package com.superscan

import android.Manifest
import android.app.Activity
import android.content.Context
import android.content.pm.PackageManager
import android.net.ConnectivityManager
import android.net.LinkProperties
import android.net.wifi.WifiManager
import android.os.Build
import android.os.Bundle
import android.os.Looper
import android.text.InputType
import android.util.TypedValue
import android.view.ViewGroup
import android.widget.Button
import android.widget.EditText
import android.widget.LinearLayout
import android.widget.ScrollView
import android.widget.TextView
import android.widget.Toast
import com.hierynomus.asn1.types.primitive.ASN1ObjectIdentifier
import com.hierynomus.smbj.SMBClient
import android.os.Handler as UiHandler
import java.net.DatagramPacket
import java.net.DatagramSocket
import java.net.Inet4Address
import java.net.InetAddress
import java.net.InetSocketAddress
import java.net.MulticastSocket
import java.net.NetworkInterface
import java.net.Socket
import java.nio.channels.SelectionKey
import java.nio.channels.Selector
import java.nio.channels.SocketChannel
import java.util.concurrent.atomic.AtomicBoolean
import java.util.concurrent.atomic.AtomicInteger
import java.util.concurrent.atomic.AtomicLong
import javax.net.ssl.SSLSocket
import javax.net.ssl.SSLSocketFactory
import kotlin.concurrent.thread


// =====================================================================================
// 1. PRIMITIVE IP MATH
// =====================================================================================
object Ip4 {
    fun bytes(ip: Int): ByteArray = byteArrayOf(
        (ip ushr 24).toByte(), (ip ushr 16).toByte(), (ip ushr 8).toByte(), ip.toByte()
    )

    fun of(a: Int, b: Int, c: Int, d: Int): Int = (a shl 24) or (b shl 16) or (c shl 8) or d

    fun str(ip: Int): String {
        val sb = StringBuilder(15)
        sb.append((ip ushr 24) and 0xFF).append('.').append((ip ushr 16) and 0xFF).append('.')
        sb.append((ip ushr 8) and 0xFF).append('.').append(ip and 0xFF)
        return sb.toString()
    }

    fun fromInet(a: InetAddress): Int {
        val b = a.address
        if (b.size != 4) return 0
        return of(b[0].toInt() and 0xFF, b[1].toInt() and 0xFF, b[2].toInt() and 0xFF, b[3].toInt() and 0xFF)
    }

    fun inet(ip: Int): InetAddress = InetAddress.getByAddress(bytes(ip))
}

class IpRange private constructor(@PublishedApi internal val o: Array<IntRange>) {

    val size: Long
        get() = o[0].count().toLong() * o[1].count() * o[2].count() * o[3].count()

    // inline so callers can `break` straight out of a full range walk
    inline fun each(sink: (Int) -> Unit) {
        for (a in o[0]) for (b in o[1]) for (c in o[2]) for (d in o[3])
            sink((a shl 24) or (b shl 16) or (c shl 8) or d)
    }

    companion object {
        fun parse(spec: String): List<IpRange> {
            val out = ArrayList<IpRange>(4)
            for (chunkRaw in spec.split(',', ';', ' ')) {
                val chunk = chunkRaw.trim()
                if (chunk.isEmpty()) continue
                val slash = chunk.indexOf('/')
                if (slash > 0) {
                    out.add(cidr(chunk.substring(0, slash), chunk.substring(slash + 1).toInt()))
                } else {
                    val parts = chunk.split('.')
                    require(parts.size == 4) { "bad range: $chunk" }
                    val r = arrayOfNulls<IntRange>(4)
                    for (i in 0..3) r[i] = span(parts[i])
                    @Suppress("UNCHECKED_CAST")
                    out.add(IpRange(r as Array<IntRange>))
                }
            }
            require(out.isNotEmpty()) { "empty range" }
            return out
        }

        private fun span(p: String): IntRange {
            val dash = p.indexOf('-')
            return if (dash < 0) {
                val v = p.toInt(); require(v in 0..255); v..v
            } else {
                val a = p.substring(0, dash).toInt()
                val b = p.substring(dash + 1).toInt()
                require(a in 0..255 && b in 0..255 && a <= b) { "bad span $p" }
                a..b
            }
        }

        private fun cidr(host: String, bits: Int): IpRange {
            require(bits in 8..32)
            val p = host.split('.').map { it.toInt() }
            require(p.size == 4)
            val base = Ip4.of(p[0], p[1], p[2], p[3])
            val mask = -1 shl (32 - bits)
            val net = base and mask
            val bcast = net or mask.inv()
            val a = (net ushr 24) and 0xFF
            val a2 = (bcast ushr 24) and 0xFF
            val b = if (bits > 16) (net ushr 16) and 0xFF else 0
            val b2 = if (bits > 16) (bcast ushr 16) and 0xFF else 255
            val c = if (bits > 24) (net ushr 8) and 0xFF else 0
            val c2 = if (bits > 24) (bcast ushr 8) and 0xFF else 255
            val d = if (bits > 24) net and 0xFF else 1
            val d2 = if (bits > 24) bcast and 0xFF else 254
            return IpRange(arrayOf(a..a2, b..b2, c..c2, d..d2))
        }
    }
}

// =====================================================================================
// 2. ZERO-ALLOC QUEUE + PRIMITIVE CONTAINERS
//    Single producer -> plain store + lazySet publish. Multi-consumer -> CAS claim
//    AFTER the read, so the producer can never recycle a slot that is mid-read.
//    The buffer is always written before the tail cursor is published (the old
//    version published first and let consumers race the store).
// =====================================================================================
class IntQueue(capacity: Int = 1 shl 12) {
    private val mask = capacity - 1
    private val buf = IntArray(capacity)
    private val head = AtomicLong(0)
    private val tail = AtomicLong(0)

    private fun slot(i: Long) = (i and mask.toLong()).toInt()

    fun offer(v: Int): Boolean {
        val t = tail.get()
        if (t - head.get() >= buf.size) return false
        buf[slot(t)] = v              // store first
        tail.lazySet(t + 1)           // then publish
        return true
    }

    fun poll(): Int {
        while (true) {
            val h = head.get()
            if (h >= tail.get()) return -1
            val v = buf[slot(h)]      // read first, claim second
            if (head.compareAndSet(h, h + 1)) return v
        }
    }

    // Non-destructive: the feeder boundary is coordinated on this, never on poll()
    fun isEmpty(): Boolean = head.get() >= tail.get()

    fun drain() {
        tail.set(head.get())
    }
}

class PortSet {
    private val keys = IntArray(128) { -1 }
    private val mask = 127
    @Volatile private var count = 0

    fun add(p: Int): Boolean {
        var i = ((p * -0x61c88647) ushr 25) and mask
        while (true) {
            val k = keys[i]
            if (k == p) return false
            if (k == -1) { keys[i] = p; count++; return true }
            i = (i + 1) and mask
        }
    }

    fun snapshot(): IntArray {
        val out = IntArray(count)
        var n = 0
        for (k in keys) if (k != -1) out[n++] = k
        return out.copyOf(n).also { it.sort() }
    }
}

class Host(val ip: Int) {
    @Volatile var alive = false
    val ports = PortSet()
    @Volatile var title: String? = null
    @Volatile var smbDialect: String? = null
    @Volatile var rpcEndpoints: Int = -1
    @Volatile var udpNames: String? = null
    @Volatile var httpPort: Int = 0
    @Volatile var lastSeen = System.currentTimeMillis()

    fun label(): String {
        val sb = StringBuilder(64)
        sb.append(Ip4.str(ip))
        udpNames?.let { sb.append("  [").append(it).append(']') }
        title?.let { sb.append("  \"").append(it.take(60)).append('"') }
        smbDialect?.let { sb.append("  smb:").append(it) }
        if (rpcEndpoints >= 0) sb.append("  msrpc-epm:").append(rpcEndpoints)
        val p = ports.snapshot()
        if (p.isNotEmpty()) {
            sb.append("  ports=")
            for (i in p.indices) { if (i > 0) sb.append(','); sb.append(p[i]) }
        }
        return sb.toString()
    }
}

// =====================================================================================
//    Primitive open-addressed host map. Probes compare the Host's own ip, so a lookup
//    is one volatile array read plus a linear scan - no boxing, no allocation, no
//    paired keys/values arrays that could desync across a grow. Structural mutation
//    (insert / grow / clear) is the only thing that ever takes the monitor.
// =====================================================================================
class HostTable {
    @Volatile private var slots: Array<Host?> = arrayOfNulls(4096)
    @Volatile private var used = 0
    private val all = ArrayList<Host>(256)

    private fun hash(ip: Int, m: Int) = ((ip * -0x61c88647) ushr 20) and m

    fun find(ip: Int): Host? {
        val s = slots
        val m = s.size - 1
        var i = hash(ip, m)
        while (true) {
            val h = s[i] ?: return null
            if (h.ip == ip) return h
            i = (i + 1) and m
        }
    }

    fun obtain(ip: Int): Host = find(ip) ?: synchronized(this) { insert(ip) }

    private fun insert(ip: Int): Host {
        find(ip)?.let { return it }
        var s = slots
        var m = s.size - 1
        if (used * 4 >= s.size * 3) {
            s = grow(s, m)
            m = s.size - 1
        }
        var i = hash(ip, m)
        while (true) {
            val h = s[i]
            if (h == null) break
            if (h.ip == ip) return h
            i = (i + 1) and m
        }
        val h = Host(ip)
        s[i] = h
        used++
        all.add(h)
        return h
    }

    private fun grow(old: Array<Host?>, m: Int): Array<Host?> {
        val n = arrayOfNulls<Host>(old.size shl 1)
        val nm = n.size - 1
        for (h in old) {
            if (h == null) continue
            var i = hash(h.ip, nm)
            while (n[i] != null) i = (i + 1) and nm
            n[i] = h
        }
        slots = n
        return n
    }

    fun size(): Int = used

    fun snapshot(): List<Host> = synchronized(this) { ArrayList(all) }

    fun snapshotSorted(): List<Host> = synchronized(this) { ArrayList(all).sortedBy { it.ip } }

    fun clear() = synchronized(this) {
        slots = arrayOfNulls(4096)
        used = 0
        all.clear()
    }
}

// =====================================================================================
// 3. BER  (manual encoder; asn-one only validates the OID)
// =====================================================================================
object Ber {
    private fun len(n: Int): ByteArray = when {
        n < 0x80 -> byteArrayOf(n.toByte())
        n < 0x100 -> byteArrayOf(0x81.toByte(), n.toByte())
        else -> byteArrayOf(0x82.toByte(), (n ushr 8).toByte(), n.toByte())
    }

    fun tlv(tag: Int, body: ByteArray): ByteArray {
        val l = len(body.size)
        val out = ByteArray(1 + l.size + body.size)
        out[0] = tag.toByte()
        System.arraycopy(l, 0, out, 1, l.size)
        System.arraycopy(body, 0, out, 1 + l.size, body.size)
        return out
    }

    fun int(v: Int): ByteArray {
        val body = when {
            v < 0x80 -> byteArrayOf(v.toByte())
            v < 0x8000 -> byteArrayOf((v ushr 8).toByte(), v.toByte())
            else -> byteArrayOf((v ushr 24).toByte(), (v ushr 16).toByte(), (v ushr 8).toByte(), v.toByte())
        }
        return tlv(0x02, body)
    }

    fun octets(s: String) = tlv(0x04, s.toByteArray(Charsets.ISO_8859_1))

    fun oid(dotted: String): ByteArray {
        @Suppress("UNUSED_VARIABLE")
        val validated = ASN1ObjectIdentifier(dotted)   // asn-one validates the arc syntax
        val arcs = dotted.split('.').map { it.toInt() }
        val body = ArrayList<Byte>(arcs.size)
        body.add((arcs[0] * 40 + arcs[1]).toByte())
        for (i in 2 until arcs.size) {
            var v = arcs[i]
            if (v < 0x80) { body.add(v.toByte()); continue }
            val stack = ArrayList<Byte>(5)
            stack.add((v and 0x7F).toByte())
            v = v ushr 7
            while (v > 0) { stack.add(((v and 0x7F) or 0x80).toByte()); v = v ushr 7 }
            for (j in stack.indices.reversed()) body.add(stack[j])
        }
        return tlv(0x06, body.toByteArray())
    }
}

// =====================================================================================
// 3b. BER DECODER - walks the TLV tree of a GetResponse and returns the sysDescr
//     OCTET STRING body. Falls back to nothing; the caller decides what to do.
//     SEQUENCE { version, community, PDU(A2) { id, err, idx, SEQ { SEQ { OID, value } } } }
// =====================================================================================
object SnmpParse {

    private class Cur(val b: ByteArray, var p: Int, val end: Int) {
        fun next(): IntArray? {
            if (p + 2 > end) return null
            val tag = b[p].toInt() and 0xFF
            var q = p + 1
            var l = b[q].toInt() and 0xFF
            q++
            if (l and 0x80 != 0) {
                val n = l and 0x7F
                if (n == 0 || n > 3 || q + n > end) return null
                l = 0
                var k = 0
                while (k < n) { l = (l shl 8) or (b[q].toInt() and 0xFF); q++; k++ }
            }
            if (l < 0 || q + l > end) return null
            p = q + l
            return intArrayOf(tag, q, l)
        }
    }

    fun sysDescr(b: ByteArray, off: Int, len: Int): String? {
        if (len < 16 || off < 0 || off + len > b.size) return null
        val end = off + len

        val root = Cur(b, off, end)
        val outer = root.next() ?: return null
        if (outer[0] != 0x30) return null

        // message body -> locate the response PDU
        val top = Cur(b, outer[1], outer[1] + outer[2])
        var pduStart = -1
        var pduLen = 0
        while (top.p < top.end) {
            val t = top.next() ?: return null
            if (t[0] == 0xA2) { pduStart = t[1]; pduLen = t[2]; break }
        }
        if (pduStart < 0) return null

        // PDU body -> the last SEQUENCE is the varbind list
        val pdu = Cur(b, pduStart, pduStart + pduLen)
        var vbStart = -1
        var vbLen = 0
        while (pdu.p < pdu.end) {
            val t = pdu.next() ?: break
            if (t[0] == 0x30) { vbStart = t[1]; vbLen = t[2] }
        }
        if (vbStart < 0) return null

        // varbind list -> varbind SEQUENCE { OID, value }
        val vbl = Cur(b, vbStart, vbStart + vbLen)
        while (vbl.p < vbl.end) {
            val vb = vbl.next() ?: break
            if (vb[0] != 0x30) continue
            val inner = Cur(b, vb[1], vb[1] + vb[2])
            inner.next() ?: continue                    // OID
            val value = inner.next() ?: continue        // value
            if (value[0] == 0x04 && value[2] > 0) {
                return String(b, value[1], value[2], Charsets.ISO_8859_1)
                    .replace(Regex("\\s+"), " ")
                    .trim()
                    .takeIf { it.isNotEmpty() }
            }
        }
        return null
    }
}

// =====================================================================================
// 4. EVENTS
// =====================================================================================
sealed class Ev {
    class Up(val ip: Int) : Ev()
    class Open(val ip: Int, val port: Int) : Ev()
    class Detail(val ip: Int, val text: String) : Ev()
    class Progress(val done: Int, val total: Int, val phase: String) : Ev()
    class Log(val msg: String) : Ev()
    class Finished(val summary: String) : Ev()
}

// =====================================================================================
// 5. SCAN ENGINE
// =====================================================================================
class ScanEngine(private val ctx: Context) {

    companion object {
        const val PING_WORKERS = 256
        const val SWEEP_LANES = 10
        const val DEEP_WORKERS = 48
        const val BANNER_WORKERS = 4
        const val CHANNEL_BATCH = 256
        const val SWEEP_TIMEOUT = 320
        const val DEEP_TIMEOUT = 420
        const val DISCOVERY_CAPACITY = 4096

        val SWEEP_PORTS = intArrayOf(80, 443, 445, 5555, 22, 8080, 3389, 5900, 139, 23, 8000, 8888)
        val DEEP_PORTS = intArrayOf(
            21, 22, 23, 80, 135, 139, 443, 445, 515, 548, 631, 1883, 3306, 3389,
            5000, 5555, 5556, 5900, 5901, 6379, 8000, 8080, 8081, 8443, 8888, 9000, 9100, 62078
        )
        val NAMES = mapOf(
            21 to "ftp", 22 to "ssh", 23 to "telnet", 80 to "http", 135 to "msrpc",
            139 to "netbios", 443 to "https", 445 to "smb", 548 to "afp", 631 to "ipp",
            1883 to "mqtt", 3306 to "mysql", 3389 to "rdp", 5555 to "adb", 5900 to "vnc",
            5901 to "vnc", 6379 to "redis", 8080 to "http-alt", 8443 to "https-alt",
            9100 to "jetdirect", 62098 to "iphone-sync", 62078 to "iphone-sync"
        )
    }

    // The single event sink. Everything routes through here - no bus, no dispatch lock.
    @Volatile var emit: (Ev) -> Unit = {}

    private val table = HostTable()
    private val running = AtomicBoolean(false)
    private val done = AtomicInteger(0)
    private val total = AtomicInteger(1)
    private val workers = ArrayList<Thread>(PING_WORKERS)
    private var coordinator: Thread? = null
    private var phaseRanges: List<IpRange> = emptyList()

    // ---------------------------------------------------------------- banner pump
    private val discoveryIps = IntQueue(DISCOVERY_CAPACITY)
    private val discoveryPorts = IntQueue(DISCOVERY_CAPACITY)
    private val bannerWorkers = ArrayList<Thread>(BANNER_WORKERS)

    // producers are the NIO lane threads; serialising the enqueue keeps the queue
    // itself a plain single-producer ring while still costing nothing per call
    @Synchronized
    private fun enqueueDiscovery(ip: Int, port: Int) {
        if (!discoveryIps.offer(ip)) return
        discoveryPorts.offer(port)
    }

    private fun initBannerExecutor() {
        synchronized(bannerWorkers) {
            if (bannerWorkers.isNotEmpty()) return
            for (i in 0 until BANNER_WORKERS) {
                val t = thread(isDaemon = true, name = "nl-banners-$i") {
                    var spins = 0
                    while (running.get()) {
                        val ip = discoveryIps.poll()
                        if (ip == -1) {
                            if (!running.get()) break
                            if (++spins < 64) Thread.onSpinWait() else { spins = 0; runCatching { Thread.sleep(3) } }
                            continue
                        }
                        spins = 0
                        val port = discoveryPorts.poll()
                        if (port == -1) continue
                        val h = table.find(ip) ?: continue
                        try {
                            when (port) {
                                80, 8080, 8000, 8888, 443, 8443 -> {
                                    if (h.httpPort == 0) h.httpPort = port
                                    val t = grabTitle(ip, port, port == 443 || port == 8443)
                                    if (t != null) { h.title = t; emit(Ev.Detail(ip, "title: $t")) }
                                }
                                445 -> {
                                    val d = smbDialect(ip)
                                    if (d != null) { h.smbDialect = d; emit(Ev.Detail(ip, "smb $d")) }
                                }
                                135 -> {
                                    val n = rpcEndpoints(ip)
                                    if (n >= 0) { h.rpcEndpoints = n; emit(Ev.Detail(ip, "msrpc epm")) }
                                }
                                5555 -> {
                                    val b = adbBanner(ip)
                                    if (b != null) emit(Ev.Detail(ip, "adb: $b"))
                                }
                            }
                        } catch (_: Throwable) {}
                    }
                }
                bannerWorkers.add(t)
            }
        }
    }

    fun hosts(): List<Host> = table.snapshotSorted()
    fun isRunning() = running.get()

    // ---------------------------------------------------------------- topology
    fun autoRange(): String? {
        val cm = ctx.getSystemService(Context.CONNECTIVITY_SERVICE) as? ConnectivityManager ?: return null
        val lp: LinkProperties = try {
            cm.getLinkProperties(cm.activeNetwork) ?: return null
        } catch (t: Throwable) { return null }

        for (addr in lp.linkAddresses) {
            val ia = addr.address
            if (ia !is Inet4Address || ia.isLoopbackAddress) continue
            val prefix = addr.prefixLength
            if (prefix < 16) continue
            val self = Ip4.fromInet(ia)
            val bits = if (prefix > 24) 24 else prefix
            val mask = -1 shl (32 - bits)
            val net = self and mask
            val a = (net ushr 24) and 0xFF
            val b = (net ushr 16) and 0xFF
            val c = (net ushr 8) and 0xFF
            return when {
                bits >= 24 -> "$a.$b.$c.1-254"
                bits >= 16 -> "$a.$b.0-255.1-254"
                else -> "$a.0-255.0-255.1-254"
            }
        }
        return null
    }

    fun gateway(): Int? {
        val wm = ctx.applicationContext.getSystemService(Context.WIFI_SERVICE) as? WifiManager ?: return null
        @Suppress("DEPRECATION")
        val dhcp = wm.dhcpInfo ?: return null
        if (dhcp.gateway == 0) return null
        return Integer.reverseBytes(dhcp.gateway)
    }

    // ---------------------------------------------------------------- lifecycle
    fun start(spec: String) {
        if (!running.compareAndSet(false, true)) return

        table.clear()
        discoveryIps.drain()
        discoveryPorts.drain()
        synchronized(bannerWorkers) { bannerWorkers.clear() }
        initBannerExecutor()

        val ranges = IpRange.parse(spec)
        val count = ranges.sumOf { it.size }
        require(count in 1L..4_000_000L) { "range too large: $count" }
        total.set(count.toInt())
        done.set(0)

        coordinator = thread(name = "nl-coord", isDaemon = true) {
            try {
                runPipeline(ranges)
            } catch (t: Throwable) {
                emit(Ev.Log("fatal: ${t.message}"))
            } finally {
                running.set(false)
                stopWorkers()
                val ports = table.snapshot().sumOf { it.ports.snapshot().size }
                emit(Ev.Finished("${table.size()} hosts / $ports open ports"))
            }
        }
    }

    fun stop() {
        running.set(false)
        stopWorkers()

        synchronized(bannerWorkers) {
            for (b in bannerWorkers) runCatching { b.interrupt() }
            bannerWorkers.clear()
        }
        discoveryIps.drain()
        discoveryPorts.drain()

        coordinator?.interrupt()
        coordinator = null
    }

    private fun stopWorkers() {
        synchronized(workers) {
            for (w in workers) runCatching { w.interrupt() }
            workers.clear()
        }
    }

    // ---------------------------------------------------------------- pipeline
    private fun runPipeline(ranges: List<IpRange>) {
        phaseRanges = ranges

        // TIER 1: ICMP
        phase("icmp", PING_WORKERS) { ip ->
            if (ping(ip, 420)) {
                markAlive(ip)
                emit(Ev.Up(ip))
            }
        }
        emit(Ev.Log("icmp tier complete: ${table.size()} responsive"))
        if (!running.get()) return

        // TIER 2: selective TCP on everything that stayed silent
        val silent = table.snapshot().filter { !it.alive }.map { it.ip }
        if (silent.isNotEmpty() && running.get()) {
            phaseSweep(silent.toIntArray(), SWEEP_PORTS, SWEEP_TIMEOUT, SWEEP_LANES, "sweep")
        }
        if (!running.get()) return

        // TIER 3: deep fingerprint on confirmed hosts - exactly once
        val live = table.snapshot().count { it.alive }
        if (live > 0) {
            done.set(0)
            total.set(live)
            phase("deep", DEEP_WORKERS) { ip ->
                val h = table.find(ip) ?: return@phase
                phaseSweep(intArrayOf(ip), DEEP_PORTS, DEEP_TIMEOUT, 1, null)
                if (h.alive) udpBundle(h)
            }
        }
        if (!running.get()) return

        // TIER 4: link-local multicast
        emit(Ev.Log("multicast tier"))
        runCatching {
            MdnsScanner(ctx).sweep(1500) { ip, name ->
                val h = table.obtain(ip)
                h.alive = true
                h.udpNames = h.udpNames?.let { "$it, $name" } ?: name
                emit(Ev.Detail(ip, name))
            }
        }
    }

    /**
     * Phase runner. The feeder publishes the boundary through `feeding` and the workers
     * only ever consult the non-destructive isEmpty(); nothing is killed early and the
     * coordinator simply joins instead of guessing from a progress counter.
     */
    private inline fun phase(tag: String, n: Int, crossinline body: (Int) -> Unit) {
        val q = IntQueue(1 shl 12)
        val feeding = AtomicBoolean(true)
        val ws = ArrayList<Thread>(n)

        for (i in 0 until n) {
            ws.add(thread(isDaemon = true, name = "nl-$tag-$i") {
                var spins = 0
                while (running.get()) {
                    val ip = q.poll()
                    if (ip == -1) {
                        // boundary reached AND drained -> done; otherwise wait for more
                        if (!feeding.get() && q.isEmpty()) break
                        if (++spins < 64) Thread.onSpinWait()
                        else { spins = 0; runCatching { Thread.sleep(0, 200_000) } }
                        continue
                    }
                    spins = 0
                    try { body(ip) } catch (_: Throwable) {}
                    val d = done.incrementAndGet()
                    if (d and 0x3F == 0) emit(Ev.Progress(d, total.get(), tag))
                }
            })
        }
        synchronized(workers) { workers.addAll(ws) }

        val targets: List<IpRange> = if (tag == "icmp") {
            phaseRanges
        } else {
            val liveIps = table.snapshot().filter { it.alive }
            IpRange.parse(liveIps.joinToString(",") { Ip4.str(it.ip) }.ifEmpty { "0.0.0.0" })
        }

        feeder@ for (r in targets) {
            r.each { ip ->
                if (!running.get()) break@feeder
                while (running.get() && !q.offer(ip)) {
                    runCatching { Thread.sleep(0, 300_000) }
                }
            }
        }
        feeding.set(false)

        for (w in ws) {
            runCatching { w.join(20_000) }
            if (w.isAlive) runCatching { w.interrupt() }
        }
        synchronized(workers) { workers.removeAll(ws.toSet()) }
        emit(Ev.Progress(done.get(), total.get(), tag))
    }

    /** Batched non-blocking connect sweep: one timeout window per channel batch. */
    fun phaseSweep(ips: IntArray, ports: IntArray, timeoutMs: Int, lanes: Int, tag: String?) {
        if (ips.isEmpty()) return
        val targets = LongArray(ips.size * ports.size)
        var k = 0
        for (ip in ips) for (p in ports) targets[k++] = (ip.toLong() shl 20) or p.toLong()
        val cursor = AtomicInteger(0)
        val laneThreads = ArrayList<Thread>(lanes)

        for (l in 0 until lanes) {
            val t = thread(isDaemon = true, name = "nl-nio-$l") {
                val sel = Selector.open()
                try {
                    while (running.get()) {
                        val from = cursor.getAndAdd(CHANNEL_BATCH)
                        if (from >= targets.size) break
                        val to = minOf(from + CHANNEL_BATCH, targets.size)
                        window(sel, targets, from, to, timeoutMs)
                    }
                } catch (_: Throwable) {
                } finally { runCatching { sel.close() } }
            }
            laneThreads.add(t)
        }
        synchronized(workers) { laneThreads.forEach { workers.add(it) } }
        for (t in laneThreads) t.join()
        synchronized(workers) { workers.removeAll(laneThreads.toSet()) }
        tag?.let { emit(Ev.Progress(done.get(), total.get(), it)) }
    }

    private fun window(sel: Selector, targets: LongArray, from: Int, to: Int, timeoutMs: Int) {
        val open = ArrayList<SocketChannel>(to - from)

        // 1. Register channels in non-blocking mode
        for (i in from until to) {
            if (!running.get()) break
            val t = targets[i]
            val ip = (t ushr 20).toInt()
            val port = (t and 0xFFFFF).toInt()
            var ch: SocketChannel? = null
            try {
                ch = SocketChannel.open()
                ch.configureBlocking(false)
                if (ch.connect(InetSocketAddress(Ip4.inet(ip), port))) {
                    onOpen(ip, port)
                    ch.close()
                } else {
                    ch.register(sel, SelectionKey.OP_CONNECT, t)
                    open.add(ch)
                }
            } catch (_: Throwable) {
                runCatching { ch?.close() }
            }
        }

        // 2. Drive the Selector event loop until deadline or empty
        val deadline = System.currentTimeMillis() + timeoutMs
        while (open.isNotEmpty() && running.get()) {
            val left = deadline - System.currentTimeMillis()
            if (left <= 0) break

            val n = sel.select(left)
            if (n > 0) {
                val it = sel.selectedKeys().iterator()
                while (it.hasNext()) {
                    val key = it.next()
                    it.remove()

                    val ch = key.channel() as SocketChannel
                    val t = key.attachment() as Long
                    if (key.isConnectable) {
                        val ok = runCatching { ch.finishConnect() }.getOrDefault(false)
                        if (ok) onOpen((t ushr 20).toInt(), (t and 0xFFFFF).toInt())
                    }
                    runCatching { key.cancel() }
                    runCatching { ch.close() }
                }
            } else if (System.currentTimeMillis() >= deadline) {
                break
            }

            open.removeAll { !it.isOpen }
        }

        // 3. Absolute cleanup safety-rail for anything left pending
        for (ch in open) {
            runCatching { ch.keyFor(sel)?.cancel() }
            runCatching { ch.close() }
        }
        runCatching { sel.selectedKeys().clear() }
    }

    // ---------------------------------------------------------------- port open
    private fun onOpen(ip: Int, port: Int) {
        val h = table.obtain(ip)
        if (!h.alive) { h.alive = true; emit(Ev.Up(ip)) }
        if (!h.ports.add(port)) return
        h.lastSeen = System.currentTimeMillis()
        emit(Ev.Open(ip, port))
        NAMES[port]?.let { emit(Ev.Detail(ip, it)) }

        when (port) {
            80, 8080, 8000, 8888, 443, 8443, 445, 135, 5555 -> enqueueDiscovery(ip, port)
        }
    }

    private fun markAlive(ip: Int) {
        val h = table.obtain(ip)
        h.alive = true
        h.lastSeen = System.currentTimeMillis()
    }

    // ---------------------------------------------------------------- probes
    private fun ping(ip: Int, timeoutMs: Int): Boolean {
        if (!running.get()) return false
        val addr = Ip4.inet(ip)
        if (runCatching { addr.isReachable(timeoutMs) }.getOrDefault(false)) return true
        return tcpProbe(ip, timeoutMs / 2)
    }

    /** Connection refused still proves the stack is up; only a hard timeout moves on. */
    private fun tcpProbe(ip: Int, timeoutMs: Int): Boolean {
        var s: Socket? = null
        try {
            for (port in intArrayOf(445, 80, 443, 22)) {
                if (!running.get()) return false
                try {
                    s = Socket()
                    s.connect(InetSocketAddress(Ip4.inet(ip), port), timeoutMs)
                    return true
                } catch (_: java.net.ConnectException) {
                    return true
                } catch (_: Throwable) {
                } finally {
                    runCatching { s?.close() }
                    s = null
                }
            }
        } catch (_: Throwable) {
            return false
        }
        return false
    }

    private fun grabTitle(ip: Int, port: Int, tls: Boolean): String? {
        var s: Socket? = null
        try {
            val raw = Socket()
            raw.connect(InetSocketAddress(Ip4.inet(ip), port), 900)
            raw.soTimeout = 1200
            s = if (tls) {
                (SSLSocketFactory.getDefault() as SSLSocketFactory)
                    .createSocket(raw, Ip4.str(ip), port, true) as SSLSocket
            } else raw
            val host = Ip4.str(ip) + if (port == 80 || port == 443) "" else ":$port"
            val out = s.getOutputStream()
            out.write("GET / HTTP/1.0\r\nHost: $host\r\nUser-Agent: NetLens/1.0\r\nConnection: close\r\n\r\n".toByteArray())
            out.flush()
            val buf = ByteArray(4096)
            val sb = StringBuilder(512)
            val input = s.getInputStream()
            var guard = 0
            while (guard++ < 8) {
                val read = input.read(buf)
                if (read <= 0) break
                sb.append(String(buf, 0, read, Charsets.ISO_8859_1))
                if (sb.length > 6000) break
            }
            val m = Regex("<title[^>]*>([^<]{1,180})", RegexOption.IGNORE_CASE).find(sb)
            return m?.groupValues?.get(1)?.trim()?.replace(Regex("\\s+"), " ")?.takeIf { it.isNotEmpty() }
                ?: sb.lineSequence().firstOrNull { it.startsWith("Server:") }?.trim()
        } catch (_: Throwable) { return null } finally { runCatching { s?.close() } }
    }

    private fun smbDialect(ip: Int): String? {
        val client = SMBClient()
        return try {
            val conn = client.connect(Ip4.str(ip), 445)
            try {
                runCatching {
                    conn.javaClass.getMethod("getNegotiatedDialect").invoke(conn)?.toString()
                }.getOrNull() ?: "smb2"
            } finally { runCatching { conn.close() } }
        } catch (_: Throwable) { null } finally { runCatching { client.close() } }
    }

    private fun adbBanner(ip: Int): String? {
        var s: Socket? = null
        return try {
            s = Socket()
            s.connect(InetSocketAddress(Ip4.inet(ip), 5555), 700)
            s.soTimeout = 600
            val b = ByteArray(32)
            val n = s.getInputStream().read(b)
            if (n > 0) String(b, 0, n).trim() else null
        } catch (_: Throwable) { null } finally { runCatching { s?.close() } }
    }

    /** MSRPC endpoint mapper bind (UUID e1af8308-5d1f-11c9-91a4-08002b14a0fa v3.0). */
    private fun rpcEndpoints(ip: Int): Int {
        var s: Socket? = null
        return try {
            s = Socket()
            s.connect(InetSocketAddress(Ip4.inet(ip), 135), 800)
            s.soTimeout = 1200
            val uuid = byteArrayOf(
                0xE1.toByte(), 0xAF.toByte(), 0x83.toByte(), 0x08, 0x5D, 0x1F, 0x11, 0xC9.toByte(),
                0x91.toByte(), 0xA4.toByte(), 0x08, 0x00, 0x2B, 0x14, 0xA0.toByte(), 0xFA.toByte()
            )
            val body = ByteArray(16 + 4 + 4 + 4 + 4 + 2 + 2)
            var o = 0
            System.arraycopy(uuid, 0, body, o, 16); o += 16
            body[o++] = 3; body[o++] = 0
            body[o++] = 0; body[o++] = 0
            o += 4
            body[o++] = 0; body[o++] = 0
            val pkt = ByteArray(16 + body.size)
            pkt[0] = 5; pkt[1] = 0; pkt[2] = 11; pkt[3] = 3
            pkt[8] = (pkt.size and 0xFF).toByte()
            pkt[9] = ((pkt.size ushr 8) and 0xFF).toByte()
            System.arraycopy(body, 0, pkt, 16, body.size)
            s.getOutputStream().apply { write(pkt); flush() }

            val hdr = ByteArray(16)
            if (readFully(s, hdr, 16) < 16) return -1
            if (hdr[2].toInt() != 12) return -1
            0
        } catch (_: Throwable) { -1 } finally { runCatching { s?.close() } }
    }

    private fun readFully(s: Socket, buf: ByteArray, len: Int): Int {
        var off = 0
        while (off < len) {
            val n = s.getInputStream().read(buf, off, len - off)
            if (n <= 0) break
            off += n
        }
        return off
    }

    // ---------------------------------------------------------------- UDP bundle
    private fun udpBundle(h: Host) {
        thread(isDaemon = true, name = "nl-udp-${h.ip}") {
            var sock: DatagramSocket? = null
            try {
                sock = DatagramSocket()
                sock.soTimeout = 100
                val ip = Ip4.inet(h.ip)

                send(sock, ip, 5353, mdnsQuery("_services._dns-sd._udp.local"))
                send(sock, ip, 5353, mdnsQuery("_http._tcp.local"))
                send(sock, ip, 137, netbiosNstat())
                send(sock, ip, 1900, ssdpSearch())
                send(sock, ip, 161, snmpGet("1.3.6.1.2.1.1.1.0"))

                val names = ArrayList<String>(4)
                val buf = ByteArray(2048)
                val deadline = System.currentTimeMillis() + 400

                while (System.currentTimeMillis() < deadline) {
                    val p = DatagramPacket(buf, buf.size)
                    try {
                        sock.receive(p)
                    } catch (_: Exception) {
                        if (System.currentTimeMillis() >= deadline || names.isNotEmpty()) break
                        continue
                    }

                    when (p.port) {
                        5353 -> DnsParse.labels(p.data, p.length).take(3).forEach { names.add(it) }
                        137 -> NetbiosParse.names(p.data, p.length).take(3).forEach { names.add(it) }
                        1900 -> {
                            val text = String(p.data, p.offset, p.length, Charsets.ISO_8859_1)
                            names.add("upnp:" + header(text, "SERVER"))
                        }
                        161 -> {
                            // walk the BER tree to the sysDescr literal, fall back to a scrub
                            val descr = SnmpParse.sysDescr(p.data, p.offset, p.length)
                                ?: printable(p.data, p.offset, p.length).take(48)
                            if (descr.isNotEmpty()) names.add("snmp:" + descr.take(48))
                        }
                        else -> names.add("udp/${p.port}")
                    }
                }

                if (names.isNotEmpty()) {
                    val joined = names.distinct().joinToString(", ")
                    h.udpNames = joined
                    emit(Ev.Detail(h.ip, joined))
                }
            } catch (_: Throwable) {
            } finally {
                runCatching { sock?.close() }
            }
        }
    }

    private fun send(s: DatagramSocket, to: InetAddress, port: Int, data: ByteArray) {
        runCatching { s.send(DatagramPacket(data, data.size, to, port)) }
    }

    private fun header(text: String, key: String): String =
        text.lineSequence().firstOrNull { it.startsWith("$key:", true) }?.substringAfter(':')?.trim() ?: "?"

    private fun printable(b: ByteArray, off: Int, len: Int): String {
        val sb = StringBuilder(64)
        for (i in off until off + len) {
            val c = b[i].toInt() and 0xFF
            if (c in 32..126) sb.append(c.toChar())
        }
        return sb.toString().replace(Regex("\\s+"), " ").trim()
    }

    private fun mdnsQuery(name: String): ByteArray {
        val out = java.io.ByteArrayOutputStream()
        out.write(byteArrayOf(0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0))
        for (lbl in name.split('.')) { out.write(lbl.length); out.write(lbl.toByteArray()) }
        out.write(0)
        out.write(byteArrayOf(0, 12, 0, 1))
        return out.toByteArray()
    }

    private fun netbiosNstat(): ByteArray {
        val q = byteArrayOf(
            0x20, 0x43, 0x4B, 0x41, 0x41, 0x41, 0x41, 0x41, 0x41, 0x41, 0x41, 0x41,
            0x41, 0x41, 0x41, 0x41, 0x41, 0x41, 0x41, 0x41, 0x41, 0x41, 0x41, 0x41,
            0x41, 0x41, 0x41, 0x41, 0x41, 0x41, 0x41, 0x41, 0x41, 0x00,
            0x00, 0x21, 0x00, 0x01
        )
        val pkt = ByteArray(12 + q.size)
        pkt[0] = 0x82.toByte(); pkt[1] = 0x28
        pkt[5] = 1
        System.arraycopy(q, 0, pkt, 12, q.size)
        return pkt
    }

    private fun ssdpSearch(): ByteArray =
        ("M-SEARCH * HTTP/1.1\r\nHOST: 239.255.255.250:1900\r\nMAN: \"ssdp:discover\"\r\n" +
            "MX: 2\r\nST: ssdp:all\r\n\r\n").toByteArray()

    private fun snmpGet(oid: String): ByteArray {
        val varbind = Ber.tlv(0x30, Ber.oid(oid) + Ber.tlv(0x05, ByteArray(0)))
        val pdu = Ber.tlv(0xA0, Ber.int(0x4E4C) + Ber.int(0) + Ber.int(0) + Ber.tlv(0x30, varbind))
        return Ber.tlv(0x30, Ber.int(1) + Ber.octets("public") + pdu)
    }
}

// =====================================================================================
// 6. DNS / NETBIOS PARSERS
// =====================================================================================
object DnsParse {
    fun labels(buf: ByteArray, len: Int): List<String> {
        val out = ArrayList<String>(8)
        if (len <= 12) return out
        var p = 12
        var guard = 0
        while (p + 12 < len && guard++ < 400) {
            p = skipName(buf, len, p)
            if (p + 10 > len) break
            val type = ((buf[p].toInt() and 0xFF) shl 8) or (buf[p + 1].toInt() and 0xFF)
            val rdlen = ((buf[p + 8].toInt() and 0xFF) shl 8) or (buf[p + 9].toInt() and 0xFF)
            val rd = p + 10
            if (rd + rdlen > len) break
            when (type) {
                12 -> readName(buf, len, rd)?.let { out.add(it) }
                33 -> if (rdlen > 6) readName(buf, len, rd + 6)?.let { out.add(it) }
                16 -> out.add(trimTxt(buf, rd, rdlen))
            }
            p = rd + rdlen
        }
        return out
    }

    private fun trimTxt(buf: ByteArray, off: Int, len: Int): String {
        val sb = StringBuilder(len)
        var i = off
        while (i < off + len) {
            val l = buf[i].toInt() and 0xFF
            if (l == 0 || i + 1 + l > off + len) break
            sb.append(String(buf, i + 1, l, Charsets.ISO_8859_1)).append(' ')
            i += 1 + l
        }
        return sb.toString().trim()
    }

    private fun skipName(buf: ByteArray, len: Int, start: Int): Int {
        var p = start
        while (p < len) {
            val l = buf[p].toInt() and 0xFF
            if (l == 0) return p + 1
            if (l and 0xC0 == 0xC0) return p + 2
            p += 1 + l
        }
        return len
    }

    private fun readName(buf: ByteArray, len: Int, start: Int): String? {
        val sb = StringBuilder(48)
        var p = start
        var hops = 0
        while (p < len && hops < 64) {
            val l = buf[p].toInt() and 0xFF
            if (l == 0) break
            if (l and 0xC0 == 0xC0) {
                if (p + 1 >= len) break
                p = ((l and 0x3F) shl 8) or (buf[p + 1].toInt() and 0xFF)
                hops++
                continue
            }
            if (p + 1 + l > len) break
            if (sb.isNotEmpty()) sb.append('.')
            sb.append(String(buf, p + 1, l, Charsets.ISO_8859_1))
            p += 1 + l
        }
        return sb.toString().removeSuffix(".local").takeIf { it.isNotEmpty() }
    }
}

object NetbiosParse {
    fun names(buf: ByteArray, len: Int): List<String> {
        if (len < 57) return emptyList()
        val count = buf[56].toInt() and 0xFF
        var p = 57
        val out = ArrayList<String>(4)
        var i = 0
        while (i < count && p + 18 <= len) {
            val raw = String(buf, p, 15, Charsets.ISO_8859_1).trim()
            if (raw.isNotEmpty()) out.add(raw)
            p += 18
            i++
        }
        return out
    }
}

// =====================================================================================
// 7. mDNS (raw multicast only - NsdManager binder is bypassed entirely)
// =====================================================================================
class MdnsScanner(private val ctx: Context) {

    fun sweep(durationMs: Long, s: (Int, String) -> Unit) {
        val wm = ctx.applicationContext.getSystemService(Context.WIFI_SERVICE) as WifiManager
        val lock = wm.createMulticastLock("netlens-mdns").apply { setReferenceCounted(false); acquire() }
        try {
            rawMulticast(durationMs, s)
        } finally {
            runCatching { if (lock.isHeld) lock.release() }
        }
    }

    private fun rawMulticast(durationMs: Long, s: (Int, String) -> Unit) {
        var sock: MulticastSocket? = null
        var selector: Selector? = null
        try {
            sock = MulticastSocket()
            sock.reuseAddress = true
            sock.timeToLive = 255

            val group = InetAddress.getByName("224.0.0.251")
            val nif = NetworkInterface.getNetworkInterfaces().toList()
                .firstOrNull { n -> n.isUp && !n.isLoopback && n.inetAddresses.toList().any { it is Inet4Address } }
            nif?.let { sock.networkInterface = it }

            runCatching { sock.joinGroup(group) }

            val channel = sock.channel
            if (channel != null) {
                channel.configureBlocking(false)
                selector = Selector.open()
                channel.register(selector, SelectionKey.OP_READ)
            }

            val q = buildQuery(listOf(
                "_services._dns-sd._udp.local", "_http._tcp.local", "_smb._tcp.local",
                "_workstation._tcp.local", "_googlecast._tcp.local", "_ipp._tcp.local"
            ))
            sock.send(DatagramPacket(q, q.size, group, 5353))

            val buf = java.nio.ByteBuffer.allocate(2048)
            val end = System.currentTimeMillis() + durationMs
            var seen = 0

            while (System.currentTimeMillis() < end && seen < 512) {
                val left = end - System.currentTimeMillis()
                if (left <= 0) break

                if (selector != null) {
                    val selected = selector.select(left)
                    if (selected == 0) continue

                    val it = selector.selectedKeys().iterator()
                    while (it.hasNext()) {
                        val key = it.next()
                        it.remove()
                        if (!key.isReadable) continue

                        buf.clear()
                        val src = channel?.receive(buf) as? InetSocketAddress ?: continue
                        val ip = Ip4.fromInet(src.address)
                        if (ip == 0) continue

                        // bounds: a DNS header alone is 12 bytes, cap the payload too
                        val length = buf.position()
                        if (length <= 12 || length > buf.capacity()) continue
                        val names = DnsParse.labels(buf.array(), length)
                        if (names.isNotEmpty()) { seen++; s(ip, names.joinToString(",").take(120)) }
                    }
                } else {
                    sock.soTimeout = 100
                    val p = DatagramPacket(ByteArray(2048), 2048)
                    try {
                        sock.receive(p)
                        val addr = p.address
                        if (addr is Inet4Address && p.length > 12) {
                            val ip = Ip4.fromInet(addr)
                            val names = DnsParse.labels(p.data, p.length)
                            if (ip != 0 && names.isNotEmpty()) { seen++; s(ip, names.joinToString(",").take(120)) }
                        }
                    } catch (_: Exception) {
                        if (System.currentTimeMillis() >= end) break
                    }
                }
            }
        } catch (_: Throwable) {
        } finally {
            runCatching { selector?.close() }
            runCatching { sock?.leaveGroup(InetAddress.getByName("224.0.0.251")) }
            runCatching { sock?.close() }
        }
    }

    private fun buildQuery(names: List<String>): ByteArray {
        val out = java.io.ByteArrayOutputStream()
        out.write(byteArrayOf(0, 0, 0, 0))
        out.write(byteArrayOf((names.size ushr 8).toByte(), names.size.toByte()))
        out.write(byteArrayOf(0, 0, 0, 0, 0, 0))
        for (n in names) {
            for (lbl in n.split('.')) { out.write(lbl.length); out.write(lbl.toByteArray()) }
            out.write(0)
            out.write(byteArrayOf(0, 12, 0, 1))
        }
        return out.toByteArray()
    }

    companion object {
        val TYPES = arrayOf(
            "_services._dns-sd._udp", "_http._tcp", "_smb._tcp", "_adb-tls-connect._tcp",
            "_workstation._tcp", "_raop._tcp", "_googlecast._tcp", "_ipp._tcp", "_ssh._tcp"
        )
    }
}

// =====================================================================================
// 8. ACTIVITY
// =====================================================================================
class SuperScanActivity : Activity() {

    private lateinit var engine: ScanEngine
    private lateinit var input: EditText
    private lateinit var status: TextView
    private lateinit var results: TextView
    private lateinit var log: TextView
    private val ui = UiHandler(Looper.getMainLooper())
    private val sink = UiSink()
    private val renderTick = object : Runnable {
        override fun run() {
            render()
            if (engine.isRunning()) ui.postDelayed(this, 300)
        }
    }

    inner class UiSink {
        fun on(e: Ev) {
            ui.post {
                when (e) {
                    is Ev.Up -> append(log, "+ ${Ip4.str(e.ip)} up")
                    is Ev.Open -> append(log, "  ${Ip4.str(e.ip)}:${e.port} ${ScanEngine.NAMES[e.port] ?: ""}")
                    is Ev.Detail -> append(log, "  ~ ${Ip4.str(e.ip)} ${e.text}")
                    is Ev.Progress -> status.text = "${e.phase}: ${e.done}/${e.total}"
                    is Ev.Log -> append(log, "# ${e.msg}")
                    is Ev.Finished -> { status.text = "done — ${e.summary}"; render() }
                }
            }
        }
    }

    private fun append(tv: TextView, line: String) {
        tv.append(line + "\n")
        if (tv.text.length > 40_000) tv.text = tv.text.takeLast(20_000)
    }

    override fun onCreate(b: Bundle?) {
        super.onCreate(b)
        CrashGuard.install(this)
        engine = ScanEngine(this)
        engine.emit = { e -> sink.on(e) }
        buildUi()
        requestPerms()
        ui.post {
            CrashGuard.read(1200)?.let { append(log, "# previous run crashed — tail of crash.txt:\n$it") }
            thread(isDaemon = true, name = "nl-watchdog") {
                while (!isFinishing) {
                    try {
                        Thread.sleep(4000)
                        if (engine.isRunning()) {
                            val sb = java.lang.StringBuilder()
                            sb.append("\n=== WATCHDOG THREAD DUMP ===\n")
                            for ((t, stack) in Thread.getAllStackTraces()) {
                                if (t.name.startsWith("nl-")) {
                                    sb.append("Thread: ${t.name} [State: ${t.state}]\n")
                                    stack.take(4).forEach { element -> sb.append("  at $element\n") }
                                    sb.append("\n")
                                }
                            }
                            sb.append("=============================\n")
                            ui.post { append(log, sb.toString()) }
                        }
                    } catch (_: Throwable) {
                    }
                }
            }
        }
    }

    override fun onDestroy() {
        engine.stop()
        engine.emit = {}
        ui.removeCallbacksAndMessages(null)
        super.onDestroy()
    }

    private fun buildUi() {
        val root = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setPadding(dp(14), dp(20), dp(14), dp(14))
        }

        root.addView(TextView(this).apply {
            text = "SuperScan"
            setTextSize(TypedValue.COMPLEX_UNIT_SP, 22f)
        })

        input = EditText(this).apply {
            hint = "10.0.1-7.1-254  |  192.168.1.0/24  (blank = auto)"
            inputType = InputType.TYPE_CLASS_TEXT
            setTextSize(TypedValue.COMPLEX_UNIT_SP, 14f)
            setSingleLine()
        }
        root.addView(input)

        val row = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        row.addView(btn("Auto") {
            val r = engine.autoRange()
            if (r == null) toast("no IPv4 link") else input.setText(r)
        })
        row.addView(btn("Scan") { launch(false) })
        row.addView(btn("mDNS") { launch(true) })
        row.addView(btn("Stop") { engine.stop(); status.text = "stopped" })
        root.addView(row)

        status = TextView(this).apply { text = "idle"; setTextSize(TypedValue.COMPLEX_UNIT_SP, 12f) }
        root.addView(status)

        results = TextView(this).apply {
            setTextSize(TypedValue.COMPLEX_UNIT_SP, 11f)
            typeface = android.graphics.Typeface.MONOSPACE
            setTextIsSelectable(true)
        }
        root.addView(results)

        log = TextView(this).apply {
            setTextSize(TypedValue.COMPLEX_UNIT_SP, 10f)
            typeface = android.graphics.Typeface.MONOSPACE
        }
        root.addView(log)

        setContentView(ScrollView(this).apply { addView(root) })
    }

    private fun btn(label: String, action: () -> Unit) = Button(this).apply {
        text = label
        setTextSize(TypedValue.COMPLEX_UNIT_SP, 12f)
        layoutParams = LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
        setOnClickListener { action() }
    }

    private fun launch(mdnsOnly: Boolean) {
        if (engine.isRunning()) { toast("already running"); return }
        log.text = ""
        ui.post(renderTick)
        if (mdnsOnly) {
            status.text = "mDNS"
            thread(isDaemon = true) {
                MdnsScanner(this).sweep(6000) { ip, name ->
                    ui.post { append(log, "* ${Ip4.str(ip)} $name") }
                }
                ui.post { status.text = "mDNS done" }
            }
            return
        }
        val spec = input.text.toString().trim().ifEmpty {
            engine.autoRange() ?: run { toast("no range"); return }
        }
        try {
            engine.start(spec)
            status.text = "starting $spec"
        } catch (t: Throwable) {
            toast("bad range: ${t.message}")
        }
    }

    private fun render() {
        val list = engine.hosts()
        if (list.isEmpty()) return
        val sb = StringBuilder(list.size * 48)
        for (h in list.take(400)) sb.append(h.label()).append('\n')
        if (list.size > 400) sb.append("... ").append(list.size - 400).append(" more")
        results.text = sb
    }

    private fun requestPerms() {
        val want = ArrayList<String>()
        want.add(Manifest.permission.INTERNET)
        want.add(Manifest.permission.ACCESS_NETWORK_STATE)
        want.add(Manifest.permission.ACCESS_WIFI_STATE)
        want.add(Manifest.permission.CHANGE_WIFI_MULTICAST_STATE)
        if (Build.VERSION.SDK_INT >= 33) want.add("android.permission.NEARBY_WIFI_DEVICES")
        else want.add(Manifest.permission.ACCESS_FINE_LOCATION)
        val missing = want.filter { checkSelfPermission(it) != PackageManager.PERMISSION_GRANTED }
        if (missing.isNotEmpty()) requestPermissions(missing.toTypedArray(), 1)
    }

    private fun dp(v: Int) = (v * resources.displayMetrics.density).toInt()
    private fun toast(s: String) = Toast.makeText(this, s, Toast.LENGTH_SHORT).show()
}

// =====================================================================================
// 9. CRASH GUARD
// =====================================================================================
object CrashGuard {

    private const val FILE_NAME = "crash.txt"
    private const val OLD_NAME  = "crash.old.txt"
    private const val MAX_BYTES = 512 * 1024
    private const val TRAIL_MAX = 40

    private val installed = AtomicBoolean(false)
    private val writing   = AtomicBoolean(false)
    @Volatile private var appRef: Context? = null
    @Volatile private var crashFile: java.io.File? = null

    private val trail = ArrayDeque<Pair<Long, String>>(TRAIL_MAX)
    private val trailLock = Any()

    fun install(ctx: Context) {
        if (!installed.compareAndSet(false, true)) return
        val app = ctx.applicationContext
        appRef = app
        crashFile = resolveTarget(app)

        val prev = Thread.getDefaultUncaughtExceptionHandler()

        Thread.setDefaultUncaughtExceptionHandler(
            object : Thread.UncaughtExceptionHandler {
                override fun uncaughtException(t: Thread?, x: Throwable?) {
                    if (x != null && !writing.getAndSet(true)) {
                        try { logThrowable(t, x) }
                        catch (_: Throwable) { }
                        finally { writing.set(false) }
                    }
                    val p = prev
                    if (p != null && t != null) {
                        p.uncaughtException(t, x)
                    } else {
                        android.os.Process.killProcess(android.os.Process.myPid())
                        kotlin.system.exitProcess(10)
                    }
                }
            }
        )
    }

    fun breadcrumb(line: String) {
        synchronized(trailLock) {
            while (trail.size >= TRAIL_MAX) trail.removeFirst()
            trail.addLast(System.currentTimeMillis() to line)
        }
    }

    private fun logThrowable(t: Thread?, x: Throwable) {
        val sb = StringBuilder(2048)
        sb.append("\n================== crash ==================\n")
        sb.append("time   : ").append(iso(System.currentTimeMillis())).append('\n')
        sb.append("thread : ").append(t?.name ?: "?").append("  id=").append(t?.id ?: -1)
        if (t != null) sb.append("  daemon=").append(t.isDaemon)
        sb.append('\n')
        sb.append("device : ").append(Build.MANUFACTURER).append(' ').append(Build.MODEL)
            .append("  android ").append(Build.VERSION.RELEASE)
            .append("  api ").append(Build.VERSION.SDK_INT).append('\n')
        sb.append("build  : ").append(Build.FINGERPRINT).append('\n')
        sb.append("app    : ").append(appDesc()).append('\n')
        sb.append("memory : ").append(Runtime.getRuntime().freeMemory() / (1 shl 20))
            .append("M free / ").append(Runtime.getRuntime().maxMemory() / (1 shl 20)).append("M max\n")
        sb.append("--- trail (last ").append(TRAIL_MAX).append(" app events) ---\n")
        dumpTrail(sb)
        sb.append("--- stacktrace ---\n")
        val sw = java.io.StringWriter(4096)
        x.printStackTrace(java.io.PrintWriter(sw))
        sb.append(sw.toString())
        sb.append("===========================================\n")

        val text = sb.toString()
        android.util.Log.e("CrashGuard", x.javaClass.name + ": " + (x.message ?: ""))

        val f = crashFile ?: resolveTarget(appRef)
        if (f == null) {
            android.util.Log.e("CrashGuard", "no writable data dir — crash lives in logcat only")
            return
        }
        try { save(f, text) }
        catch (e: Throwable) { android.util.Log.e("CrashGuard", "persist failed: ${e.message}") }
    }

    private fun resolveTarget(c: Context?): java.io.File? {
        val targetContext = c ?: appRef ?: return null
        val primary = java.io.File(targetContext.filesDir, FILE_NAME)
        if (probe(primary)) return primary
        return null
    }

    private fun probe(f: java.io.File): Boolean = try {
        f.parentFile?.mkdirs()
        if (!f.exists()) f.createNewFile()
        f.canWrite()
    } catch (_: Throwable) { false }

    private fun save(f: java.io.File, text: String) {
        if (f.length() > MAX_BYTES) {
            val old = java.io.File(f.parentFile, OLD_NAME)
            if (old.exists()) old.delete()
            f.renameTo(old)
        }
        java.io.FileOutputStream(f, true).use { it.write(text.toByteArray(Charsets.UTF_8)) }
    }

    fun path(): String? = crashFile?.absolutePath

    fun read(maxChars: Int = 6000): String? = crashFile?.takeIf { it.exists() }
        ?.let { f -> runCatching { f.readText() }.getOrNull() }
        ?.let { if (it.length > maxChars) it.takeLast(maxChars) else it }

    fun clear() { runCatching { crashFile?.delete() } }

    private fun dumpTrail(sb: StringBuilder) {
        synchronized(trailLock) {
            if (trail.isEmpty()) { sb.append("  (none)\n"); return }
            for ((ms, line) in trail) sb.append("  ").append(iso(ms)).append("  ").append(line).append('\n')
        }
    }

    private fun appDesc(): String {
        val c = appRef ?: return "?"
        return try {
            val pi = c.packageManager.getPackageInfo(c.packageName, 0)
            val code = if (Build.VERSION.SDK_INT >= 28) pi.longVersionCode
                       else @Suppress("DEPRECATION") pi.versionCode.toLong()
            "${c.packageName} v${pi.versionName} ($code)"
        } catch (_: Throwable) { c.packageName }
    }

    private fun iso(ms: Long): String =
        java.text.SimpleDateFormat("yyyy-MM-dd HH:mm:ss.SSS", java.util.Locale.US)
            .format(java.util.Date(ms))
}