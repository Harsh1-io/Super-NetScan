package com.superscan

import android.app.Activity
import android.content.ClipData
import android.content.ClipboardManager
import android.content.Context
import android.content.Intent
import android.graphics.Color
import android.graphics.Typeface
import android.net.Uri
import android.net.http.SslError
import android.os.Bundle
import android.text.InputType
import android.view.View
import android.view.ViewGroup
import android.webkit.SslErrorHandler
import android.webkit.WebView
import android.webkit.WebViewClient
import android.widget.AdapterView
import android.widget.ArrayAdapter
import android.widget.Button
import android.widget.CheckBox
import android.widget.CompoundButton
import android.widget.EditText
import android.widget.LinearLayout
import android.widget.ListView
import android.widget.ProgressBar
import android.widget.ScrollView
import android.widget.TextView
import android.widget.Toast
import java.io.BufferedReader
import java.io.File
import java.io.FileOutputStream
import java.io.InputStreamReader
import java.net.InetSocketAddress
import java.net.NetworkInterface
import java.net.Socket
import java.util.ArrayList

class NetResultActivity : Activity(), SMBWorkerFragment.Listener {

    private var rootLayout: LinearLayout? = null
    private var scrollContainer: ScrollView? = null
    private var cardsContainer: LinearLayout? = null
    private var headerText: TextView? = null
    private var btnScan: Button? = null
    private var btnToggleWeb: Button? = null

    // Parallel lists. Index i in every list belongs to the same card.
    private val webFrames = ArrayList<LinearLayout>()
    private val webViews = ArrayList<WebView>()
    private val webHolders = ArrayList<Array<Any?>>()
    private val webLoaded = ArrayList<Boolean>()
    private val webSslBroken = ArrayList<Boolean>()
    // True once the card got an HTTP/HTTPS tag, i.e. a webview that is worth showing.
    private val webHasHttp = ArrayList<Boolean>()
    private var allWebShown: Boolean = false

    // SMB endpoint per card, so the bulk toggle can open the browser for hosts with no web port.
    private val smbTargetIp = HashMap<Int, String>()
    private val smbTargetPort = HashMap<Int, String>()

    // Inline SMB browser per card index. The panel lives inside the card's web
    // frame, so it shows exactly where the webview normally sits.
    private val smbPanels = HashMap<Int, SmbPanel>()

    // The panel whose connect is running right now. Only one at a time, so the
    // fragment callbacks (which carry no sender) can still be routed correctly.
    private var smbConnectingPanel: SmbPanel? = null
    // The panel the user last touched, used to route browse-phase callbacks.
    private var smbActivePanel: SmbPanel? = null
    // Panels waiting for their turn to run the auth test.
    private val smbQueue = ArrayList<SmbPanel>()

    // How many confirmation passes the current sweep command gets. Single-subnet sweeps
    // get two (cheap), wide sweeps get one so they do not take twice as long.
    private var sweepPasses: Int = 2

    private var density: Float = 1.0f

    /**
     * simple_list_item_1 inherits the platform theme text colour, which is dark
     * on our dark panel. Force the row text light so names stay readable.
     */
    private inner class SmbRowAdapter(
        context: Context,
        items: List<String>
    ) : ArrayAdapter<String>(
        context,
        android.R.layout.simple_list_item_1,
        ArrayList<String>(items)
    ) {
        override fun getView(position: Int, convertView: View?, parent: ViewGroup): View {
            val row = super.getView(position, convertView, parent)
            if (row is TextView) {
                row.setTextColor(Color.parseColor("#E3E3E3"))
                row.setTextSize(14.0f)
                row.setPadding(dp(10), dp(10), dp(10), dp(10))
            }
            return row
        }
    }

    private inner class SmbPanel(
        val cardIndex: Int,
        val container: LinearLayout,
        val serverInput: EditText,
        val usernameInput: EditText,
        val passwordInput: EditText,
        val anonymousCheckbox: CheckBox,
        val connectButton: Button,
        val statusText: TextView,
        val pathText: TextView,
        val progressBar: ProgressBar,
        val filesList: ListView,
        val backButton: Button
    ) {
        var showingShares: Boolean = true
        var connectAttempted: Boolean = false
        var currentShare: String = ""
        var shares: List<String> = emptyList()
        var currentEntries: List<SmbEntry> = emptyList()
        val navigationStack = ArrayList<String>()

        // Auth modes left to try for the current connect. true == anonymous.
        val pendingModes = ArrayList<Boolean>()
        var attemptIndex: Int = 0
        var endpointInUse: String = ""
        // This panel's own worker, so several hosts can stay connected at once.
        var worker: SMBWorkerFragment? = null
    }

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)

        val prevHandler = Thread.getDefaultUncaughtExceptionHandler()
        Thread.setDefaultUncaughtExceptionHandler(
            object : Thread.UncaughtExceptionHandler {
                override fun uncaughtException(t: Thread?, x: Throwable?) {
                    if (x != null) {
                        logThrowable(x)
                    }
                    val prev = prevHandler
                    if (prev != null && t != null) {
                        prev.uncaughtException(t, x)
                    }
                }
            }
        )

        // Retained workers would still be pointing at the previous instance.
        removeAllWorkers()

        trimWebViewCache()

        val density = resources.displayMetrics.density
        this.density = density
        val paddingDim = (14 * density).toInt()

        val root = LinearLayout(this)
        root.setOrientation(LinearLayout.VERTICAL)
        root.setBackgroundColor(Color.parseColor("#222222"))
        root.setPadding(paddingDim, paddingDim, paddingDim, paddingDim)
        rootLayout = root

        val titleLabel = TextView(this)
        titleLabel.setText("AUTOMATIC SUBNET SCANNER")
        titleLabel.setTextColor(Color.parseColor("#E3E3E3"))
        titleLabel.setTextSize(16.0f)
        titleLabel.setTypeface(Typeface.DEFAULT_BOLD)
        root.addView(titleLabel, LinearLayout.LayoutParams(-2, -2))

        val btn = Button(this)
        btn.setText("START AUTO SUBNET DISCOVERY")
        val btnParams = LinearLayout.LayoutParams(-1, -2)
        btnParams.topMargin = (8 * density).toInt()
        btnParams.bottomMargin = (10 * density).toInt()
        root.addView(btn, btnParams)
        btnScan = btn

        btn.setOnClickListener(
            object : View.OnClickListener {
                override fun onClick(v: View?) {
                    runSubnetDiscovery()
                }
            }
        )

        val btnWeb = Button(this)
        btnWeb.setText("SHOW ALL WEBVIEWS")
        val webBtnParams = LinearLayout.LayoutParams(-1, -2)
        webBtnParams.bottomMargin = (10 * density).toInt()
        root.addView(btnWeb, webBtnParams)
        btnToggleWeb = btnWeb
        btnWeb.setOnClickListener(
            object : View.OnClickListener {
                override fun onClick(v: View?) {
                    toggleAllWebViews()
                }
            }
        )

        val header = TextView(this)
        header.setText("Status: Ready to map local network")
        header.setTextColor(Color.parseColor("#A3A3A3"))
        header.setTextSize(13.0f)
        header.setTypeface(Typeface.MONOSPACE)
        val progressParams = LinearLayout.LayoutParams(-2, -2)
        progressParams.bottomMargin = (10 * density).toInt()
        root.addView(header, progressParams)
        headerText = header

        val scroll = ScrollView(this)
        scrollContainer = scroll

        val contentList = LinearLayout(this)
        contentList.setOrientation(LinearLayout.VERTICAL)
        cardsContainer = contentList

        scroll.addView(contentList, -1, -2)
        root.addView(scroll, LinearLayout.LayoutParams(-1, 0, 1.0f))

        setContentView(root)

        runSubnetDiscovery()
    }

    override fun onDestroy() {
        if (!isChangingConfigurations) {
            removeAllWorkers()
        }
        smbConnectingPanel = null
        smbActivePanel = null
        smbQueue.clear()
        super.onDestroy()
    }

    private companion object {
        private var scanning: Boolean = false
        private val TARGET_PORTS: IntArray = intArrayOf(80, 443, 8000, 8080, 8888, 445, 1445, 3389, 5900)
        private val SMB_PORTS: IntArray = intArrayOf(445, 1445)
        private const val RDP_PKG: String = "com.iiordanov.freeaRDP"
        private const val VNC_PKG: String = "com.iiordanov.freebVNC"
        private const val REMOTE_CANVAS: String = "com.iiordanov.bVNC.RemoteCanvasActivity"
        private const val SMB_DEFAULT_USER: String = "student"
        private const val SMB_DEFAULT_PASS: String = "student"
    }

    private fun isSmbPort(portStr: String): Boolean {
        var i = 0
        while (i < SMB_PORTS.size) {
            if (portStr.equals(java.lang.String.valueOf(SMB_PORTS[i]))) return true
            i++
        }
        return false
    }

    private fun trimWebViewCache() {
        try {
            val probe = WebView(this)
            probe.clearCache(true)
            probe.destroy()
        } catch (x: Exception) {
            logThrowable(x)
        }
    }

    // ------------------------------------------------------------------ scan

    /**
     * Ranks interfaces so the real LAN link beats cellular, VPN and Wi-Fi Direct.
     * A manually configured / static LAN must still win, which is why the plain
     * wlan/eth names score highest.
     */
    private fun interfaceScore(name: String): Int {
        val n = name.lowercase()
        if (n.startsWith("p2p")) return 0
        if (n.contains("wlan") || n.contains("wifi") || n.startsWith("eth") || n.startsWith("ap")) return 3
        if (n.contains("rmnet") || n.contains("ccmni") || n.contains("cell") || n.startsWith("pdp")) return 1
        if (n.startsWith("tun") || n.startsWith("dummy") || n.startsWith("sit") || n.startsWith("ip6") || n.startsWith("bt-")) return 0
        return 2
    }

    private fun runSubnetDiscovery() {
        if (scanning) return
        scanning = true

        val btnHandle = btnScan
        if (btnHandle != null) btnHandle.setEnabled(false)

        val ht = headerText
        if (ht != null) ht.setText("Detecting local topology baseline...")

        val discoveryWorker = Thread(
            object : Runnable {
                override fun run() {
                    var sweepCmd: String? = null
                    try {
                        // Pick the best interface, not merely the first one with an IPv4
                        // address. On phones with cellular / VPN / p2p links the first hit
                        // is often the wrong subnet entirely.
                        var bestScore = -1
                        var bestBytes: ByteArray? = null
                        var bestPrefix = 24

                        val interfaces = NetworkInterface.getNetworkInterfaces()
                        while (interfaces.hasMoreElements()) {
                            val iface = interfaces.nextElement()
                            if (iface.isLoopback || !iface.isUp) continue

                            val score = interfaceScore(iface.name)
                            if (score <= bestScore) continue

                            val interfaceAddresses = iface.interfaceAddresses
                            var a = 0
                            while (a < interfaceAddresses.size) {
                                val ifaceAddr = interfaceAddresses.get(a)
                                val ipBytes = ifaceAddr.address.address
                                if (ipBytes != null && ipBytes.size == 4) {
                                    bestScore = score
                                    bestBytes = ipBytes
                                    bestPrefix = ifaceAddr.networkPrefixLength.toInt()
                                    break
                                }
                                a++
                            }
                        }

                        val bytes = bestBytes
                        if (bytes != null) {
                            val r0 = toUnsigned(java.lang.reflect.Array.getByte(bytes, 0))
                            val r1 = toUnsigned(java.lang.reflect.Array.getByte(bytes, 1))
                            val r2 = toUnsigned(java.lang.reflect.Array.getByte(bytes, 2))
                            sweepCmd = buildSweepCommand(r0, r1, r2, bestPrefix)
                        }
                    } catch (ex: Exception) {
                        logThrowable(ex)
                    }

                    if (sweepCmd == null) {
                        sweepCmd = buildSweepCommand(192, 168, 1, 24)
                    }

                    executeNativePingSweep(sweepCmd)
                }
            }
        )
        discoveryWorker.start()
    }

    private fun toUnsigned(b: Byte): Int {
        val v = b.toInt()
        return if (v < 0) v + 256 else v
    }

    // Builds a batched shell sweep sized to the detected prefix (handles /16 through /24).
    private fun buildSweepCommand(ip0: Int, ip1: Int, ip2: Int, rawPrefix: Int): String {
        val prefix = if (rawPrefix < 16) 16 else if (rawPrefix > 24) 24 else rawPrefix
        val hostBits = 32 - prefix

        var thirdBits = hostBits - 8
        if (thirdBits > 8) thirdBits = 8
        if (thirdBits < 0) thirdBits = 0
        val thirdCount = 1 shl thirdBits

        val maskThird = if (thirdBits >= 8) 0 else (0xFF shl thirdBits) and 0xFF
        val baseThird = ip2 and maskThird

        // Two echo requests per host: with a cold ARP entry the first packet is regularly
        // dropped, which is what made the first sweep miss hosts on static/manual setups.
        val ping = "ping -c 2 -W 1 "

        // /24 (and narrower): third octet fixed, sweep last octet only. Cheap enough to
        // run twice, so the caller confirms the result with a second pass.
        if (thirdCount <= 1) {
            sweepPasses = 2
            val base = ip0.toString() + "." + ip1.toString() + "." + ip2.toString() + "."
            return "sleep 1; for i in \$(seq 1 254); do (" + ping + base + "\$i >/dev/null && echo " + base + "\$i) & done; wait"
        }

        // /16 ../23: walk the free part of the third octet, batching 4 subnets (4x254 pings)
        // per wait. Wide enough that a single pass is the right trade-off.
        sweepPasses = 1
        val endThird = baseThird + thirdCount - 1
        val pre = ip0.toString() + "." + ip1.toString() + "."
        val batch = 4
        return "sleep 1; n=0; for c in \$(seq " + baseThird + " " + endThird + "); do " +
            "for i in \$(seq 1 254); do (" + ping + pre + "\$c.\$i >/dev/null && echo " + pre + "\$c.\$i) & done; " +
            "n=\$((n+1)); if [ \$((n%" + batch + ")) -eq 0 ]; then wait; fi; done; wait"
    }

    private fun executeNativePingSweep(sweepCmd: String) {
        val verifiedHosts = ArrayList<String>()

        // Confirmation pass: pass one warms the neighbour table, pass two catches anything
        // it dropped. Duplicates are filtered so cards never get twin tags.
        var pass = 0
        while (pass < sweepPasses) {
            if (pass > 0) {
                runOnUiThread(
                    object : Runnable {
                        override fun run() {
                            val ht = headerText
                            if (ht != null) ht.setText("Confirming sweep: " + verifiedHosts.size.toString() + " hosts so far...")
                        }
                    }
                )
            }
            runSweep(sweepCmd, verifiedHosts)
            pass++
        }

        executeDeepServiceScan(verifiedHosts)
    }

    private fun runSweep(sweepCmd: String, verifiedHosts: ArrayList<String>) {
        try {
            val proc = Runtime.getRuntime().exec(arrayOf("sh", "-c", sweepCmd))
            val reader = BufferedReader(InputStreamReader(proc.inputStream))

            while (true) {
                val line = reader.readLine() ?: break
                if (line.length > 0 && !verifiedHosts.contains(line)) {
                    verifiedHosts.add(line)

                    val currentCount = verifiedHosts.size
                    runOnUiThread(
                        object : Runnable {
                            override fun run() {
                                val ht = headerText
                                if (ht != null) ht.setText("Hosts Discovered: " + currentCount.toString())
                            }
                        }
                    )
                }
            }
            proc.waitFor()
        } catch (x: Exception) {
            logThrowable(x)
        }
    }

    private fun executeDeepServiceScan(discoveredIps: ArrayList<String>) {
        val serviceResultsList = ArrayList<Any?>()

        val targetListClass = Class.forName("java.util.ArrayList")
        val listAddMethod = targetListClass.getMethod("add", Any::class.java)

        try {
            val threads = ArrayList<Thread>()
            var i = 0
            while (i < discoveredIps.size) {
                val hostTarget = discoveredIps.get(i)

                val th = Thread(
                    object : Runnable {
                        override fun run() {
                            var p = 0
                            while (p < TARGET_PORTS.size) {
                                val port = TARGET_PORTS[p]

                                // One silent retry: a dropped SYN on a busy Wi-Fi link would
                                // otherwise cost the tag for an open port.
                                var open = isPortAvailable(hostTarget, port)
                                if (!open) open = isPortAvailable(hostTarget, port)

                                if (open) {
                                    val portStr = java.lang.String.valueOf(port)
                                    val tokenDescriptor = hostTarget + "|" + portStr

                                    synchronized(serviceResultsList) {
                                        listAddMethod.invoke(serviceResultsList, tokenDescriptor)
                                    }
                                }
                                p++
                            }
                        }
                    }
                )
                threads.add(th)
                th.start()
                i++
            }

            var j = 0
            while (j < threads.size) {
                threads.get(j).join()
                j++
            }
        } catch (x: Exception) {
            logThrowable(x)
        }

        runOnUiThread(
            object : Runnable {
                override fun run() {
                    scanning = false
                    val btnHandle = btnScan
                    if (btnHandle != null) btnHandle.setEnabled(true)
                    val ht = headerText
                    if (ht != null) ht.setText("Scan Complete. Discovered Hits: " + serviceResultsList.size.toString())

                    renderInterfaceCards(serviceResultsList)
                }
            }
        )
    }

    private fun isPortAvailable(host: String, port: Int): Boolean {
        val s = Socket()
        try {
            val addr = InetSocketAddress(host, port)
            // 500ms instead of 300ms: a handshake on a slow / power-saving link needs it.
            s.connect(addr, 500)
            return true
        } catch (x: Exception) {
            return false
        } finally {
            try {
                s.close()
            } catch (x: Exception) {
                // ignore
            }
        }
    }

    // Mirrors: am start -a android.intent.action.VIEW -d "<url>" -n <pkg>/<activity>
    private fun launchExternal(schemeUrl: String, pkg: String, cls: String) {
        try {
            val intent = Intent(Intent.ACTION_VIEW)
            intent.setData(Uri.parse(schemeUrl))
            intent.setClassName(pkg, cls)
            startActivity(intent)
        } catch (x: Exception) {
            logThrowable(x)
        }
    }

    private fun copyToClipboard(label: String, text: String) {
        try {
            val clipboard = getSystemService(Context.CLIPBOARD_SERVICE) as ClipboardManager
            clipboard.setPrimaryClip(ClipData.newPlainText(label, text))
        } catch (x: Exception) {
            logThrowable(x)
        }
    }

    private fun toast(msg: String) {
        runOnUiThread(
            object : Runnable {
                override fun run() {
                    try {
                        Toast.makeText(this@NetResultActivity, msg, Toast.LENGTH_SHORT).show()
                    } catch (x: Exception) {
                        // ignore
                    }
                }
            }
        )
    }

    private fun dp(value: Int): Int =
        (value * resources.displayMetrics.density + 0.5f).toInt()

    // ------------------------------------------------------------------ web / smb slot

    private fun slotLabel(cardIndex: Int): TextView =
        webFrames.get(cardIndex).getChildAt(0) as TextView

    private fun slotWebView(cardIndex: Int): WebView =
        webFrames.get(cardIndex).getChildAt(1) as WebView

    private fun isSmbOpen(cardIndex: Int): Boolean {
        val panel = smbPanels.get(cardIndex) ?: return false
        return panel.container.getVisibility() == View.VISIBLE
    }

    // Puts the webview back into the card's slot.
    private fun showWebSlot(cardIndex: Int) {
        if (cardIndex < 0 || cardIndex >= webFrames.size) return
        slotLabel(cardIndex).setVisibility(View.VISIBLE)
        slotWebView(cardIndex).setVisibility(View.VISIBLE)
        val panel = smbPanels.get(cardIndex)
        if (panel != null) panel.container.setVisibility(View.GONE)
    }

    // Puts the inline SMB browser into the card's slot, hiding the webview.
    private fun showSmbSlot(cardIndex: Int) {
        if (cardIndex < 0 || cardIndex >= webFrames.size) return
        val panel = smbPanels.get(cardIndex) ?: return
        slotLabel(cardIndex).setVisibility(View.GONE)
        slotWebView(cardIndex).setVisibility(View.GONE)
        panel.container.setVisibility(View.VISIBLE)
        webFrames.get(cardIndex).setVisibility(View.VISIBLE)
    }

    private fun toggleAllWebViews() {
        allWebShown = !allWebShown

        var i = 0
        while (i < webFrames.size) {
            val frame = webFrames.get(i)

            if (!allWebShown) {
                frame.setVisibility(View.GONE)
                i++
                continue
            }

            // A hard certificate failure stays collapsed.
            if (webSslBroken.get(i) && !isSmbOpen(i)) {
                frame.setVisibility(View.GONE)
                i++
                continue
            }

            frame.setVisibility(View.VISIBLE)

            // Host with no web port: the webview would hit a dead http://ip, so surface
            // the inline SMB browser for that card instead.
            val smbIp = smbTargetIp.get(i)
            if (!webHasHttp.get(i) && smbIp != null) {
                ensureSmbPanelShown(i, smbIp, smbTargetPort.get(i) ?: "445")
                i++
                continue
            }

            if (isSmbOpen(i)) {
                slotLabel(i).setVisibility(View.GONE)
                slotWebView(i).setVisibility(View.GONE)
            } else {
                slotLabel(i).setVisibility(View.VISIBLE)
                slotWebView(i).setVisibility(View.VISIBLE)
                if (!webLoaded.get(i)) {
                    val url = webHolders.get(i).get(0) as? String
                    if (url != null && url.length > 0) {
                        webViews.get(i).loadUrl(url)
                        webLoaded.set(i, true)
                    }
                }
            }
            i++
        }

        val btnHandle = btnToggleWeb
        if (btnHandle != null) {
            if (allWebShown) btnHandle.setText("HIDE ALL WEBVIEWS")
            else btnHandle.setText("SHOW ALL WEBVIEWS")
        }
    }

    // ------------------------------------------------------------------ render

    private fun renderInterfaceCards(nodesObj: Any?) {
        if (nodesObj == null) return
        val nodes = nodesObj as ArrayList<*>
        val container = cardsContainer ?: return
        container.removeAllViews()

        webFrames.clear()
        webViews.clear()
        webHolders.clear()
        webLoaded.clear()
        webSslBroken.clear()
        webHasHttp.clear()
        smbTargetIp.clear()
        smbTargetPort.clear()
        allWebShown = false
        val btnWebHandle = btnToggleWeb
        if (btnWebHandle != null) btnWebHandle.setText("SHOW ALL WEBVIEWS")

        // Cards are rebuilt from scratch, so every SMB panel and worker go away too.
        smbPanels.clear()
        smbQueue.clear()
        smbConnectingPanel = null
        smbActivePanel = null
        removeAllWorkers()

        val density = resources.displayMetrics.density
        val marginTen = (10 * density).toInt()
        val padTwelve = (12 * density).toInt()
        val totalNodes = nodes.size

        val processedIps = java.lang.reflect.Array.newInstance(java.lang.String::class.java, totalNodes)
        val cardViewsMap = java.lang.reflect.Array.newInstance(LinearLayout::class.java, totalNodes)
        val labelsMap = java.lang.reflect.Array.newInstance(TextView::class.java, totalNodes)
        val urlHolders = java.lang.reflect.Array.newInstance(java.lang.Object::class.java, totalNodes)
        var mapSize = 0

        // Cache raw java.lang.String utility methods to dodge compiled dependency on StringsKt hooks
        val stringClass = Class.forName("java.lang.String")
        val indexOfMethod = stringClass.getMethod("indexOf", Int::class.java)
        val substringMethod = stringClass.getMethod("substring", Int::class.java, Int::class.java)

        var i = 0
        while (i < nodes.size) {
            val token = nodes.get(i) as String

            // Structural string parsing via java.lang.String reflection invocations
            val pipeCharInt = '|'.code
            val pipeIdxObj = indexOfMethod.invoke(token, pipeCharInt) as java.lang.Number
            val pipeIdx = pipeIdxObj.intValue()

            if (pipeIdx > 0) {
                val nodeIp = substringMethod.invoke(token, 0, pipeIdx) as String
                val portStr = substringMethod.invoke(token, pipeIdx + 1, token.length) as String

                var existingCardIdx = -1
                var c = 0
                while (c < mapSize) {
                    val checkIp = java.lang.reflect.Array.get(processedIps, c) as String
                    if (checkIp.equals(nodeIp)) {
                        existingCardIdx = c
                        break
                    }
                    c++
                }

                val currentCardWrapper: LinearLayout
                val currentTagsContainer: LinearLayout
                val currentWebView: WebView
                val currentUrlLabel: TextView
                val currentUrlHolder: Array<Any?>

                if (existingCardIdx >= 0) {
                    currentCardWrapper = java.lang.reflect.Array.get(cardViewsMap, existingCardIdx) as LinearLayout
                    val titleBar = currentCardWrapper.getChildAt(0) as LinearLayout
                    currentTagsContainer = titleBar.getChildAt(1) as LinearLayout
                    val currentWebFrame = currentCardWrapper.getChildAt(1) as LinearLayout
                    currentUrlLabel = java.lang.reflect.Array.get(labelsMap, existingCardIdx) as TextView
                    currentWebView = currentWebFrame.getChildAt(1) as WebView
                    currentUrlHolder = java.lang.reflect.Array.get(urlHolders, existingCardIdx) as Array<Any?>
                } else {
                    currentCardWrapper = LinearLayout(this)
                    currentCardWrapper.setOrientation(LinearLayout.VERTICAL)
                    val wrapperParams = LinearLayout.LayoutParams(-1, -2)
                    wrapperParams.bottomMargin = marginTen
                    currentCardWrapper.setLayoutParams(wrapperParams)

                    val titleBar = LinearLayout(this)
                    titleBar.setOrientation(LinearLayout.HORIZONTAL)
                    titleBar.setBackgroundColor(Color.parseColor("#333333"))
                    titleBar.setPadding(padTwelve, padTwelve, padTwelve, padTwelve)

                    val ipView = TextView(this)
                    ipView.setText(nodeIp)
                    ipView.setTextSize(20.0f)
                    ipView.setTextColor(Color.parseColor("#E3E3E3"))
                    titleBar.addView(ipView, LinearLayout.LayoutParams(0, -2, 1.0f))

                    currentTagsContainer = LinearLayout(this)
                    currentTagsContainer.setOrientation(LinearLayout.HORIZONTAL)
                    titleBar.addView(currentTagsContainer, LinearLayout.LayoutParams(-2, -2))
                    currentCardWrapper.addView(titleBar, LinearLayout.LayoutParams(-1, -2))

                    val webFrame = LinearLayout(this)
                    webFrame.setOrientation(LinearLayout.VERTICAL)
                    webFrame.setPadding(padTwelve, padTwelve, padTwelve, padTwelve)
                    webFrame.setBackgroundColor(Color.parseColor("#1E1E1E"))
                    webFrame.setVisibility(View.GONE)

                    currentUrlLabel = TextView(this)
                    currentUrlLabel.setText("Webview of http://" + nodeIp)
                    currentUrlLabel.setTextColor(Color.parseColor("#A3A3A3"))
                    currentUrlLabel.setTextSize(11.0f)
                    webFrame.addView(currentUrlLabel, LinearLayout.LayoutParams(-1, -2))

                    currentWebView = WebView(this)
                    currentWebView.setBackgroundColor(Color.parseColor("#11151F"))
                    val settings = currentWebView.settings
                    settings.setJavaScriptEnabled(true)
                    // Fit desktop-only pages to screen width without switching UA to desktop mode.
                    settings.setUseWideViewPort(true)
                    settings.setLoadWithOverviewMode(true)
                    settings.setBuiltInZoomControls(true)
                    settings.setDisplayZoomControls(false)
                    // Stop WebView HTTP/resource cache from growing on disk (WebSettings.LOAD_NO_CACHE == 2).
                    settings.setCacheMode(2)
                    if (android.os.Build.VERSION.SDK_INT >= 21) {
                        settings.setMixedContentMode(0)
                    }
                    val wvParams = LinearLayout.LayoutParams(-1, (220 * density).toInt())
                    wvParams.topMargin = (6 * density).toInt()
                    webFrame.addView(currentWebView, wvParams)
                    currentCardWrapper.addView(webFrame, LinearLayout.LayoutParams(-1, -2))

                    // Live URL holder so every card always has something to load
                    val holder = java.lang.reflect.Array.newInstance(java.lang.Object::class.java, 1)
                    java.lang.reflect.Array.set(holder, 0, "http://" + nodeIp)
                    currentUrlHolder = holder as Array<Any?>

                    val cardIndex = mapSize
                    val targetWebFrameVal = webFrame
                    val targetWebViewVal = currentWebView
                    val targetHolderVal = currentUrlHolder
                    val targetLabelVal = currentUrlLabel

                    webFrames.add(webFrame)
                    webViews.add(currentWebView)
                    webHolders.add(currentUrlHolder)
                    webLoaded.add(false)
                    webSslBroken.add(false)
                    webHasHttp.add(false)

                    currentWebView.setWebViewClient(
                        object : WebViewClient() {

                            var sslErrorSeen: Boolean = false
                            var fallbackDone: Boolean = false
                            var currentUrl: String = ""

                            override fun shouldOverrideUrlLoading(view: WebView?, urlStr: String?): Boolean {
                                if (urlStr != null) currentUrl = urlStr
                                return false
                            }

                            override fun onReceivedSslError(
                                view: WebView?,
                                handler: SslErrorHandler?,
                                error: SslError?
                            ) {
                                if (handler == null) return
                                sslErrorSeen = true

                                val primary = if (error != null) error.getPrimaryError() else -1

                                if (primary == SslError.SSL_UNTRUSTED || primary == SslError.SSL_IDMISMATCH) {
                                    // No trusted CA / self-signed cert, or the cert simply doesn't
                                    // match the bare IP we dialed -> render it anyway.
                                    webSslBroken.set(cardIndex, false)
                                    handler.proceed()
                                } else {
                                    // Genuinely broken cert (expired, not yet valid, date invalid):
                                    // cancel so no blank page is rendered.
                                    webSslBroken.set(cardIndex, true)
                                    handler.cancel()
                                    targetWebFrameVal.setVisibility(View.GONE)
                                    toast("HTTPS cert problem: " + nodeIp)
                                }
                            }

                            override fun onReceivedError(
                                view: WebView?,
                                errorCode: Int,
                                description: String?,
                                failingUrl: String?
                            ) {
                                if (failingUrl == null) return
                                if (fallbackDone || sslErrorSeen) return
                                if (failingUrl != currentUrl) return
                                if (errorCode != ERROR_FAILED_SSL_HANDSHAKE && errorCode != ERROR_IO) return
                                if (!failingUrl.startsWith("https://")) return

                                // Server has no TLS at all on that port (plain HTTP behind 443/8443).
                                fallbackDone = true
                                val fallbackUrl = "http://" + failingUrl.substring(8)
                                java.lang.reflect.Array.set(targetHolderVal, 0, fallbackUrl)
                                currentUrl = fallbackUrl
                                targetLabelVal.setText("Webview of " + fallbackUrl)
                                view?.loadUrl(fallbackUrl)
                            }
                        }
                    )

                    titleBar.setOnClickListener(
                        object : View.OnClickListener {
                            private var hasLoaded: Boolean = false
                            override fun onClick(v: View?) {
                                if (targetWebFrameVal.getVisibility() == View.VISIBLE) {
                                    targetWebFrameVal.setVisibility(View.GONE)
                                } else {
                                    targetWebFrameVal.setVisibility(View.VISIBLE)
                                    if (isSmbOpen(cardIndex)) {
                                        slotLabel(cardIndex).setVisibility(View.GONE)
                                        slotWebView(cardIndex).setVisibility(View.GONE)
                                        return
                                    }
                                    if (!hasLoaded || webSslBroken.get(cardIndex)) {
                                        webSslBroken.set(cardIndex, false)
                                        val currentConfiguredUrl = java.lang.reflect.Array.get(targetHolderVal, 0) as String
                                        if (currentConfiguredUrl.length > 0) {
                                            targetWebViewVal.loadUrl(currentConfiguredUrl)
                                            hasLoaded = true
                                            webLoaded.set(cardIndex, true)
                                        }
                                    }
                                }
                            }
                        }
                    )

                    java.lang.reflect.Array.set(processedIps, mapSize, nodeIp)
                    java.lang.reflect.Array.set(cardViewsMap, mapSize, currentCardWrapper)
                    java.lang.reflect.Array.set(labelsMap, mapSize, currentUrlLabel)
                    java.lang.reflect.Array.set(urlHolders, mapSize, currentUrlHolder)
                    mapSize++
                    container.addView(currentCardWrapper)
                }

                // Card index for the bulk toggle. On the reuse path the index is the existing one.
                val tagCardIndex = if (existingCardIdx >= 0) existingCardIdx else mapSize - 1

                val tag = TextView(this)
                tag.setTextSize(13.0f)
                if (portStr.equals("80") || portStr.equals("8080") || portStr.equals("8000") || portStr.equals("8888")) {
                    tag.setText("HTTP ")
                    tag.setTextColor(Color.parseColor("#10B981"))
                    tag.setPadding(0, 0, (8 * density).toInt(), 0)
                    tag.setClickable(true)
                    currentTagsContainer.addView(tag, LinearLayout.LayoutParams(-2, -2))
                    val targetUrl = "http://" + nodeIp + ":" + portStr
                    java.lang.reflect.Array.set(currentUrlHolder, 0, targetUrl)
                    currentUrlLabel.setText("Webview of " + targetUrl)
                    webHasHttp.set(tagCardIndex, true)
                    tag.setOnClickListener(
                        object : View.OnClickListener {
                            override fun onClick(v: View?) {
                                showCardUrl(tagCardIndex, targetUrl)
                            }
                        }
                    )
                } else if (portStr.equals("443")) {
                    tag.setText("HTTPS ")
                    tag.setTextColor(Color.parseColor("#10B981"))
                    tag.setPadding(0, 0, (8 * density).toInt(), 0)
                    tag.setClickable(true)
                    currentTagsContainer.addView(tag, LinearLayout.LayoutParams(-2, -2))
                    val targetUrl = "https://" + nodeIp + ":443"
                    java.lang.reflect.Array.set(currentUrlHolder, 0, targetUrl)
                    currentUrlLabel.setText("Webview of " + targetUrl)
                    webHasHttp.set(tagCardIndex, true)
                    tag.setOnClickListener(
                        object : View.OnClickListener {
                            override fun onClick(v: View?) {
                                showCardUrl(tagCardIndex, targetUrl)
                            }
                        }
                    )
                } else if (portStr.equals("3389")) {
                    tag.setText("RDP ")
                    tag.setTextColor(Color.parseColor("#3B82F6"))
                    currentTagsContainer.addView(tag, LinearLayout.LayoutParams(-2, -2))
                    tag.setPadding(0, 0, (8 * density).toInt(), 0)
                    tag.setClickable(true)
                    val targetIp = nodeIp
                    tag.setOnClickListener(
                        object : View.OnClickListener {
                            override fun onClick(v: View?) {
                                launchExternal("rdp://student:student@" + targetIp + ":3389", RDP_PKG, REMOTE_CANVAS)
                            }
                        }
                    )
                } else if (isSmbPort(portStr)) {
                    tag.setText("SMB ")
                    tag.setTextColor(Color.parseColor("#F59E0B"))
                    currentTagsContainer.addView(tag, LinearLayout.LayoutParams(-2, -2))
                    tag.setPadding(0, 0, (8 * density).toInt(), 0)
                    tag.setClickable(true)
                    val targetIp = nodeIp
                    val targetPort = portStr
                    // Remember the endpoint so SHOW ALL WEBVIEWS can open this browser on web-less hosts.
                    smbTargetIp.put(tagCardIndex, nodeIp)
                    smbTargetPort.put(tagCardIndex, portStr)
                    tag.setOnClickListener(
                        object : View.OnClickListener {
                            override fun onClick(v: View?) {
                                // Copy the host, then drop the inline SMB browser into the
                                // card's slot where the webview normally sits.
                                copyToClipboard("smb", targetIp)
                                toast("SMB IP copied: " + targetIp)
                                toggleSmbPanel(tagCardIndex, targetIp, targetPort)
                            }
                        }
                    )
                } else if (portStr.equals("5900")) {
                    tag.setText("VNC ")
                    tag.setTextColor(Color.parseColor("#EC4899"))
                    currentTagsContainer.addView(tag, LinearLayout.LayoutParams(-2, -2))
                    tag.setPadding(0, 0, (8 * density).toInt(), 0)
                    tag.setClickable(true)
                    val targetIp = nodeIp
                    tag.setOnClickListener(
                        object : View.OnClickListener {
                            override fun onClick(v: View?) {
                                launchExternal("vnc://myusername:mypassword@" + targetIp + ":5900", VNC_PKG, REMOTE_CANVAS)
                            }
                        }
                    )
                }
            }
            i++
        }
    }

    // Loads a URL into a card's webview and reveals it (used by the HTTP/HTTPS tags).
    private fun showCardUrl(cardIndex: Int, url: String) {
        if (cardIndex < 0 || cardIndex >= webFrames.size) return
        try {
            java.lang.reflect.Array.set(webHolders.get(cardIndex), 0, url)
            webSslBroken.set(cardIndex, false)
            webViews.get(cardIndex).loadUrl(url)
            webLoaded.set(cardIndex, true)
            webFrames.get(cardIndex).setVisibility(View.VISIBLE)
            showWebSlot(cardIndex)
        } catch (x: Exception) {
            logThrowable(x)
        }
    }

    // ------------------------------------------------------------------ inline SMB browser

    // Manual open: reveal the browser. Connect only if this panel has no worker yet, so
    // re-opening a live panel does not tear down its connection.
    private fun toggleSmbPanel(cardIndex: Int, ip: String, port: String) {
        if (cardIndex < 0 || cardIndex >= webFrames.size) return

        var panel = smbPanels.get(cardIndex)
        if (panel == null) {
            panel = buildSmbPanel(cardIndex, ip, port)
            smbPanels.put(cardIndex, panel)
        }

        if (panel.container.getVisibility() == View.VISIBLE) {
            // Collapse the browser and bring the webview back into the slot.
            showWebSlot(cardIndex)
            return
        }

        showSmbSlot(cardIndex)
        smbActivePanel = panel
        if (panel.worker == null) {
            panel.connectAttempted = true
            enqueueSmbConnect(panel, ip + ":" + port)
        }
    }

    // Bulk-toggle path: open the browser and queue the auth test. Every panel gets
    // tested, they simply take turns.
    private fun ensureSmbPanelShown(cardIndex: Int, ip: String, port: String) {
        if (cardIndex < 0 || cardIndex >= webFrames.size) return

        var panel = smbPanels.get(cardIndex)
        if (panel == null) {
            panel = buildSmbPanel(cardIndex, ip, port)
            smbPanels.put(cardIndex, panel)
        }

        // Auto-open always starts from the configured credentials: make sure anonymous
        // is off so the first attempt is the password, not a guest probe.
        if (panel.anonymousCheckbox.isChecked) {
            panel.anonymousCheckbox.setChecked(false)
        }

        showSmbSlot(cardIndex)

        if (!panel.connectAttempted) {
            panel.connectAttempted = true
            enqueueSmbConnect(panel, ip + ":" + port)
        }
    }

    /**
     * Runs one connect at a time. The fragment callbacks carry no sender, so keeping a
     * single in-flight connect is what makes routing reliable; the others wait in the
     * queue instead of being parked as idle.
     */
    private fun enqueueSmbConnect(panel: SmbPanel, endpoint: String) {
        if (smbConnectingPanel == null) {
            startSmbConnection(panel, endpoint)
            return
        }
        if (panel !== smbConnectingPanel && !smbQueue.contains(panel)) {
            panel.endpointInUse = endpoint
            smbQueue.add(panel)
            panel.progressBar.setVisibility(View.VISIBLE)
            panel.statusText.setText("Queued · testing " + endpoint + " next…")
        }
    }

    // Frees the in-flight slot and starts the next queued host, if any.
    private fun releaseConnectSlot(panel: SmbPanel) {
        if (smbConnectingPanel === panel) smbConnectingPanel = null
        while (smbConnectingPanel == null && smbQueue.size > 0) {
            val next = smbQueue.removeAt(0)
            startSmbConnection(next, next.endpointInUse)
        }
    }

    // The SMB browser is built straight into the card's web frame, at the same
    // index slot the webview occupies, so it renders where the webview would.
    // It stops at the Back button; the file list scrolls inside it.
    private fun buildSmbPanel(cardIndex: Int, ip: String, port: String): SmbPanel {
        val frame = webFrames.get(cardIndex)

        val root = LinearLayout(this)
        root.setOrientation(LinearLayout.VERTICAL)
        root.setVisibility(View.GONE)

        val title = TextView(this)
        title.setText("SMB Browser  ·  " + ip + "   (tap for settings)")
        title.setTextColor(Color.parseColor("#E3E3E3"))
        title.setTextSize(14.0f)
        title.setTypeface(Typeface.DEFAULT_BOLD)
        title.setPadding(0, dp(4), 0, dp(4))
        root.addView(title, LinearLayout.LayoutParams(-1, -2))

        val serverInput = EditText(this)
        serverInput.setHint("Server IP or IP:port")
        serverInput.setSingleLine(true)
        serverInput.setText(ip + ":" + port)
        serverInput.setTextColor(Color.parseColor("#E3E3E3"))
        serverInput.setVisibility(View.GONE)
        root.addView(serverInput, LinearLayout.LayoutParams(-1, -2))

        val usernameInput = EditText(this)
        usernameInput.setHint("Username")
        usernameInput.setSingleLine(true)
        usernameInput.setTextColor(Color.parseColor("#E3E3E3"))
        usernameInput.setVisibility(View.GONE)
        root.addView(usernameInput, LinearLayout.LayoutParams(-1, -2))

        val passwordInput = EditText(this)
        passwordInput.setHint("Password")
        passwordInput.setSingleLine(true)
        passwordInput.setInputType(InputType.TYPE_CLASS_TEXT or InputType.TYPE_TEXT_VARIATION_PASSWORD)
        passwordInput.setTextColor(Color.parseColor("#E3E3E3"))
        passwordInput.setVisibility(View.GONE)
        root.addView(passwordInput, LinearLayout.LayoutParams(-1, -2))

        val anonymousCheckbox = CheckBox(this)
        anonymousCheckbox.setText("Connect anonymously")
        anonymousCheckbox.setTextColor(Color.parseColor("#E3E3E3"))
        anonymousCheckbox.setVisibility(View.GONE)
        root.addView(anonymousCheckbox, LinearLayout.LayoutParams(-1, -2))

        // Anonymous clears and locks the credentials; un-checking restores the defaults.
        anonymousCheckbox.setOnCheckedChangeListener(
            object : CompoundButton.OnCheckedChangeListener {
                override fun onCheckedChanged(buttonView: CompoundButton?, isChecked: Boolean) {
                    usernameInput.setEnabled(!isChecked)
                    passwordInput.setEnabled(!isChecked)
                    if (isChecked) {
                        usernameInput.setText("")
                        passwordInput.setText("")
                    } else {
                        if (usernameInput.text.length == 0) usernameInput.setText(SMB_DEFAULT_USER)
                        if (passwordInput.text.length == 0) passwordInput.setText(SMB_DEFAULT_PASS)
                    }
                }
            }
        )

        // Not anonymous by default. Text is written LAST so the listener above cannot wipe it.
        anonymousCheckbox.setChecked(false)
        usernameInput.setText(SMB_DEFAULT_USER)
        passwordInput.setText(SMB_DEFAULT_PASS)
        usernameInput.setEnabled(true)
        passwordInput.setEnabled(true)

        // Tapping the title collapses/expands the connection settings.
        title.setOnClickListener(
            object : View.OnClickListener {
                private var expanded: Boolean = false
                override fun onClick(v: View?) {
                    expanded = !expanded
                    val vis = if (expanded) View.VISIBLE else View.GONE
                    serverInput.setVisibility(vis)
                    usernameInput.setVisibility(vis)
                    passwordInput.setVisibility(vis)
                    anonymousCheckbox.setVisibility(vis)
                    if (expanded) title.setText("SMB Browser  ·  " + ip + "   (tap to hide settings)")
                    else title.setText("SMB Browser  ·  " + ip + "   (tap for settings)")
                }
            }
        )

        val connectButton = Button(this)
        connectButton.setText("Connect")
        root.addView(connectButton, LinearLayout.LayoutParams(-1, -2))

        val statusText = TextView(this)
        statusText.setText("Ready")
        statusText.setTextColor(Color.parseColor("#A3A3A3"))
        statusText.setTextSize(12.0f)
        statusText.setPadding(0, dp(6), 0, dp(6))
        root.addView(statusText, LinearLayout.LayoutParams(-1, -2))

        val progressBar = ProgressBar(this)
        progressBar.setVisibility(View.GONE)
        root.addView(progressBar, LinearLayout.LayoutParams(-2, -2))

        val pathText = TextView(this)
        pathText.setText("Available shares")
        pathText.setTextColor(Color.parseColor("#E3E3E3"))
        pathText.setTextSize(12.0f)
        pathText.setPadding(0, dp(6), 0, dp(6))
        root.addView(pathText, LinearLayout.LayoutParams(-1, -2))

        // Scrolling list sits directly above the Back button, so the panel ends there.
        val filesList = ListView(this)
        filesList.setBackgroundColor(Color.parseColor("#1E1E1E"))
        filesList.setCacheColorHint(Color.TRANSPARENT)
        filesList.setDivider(null)
        filesList.setDividerHeight(dp(1))
        root.addView(filesList, LinearLayout.LayoutParams(-1, dp(150)))

        val backButton = Button(this)
        backButton.setText("Back")
        root.addView(backButton, LinearLayout.LayoutParams(-1, -2))

        frame.addView(root, LinearLayout.LayoutParams(-1, -2))

        val panel = SmbPanel(
            cardIndex = cardIndex,
            container = root,
            serverInput = serverInput,
            usernameInput = usernameInput,
            passwordInput = passwordInput,
            anonymousCheckbox = anonymousCheckbox,
            connectButton = connectButton,
            statusText = statusText,
            pathText = pathText,
            progressBar = progressBar,
            filesList = filesList,
            backButton = backButton
        )

        connectButton.setOnClickListener(
            object : View.OnClickListener {
                override fun onClick(v: View?) {
                    val server = panel.serverInput.text.toString().trim()
                    val username = panel.usernameInput.text.toString().trim()
                    val password = panel.passwordInput.text.toString()
                    val anonymous = panel.anonymousCheckbox.isChecked

                    if (server.length == 0) {
                        panel.statusText.setText("Server address required")
                        return
                    }
                    if (!anonymous && username.length == 0) {
                        panel.statusText.setText("Username required")
                        return
                    }
                    if (!anonymous && password.length == 0) {
                        panel.statusText.setText("Password required")
                        return
                    }
                    smbActivePanel = panel
                    if (smbConnectingPanel === panel) {
                        // Already mid-connect: restart it with the new settings.
                        startSmbConnection(panel, server)
                    } else {
                        enqueueSmbConnect(panel, server)
                    }
                }
            }
        )

        filesList.setOnItemClickListener(
            object : AdapterView.OnItemClickListener {
                override fun onItemClick(parent: AdapterView<*>?, view: View?, position: Int, id: Long) {
                    // Route the answer back here, and drive this panel's own worker.
                    smbActivePanel = panel
                    if (panel.showingShares) {
                        if (position < 0 || position >= panel.shares.size) return
                        panel.worker?.openShare(panel.shares.get(position))
                    } else {
                        if (position < 0 || position >= panel.currentEntries.size) return
                        val entry = panel.currentEntries.get(position)
                        if (entry.isDirectory) {
                            val currentPath =
                                if (panel.navigationStack.size > 0) panel.navigationStack.get(panel.navigationStack.size - 1) else ""
                            val nextPath =
                                if (currentPath.length == 0) entry.name else currentPath + "\\" + entry.name
                            panel.navigationStack.add(nextPath)
                            panel.worker?.browsePath(nextPath)
                        }
                    }
                }
            }
        )

        backButton.setOnClickListener(
            object : View.OnClickListener {
                override fun onClick(v: View?) {
                    if (panel.showingShares) return
                    smbActivePanel = panel
                    if (panel.navigationStack.size > 1) {
                        panel.navigationStack.removeAt(panel.navigationStack.size - 1)
                        panel.worker?.browsePath(panel.navigationStack.get(panel.navigationStack.size - 1))
                    } else {
                        panel.worker?.showShares()
                    }
                }
            }
        )

        return panel
    }

    // Order is decided by what is actually configured, not by the checkbox: a username
    // in the field means credentials first, empty fields mean anonymous first. The other
    // mode is always queued as the fallback.
    private fun startSmbConnection(panel: SmbPanel, endpoint: String) {
        panel.endpointInUse = endpoint
        panel.pendingModes.clear()

        val hasUser = panel.usernameInput.text.toString().trim().length > 0
        if (hasUser) {
            panel.pendingModes.add(false)   // configured credentials first
            panel.pendingModes.add(true)    // anonymous only as the fallback
        } else {
            panel.pendingModes.add(true)    // no credentials configured -> guest first
            panel.pendingModes.add(false)
        }
        panel.attemptIndex = 0
        smbConnectingPanel = panel
        spinUpWorker(panel)
    }

    private fun currentModeLabel(panel: SmbPanel): String {
        if (panel.attemptIndex < panel.pendingModes.size && panel.pendingModes.get(panel.attemptIndex)) {
            return "anonymous"
        }
        return "credentials"
    }

    // Spins up a worker for the current attempt mode. Shared by the first try and the
    // automatic retry with the other mode.
    private fun spinUpWorker(panel: SmbPanel) {
        val anonymous = panel.attemptIndex < panel.pendingModes.size && panel.pendingModes.get(panel.attemptIndex)
        val endpoint = panel.endpointInUse

        // Fall back to the defaults so an auto-connect never dials with empty credentials.
        val typedUser = panel.usernameInput.text.toString().trim()
        val typedPass = panel.passwordInput.text.toString()
        val username = if (typedUser.length > 0) typedUser else SMB_DEFAULT_USER
        val password = if (typedPass.length > 0) typedPass else SMB_DEFAULT_PASS

        // Only this panel's previous worker is replaced; other panels keep theirs, which
        // is what lets several hosts stay connected at the same time.
        val tag = SMBWorkerFragment.TAG + "_" + panel.cardIndex
        val previous = fragmentManager.findFragmentByTag(tag)
        if (previous != null) {
            fragmentManager.beginTransaction()
                .remove(previous)
                .commitNow()
        }

        val worker = SMBWorkerFragment.newInstance(
            endpoint = endpoint,
            anonymous = anonymous,
            username = username,
            password = password
        )

        panel.worker = worker
        smbConnectingPanel = panel
        smbActivePanel = panel

        fragmentManager.beginTransaction()
            .add(worker, tag)
            .commitNow()

        val attemptPrefix = if (panel.attemptIndex > 0) "Retry · " else ""
        panel.statusText.setText(
            attemptPrefix + (
                if (anonymous) "Connecting to " + endpoint + "… (anonymous)"
                else "Connecting to " + endpoint + "… as " + username
                )
        )
        panel.pathText.setText("Available shares")
        panel.filesList.setAdapter(null)
        panel.progressBar.setVisibility(View.VISIBLE)
        panel.showingShares = true
        panel.currentShare = ""
        panel.navigationStack.clear()
    }

    // Removes every worker fragment. Used when the cards are rebuilt or the activity goes.
    private fun removeAllWorkers() {
        try {
            val live = fragmentManager.fragments
            val snapshot = ArrayList<Any?>()
            var k = 0
            while (k < live.size) {
                snapshot.add(live.get(k))
                k++
            }
            var i = 0
            while (i < snapshot.size) {
                val f = snapshot.get(i)
                if (f is SMBWorkerFragment) {
                    fragmentManager.beginTransaction()
                        .remove(f)
                        .commitAllowingStateLoss()
                }
                i++
            }
        } catch (x: Exception) {
            logThrowable(x)
        }
    }

    // ---- SMBWorkerFragment.Listener, routed to the panel that owns the event ----

    override fun onSharesFound(names: List<String>) {
        val panel = smbConnectingPanel ?: smbActivePanel ?: return
        panel.shares = names
        panel.showingShares = true
        panel.currentShare = ""
        panel.navigationStack.clear()
        panel.filesList.adapter = SmbRowAdapter(this, names)
        panel.pathText.setText("Available shares")
        panel.statusText.setText("Found " + names.size.toString() + " shares · via " + currentModeLabel(panel))
        panel.progressBar.setVisibility(View.GONE)
        // This host is done testing: let the next queued host take its turn.
        releaseConnectSlot(panel)
    }

    override fun onShareOpened(name: String) {
        val panel = smbActivePanel ?: return
        panel.currentShare = name
        panel.showingShares = false
        panel.navigationStack.clear()
        panel.navigationStack.add("")
        panel.pathText.setText("Share: " + name)
    }

    override fun onEntriesFound(path: String, entries: List<SmbEntry>) {
        val panel = smbActivePanel ?: return
        panel.currentEntries = entries
        panel.showingShares = false

        val displayNames = ArrayList<String>()
        var i = 0
        while (i < entries.size) {
            val entry = entries.get(i)
            if (entry.isDirectory) displayNames.add(entry.name + "/")
            else displayNames.add(entry.name)
            i++
        }

        panel.filesList.adapter = SmbRowAdapter(this, displayNames)

        val shownPath = if (path.length == 0) "\\" else path
        panel.pathText.setText("Share: " + panel.currentShare + "    Path: " + shownPath)
        panel.statusText.setText("Found " + entries.size.toString() + " items · via " + currentModeLabel(panel))
        panel.progressBar.setVisibility(View.GONE)
    }

    override fun onStatus(message: String) {
        val panel = smbConnectingPanel ?: smbActivePanel ?: return
        panel.statusText.setText(message)
    }

    override fun onConnectionFailed(message: String) {
        val panel = smbConnectingPanel ?: smbActivePanel ?: return

        // That mode was rejected (bad password, or a server that only allows guests).
        // Try the other one before declaring failure.
        if (panel.attemptIndex + 1 < panel.pendingModes.size) {
            panel.attemptIndex++
            panel.statusText.setText("Auth failed · retrying " + currentModeLabel(panel) + "…")
            // Posted, because the failure can arrive while a fragment transaction is
            // still executing and the retry commits a new one.
            panel.container.post(
                object : Runnable {
                    override fun run() {
                        spinUpWorker(panel)
                    }
                }
            )
            return
        }

        panel.statusText.setText("Connect failed: " + message)
        panel.progressBar.setVisibility(View.GONE)
        panel.connectButton.setVisibility(View.VISIBLE)
        // Both modes failed: free the slot so the queue keeps moving.
        releaseConnectSlot(panel)
    }

    private fun logThrowable(x: Throwable) {
        try {
            val f = File(filesDir, "crash.txt")
            if (f.length() > 65536) {
                try {
                    f.delete()
                } catch (y: Exception) {
                    // ignore
                }
            }
            val sb = StringBuilder()
            sb.append("=== crash on ")
            sb.append(Thread.currentThread().name)
            sb.append(" ===\n")
            sb.append(x.toString())
            sb.append("\n")
            val st = x.stackTrace
            var i = 0
            while (i < st.size) {
                sb.append("  at ")
                sb.append(st[i].toString())
                sb.append("\n")
                i++
            }
            val cause = x.cause
            if (cause != null) {
                sb.append("caused by: ")
                sb.append(cause.toString())
                sb.append("\n")
            }
            val text = sb.toString()
            val bytes = ByteArray(text.length)
            var j = 0
            while (j < text.length) {
                bytes[j] = text.get(j).code.toByte()
                j++
            }
            val out = FileOutputStream(f, true)
            try {
                out.write(bytes)
                out.flush()
            } finally {
                try {
                    out.close()
                } catch (y: Exception) {
                    // ignore
                }
            }
        } catch (y: Throwable) {
            // safety
        }
    }
}