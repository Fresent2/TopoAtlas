"""Exercise the published atlas in an isolated Chromium profile. Requires websocket-client.

python scripts/browser-smoke.py --url http://127.0.0.1:4173/ --browser PATH --output DIR
The result records browser interaction. An existing browser profile is never selected.
"""
import argparse
import base64
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time
from urllib import request

import websocket


def stamp():
    return datetime.now(timezone.utc).isoformat()


class Browser:
    def __init__(self, exe, mode):
        self.profile = tempfile.TemporaryDirectory(prefix="topoatlas-ui-", ignore_cleanup_errors=True)
        self.errors = []
        self.request_id = 0
        self.ws = None
        self.proc = subprocess.Popen([str(exe), "--headless", "--no-first-run", "--no-default-browser-check",
            "--disable-sync", "--disable-extensions", "--disable-background-networking", "--use-angle=swiftshader",
            "--enable-unsafe-swiftshader", "--remote-debugging-port=0", "--user-data-dir="+self.profile.name,
            "--window-size=1552,1034", "about:blank"], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
            creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
        port_file = Path(self.profile.name)/"DevToolsActivePort"
        deadline = time.monotonic()+20
        while not port_file.exists() and time.monotonic()<deadline:
            time.sleep(.12)
        opener = request.build_opener(request.ProxyHandler({}))
        with opener.open("http://127.0.0.1:"+port_file.read_text().splitlines()[0]+"/json/list", timeout=10) as response:
            page = next(tab for tab in json.load(response) if tab["type"]=="page")
        self.ws = websocket.create_connection(page["webSocketDebuggerUrl"], suppress_origin=True, timeout=45)
        self.call("Runtime.enable"); self.call("Page.enable"); self.call("Log.enable")
        mobile = mode=="mobile"
        self.call("Emulation.setDeviceMetricsOverride", width=390 if mobile else 1552, height=844 if mobile else 1034,
                  deviceScaleFactor=1.5 if mobile else 1, mobile=mobile)
        if mobile:
            self.call("Emulation.setTouchEmulationEnabled",enabled=True,maxTouchPoints=5)
        if mode=="reduced":
            self.call("Emulation.setEmulatedMedia",features=[{"name":"prefers-reduced-motion","value":"reduce"}])
        instrumentation = """
          window.__atlasDraws = 0;
          if (window.WebGL2RenderingContext) for (const method of ['drawElements','drawArrays']) {
            const proto=WebGL2RenderingContext.prototype, original=proto[method];
            proto[method]=function(...args) { window.__atlasDraws++; return original.apply(this,args); };
          }
        """
        if mode=="canvas":
            instrumentation += """
              const original=HTMLCanvasElement.prototype.getContext;
              HTMLCanvasElement.prototype.getContext=function(name,...args) {
                return name==='webgl2' ? null : original.call(this,name,...args);
              };
            """
        self.call("Page.addScriptToEvaluateOnNewDocument", source=instrumentation)

    def close(self):
        if self.ws:
            try: self.ws.send(json.dumps(dict(id=99999,method="Browser.close")))
            except websocket.WebSocketException: pass
            self.ws.close()
        try: self.proc.wait(timeout=5)
        except subprocess.TimeoutExpired:
            self.proc.terminate();self.proc.wait(timeout=5)
        self.profile.cleanup()

    def call(self, method, **params):
        self.request_id += 1
        self.ws.send(json.dumps(dict(id=self.request_id, method=method, params=params)))
        while True:
            msg=json.loads(self.ws.recv())
            event=msg.get("method")
            if event=="Runtime.exceptionThrown":
                e=msg["params"]["exceptionDetails"]
                self.errors.append(e.get("exception",{}).get("description",e["text"]))
            if event=="Runtime.consoleAPICalled" and msg["params"]["type"]=="error":
                self.errors.extend(str(arg.get("value",arg.get("description","error"))) for arg in msg["params"]["args"])
            if msg.get("id")==self.request_id:
                if "error" in msg:raise RuntimeError(msg["error"])
                return msg["result"]

    def js(self, expression):
        result=self.call("Runtime.evaluate",expression=expression,returnByValue=True,userGesture=True,awaitPromise=True)
        if "exceptionDetails" in result:
            e=result["exceptionDetails"];raise RuntimeError(e.get("exception",{}).get("description",e["text"]))
        return result["result"].get("value")

    def wait(self, expression, seconds=22):
        until=time.monotonic()+seconds
        while time.monotonic()<until:
            if self.js("Boolean("+expression+")"):return True
            time.sleep(.12)
        raise AssertionError((expression, self.errors, self.js("({url:location.href,body:document.body.innerText.slice(0,260)})")))

    def click(self, selector):
        self.js("document.querySelector("+json.dumps(selector)+").click()")

    def change(self, selector, value):
        self.js("(()=>{const el=document.querySelector("+json.dumps(selector)+");el.value="+json.dumps(value)+
               ";el.dispatchEvent(new Event('change',{bubbles:true}));})()")

    def screen(self, selector, dest):
        rect=self.js("(()=>{const r=document.querySelector("+json.dumps(selector)+
            ").getBoundingClientRect();return {x:r.x+scrollX,y:r.y+scrollY,width:r.width,height:r.height,scale:1}})()")
        image=self.call("Page.captureScreenshot",format="webp",quality=90,clip=rect,captureBeyondViewport=True)
        dest.write_bytes(base64.b64decode(image["data"]))

    def mouse(self,event,x,y,**opts):
        self.call("Input.dispatchMouseEvent",type=event,x=x,y=y,**opts)

    def touch(self,event,points):
        self.call("Input.dispatchTouchEvent",type=event,touchPoints=[
            dict(id=i+1,x=x,y=y) for i,(x,y) in enumerate(points)])


def exercise(browser, base, mode, output, report):
    b=browser
    checks=report["checks"]
    def passed(name,**data):
        checks.append(dict(check=name,**data))
        print(mode, name,flush=True)
    b.call("Page.navigate",url=base.rstrip("#")+"#/graph")
    ready="document.querySelector('.torus-star')?.style.transform"
    b.wait(ready,75)
    b.js("document.querySelector('#graph-canvas').scrollIntoView({block:'center',behavior:'instant'})")
    node_count=b.js("TOPOATLAS.graph.nodes.length")
    assert node_count==b.js("document.querySelectorAll('.torus-star').length")
    assert b.js("TOPOATLAS.graph.edges.filter(e=>e.type==='prerequisite').length")==b.js("document.querySelectorAll('#graph-edge-list li').length")
    if mode!="canvas":b.wait("document.querySelector('.torus-scene').dataset.renderer==='three-webgl2'")
    renderer=b.js("document.querySelector('.torus-scene').dataset.renderer")
    assert renderer==("canvas2d" if mode=="canvas" else "three-webgl2"),(renderer,b.errors)
    assert b.js("document.documentElement.scrollWidth<=innerWidth+1")
    if renderer=="three-webgl2":b.wait("window.__atlasDraws>0")
    passed("renderer, all knowledge stars and prerequisite directions",renderer=renderer,nodes=node_count)
    pose="document.querySelector('.torus-star').style.transform"
    toggle=".torus-dock [data-action=graph-motion]"
    if mode=="reduced":
        assert b.js("document.querySelector('[data-action=graph-motion]').getAttribute('aria-pressed')")== "false"
        first=b.js(pose);time.sleep(.6);assert b.js(pose)==first
        b.click(toggle)
        b.wait(pose+"!=="+json.dumps(first))
        passed("reduced-motion preference and explicit opt-in")
    else:
        first=b.js(pose);b.wait(pose+"!=="+json.dumps(first))
        passed("automatic orbit changes projected star positions")
    b.click(toggle)
    b.wait("document.querySelector('[data-action=graph-motion]').getAttribute('aria-pressed')==='false'")
    time.sleep(.3)
    p0=b.js(pose);frames=b.js("window.__atlasDraws");time.sleep(.5)
    assert p0==b.js(pose) and frames==b.js("window.__atlasDraws")
    assert b.js("document.querySelectorAll('.star-label:not([hidden])').length")>0
    if mode in {"desktop","mobile","canvas"}: b.screen("#graph-canvas" if mode=="mobile" else ".graph-body",output/(mode+"-overview.webp"))
    passed("pause freezes the camera and renderer")
    b.click(toggle)
    if renderer=="three-webgl2":b.wait("window.__atlasDraws>"+str(frames))
    b.click(toggle) # Stabilize the camera for pointer dispatch.
    if mode=="desktop":
        x,y=b.js("(()=>{const r=document.querySelector('.torus-scene').getBoundingClientRect();return [r.x+r.width*.45,r.y+r.height*.55]})()")
        previous=b.js(pose)
        b.mouse("mousePressed",x,y,button="left",buttons=1,clickCount=1)
        b.mouse("mouseMoved",x+46,y+17,button="left",buttons=1)
        b.mouse("mouseReleased",x+46,y+17,button="left",clickCount=1)
        b.wait(pose+"!=="+json.dumps(previous))
        b.mouse("mouseWheel",x,y,deltaX=0,deltaY=-170)
        b.wait("parseInt(document.querySelector('#torus-zoom').innerText)>100")
        b.js("document.querySelector('.torus-scene').focus({preventScroll:true})")
        visible_pose="JSON.stringify(Array.from(document.querySelectorAll('.torus-star:not([hidden])')).slice(0,16).map(n=>[n.dataset.node,n.style.transform]))"
        previous=b.js(visible_pose)
        assert b.js("document.activeElement.matches('.torus-scene')")
        b.call("Input.dispatchKeyEvent",type="keyDown",key="ArrowRight",code="ArrowRight",windowsVirtualKeyCode=39)
        b.call("Input.dispatchKeyEvent",type="keyUp",key="ArrowRight",code="ArrowRight",windowsVirtualKeyCode=39)
        b.wait(visible_pose+"!=="+json.dumps(previous))
        b.click(".torus-dock [data-action=graph-fit]")
        b.js("new Promise(resolve=>requestAnimationFrame(()=>requestAnimationFrame(()=>resolve(true))))")
        passed("drag rotation, physical wheel zoom and keyboard camera control")
    selected=b.js("""(()=>{for(const n of document.querySelectorAll('.torus-star:not([hidden])')) {
      const r=n.getBoundingClientRect(),x=r.x+r.width/2,y=r.y+r.height/2;
      if(y>90&&y<innerHeight-40&&x>8&&x<innerWidth-10&&document.elementFromPoint(x,y)?.closest('.torus-star')===n)
        return [n.dataset.node,x,y];
    }})()""")
    assert selected, "No reachable star"
    node,x,y=selected
    if mode=="mobile":
        b.touch("touchStart",[(x,y)]);b.touch("touchEnd",[])
    else:
        b.mouse("mouseMoved",x,y);b.mouse("mousePressed",x,y,button="left",clickCount=1)
        b.mouse("mouseReleased",x,y,button="left",clickCount=1)
    b.wait("document.querySelector('#graph-detail .star-identity')?.textContent.includes("+json.dumps(node)+")")
    b.wait("document.querySelector('.torus-star.is-selected .star-label:not([hidden])')?.textContent.length>0")
    b.click(toggle)
    first=b.js(pose);frames=b.js("window.__atlasDraws")
    if renderer=="three-webgl2":b.wait("window.__atlasDraws>"+str(frames))
    time.sleep(.4);assert first==b.js(pose)
    if mode=="desktop":b.screen(".graph-body",output/"desktop-selected.webp")
    passed("physical star selection, fixed reading position and animated relations",selected=node)
    if mode=="desktop":
        for _ in range(11):b.click(".torus-dock [data-action=graph-in]")
        b.wait("document.querySelector('#torus-zoom').textContent==='800%'")
        b.click(".torus-dock [data-action=graph-fit]")
        b.wait("document.querySelector('#torus-zoom').textContent==='100%'")
        b.click(".torus-dock [data-action=graph-expand]")
        b.wait("document.fullscreenElement || document.querySelector('.is-expanded')")
        b.click(".torus-dock [data-action=graph-expand]")
        b.wait("!document.fullscreenElement && !document.querySelector('#graph-workspace.is-expanded')")
        passed("800 percent zoom, reset and fullscreen")
    if mode=="mobile":
        area=b.js("(()=>{const r=document.querySelector('#graph-canvas').getBoundingClientRect();return [r.x+r.width/2,r.y+r.height/2]})()")
        x,y=area;b.touch("touchStart",[(x-34,y),(x+34,y)])
        b.touch("touchMove",[(x-57,y),(x+57,y)]);b.touch("touchEnd",[])
        b.wait("parseInt(document.querySelector('#torus-zoom').textContent)>110")
        passed("native two-finger zoom")
    b.click("[data-action=graph-clear]");b.change("#graph-focus-select","DUA-021")
    b.wait("document.querySelector('#graph-detail .star-identity')?.textContent.includes('DUA-021')")
    one=b.js("document.querySelectorAll('.torus-star').length")
    b.change("#graph-hops","2");b.wait("location.hash.includes('hops=2')")
    two=b.js("document.querySelectorAll('.torus-star').length");assert one<two<=node_count
    b.click("[data-action=graph-clear]");b.change("#graph-edge-kind","model-comparison")
    b.wait("location.hash.includes('relation=model-comparison')")
    expected=b.js("TOPOATLAS.graph.edges.filter(e=>e.type==='model-comparison').length")
    assert b.js("document.querySelectorAll('#graph-edge-list li').length")==expected
    passed("one/two-hop neighborhoods and evidenced relation filter",one=one,two=two,model_edges=expected)
    b.click('[data-action=graph-mode][data-value=proof]')
    b.wait("location.hash.includes('mode=proof') && document.querySelector('#graph-canvas canvas')")
    b.click('[data-action=graph-mode][data-value=concept]')
    b.wait(ready)
    if mode=="desktop":
        b.wait("document.querySelector('.torus-scene').dataset.renderer==='three-webgl2'")
        lost=b.js("""(()=>{const gl=document.querySelector('.torus-scene canvas.torus-gpu').getContext('webgl2');
          const ext=gl.getExtension('WEBGL_lose_context'); if(!ext)return false; ext.loseContext();return true})()""")
        assert lost
        b.wait("document.querySelector('.torus-scene').dataset.renderer==='canvas2d'")
        b.click(".torus-dock [data-action=graph-in]")
        b.wait("parseInt(document.querySelector('#torus-zoom').innerText)>100")
        passed("live WebGL context loss retains a navigable Canvas star chart")
        b.js("location.hash='#/acceptance'")
        b.wait("document.querySelector('h1')?.textContent.includes('验收')")
        assert b.js("TOPOATLAS.acceptance.summary.strictly_verified_candidates")>0
        b.js("location.hash='#/entry/DUA-021'")
        b.wait("document.querySelector('.katex')")
        assert b.js("document.querySelectorAll('.katex').length")>3
        passed("acceptance register and mathematical article navigation")
    assert not b.errors,b.errors
    passed("proof view, return navigation, and browser error check")


def exercise_reader(b, base, output, report):
    from hashlib import sha256
    from urllib.parse import urljoin
    def passed(name, **data):
        report["checks"].append(dict(check=name, **data))
        print("reader", name, flush=True)
    def goto(route, ready):
        b.js("location.hash=" + json.dumps(route))
        b.wait(ready)
    def typed(selector, value):
        b.js("(()=>{const el=document.querySelector("+json.dumps(selector)+");el.value="+json.dumps(value)+
             ";el.dispatchEvent(new Event('input',{bubbles:true}));})()")
    def uploaded(selector, filename):
        root = b.call("DOM.getDocument")["root"]["nodeId"]
        node = b.call("DOM.querySelector",nodeId=root,selector=selector)["nodeId"]
        b.call("DOM.setFileInputFiles",nodeId=node,files=[str(filename)])
    def downloaded(folder, name):
        file = folder/name
        deadline = time.monotonic()+18
        while time.monotonic()<deadline:
            if file.is_file() and file.stat().st_size: return file
            time.sleep(.12)
        raise AssertionError("Browser download did not finish: "+name)

    b.call("Page.navigate",url=base.rstrip("#")+"#/")
    b.wait("window.TOPOATLAS?.entries.length && document.querySelector('#main h1')",75)
    assert b.js("TOPOATLAS.modules.length")==6
    assert b.js("!performance.getEntriesByType('resource').some(r=>r.name.endsWith('/three.min.js'))")
    b.click('[data-action="search"]')
    b.wait("document.activeElement?.id==='global-search'")
    typed("#global-search","帽积")
    b.wait("document.querySelector('#global-results a')?.innerText.includes('帽积')")
    typed("#global-search","DUA-021")
    b.wait("""document.querySelector('#global-results a[href="#/entry/DUA-021"]')""")
    b.click('#global-results a[href="#/entry/DUA-021"]')
    b.wait("location.hash==='#/entry/DUA-021' && document.querySelectorAll('#article-prose .katex').length>3")
    assert b.js("document.querySelector('#article-prose img')?.alt.length")>8
    passed("Chinese and ID search, rendered mathematics, figure descriptions, lazy graphics bundle")

    b.click('[data-action="section-reading"]')
    b.wait("document.querySelectorAll('.reading-fold:not([open])').length>0")
    section=b.js("""(()=>{const d=Array.from(document.querySelectorAll('.reading-fold')).slice(1)
      .find(s=>s.querySelector('a[href^="#/entry/"]'));return d?.querySelector('h2').id})()""")
    assert section
    b.click('.toc a[data-target="'+section+'"]')
    b.wait("document.getElementById("+json.dumps(section)+").closest('details').open")
    anchor='document.getElementById('+json.dumps(section)+')'
    dest=b.js("(()=>{const s="+anchor+".closest('details'),a=s.querySelector('a[href^=\"#/entry/\"]');"
        "a.scrollIntoView({behavior:'instant',block:'center'});return a.hash})()")
    before=b.js(anchor+".getBoundingClientRect().top")
    b.js(anchor+""".closest('details').querySelector('a[href^="#/entry/"]').click()""")
    b.wait("location.hash==="+json.dumps(dest)+" && document.querySelector('.reader-meta .mono')?.textContent==="+json.dumps(dest.split("/")[-1]))
    b.js("history.back()")
    b.wait("document.getElementById("+json.dumps(section)+")?.closest('details')?.open")
    b.wait("Math.abs("+anchor+".getBoundingClientRect().top - "+str(before)+")<36")
    passed("expand a proof section, follow a mathematical term and return to its reading position",section=section)
    previous=b.js("Array.from(document.querySelectorAll('.reading-fold'), d=>d.open)")
    assert not all(previous)
    b.js("""window.addEventListener('beforeprint',()=>{
      window.__printedSections=Array.from(document.querySelectorAll('.reading-fold'),d=>d.open)
    },{once:true})""")
    pdf=base64.b64decode(b.call("Page.printToPDF", printBackground=True, preferCSSPageSize=True)["data"])
    assert pdf.startswith(b"%PDF-") and len(pdf)>20000
    assert all(b.js("window.__printedSections"))
    assert b.js("Array.from(document.querySelectorAll('.reading-fold'),d=>d.open)")==previous
    passed("print full article from folded reading and restore the original open sections", pdf_bytes=len(pdf))
    b.click('[data-action="bookmark"]')
    b.click('[data-action="mark-read"]')
    b.click('#reader-tab-notes')
    note="测试笔记 · 帽积在九点曲面的系数是 F₂。"
    typed("#entry-note",note)
    b.wait("document.querySelector('#note-status')?.textContent.includes('已保存')")
    mode=b.js("document.documentElement.dataset.theme")
    b.click('[data-action="theme"]')
    b.wait("document.documentElement.dataset.theme!=="+json.dumps(mode))
    theme=b.js("document.documentElement.dataset.theme")
    b.call("Page.reload",ignoreCache=True)
    b.wait("document.querySelector('#entry-note')?.value==="+json.dumps(note),60)
    assert b.js("document.documentElement.dataset.theme")==theme
    assert b.js("document.querySelector('[data-action=bookmark]').getAttribute('aria-pressed')")=="true"
    assert b.js("document.querySelector('[data-action=mark-read]').getAttribute('aria-pressed')")=="true"
    passed("bookmark, completed reading, autosaved note and theme persist across reload")

    with tempfile.TemporaryDirectory(prefix="topoatlas-downloads-") as name:
        folder=Path(name)
        b.call("Browser.setDownloadBehavior",behavior="allow",downloadPath=str(folder))
        goto("#/notebook","document.querySelector('#notebook-file')")
        b.click('[data-action="export-notebook"]')
        export=downloaded(folder,"TopoAtlas-Reading-Notes.json")
        notebook=json.loads(export.read_bytes())
        assert notebook["notes"]["DUA-021"]["text"]==note
        assert "DUA-021" in notebook["bookmarks"] and "DUA-021" in notebook["read"]
        # Only this test's isolated and disposable Chromium profile is affected.
        b.js("localStorage.removeItem('topoatlas.notebook')")
        b.call("Page.reload",ignoreCache=True)
        b.wait("document.querySelector('#notebook-file') && !document.querySelector('.note-card')",60)
        uploaded("#notebook-file",export)
        b.wait("document.querySelector('.note-card pre')?.textContent==="+json.dumps(note))
        passed("real JSON export, import through the file chooser and restored note")
        goto("#/formal/surface-cap","document.querySelectorAll('.proof-step').length>2")
        step_count=b.js("document.querySelectorAll('.proof-step').length")
        b.click("details.step-code summary")
        b.wait("document.querySelector('details.step-code[open] .code-line')")
        d=b.js("TOPOATLAS.lean.trails.find(t=>t.id==='surface-cap').core_declaration")
        b.click('.next-prev a[href^="#/lean?declaration="]')
        b.wait("document.querySelector('#lean-details h2')?.textContent==="+json.dumps(d))
        assert b.js("document.querySelector('#lean-details').innerText.includes('Quot.sound')")
        b.click("#lean-details .type-details summary")
        b.wait("document.querySelector('#lean-details .type-details[open] pre')")
        b.click("#lean-details .closure-panel details summary")
        b.wait("document.querySelector('.closure-panel details[open] li')")
        b.click('#lean-details .facts-grid a[href^="#/source"]')
        b.wait("document.querySelector('#main h1')?.innerText==='源码阅读'")
        filename=b.js("document.querySelector('[data-action=download-source]').dataset.file")
        expected=b.js("TOPOATLAS.lean.audit.source_sha256["+json.dumps(filename)+"]")
        b.click('[data-action="download-source"]')
        body=downloaded(folder,Path(filename).name).read_bytes()
        assert sha256(body).hexdigest()==expected and d.split(".")[-1].encode() in body
        passed("step-by-step Lean proof, audited type, axiom set, dependency closure and actual source download",
               declaration=d,steps=step_count,source=filename,sha256=expected)
        signed="TopoAtlas.IntegralCap.capMiddleDuality"
        goto("#/lean?declaration="+signed,"document.querySelector('#lean-details h2')?.textContent==="+json.dumps(signed))
        assert b.js("document.querySelector('.result-bar').innerText.includes('1 个归纳类型')")
        b.click("#lean-details .type-details summary")
        b.wait("document.querySelector('#lean-details .type-details[open] pre')?.innerText.includes('ℤ')")
        b.click('#lean-details .facts-grid a[href^="#/source"]')
        b.wait("document.querySelector('[data-action=download-source]')?.dataset.file.endsWith('IntegralCap.lean')")
        file=b.js("document.querySelector('[data-action=download-source]').dataset.file")
        check=b.js("TOPOATLAS.lean.audit.source_sha256["+json.dumps(file)+"]")
        b.click('[data-action="download-source"]')
        signed_source=downloaded(folder,Path(file).name).read_bytes()
        assert sha256(signed_source).hexdigest()==check and b"capMiddleDuality" in signed_source
        passed("signed integral cap isomorphism, integer type and downloadable verified source",declaration=signed,source=file,sha256=check)

    goto("#/acceptance?status=open&module=duality","document.querySelector('.register-row')")
    b.click(".register-row summary")
    b.wait("document.querySelector('.register-row[open] .register-body')?.innerText.includes('适用条件')")
    assert b.js("Array.from(document.querySelectorAll('.register-id')).length") == b.js(
      "TOPOATLAS.acceptance.candidates.filter(r=>r.status==='open'&&r.module==='duality').length")
    goto("#/references","document.querySelector('.reference-card a')")
    assert b.js("Array.from(document.querySelectorAll('.reference-card a')).some(a=>a.href.includes('cornell.edu'))")
    ids=b.js("TOPOATLAS.modules.map(m=>({id:m.id,n:TOPOATLAS.entries.filter(e=>e.module===m.id).length}))")
    for volume in ids:
        goto("#/volume/"+volume["id"],"document.querySelectorAll('#library-results .entry-row').length==="+str(volume["n"]))
    goto("#/paths","document.querySelector('#main a[href^=\"#/paths/\"]')")
    b.click('#main a[href^="#/paths/"]')
    b.wait("document.querySelector('.route-detail')")
    passed("open mathematical goals and assumptions, references, all six catalogs and a reading pathway")
    for item in [dict(id="reading",n=sum(v["n"] for v in ids)), *ids]:
        url=urljoin(base,"reading.html" if item["id"]=="reading" else "volumes/"+item["id"]+".html")
        b.call("Page.navigate",url=url)
        b.wait("document.querySelectorAll('.book-article').length==="+str(item["n"]),60)
        assert b.js("document.querySelectorAll('.katex').length")>item["n"]
    assert not b.errors,b.errors
    passed("independent whole book and six static volumes with mathematical typesetting",articles=sum(v["n"] for v in ids))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--browser",type=Path,required=True);p.add_argument("--url",required=True)
    p.add_argument("--output",type=Path,required=True)
    p.add_argument("--modes",nargs="+",choices=["desktop","mobile","reduced","canvas","reader"],default=["desktop","mobile","reduced","canvas","reader"])
    args=p.parse_args();args.output.mkdir(parents=True,exist_ok=True)
    for mode in args.modes:
        report={"started_at_utc":stamp(),"mode":mode,"url":args.url,"checks":[]}
        browser=Browser(args.browser,mode)
        try:
            report["browser"]=browser.call("Browser.getVersion")["product"]
            if mode=="reader": exercise_reader(browser,args.url,args.output,report)
            else: exercise(browser,args.url,mode,args.output,report)
            report["status"]="passed"
        except Exception as e:
            report.update(status="failed",error=repr(e),browser_errors=browser.errors)
            raise
        finally:
            report["finished_at_utc"]=stamp()
            (args.output/(mode+".json")).write_text(json.dumps(report,ensure_ascii=False,indent=2)+"\n",encoding="utf8")
            browser.close()


if __name__=="__main__":
    main()
