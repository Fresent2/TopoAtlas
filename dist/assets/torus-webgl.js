/* WebGL layer of the atlas. Camera coordinates are shared with the accessible star buttons. */
(() => {
  "use strict";
  let T;
  const tau = 2 * Math.PI;
  const rgb = hex => [1, 3, 5].map(i => parseInt(hex.slice(i, i + 2), 16) / 255);
  const attribute = (values, size) => new T.Float32BufferAttribute(values, size);
  function geometry(attributes, indices) {
    const result = new T.BufferGeometry();
    for (const [name, [values, size]] of Object.entries(attributes))
      result.setAttribute(name, attribute(values, size));
    if (indices) result.setIndex(indices);
    return result;
  }
  function seeded(seed) {
    return () => {
      seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
      return seed / 4294967296;
    };
  }
  function shade(hex, strength = 1) { return rgb(hex).map(value => value * strength); }
  function mix(a, b, t) { return a.map((v, i) => v + (b[i] - v) * t); }
  function bandColor(palette, u) {
    const x = ((u / tau % 1 + 1) % 1) * palette.length;
    const i = Math.floor(x) % palette.length;
    return mix(palette[i], palette[(i + 1) % palette.length], Math.max(0, (x - i - 0.67) / 0.33));
  }

  const shellVertex = `
    attribute vec3 tint;
    varying vec2 atlasUV;
    varying vec3 ink;
    varying vec3 viewNormal;
    varying vec3 viewPosition;
    void main() {
      vec4 p = modelViewMatrix * vec4(position, 1.);
      atlasUV = uv;
      ink = tint;
      viewNormal = normalize(normalMatrix * normal);
      viewPosition = p.xyz;
      gl_Position = projectionMatrix * p;
    }
  `;
  const shellFragment = `
    uniform float uTime;
    varying vec2 atlasUV;
    varying vec3 ink;
    varying vec3 viewNormal;
    varying vec3 viewPosition;
    float gridLine(float coord) {
      float derivative = max(fwidth(coord), 0.0001);
      float distanceToLine = abs(fract(coord + .5) - .5) / derivative;
      return 1. - smoothstep(.13, 1.12, distanceToLine);
    }
    void main() {
      float front = max(dot(normalize(viewNormal), normalize(-viewPosition)), 0.);
      float rim = pow(1. - front, 2.5);
      float meridian = gridLine(atlasUV.x * 42.);
      float parallel = gridLine(atlasUV.y * 13.);
      float wave = .5 + .5 * sin(6.283185 * (atlasUV.y * 2. + atlasUV.x * 3.) - uTime * .22);
      float filament = pow(wave, 16.);
      float near = clamp((14. - length(viewPosition)) / 7., .12, 1.);
      float opacity = (.025 + .10 * rim + .034 * filament + .14 * max(meridian, parallel)) * near;
      vec3 color = mix(ink * .68, ink + vec3(.08, .13, .16), rim * .6 + filament * .18);
      gl_FragColor = vec4(color, opacity);
    }
  `;

  const dustVertex = `
    attribute vec4 orbit;
    attribute vec3 tint;
    uniform float uTime;
    uniform float uDpr;
    uniform float uZoom;
    varying vec3 ink;
    varying float strength;
    void main() {
      float u = orbit.x + .016 * sin(uTime * .10 + orbit.w * 18.);
      float v = orbit.y + .075 * sin(uTime * .17 + orbit.w * 27.);
      float tube = .72 + orbit.z;
      vec3 surface = vec3((2.22 + tube*cos(v))*cos(u), tube*sin(v), (2.22 + tube*cos(v))*sin(u));
      vec4 p = modelViewMatrix * vec4(surface,1.);
      float near = clamp((14. + p.z)/7., .12, 1.);
      gl_Position = projectionMatrix * p;
      gl_PointSize = uDpr * clamp((1.1 + 2.8 * pow(orbit.w, 5.)) * sqrt(uZoom) * (8.8 / -p.z), 1., 8.);
      ink = tint;
      strength = near * (.32 + .55 * orbit.w) * (.87 + .13 * sin(uTime*.63 + orbit.x*8.));
    }
  `;
  const pointFragment = `
    varying vec3 ink;
    varying float strength;
    void main() {
      vec2 xy = 2. * gl_PointCoord - 1.;
      float r = dot(xy,xy);
      if (r >= 1.) discard;
      gl_FragColor = vec4(ink, exp(-3.1*r) * strength);
    }
  `;
  const skyVertex = `
    attribute float seed;
    uniform float uTime;
    uniform float uDpr;
    varying vec3 ink;
    varying float strength;
    void main() {
      gl_Position = vec4(position.xy, .99, 1.);
      gl_PointSize = uDpr * (1.05 + 2.9 * pow(seed, 7.));
      ink = mix(vec3(.45,.65,.92),vec3(.93,.89,.77),seed);
      strength = (.33 + .67*seed) * (.83 + .17*sin(seed*190. + uTime*.51));
    }
  `;
  const relationVertex = `
    attribute float progress;
    attribute float seed;
    attribute vec3 tint;
    attribute float emphasis;
    uniform float uTime;
    varying vec3 ink;
    varying float intensity;
    varying float arc;
    void main() {
      vec4 p = modelViewMatrix * vec4(position,1.);
      float near = clamp((14. + p.z)/7., .20, 1.);
      gl_Position = projectionMatrix * p;
      arc = progress - fract(seed + uTime*(.073 + seed*.065));
      intensity = emphasis * near;
      ink = tint;
    }
  `;
  const relationFragment = `
    varying vec3 ink;
    varying float intensity;
    varying float arc;
    void main() {
      float trail = smoothstep(-.19, .0, arc) * (1. - smoothstep(.0,.024,arc));
      gl_FragColor = vec4(ink, intensity * (.62 + .95*trail));
    }
  `;
  const photonVertex = `
    attribute vec4 pathAngles;
    attribute float seed;
    attribute float emphasis;
    attribute vec3 tint;
    uniform float uTime;
    uniform float uDpr;
    uniform float uZoom;
    varying vec3 ink;
    varying float strength;
    void main() {
      float t = fract(seed + uTime*(.073 + seed*.065));
      vec2 angle = pathAngles.xy + t * pathAngles.zw;
      float tube = .745 + .09*sin(t*3.141593);
      float ring = 2.22 + tube*cos(angle.y);
      vec3 pos = vec3(ring*cos(angle.x), tube*sin(angle.y), ring*sin(angle.x));
      vec4 p = modelViewMatrix*vec4(pos,1.);
      gl_Position = projectionMatrix*p;
      gl_PointSize = uDpr * (3.4 + 5.*emphasis) * pow(uZoom,.27) * (9. / -p.z);
      float fade = smoothstep(0.,.065,t) * (1.-smoothstep(.94,1.,t));
      strength = fade * emphasis;
      ink = mix(tint, vec3(1.), .26);
    }
  `;

  class TorusField {
    constructor(canvas, context, {point, edges, modules, moduleId, palette}) {
      this.canvas = canvas;
      this.renderer = new T.WebGLRenderer({canvas, context, antialias:true, alpha:true, powerPreference:"low-power"});
      this.renderer.setClearColor(0x000000, 0);
      this.scene = new T.Scene();
      this.world = new T.Group();
      this.scene.add(this.world);
      this.camera = new T.PerspectiveCamera(36, 1, .1, 45);
      this.camera.position.z = 10;
      this.uniforms = {uTime:{value:0}, uDpr:{value:1}, uZoom:{value:1}};
      this.disposables = [];
      this.edges = edges;
      const colors = palette.map((hex,i) => shade(hex, moduleId === "all" || modules[i]?.id === moduleId ? 1 : .30));
      this.addSky();
      this.addShell(point, colors);
      this.addDust(colors);
      this.addRelations();
      this.setActive(null);
    }
    object(Class, model, vertexShader, fragmentShader, parent = this.world, extra = {}) {
      const material = new T.ShaderMaterial({
        vertexShader, fragmentShader, uniforms:this.uniforms, transparent:true,
        depthWrite:false, depthTest:false, blending:T.AdditiveBlending, ...extra
      });
      const object = new Class(model, material);
      object.frustumCulled = false;
      object.renderOrder = this.disposables.length;
      parent.add(object);
      this.disposables.push(model, material);
      return object;
    }
    addSky() {
      const rand = seeded(8118), pos = [], seeds = [];
      for (let i=0; i<650; i++) {pos.push(2*rand()-1,2*rand()-1,0);seeds.push(rand());}
      this.object(T.Points, geometry({position:[pos,3],seed:[seeds,1]}), skyVertex, pointFragment, this.scene);
    }
    addShell(point, colors) {
      const pos=[], normals=[], uvs=[], tints=[], index=[];
      const cols=168, rows=48;
      for (let i=0;i<=cols;i++) {
        const u=tau*i/cols, color=bandColor(colors,u);
        for (let j=0;j<=rows;j++) {
          const v=tau*j/rows, p=point(u,v);
          pos.push(p.x,p.y,p.z);
          normals.push(Math.cos(u)*Math.cos(v),Math.sin(v),Math.sin(u)*Math.cos(v));
          uvs.push(i/cols,j/rows);tints.push(...color);
          if (i<cols && j<rows) {
            const a=i*(rows+1)+j, b=a+rows+1;
            index.push(a,a+1,b,b,a+1,b+1);
          }
        }
      }
      const model=geometry({position:[pos,3],normal:[normals,3],uv:[uvs,2],tint:[tints,3]},index);
      this.object(T.Mesh, model, shellVertex, shellFragment, this.world, {side:T.DoubleSide,forceSinglePass:true});
    }
    addDust(colors) {
      const rand=seeded(143013), pos=[], orbits=[], tints=[];
      for(let i=0;i<11500;i++) {
        const u=tau*rand(), strength=rand();
        // Some grains follow two intertwined bands around the torus; the mathematical vertices stay fixed.
        const band=i%3===0;
        const v=band ? 3*u + (i%2)*Math.PI + .40*(rand()+rand()-1) : tau*rand();
        orbits.push(u,v,(rand()+rand()-1)*(band ? .08 : .17),strength);
        pos.push(0,0,0);tints.push(...bandColor(colors,u));
      }
      this.object(T.Points,geometry({position:[pos,3],orbit:[orbits,4],tint:[tints,3]}),dustVertex,pointFragment);
    }
    addRelations() {
      const pos=[], travel=[], seeds=[], lineTint=[], linePower=[];
      const spots=[], angles=[], phases=[], spotTint=[], spotPower=[], rand=seeded(763);
      this.ranges=[];
      for (const edge of this.edges) {
        const seed=rand(), start=pos.length/3;
        edge.phase=seed;
        for(let i=1;i<edge.path.length;i++) {
          for (const j of [i-1,i]) {
            const p=edge.path[j];pos.push(p.x,p.y,p.z);
            travel.push(j/(edge.path.length-1));seeds.push(seed);
            lineTint.push(0,0,0);linePower.push(0);
          }
        }
        this.ranges.push([start,pos.length/3]);
        const a=edge.from,b=edge.to;
        const delta=(v,w)=>Math.atan2(Math.sin(w-v),Math.cos(w-v));
        angles.push(a.u,a.v,delta(a.u,b.u),delta(a.v,b.v));
        spots.push(0,0,0);phases.push(seed);spotTint.push(0,0,0);spotPower.push(0);
      }
      this.lines=geometry({position:[pos,3],progress:[travel,1],seed:[seeds,1],tint:[lineTint,3],emphasis:[linePower,1]});
      this.photons=geometry({position:[spots,3],pathAngles:[angles,4],seed:[phases,1],tint:[spotTint,3],emphasis:[spotPower,1]});
      this.object(T.LineSegments,this.lines,relationVertex,relationFragment);
      this.object(T.Points,this.photons,photonVertex,pointFragment);
    }
    setActive(active) {
      if (active === this.active) return;
      this.active=active;
      const lineTint=this.lines.getAttribute("tint"), linePower=this.lines.getAttribute("emphasis");
      const spotTint=this.photons.getAttribute("tint"), spotPower=this.photons.getAttribute("emphasis");
      this.edges.forEach((edge,i)=>{
        const incoming=active && edge.to===active, outgoing=active && edge.from===active;
        const rgbValue=rgb(incoming ? "#71f4d3" : outgoing ? "#ffc77c" : edge.from.color);
        const strength=incoming || outgoing ? .93 : active ? .026 : .21;
        const [start,end]=this.ranges[i];
        for(let j=start;j<end;j++){lineTint.setXYZ(j,...rgbValue);linePower.setX(j,strength);}
        spotTint.setXYZ(i,...rgbValue);
        spotPower.setX(i,incoming || outgoing ? 1 : active || edge.phase>.16 ? 0 : .86);
      });
      for (const data of [lineTint,linePower,spotTint,spotPower]) data.needsUpdate=true;
    }
    render(view, active) {
      this.setActive(active || null);
      const {w,h,ratio,base,zoom,cx,cy,pan,yaw,pitch,time}=view;
      if(w!==this.width || h!==this.height || ratio!==this.ratio) {
        this.width=w;this.height=h;this.ratio=ratio;
        this.renderer.setPixelRatio(ratio);this.renderer.setSize(w,h,false);
      }
      this.world.rotation.set(pitch,-yaw,.18,"ZXY");
      this.camera.aspect=w/h;
      this.camera.fov=Math.atan(h/(2*base*zoom*10))*360/Math.PI;
      this.camera.updateProjectionMatrix();
      this.camera.projectionMatrix.elements[8]=-2*(cx+pan.x-w/2)/w;
      this.camera.projectionMatrix.elements[9]=2*(cy+pan.y-h/2)/h;
      this.camera.projectionMatrixInverse.copy(this.camera.projectionMatrix).invert();
      this.uniforms.uTime.value=time;this.uniforms.uDpr.value=ratio;this.uniforms.uZoom.value=zoom;
      this.renderer.render(this.scene,this.camera);
    }
    dispose() {
      for (const object of this.disposables) object.dispose();
      this.renderer.dispose();
      this.renderer.forceContextLoss();
    }
  }

  window.TopoAtlasTorusField = (canvas, options) => {
    T = window.TopoAtlasThree;
    if (!T) return null;
    const context=canvas.getContext("webgl2",{alpha:true,antialias:true,powerPreference:"low-power",premultipliedAlpha:true});
    if (!context) return null;
    return new TorusField(canvas,context,options);
  };
})();
