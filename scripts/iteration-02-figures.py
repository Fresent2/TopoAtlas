"""Render the authored mathematical figures from explicit flags, coordinates and maps."""
from pathlib import Path
from html import escape
from math import sin, cos, pi
from itertools import pairwise
import json

ROOT = Path(__file__).resolve().parents[1]
FIGURES = ROOT / "content/figures/iteration-02"
ink, teal, blue, ochre, pale, blush = "#19393e", "#26766e", "#38658b", "#ab562c", "#e3f2ec", "#fae9d9"


class Plate:
    def __init__(self, entry, title, description):
        self.entry, self.title, self.description = entry, title, description
        self.parts = []
        self.text(33, 43, title, 24, "start", ink, 650)
        self.line((34, 62), (726, 62), "#ceded9", 1)

    def text(self, x, y, value, size=18, anchor="middle", color=ink, weight=450):
        self.parts.append(f'<text x="{x:.2f}" y="{y:.2f}" font-size="{size}" text-anchor="{anchor}" fill="{color}" font-weight="{weight}">{escape(str(value))}</text>')

    def line(self, a, b, stroke=teal, width=2, arrow=False, dash=False):
        marker = ' marker-end="url(#tip)"' if arrow else ''
        d = ' stroke-dasharray="5 6"' if dash else ''
        self.parts.append(f'<path d="M{a[0]:.2f},{a[1]:.2f} L{b[0]:.2f},{b[1]:.2f}" fill="none" stroke="{stroke}" stroke-width="{width}"{marker}{d}/>')

    def poly(self, ps, fill=pale, stroke=teal, width=2, opacity=1):
        coords = " ".join(f"{x:.2f},{y:.2f}" for x, y in ps)
        self.parts.append(f'<polygon points="{coords}" fill="{fill}" fill-opacity="{opacity}" stroke="{stroke}" stroke-width="{width}"/>')

    def dot(self, p, r=5, fill=ink, stroke="none", width=2):
        self.parts.append(f'<circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r}" fill="{fill}" stroke="{stroke}" stroke-width="{width}"/>')

    def path(self, d, stroke=teal, width=2, fill="none", dash=False):
        self.parts.append(f'<path d="{d}" stroke="{stroke}" stroke-width="{width}" fill="{fill}"'+(' stroke-dasharray="5 6"' if dash else '')+'/>')

    def note(self, x, y, *lines):
        for i, line in enumerate(lines):
            self.text(x, y + 26*i, line, 17, "start", ink)

    def save(self):
        FIGURES.mkdir(parents=True, exist_ok=True)
        slug = self.entry.lower()
        svg = (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 760 300" role="img" aria-labelledby="title desc"><title id="title">{escape(self.title)}</title><desc id="desc">{escape(self.description)}</desc>'
               '<defs><marker id="tip" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="4" markerHeight="4" orient="auto-start-reverse"><path d="M0 0L10 5L0 10Z" fill="context-stroke"/></marker></defs>'
               '<rect width="760" height="300" rx="14" fill="#fafcf9"/><g font-family="Noto Sans CJK SC, Microsoft YaHei, system-ui, sans-serif" stroke-linecap="round" stroke-linejoin="round">'
               + "\n".join(self.parts) + '</g></svg>\n')
        (FIGURES / (slug+".svg")).write_bytes(svg.encode())
        return {"entry": self.entry, "file": "figures/iteration-02/"+slug+".svg", "alt": self.description,
                "source": "scripts/iteration-02-figures.py", "title": self.title}


def mid(a,b):
    return tuple((x+y)/2 for x,y in zip(a,b))


def center(*ps):
    return tuple(sum(cs)/len(cs) for cs in zip(*ps))


def around(x,y,r,n=6,angle=0):
    return [(x+r*cos(angle+2*pi*i/n),y+r*sin(angle+2*pi*i/n)) for i in range(n)]


def draw():
    out=[]
    def plate(entry,title,alt):
        p=Plate(entry,title,alt)
        out.append(p)
        return p

    p=plate("FND-017","一个三角形的六条最大面旗标","三角形被三个边中点和面心分成六块，着色的一块对应顶点、边、面的一条旗标。")
    tri=[(75,247),(341,247),(210,84)]
    g=center(*tri)
    for i,a in enumerate(tri):
        b=tri[(i+1)%3]
        m=mid(a,b)
        for v,shade in [(a,blush if i==0 else pale),(b,"#eff5f1")]:
            p.poly([v,m,g],shade)
        p.dot(m,4,blue)
    p.dot(g,6,ochre);p.note(405,117,"v ⊂ e ⊂ t","小三角形的三个顶点","分别是 v、边中点与面心。","二维网格缩小因子至多 2/3。")

    p=plate("FND-018","交换两个方向会反转方形定向","两个单位区间的乘积方形沿对角线翻转，横轴与纵轴交换，有向面积变号。")
    for x,flip in [(88,False),(462,True)]:
        pts=[(x,232),(x+132,232),(x+132,100),(x,100)]
        p.poly(pts,blush if flip else pale);p.line(pts[0],pts[2],blue,1,False,True)
        perm=[0,3,2,1,0] if flip else [0,1,2,3,0]
        for i,j in pairwise(perm):p.line(pts[i],pts[j],ochre if flip else teal,3,True)
        p.text(x+66,266,"dy ∧ dx" if flip else "dx ∧ dy")
    p.line((266,164),(413,164),ink,2,True);p.text(340,145,"(x,y) ↦ (y,x)",16)

    p=plate("FND-019","端点差只在同一条道路分支中消失","两条不相连的路径分支各给一个零次基元，同一分支内两端点之差是路径的边界。")
    p.path("M75 181 Q132 84 230 182 T329 170",teal,5);p.path("M410 180 Q473 113 543 168 T672 137",ochre,5)
    for x,y,t in [(75,181,"x"),(230,182,"y"),(410,180,"z"),(672,137,"w")]:
        p.dot((x,y));p.text(x,y+27,t)
    p.text(201,251,"[x] = [y]",19);p.text(535,251,"[z] = [w]",19)

    p=plate("FND-020","五引理的比较图","两条五项正合列通过五个竖直箭头交换，正中箭头的单射性与满射性分别由两次追图证明。")
    for j,y in enumerate([110,224]):
        for i,x in enumerate([70,222,374,526,678]):
            p.text(x,y,("A B C D E".split()[i])+("′" if j else ""),23,color=ochre if i==2 else ink)
            if i<4:p.line((x+22,y-7),(x+130,y-7),teal,2,True)
            if j==0:p.line((x,y+12),(x,191),ochre if i==2 else blue,2,True)
    p.text(373,270,"每行正合 · 每格交换",16)

    p=plate("FND-021","区间细分及其链同伦逆","区间上方的一条边在下方分成两边，折叠左半段时中点扫出路径 e₀。")
    for y,row in [(105,['u','v']),(215,['u','m','v'])]:
        xs=[110,625] if len(row)==2 else [110,367,625]
        for a,b in pairwise(xs):p.line((a,y),(b-6,y),teal,3,True)
        for x,t in zip(xs,row):p.dot((x,y));p.text(x,y-13,t,16)
    p.line((367,205),(116,115),ochre,2,True,True);p.text(256,179,"r(m) = u",16)
    p.text(367,265,"S(e) = e₀ + e₁",20)

    p=plate("HOM-019","把一条横跨覆盖的链细分成小链","两块交叠开集覆盖区间，横跨两块的原链细分后每个小段完整落在至少一个开集内。")
    for x1,x2,y,t,c in [(74,440,118,"U",teal),(325,688,152,"V",ochre)]:
        p.line((x1,y),(x2,y),c,9);p.text(x1-23,y+6,t,18,color=c)
    for i in range(8):
        x=76+76*i;p.line((x,220),(x+72,220),teal if i<4 else ochre,3,True);p.dot((x,220),3)
    p.text(376,266,"同伦 T 也保留每个小段原有的支撑。",16)

    p=plate("HOM-020","圆盘对的连接映射","定向圆盘按放射线三角剖分，内边成对抵消，弧形外边界给出圆周生成元。")
    c=(204,173);ps=around(*c,85,8,-pi/2)
    for i,a in enumerate(ps):
        b=ps[(i+1)%len(ps)];p.poly([c,a,b],pale);p.line(a,b,ochre,3,True)
    p.dot(c);p.note(379,131,"[D², S¹]  ↦  [∂D²]","内部径向边出现两次。","外边界各边只出现一次。")

    p=plate("HOM-021","骨架中相邻三个次数","边界先从相对群进入旧骨架，再投影到旧骨架的相对群，箭头的复合是胞腔微分。")
    for x,t in [(102,"Cₚ"),(378,"Hₚ₋₁(Xᵖ⁻¹)"),(656,"Cₚ₋₁")]:p.text(x,143,t,23)
    p.line((141,137),(294,137),teal,2,True);p.line((463,137),(601,137),teal,2,True)
    p.text(219,118,"连接 ∂",16);p.text(531,118,"投影 j",16)
    p.path("M104 164 Q380 294 654 164",ochre,2);p.text(382,251,"dₚ = j ∘ ∂",21)

    p=plate("HOM-022","零次棱柱是一个点扫出的路径","底空间中的点 x 在连续同伦下扫出一条从 f(x) 到 g(x) 的奇异路径，其有向边界是两端之差。")
    p.path("M91 233 C232 228 320 78 464 116 S593 155 682 91",teal,4)
    for xy,t,dy in [((91,233),"f(x)",29),((682,91),"g(x)",32)]:p.dot(xy,8,ochre);p.text(xy[0],xy[1]+dy,t)
    p.text(434,214,"∂P₀[x] = [g(x)] − [f(x)]",21)

    p=plate("HOM-005","三角柱中的三个定向三单形","三角形乘区间分为三块，三块依次含四个顶点 0₀1₀2₀2₁、0₀1₀1₁2₁、0₀0₁1₁2₁。")
    for z in range(3):
        x=50+238*z;b=[(x,236),(x+135,236),(x+72,181)];t=[(a+16,v-84) for a,v in b]
        k=2-z;verts=b[:k+1]+t[k:]
        p.poly([verts[0],verts[1],verts[2]],pale)
        for i in range(3):
            p.line(b[i],b[(i+1)%3],"#98afa9",1);p.line(t[i],t[(i+1)%3],"#98afa9",1);p.line(b[i],t[i],"#98afa9",1)
        for i,a in enumerate(verts):
            for bb in verts[i+1:]:p.line(a,bb,ochre,2)
            p.dot(a,4,ink)
        p.text(x+77,271,["i = 2","i = 1","i = 0"][z],16)

    p=plate("HOM-023","圆盘收缩中的点轨迹","三个同心轮廓和沿半径向内的轨迹给出圆盘收缩同伦，所有点在末时刻都到达圆心。")
    c=(202,177)
    for r in [90,59,27]:p.dot(c,r,"none","#91b6ac",2)
    for a in around(*c,84,7):p.line(a,mid(c,mid(c,a)),teal,2,True)
    p.dot(c,5,ochre);p.note(390,133,"Hₜ(x) = (1−t)x","p ∘ i = id","i ∘ p 由 H 连到恒等映射。")

    p=plate("COH-018","同一条对角线的前面与后面","在有序三角形 012 上，前边 01 和后边 12 共享切分顶点 1。把仿射三角形作为奇异单形时，同一限制仍给这两条边。")
    a,b,c=(78,238),(215,107),(351,238)
    p.poly([a,b,c],"#f0f5ef");p.line(a,b,blue,5,True);p.line(b,c,ochre,5,True)
    for i,v in enumerate([a,b,c]):p.dot(v);p.text(v[0],v[1]+25,i)
    p.note(405,136,"α 取值于 [0,1]","β 取值于 [1,2]","(α ⌣ β)(012) = α(01) β(12)")

    p=plate("COH-019","次数相加与有限卷积","两份齐次分量的乘积沿等总次数的反对角线相加。图中突出总次数为三的三项，未出现的次数系数为零。")
    for i in range(4):
        for j in range(3):
            x,y=95+65*i,234-57*j
            p.dot((x,y),13,ochre if i+j==3 else "#c8dbd5")
            p.text(x,y+5,i+j,13,color="white" if i+j==3 else ink)
    p.text(193,281,"第一因子的次数  p →",15)
    p.note(405,127,"三次分量","a₁ b₂ + a₂ b₁ + a₃ b₀","每个输入只有有限个非零分量。")

    p=plate("COH-020","折叠后，两项端面边界相消","单形的前两个顶点有相同的像；删去其中任一个得到同一个非退化边，而其边界符号相反。")
    a,b,c=(74,234),(204,108),(332,234);p.poly([a,b,c]);p.text(203,211,"0  1  2")
    p.line((356,171),(434,171),ochre,3,True)
    p.line((484,201),(655,129),blue,4);p.dot((484,201),8);p.dot((655,129),8)
    p.text(487,237,"f(0) = f(1)");p.text(658,101,"f(2)")
    p.text(384,277,"删 0 与删 1 的贡献互为相反数；余下的面仍有重复。",15)

    p=plate("COH-021","两份乘二复形的张量积","五次链有两个生成元，其边界都是同一基元的二倍。两者之差是循环，六次边界只给它的二倍。")
    p.text(114,165,"ℤ",29);p.text(382,165,"ℤ ⊕ ℤ",29);p.text(643,165,"ℤ",29)
    p.line((149,157),(309,157),teal,3,True);p.line((452,157),(605,157),ochre,3,True)
    p.text(227,133,"(−2, 2)");p.text(529,133,"(2, 2)")
    p.text(114,210,"次数 6");p.text(382,210,"次数 5");p.text(643,210,"次数 4")
    p.text(380,270,"五次同调由 (1,−1) 生成，阶为 2。",16)

    p=plate("COH-022","系数提升留下一个二阶障碍","Klein 瓶只有一个二维胞腔，胞腔边界在 b 方向绕两遍；b 对偶余链取整数提升，其余边界等于二倍的顶胞腔余链。")
    p.poly([(73,113),(251,113),(251,239),(73,239)],pale)
    p.line((85,112),(234,112),ochre,3,True);p.line((86,240),(235,240),ochre,3,True)
    p.line((72,220),(72,125),blue,3,True);p.line((252,126),(252,218),blue,3,True)
    p.note(334,124,"胞腔边界  ∂e² = 2b","δ(b*) = 2e²*","除以 2 后的整数类生成 H²(K;ℤ)。")

    p=plate("COH-023","两条射影直线的横截交点","在复射影平面中，方程 z₀=0 与 z₁=0 定义的两条超平面相交于 [0:0:1]；复坐标的局部交数为正一。")
    p.poly([(69,228),(239,112),(320,144),(147,258)],pale)
    p.poly([(104,129),(182,102),(303,223),(221,251)],blush,ochre,2,.85)
    p.dot((197,181),7,ink);p.note(374,135,"z₀ = z₁ = 0","在仿射图 z₂ ≠ 0 内横截相交。","⟨h², [ℂP²]⟩ = +1")

    p=plate("HTP-017","从一条边送回基点闭路","端点到基点选定路径。给边 pq 添上两条基点路径构成闭路；三角形的三条边在基本群的交换化中满足边界关系。")
    o,a,b=(96,218),(240,101),(303,220)
    p.poly([o,a,b],pale);p.line(o,a,blue,3,True);p.line(a,b,ochre,4,True);p.line(b,o,blue,3,True)
    for v,t in [(o,'x₀'),(a,'p'),(b,'q')]:p.dot(v);p.text(v[0],v[1]+25,t)
    p.note(390,137,"边 e : p → q","ℓₚ · e · ℓq⁻¹","在一维循环上，变更路径的项成对消去。")

    p=plate("HTP-018","同一方块的两种读法","四张相对边界的立方映射分别放在四个子方块中。先横拼再竖拼，或先竖拼再横拼，对四个象限给出相同重参数化。")
    for i in range(2):
        for j in range(2):
            x,y=68+i*95,94+j*78
            p.poly([(x,y),(x+95,y),(x+95,y+78),(x,y+78)],pale if i==j else blush)
            p.text(x+47,y+47,'abcd'[2*j+i],23)
    p.note(342,128,"第一坐标：左半区与右半区","第二坐标：下半区与上半区","常值边界给两种合成同一个单位。")

    p=plate("HTP-019","带基点的升起唯一","覆盖邻域里的两张开片分别同胚到底部的同一开集。固定起点后，基底上一条道路的提升在每个开片内唯一延续。")
    for y,stroke in [(100,blue),(160,teal),(245,ochre)]:
        p.path(f"M62,{y} Q166,{y-35} 272,{y}",stroke,4);p.dot((114,y-13),5,stroke)
    p.line((287,105),(294,223),ink,2,True,True)
    p.note(358,123,"每个开片映同胚至 U。","n ≥ 2 时 Sⁿ 单连通，基点选定提升。","同样提升带基点同伦，得到单射。")

    p=plate("HTP-020","Hopf 纤维化中的连接映射","长正合列的两侧群消失时连接同态为同构。这里底空间球面的二次同伦映入圆周纤维的一次同伦。")
    xs=[99,275,488,664]
    for x,t in zip(xs,["π₂(S³)","π₂(S²)","π₁(S¹)","π₁(S³)"]):p.text(x,162,t,22)
    for u,v in pairwise(xs):p.line((u+57,155),(v-57,155),teal,3,True)
    p.text(380,126,"∂",23,color=ochre)
    for x,t in zip(xs,["0","ℤ","ℤ","0"]):p.text(x,216,t,24,color=ochre)
    p.text(380,266,"改变纤维定向会改变两个生成元之间的符号。",16)

    p=plate("CHR-017","行列式的两个连通区域","一个正定向标架与一个反射标架分别产生正、负行列式；连续转移矩阵沿连通交集不能越过零行列式。")
    for x,sign in [(158,1),(394,-1)]:
        p.line((x,222),(x+sign*70,221),blue,4,True);p.line((x,222),(x,114),ochre,4,True)
        p.text(x,261,"det > 0" if sign>0 else "det < 0")
    p.note(495,140,"符号相乘","写成 F₂ 时为相加。","反射可实现非零符号。")

    p=plate("CHR-018","三重交为神经的二维面提供见证","三块开集的共同交点让三个转移矩阵可以在同一点相乘；如果只有两两相交，神经仅有三条边，不能强加面关系。")
    for x,y,color in [(150,153,blue),(228,153,teal),(188,211,ochre)]:p.dot((x,y),57,"none",color,3)
    p.dot((189,172),6,ink);p.text(188,279,"同一点 x ∈ Uᵢ ∩ Uⱼ ∩ Uₖ",16)
    p.note(382,135,"gᵢⱼ(x) gⱼₖ(x) = gᵢₖ(x)","取行列式符号得 εᵢⱼ + εⱼₖ = εᵢₖ。")

    p=plate("CHR-019","换帧符号与闭路和","在三边圆周上，两份各有一个负接缝的线丛相乘后每条边的符号逐项相加，沿闭路的两个负号相消。")
    for j,values in enumerate([["−","+","+"],["+","−","+"],["−","−","+"]]):
        x=132+244*j;ps=around(x,176,63,3,-pi/2)
        for i,(a,b) in enumerate(zip(ps,ps[1:]+ps[:1])):
            p.line(a,b,ochre if values[i]=="−" else teal,3)
            m=mid(a,b);p.text(m[0]+12,m[1]-5,values[i],22)
        p.text(x,269,["L","M","L ⊗ M"][j])
    p.text(250,184,"⊗",22);p.text(501,184,"=",22)

    p=plate("CHR-020","赤道接合函数的绕数","南北两片平凡线丛沿赤道由圆周到单位复数的函数接合。两次绕行给第一 Chern 数的绝对值二，符号由边界与标架约定决定。")
    p.dot((160,174),83,"none",blue,3);p.path("M77,174 C100,201 220,201 243,174",teal,3)
    p.path("M77,174 C100,147 220,147 243,174",teal,2,dash=True)
    p.text(161,121,"N");p.text(161,242,"S");p.note(334,135,"沿交叠赤道：g(eⁱᶿ) = exp(ikθ)","绕数 k 在圆盘可延拓的换帧下不变。")

    p=plate("CHR-021","共轭线丛的两个 Chern 根","复线丛的底层实丛复化后分裂成原线丛与其共轭。两根为 x 和 −x，二阶对称积为 −x²。")
    p.text(153,182,"(Lℝ)ℂ",29);p.line((211,170),(321,123),teal,2,True);p.line((211,178),(321,223),ochre,2,True)
    p.text(357,125,"L");p.text(357,233,"L̄");p.note(427,133,"c₁(L) = x","c₁(L̄) = −x","p₁(Lℝ) = −c₂((Lℝ)ℂ) = x²")

    p=plate("CHR-022","平凡丛的纤维相对生成元","在基底上画出数根区间纤维，两个端点属于球丛；纤维相对基本余类给整个圆盘丛对的 Thom 类。")
    p.poly([(65,133),(288,105),(288,218),(65,246)],pale)
    for i in range(6):
        x=77+39*i;y=132-5*i;p.line((x,y),(x,y+112),blue,2);p.dot((x,y),4,ochre);p.dot((x,y+112),4,ochre)
    p.note(355,132,"(D(E), S(E)) = B × (Dʳ, Sʳ⁻¹)","每根纤维限制为选定相对生成元。","零截面与无零截面在圆盘丛内同伦。")

    p=plate("DUA-015","顶点 0 的实际六边形链接","九点面表中含 0 的六个三角形删去 0 后留下边 14、43、32、28、86、61。它们组成一个连通六边形。")
    v=(185,178);ps=around(*v,82,6,-pi/2)
    for (q,r),i in zip(zip(ps,ps[1:]+ps[:1]),[1,4,3,2,8,6]):
        p.poly([v,q,r],pale,"#b1c6be",1);p.line(q,r,teal,4);p.dot(q,4);p.text(q[0]+12,q[1]-3,i)
    p.dot(v,6,ochre);p.text(206,187,"0")
    p.note(383,137,"link(0) 的六条边首尾相接。","圆周链接控制顶点星的圆盘邻域。")

    p=plate("DUA-016","把旗标 v < e < t 拼成对偶二维块","围绕原顶点的每个三角形贡献两个重心旗标。绿色区域仅拼接真实包含关系，其外边界沿原边中点与两个相邻面心连成的折线。")
    v=(194,176);qs=around(*v,95,6,-pi/2)
    for a,b in zip(qs,qs[1:]+qs[:1]):
        m,n,c=mid(v,a),mid(v,b),center(v,a,b)
        p.poly([v,a,b],"#f4f6ee","#a3b2aa",1)
        p.poly([v,m,c],pale,teal,1);p.poly([v,c,n],pale,teal,1)
        p.line(m,c,ochre,3);p.line(c,n,ochre,3);p.dot(c,3,blue);p.dot(m,3,ochre)
    p.dot(v,5);p.note(377,128,"橙边：bₑ 与 bₜ 相连","内部的 [v,bₑ] 与 [v,bₜ] 成对消去。","边界给出 ∂D(v*) = D(δv*)。")

    p=plate("DUA-017","同一条公共边的两种定向","相邻三角形按曲面定向取向，沿公共边产生相反的整数关联数；模二下两个系数变成一加一。")
    a,b,c,d=(82,222),(227,222),(227,104),(351,222)
    p.poly([a,b,c],pale);p.poly([b,d,c],blush,ochre)
    p.line((220,201),(220,127),blue,3,True);p.line((235,128),(235,202),ochre,3,True)
    p.note(412,132,"整数：(+1) + (−1) = 0","模二：1 + 1 = 0","有边界时，边缘只出现一次。")

    p=plate("DUA-018","环面上两条生成曲线的交点","在方形基本域里，水平与竖直曲线横截于一点。模二杯积迹的两个非对角元均为一，同向平移给出零对角元。")
    p.poly([(69,97),(254,97),(254,255),(69,255)],pale)
    p.line((72,171),(248,171),blue,4,True);p.line((151,251),(151,103),ochre,4,True);p.dot((151,171),6)
    p.note(359,132,"⟨α ⌣ β,[T²]⟩ = 1","α² = β² = 0","这两个坐标给出互换经线与纬线的矩阵。")

    p=plate("DUA-019","绕行后翻号的局部定向","把长方形的左右端反向粘合。沿中心圆走一周，横向定向反转；局部系统的系数同时翻号，使相对基本链相容。")
    p.poly([(67,121),(320,121),(320,226),(67,226)],pale)
    p.line((67,215),(67,133),ochre,3,True);p.line((320,133),(320,215),ochre,3,True)
    p.line((78,174),(308,174),blue,2,True,True)
    p.note(374,136,"绕中心一次：u ↦ −u","定向局部系统同样执行乘以 −1。","真实边界只在相对复形中消失。")

    p=plate("DUA-020","支撑与穿孔空间的两个端","紧支撑上同调由紧集与其补的相对上同调取直极限。在穿孔平面取同心闭环带，补有靠近孔与通向无穷的两个分支。")
    p.dot((181,174),86,pale,teal,2);p.dot((181,174),40,"#fafcf9",ochre,2);p.dot((181,174),4,"none",ink,1)
    p.line((201,172),(238,172),blue,2,True)
    p.note(348,127,"K = { a ≤ ‖x‖ ≤ b }","内端与无穷端共同进入相对正合列。","普通 H⁰ 与紧支撑 H⁰ 的值不同。")

    p=plate("FND-023","区间的相对基本类与两个端点","一条有向区间链在普通链中取右端点减左端点的边界；相对于两个端点它成为一次循环。")
    p.line((95,159),(353,159),teal,5,True)
    for x,val in [(95,"−1"),(353,"+1")]:
        p.dot((x,159),8,ochre);p.text(x,203,val)
    p.note(430,132,"∂e = [右] − [左]","端点差属于增广的核。","在相对链里两个端点同时消失。")

    p=plate("HOM-024","八边形的两对把手生成元","有向八边形的边词是两个交换子的乘积。每个字母连同其逆出现一次，顶维胞腔的整数边界为零。")
    vertices=around(200,175,89,8,-pi/2+pi/8)
    p.poly(vertices,pale)
    for i,label in enumerate(["a","b","a⁻¹","b⁻¹","c","d","c⁻¹","d⁻¹"]):
        a,b=vertices[i],vertices[(i+1)%8];u,v=mid(a,b)
        p.line(a,b,blue if i<4 else ochre,3,True)
        p.text(200+1.23*(u-200),180+1.21*(v-175),label,15)
    p.note(383,121,"[a,b] · [c,d] = 1","四条边类在 H₁ 中自由。","每个把手贡献一个交叉块。")

    p=plate("COH-026","实射影四维空间的胞腔边界","从四次向零次的四条整数微分依次是二、零、二、零；采用定向系数时依次是零、负二、零、负二。")
    for y,label,coeff in [(132,"整数",["2","0","2","0"]),(226,"定向系数",["0","−2","0","−2"])]:
        p.text(38,y+5,label,17,"start")
        for i in range(5):
            x=163+124*i;p.text(x,y+5,"ℤ",23)
            if i<4:
                p.line((x+19,y-1),(x+103,y-1),teal,2,True);p.text(x+59,y-12,coeff[i],18)
            if y==132:p.text(x,94,f"C{4-i}",16)

    p=plate("HTP-022","Klein 瓶的取向双覆盖","普遍覆盖中竖直跨一个基本带同时反射水平方向；再跨一带恢复原方向。两个带合在一起给环面的取向双覆盖。")
    for row,y in enumerate([104,179]):
        p.poly([(77,y),(307,y),(307,y+72),(77,y+72)],pale if row==0 else blush)
        a,b=(99,y+35),(285,y+35)
        p.line(a if row==0 else b,b if row==0 else a,blue,3,True)
    p.note(383,126,"v(x,y) = (−x,y+1)","v²(x,y) = (x,y+2)","两次反射合成平移。")

    p=plate("CHR-025","两条复射影直线的唯一交点","仿射图中两条复超平面被两个独立线性方程切出；图上两条实迹线表示其横截，复定向给正交号。")
    p.line((93,230),(298,109),teal,4)
    p.line((105,104),(290,237),blue,4)
    p.dot((194,170),7,ochre);p.text(201,263,"仿射坐标中的实切片",15)
    p.note(375,122,"z₀ = z₁ = 0","唯一交点 [0 : 0 : 1]","两个复法向确定正实定向。")

    p=plate("DUA-022","Möbius 带边界在核心圆上绕两周","矩形的两个竖边反向粘合；边界沿上长边向右后接下长边向右，投影到核心圆走过两次。")
    p.poly([(66,115),(333,115),(333,226),(66,226)],pale)
    for y in [115,226]:p.line((88,y),(311,y),blue,4,True)
    p.line((66,213),(66,128),ochre,3,True);p.line((333,128),(333,213),ochre,3,True)
    p.line((79,170),(320,170),teal,2,True,True)
    p.note(396,128,"∂B ≅ S¹ → 核心 S¹","r 在边界的度数为 2。","取整系数产生相对一次二挠。")

    p=plate("FND-024","把同一等式追到四类证据","实际面表导出几何末顶点与链级帽积，两条映射逐基比较后进入同调商；源文件和公理表给出编译证据。")
    points=[(87,166),(263,116),(263,212),(470,166),(662,166)]
    for i,j in [(0,1),(0,2),(1,3),(2,3),(3,4)]:
        a,b=points[i],points[j];p.line((a[0]+15,a[1]),(b[0]-18,b[1]),teal,2,True)
    for (x,y),label in zip(points,["十八面","末顶点","帽积","逐基相等","同调商"]):
        p.dot((x,y),7,ochre);p.text(x,y+28,label,16)

    p=plate("DUA-023","整系数杯积的两处跨缝面","两个图分别显示有序面 028 和 068 上作前边与后边评价。前者给 ab 的正贡献，后者给 ba 的负贡献。")
    for x,labels,caption in [(83,["0","2","8"],"a ⌣ b：+1"),(429,["0","6","8"],"b ⌣ a：−1")]:
        a,b,c=(x,220),(x+85,105),(x+192,220)
        p.poly([a,b,c],pale);p.line(a,b,teal,3,True);p.line(b,c,ochre,3,True)
        for pt,t in zip([a,b,c],labels):p.dot(pt,4,ink);p.text(pt[0],pt[1]-12,t,16)
        p.text(x+92,259,caption,18)

    p=plate("DUA-021","一维帽积为什么保留后边", "在有序面 i＜j＜k 内，只有边 ij 的重心到面心这段对偶边在末顶点映射下成为非退化边 jk，另外两段投影为 kk。")
    for x in (54,448):
        i,j,k=(x,235),(x+219,235),(x+107,91)
        p.poly([i,j,k],"#f0f6f0",teal,2)
        if x==54:
            face=center(i,j,k)
            for a,b in [(j,k),(i,k)]:
                p.line(mid(a,b),face,"#7d9190",2,False,True)
                p.dot(mid(a,b),4,blue)
            p.line(mid(i,j),face,ochre,4,True)
            p.dot(mid(i,j),5,ochre);p.dot(face,5,ink)
        else:
            p.line(j,k,ochre,4,True)
        for vertex,label,dx,dy in [(i,"i",-9,17),(j,"j",9,17),(k,"k",14,-1)]:
            p.dot(vertex,4,ink);p.text(vertex[0]+dx,vertex[1]+dy,label,18)
    p.line((308,162),(414,162),ink,2,True);p.text(359,141,"末顶点",17)
    p.text(164,282,"重心细分中的三段对偶边",16)
    p.text(557,282,"α[i,j] · [j,k]",18)

    return [p.save() for p in out]


if __name__ == "__main__":
    metadata = draw()
    (FIGURES / "index.json").write_bytes((json.dumps(metadata, ensure_ascii=False, indent=2)+"\n").encode())
    print(f"Rendered {len(metadata)} original diagrams.")
