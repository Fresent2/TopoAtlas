# 形式化范围与数学模型

编译器核对了 740 条显式声明。以下五条路线各列出对象、系数、实际构造和开放边界。

## T1 · 连续同伦怎样成为奇异链同伦

在有相应余幂和同调的预加性范畴内，给定系数对象与拓扑空间间的连续同伦。时间从每个标准单形的仿射坐标得到；链级消项来自有署名的 mathlib 移植。

**沿切点分成两层。** 切点决定哪些重心坐标进入时间参数。空间方向把一个顶点重复，产生棱柱片。

**比较面与退化。** 在同一层删顶点或插入重复顶点，空间限制和时间切点满足相同的单调映射恒等式。

**拼成单纯同伦。** 首片和末片在端面给出原连续映射，内部限制由同一套恒等式配对。

**取有符号和并下降。** 复用抽象单纯对象的交错和消项构造。从真正的链同伦对标准函子取同调。

**把同伦逆送进同调。** 两组连续同伦给出双侧逆；可缩空间可与点比较正次同调。

改换成其他模型的链等价需要独立的比较。此路线认证标准奇异同调。 [分步阅读](https://fresent2.github.io/TopoAtlas/#/formal/singular-prism)

## T2 · 从上链乘法到真正的分次直和环

在闭于取子列表的有序复形上，先处理实际支持余循环的商，再装配有限支撑环。分次交换的符号只作用于齐次元。

**检查乘积能否下降。** Leibniz 公式使改变循环代表得到余边界。双线性和结合性均在实际商中成立。

**找出交换同伦。** cup-one 在正第二次数给出两种乘法差的原像；普通零次独立处理。

**装配不同次数。** 带次数标签的乘法、单位和分配律生成直和环；齐次嵌入保留原杯积。

**比较折叠前后。** 重复顶点的面成对抵消。将严格余链零延拓到退化闭包后，两个商之间有双向逆。

**识别严格映射的环逆像。** 逐次逆像相容于乘法与单位，并满足恒等和复合律。

退化闭包是从原有序复形生成的。一般拓扑空间上奇异杯积与这一乘法的比较仍需空间层面的证明。 [分步阅读](https://fresent2.github.io/TopoAtlas/#/formal/total-ring)

## T3 · 在真实立方环路上交换两种拼接

在 mathlib 的相对边界立方映射与同伦商上，沿两个不同的坐标轴实际定义合成。几何重参数化和同伦商复用 mathlib，双运算与群乘法的比较由项目装配。

**给代表元做两次拼接。** 两条不同坐标分别提供横纵操作。取商与在代表元上拼接相容。

**比较四个子立方。** 使用轴不同的几何互换律，把四块的两种组装送入同一个商。

**利用共同单位。** 常值环路在两个方向都是单位，将乘法互换归结为抽象两操作引理。

**识别实际群乘法。** 把选择的坐标合成识别为 mathlib 同伦群上的乘法。

此处证明交换性。具体空间的高阶同伦群的生成元及阶数需要其他方法。 [分步阅读](https://fresent2.github.io/TopoAtlas/#/formal/cube-interchange)

## T4 · 从真实向量丛图册到取向类

从 VectorBundleCore 的连续线性坐标变换写出可逆矩阵。符号按真实神经的边取值；三角形上的同一点见证余循环等式。

**从基向量读取矩阵。** 反向坐标变换给出矩阵逆。逐列取值和坐标连续性给矩阵函数连续。

**在连通二重交取一个符号。** 用行列式的连续性和非零性排除变号，故任何采样点都给相同位。

**在三重交粘合。** 三条边都可在同一见证点取值，再由矩阵乘法得到神经上的余循环。

**由余边界选择真实标架。** 用一根坐标轴的反射实现所需符号，得到逐点正行列式判据。

**检验不依赖取帧的意义。** 连通图块上的连续换帧只改一个余边界；三边秩一模型有非零实例。

余类属于给定图册的神经。到一般奇异 w₁ 的识别还要处理细化以及覆盖比较。 [分步阅读](https://fresent2.github.io/TopoAtlas/#/formal/bundle-atlas)

## T5 · 十八面基本链上的帽积与几何对偶

在同一份九点、二十七边、十八面的数据上构造有向面基本循环、几何对偶旗标与帽积。模二和整系数各有到原链的帽积、两侧同伦逆与三个次数的实际同构。

**核查每个局部邻域。** 周期半方格恰好给十八面，每条边有两个面，顶点链接是一个连通六边形。

**从旗标计算边界。** 像子模中的对偶块从包含链构造，余边界与重心边界在每个次数相容。

**把基本链送进帽积。** 十八面之和的模二边界为零。对每面在前面取值并保留后面，得帽积的三个矩阵。

**追踪末顶点。** 原顶点、边、面的重心分别映到该单形的最后顶点；退化像取零。每个剩余旗标恰好贡献对应帽积系数。

**在真正的同调商上求逆。** 两侧复合与恒等链同伦，所以诱导映射互逆。

**恢复每个真实面与旗标的定向。** 对偶边段的系数是面定向乘边在面中的关联数。对偶三角再乘带负号的顶点关联数。两类内部面分别由边界复合为零和基本链闭性消失。

**在整数上核验逆与正负号。** 反次数余链的第一个微分取负。整数映射锥中的单位主元给出逆和两侧链同伦，核验后限制到核并下降到商。两条绕行余链的杯积评价分别为正一和负一。

本轮两组系数证书限于这个定向的有限面表。任意闭组合曲面的整系数对偶构造、与圆周乘积的几何实现同胚和与奇异帽积的比较仍需独立证明。 [分步阅读](https://fresent2.github.io/TopoAtlas/#/formal/surface-cap)

## 第一轮可追溯说明（0.1.0）

以下记录对应原始发布时的数学范围与计数。本轮扩大或闭合的目标见前面的五条路线。

本库把“自然语言数学条目”“实际 Lean 陈述”和“展示层的知识图谱”分开维护。数学条目可以介绍一般定理，某条 Lean 声明可能只覆盖其代数步骤或有限模型；这种对应关系必须以 `coverage` 和具体假设解释。`verified` 只说明当前源码经固定版本 Lean 编译及公理审计，不自动把一个特例升级为一般拓扑定理。

项目新增的 Lean 文件和证明属于本轮实现贡献。`project-new` 不表示相关标准数学定理是新的研究成果；`mathlib-reuse` 则明确表示使用已有证明、同构或类型类实例。

### 五条核心方向的实际成果

| 核心方向 | 已实现的对象与结论 | 尚需单独构造的桥梁 |
|---|---|---|
| 链同伦与同调 | 任意环上三项模链复形的循环、边界、实际同调商模、链映射诱导映射；中间次数链同伦推出诱导映射相等 | 将连续同伦转换为奇异链同伦的棱柱算子，及与本项目三项表示的比较 |
| 杯积 | 真实交替余边界及任意次数带符号 Leibniz；任意有序复形所有自然次数的杯积商下降、双线性、结合律和单位；显式cup₁同伦及完整分次交换律；保实际严格单形映射的自然性；与原低次模型及9顶点例子的比较 | 打包为单个分次直和环、与一般奇异上同调的比较 |
| 高阶同伦交换性 | 自行写出的抽象 Eckmann–Hilton 论证；透明复用 mathlib 的实际 `πₙ₊₂(X,x)` 交换群实例 | 项目未重新实现完整的同伦群几何构造；复用项与新增代数证明分别计数 |
| 有限转移符号与规范不变性 | 允许缺边和缺面的有序骨架；规范变换为实际余边界；F₂ 到整数 ±1 的乘法符号对应；零类等价于可选择一致正号的局部框架 | 一般向量丛的连续转移函数、行列式符号，以及有限神经与空间上同调的比较 |
| 对偶配对 | 一个具体 9 顶点复形的实际 H¹、H² 分类和非退化杯积迹配对；另有任意有限自由模的标准辛配对模块 | 与标准拓扑环面的几何同胚、单纯—奇异比较，以及一般闭流形的帽积/对偶胞腔证明 |

另有独立的真实奇异同调入口：直接使用固定 mathlib 的 `singularHomologyFunctor` 证明全不连通空间的正次数同调为零、零次同调为点集索引的系数直和，并给出有限离散空间和点的具体线性同构。该模块全部标为 mathlib 复用；它不是用自定义代数对象替代“奇异同调”这个名字。

### 一、链同伦：商空间由什么构成

`Foundations/ChainComplex.lean` 定义三项链复形

\[
C_2\xrightarrow{d_2} C_1\xrightarrow{d_1} C_0,\qquad d_1d_2=0.
\]

`ThreeTerm` 的环可以非交换；每个链群是相应的左模。平方为零是链复形本身的定义条件，而不是假称已经证明任何给定拓扑边界公式。源码由这个条件证明

\[
B_1=\operatorname{im}d_2\subseteq Z_1=\ker d_1.
\]

边界先通过循环模的包含映射拉回为子模，`Homology` 才是这个真实子模的商。`classOf_eq_iff` 证明两个循环同类当且仅当它们之差是边界，`exact_iff_homology_eq_zero` 则证明中间次数正合与所有同调类为零等价。

`Homology/InducedMaps.lean` 中的 `ChainMap` 同时记录三个次数的线性映射及两个交换方程。`cycleMap` 限制映射到循环，`homologyMap` 使用 mathlib 的商模 API 构造线性映射，随后证明恒等和复合关系。

核心声明 `TopoAtlas.ThreeTerm.ChainMap.homotopic_induce_same_map` 要求明确的链同伦方程

\[
f_1(x)-g_1(x)=d'_2h_1(x)+h_0d_1(x).
\]

对于循环，第二项为零，第一项是边界。商映射的相等由循环代表的满射性推出。该证明适用于一个任意选定的中间次数；没有把未构造的奇异棱柱算子当作隐含条件。

### 二、杯积：包含真实的带符号余链计算

#### 一般次数的核心版本

`GeneralCup.lean`、`GeneralCohomology.lean`、`GeneralOperations.lean` 和 `GeneralNaturality.lean` 把构造推进到所有自然次数。单形由严格递增的顶点列表表示，`OrderedComplex` 要求实际单形集合对子列表封闭。原始列表函数只在该次数对应的真实单形上被观察；不存在的单形、不同长度的列表不会影响商类。

递归定义的交替微分已证明等于明确的面求和：

\[
(\delta f)(s)=\sum_{i=0}^{|s|-1}(-1)^i f(s\setminus i).
\]

一般 Alexander–Whitney 公式为

\[
(f\smile_p g)(s)=f(\operatorname{take}_{p+1}s)\,g(\operatorname{drop}_{p}s).
\]

前后面共享一个顶点。`General.leibniz` 对任意 `p` 证明带符号 Leibniz 恒等式，并明确列出所需前面存在的长度条件；应用于相应次数的单形时该条件由长度自动满足。`delta_delta` 与此独立地证明了真实微分平方为零，均没有把目标公式设成结构假设。

`General.cup_respects_cohomology` 和 `General.cupClass` 在所有 `p,q : ℕ` 上构造 `Hᵖ × Hᑫ → Hᵖ⁺ᑫ`。当两个次数都为正时，更换代表元的原像是 `u∪b+(-1)^p a′∪v`；零次分支单独处理。

普通 H⁰ 的语义有专门检查：边界关系使用的原像必须在空列表取值零，所以其微分在单个顶点上为零。`h0_class_eq_iff` 证明 H⁰ 类相等恰好是实际顶点上的值相等，`unitClass_nonzero` 证明含一个实际顶点、系数环非平凡时 H⁰ 单位不为零，避免把普通上同调误写为约化上同调。

在这些实际商类型上，源码已经证明全次数双线性、结合律和左右单位。次数重标显式处理 `(p+q)+r=p+(q+r)` 的类型索引。自然性针对将每个实际严格有序单形送为实际严格有序单形的顶点映射，因而不允许同一单形内的顶点被折叠；这里没有宣称任意连续映射已经转化为这种单纯映射。

`LowDegreeComparison.lean` 进一步构造一般列表模型与其三骨架上旧模型在 H¹、H² 的实际双向逆，并证明 `(1,1)` 杯积相容。以下低次公式和有限计算因此有清楚的比较接口，而不只依靠名称相似。

#### 商模与双线性接口已经真正打包

`GeneralModule.lean` 在原来的 `General.Cycle` 和 `General.H` 上构造 `AddCommGroup` 与 `Module R` 实例。旧 `addClass`、`smulClass` 与这些实例的运算定义相同；没有另造一个更容易运算却无法比较的“上同调对象”。`cupBilinear` 把已证明良定的杯积打包为 `Hᵖ →ₗ[R] Hᑫ →ₗ[R] Hᵖ⁺ᑫ`，`ComplexMap.pullbackLinear` 是原逆变映射的线性版本。

`boundarySubmodule` 用明确的支持原像条件定义边界子模，并保留空列表值为零的普通 H⁰ 约定。`classLinearMap_ker` 证明它正好等于实际商投影的核；`supportedQuotientEquiv` 给出标准子模商与原 setoid 商之间的线性等价。这样既能沿用实际支持上的代表元证明，也能直接使用 mathlib 的模与线性映射 API。

#### 显式 cup₁ 同伦与任意次数分次交换律

`CupOne.lean` 和 `GradedCommutativity.lean` 进一步构造真实的杯一运算。对于正次数 $p,q$，它把后一个余链作用于连续的 $q$ 维面，再将这个面内部的顶点从前一个余链的参数中删除；不同插入位置带明确的 Koszul 符号。源码采用对前一个次数的递归，使每个插入位置与符号都由实际定义产生。

核心定理 `General.cupOne_homotopy` 对任意原始余链证明

\[
\delta U_{p,q}(f,g)
=U_{p+1,q}(\delta f,g)-(-1)^pU_{p,q+1}(f,\delta g)
 +(-1)^p f\smile g-(-1)^{p+pq}g\smile f,
\qquad q>0.
\]

这不是把交换性或链同伦设为前提。证明对 $p$ 归纳，使用已经证明的实际 Leibniz 公式，并在交换环中核对所有符号。对于闭余链，前两项在相应实际子单形上消失，因此 $(-1)^pU_{p,q}(f,g)$ 是交换差的明确原像。

次数为零的情形单独处理：零次闭余链在一条实际边的两个端点取值相同，所以它可以从杯积的第一个顶点移动到最后一个顶点；边界原像仍在空列表为零。这保留了普通 H⁰，不借助约化或增广约定偷换边界。

最终 `General.cupClass_graded_commutative` 对所有 $p,q:\mathbb N$ 证明

\[
[a]\smile[b]=(-1)^{pq}[b]\smile[a],
\]

并显式处理 $p+q=q+p$ 的次数重标。这里已经完成该有序复形模型中的任意次数分次交换律；仍未构造的是与任意连续空间奇异上同调的比较，以及单个分次直和环的类型类打包。

#### 从原始低次公式开始

`Cohomology/LowDegreeCup.lean` 使用实际有序顶点的函数，定义

\[
\begin{aligned}
(\delta_0f)(i,j)&=f(j)-f(i),\\
(\delta_1a)(i,j,k)&=a(j,k)-a(i,k)+a(i,j),\\
(\delta_2b)(i,j,k,l)&=b(j,k,l)-b(i,k,l)+b(i,j,l)-b(i,j,k).
\end{aligned}
\]

两个 `δ²=0` 结论通过具体代数恒等式证明。`ThreeSkeleton` 记录实际存在的边、三角形和四面体及面闭合条件，因此一个未填充三角形不会因为三个顶点存在就被自动加入。

一次余链的 Alexander–Whitney 乘积为

\[
(a\smile b)(i,j,k)=a(i,j)b(j,k).
\]

`leibniz11` 在任意交换环上证明带负号的公式

\[
\delta(a\smile b)=(\delta a)\smile b-a\smile(\delta b).
\]

这里没有将 Leibniz 公式设为一个待满足的结构字段。`cup_respects_cohomology` 为更换两边代表元提供明确原像：若 `a-a′=δf`、`b-b′=δg`，相应二次差的原像为 `f∪b-a′∪g`。

`cupClass` 是通过商的提升函数实际定义出来的 `H¹ × H¹ → H²`。`CupBilinearity.lean` 和 `CupNaturality.lean` 在这些商类型上证明双线性、标量相容及保持单形的顶点映射下的自然性。加法与数乘已经构造并核验，但通用 `H1/H2` 类型当前没有统一打包为全分次环实例。

#### 较早的抽象环模块如何理解

`Cohomology/ProductDescent.lean` 保留一个有独立价值的抽象商环构造：给定平方为零、满足**不带分次符号** Leibniz 法则的加法微分，证明循环乘法下降到边界商。它的元数据为 `conditional`；适合特征二或另有该假设的代数情形，不能当作一般整系数分次余链环的完成证明。具体带符号计算由 `LowDegreeCup` 与一般次数的 `GeneralCup` 模块承担。

### 三、9 顶点有限模型：维数与非退化性来自证明

#### 复形数据

`TorusCupExample.lean` 的 `facets` 列出 18 个递增三角形，其所有边构成 27 条递增边，顶点为 `Fin 9`。它是 3×3 周期方格剖分的组合模型；程序的定理只依赖明确列出的有限数据，不借用“它是环面”这一几何判断。

系数固定为 `ZMod 2`。水平、竖直一次闭余链分别为 `alpha`、`beta`。`trace` 把二余链在全部 18 个面上的值相加。`trace_delta1` 对**任意**一次余链证明迹为零，因为每条边在这些面中出现两次。这构成了一个实际闭二链上的求值函数。

#### 构造 H¹ 的两个坐标

对任意一次余链定义

\[
x(a)=a_{01}+a_{12}-a_{02},\qquad
y(a)=a_{03}+a_{36}-a_{06}.
\]

这些值在加余边界时不变。`TorusCertificates.lean` 沿原图的显式生成树，构造零余链 `normalizingPrimitive a`，并对全部 27 条实际边证明

\[
a-x(a)\alpha-y(a)\beta=\delta_0(\text{normalizingPrimitive}(a)).
\]

证明需要 `a` 在 18 个实际面上的闭性条件。外部生成器只给出每个边恒等式所用的三角形条件线性组合；每条恒等式最终都由 Lean 的环策略和模二算术检查，输入的 `a` 是任意的。

因此 `h1Equiv` 是真实商类型与 `F₂ × F₂` 的双向逆，`coordinates_add` 和 `coordinates_smul` 证明它与原先构造的商运算相容。`h1_ncard` 得到这个 H¹ 恰有四个元素。

#### 构造 H² 的一个坐标

以三角形为顶点、共享边为连线建立双图。生成器选取双图的一棵生成树；对每条树边，把子树中各面的余链值相加，得到一次余链 `tracePrimitive b`。`trace_normalization_on_faces` 对**任意**二余链证明

\[
b-\operatorname{trace}(b)\,\theta=\delta_1(\text{tracePrimitive}(b)),
\]

其中 `θ` 仅在一个指定面取值 1，在其余面取值 0。于是总迹不仅能检测一个非零例子，而且能完整区分所有 H² 类。`h2Equiv` 给出 `H² ≃ F₂`，`h2_ncard` 得到恰有两个类。

#### 真正的杯积配对

`TorusDuality.lean` 定义

\[
P(a,b)=\operatorname{traceClass}(a\smile b).
\]

通过实际杯积的双线性及四个生成元计算，证明

\[
P(a,b)=x(a)y(b)+y(a)x(b).
\]

`cupPairing_nondegenerate` 用与两个坐标类配对来检测 `x(a)` 和 `y(a)`，再用 `h1Equiv` 的单射性推出 `a=0`。这个结论没有在任何结构中被预先假定。

`alpha_square_zero`、`beta_square_zero` 和 `alpha_cup_beta_generator` 进一步证明

\[
[\alpha]^2=[\beta]^2=0,\qquad[\alpha]\smile[\beta]=[\theta].
\]

因此这里已得到有限模型上有内容的上同调乘法及一次对偶配对。仍待完成的是几何实现的同胚、与奇异上同调的比较、任意闭流形的一般对偶证明。`Duality/IntersectionForm.lean` 中任意有限秩的标准辛形式是另一条独立的线性代数证明，不替代上述实际商空间论证。

#### 一般模型与九顶点模型之间的实际桥梁

`TorusGeneralBridge.lean` 取18个三角形列表的所有子列表作为实际单形，得到 `General.OrderedComplex (Fin 9)`。`lowSkeleton_eq` 证明它的边、三角形与原有限模型完全一致，并且不存在四面体。这个识别是 Lean 中的结构相等，未借助几何直觉。

结合通用低次比较，`generalH1Equiv` 与 `generalH2Equiv` 把一般模型中的真实 H¹、H² 商分别识别为 F₂²、F₂。`general_cup_coordinates` 在通用 `General.cupClass` 上重现 $xy'+yx'$ 公式。由此，通用任意次数理论和可计算有限例子在代码中已闭合，而不是两个名称相似但无法互通的分支。

#### 完整次数分类与完美线性对偶

`TorusLinear.lean` 将已有分类升级为真正的模同构 `generalH1LinearEquiv`、`generalH2LinearEquiv`。它还补全了其他次数：对任意交换环 R，零次闭余链沿明确的八条生成树边取相同值，故 `generalH0LinearEquiv` 证明 H⁰≃ₗR；每个实际单形至多有三个顶点，故 `higher_class_eq_zero` 证明 n≥3 时任意上同调类为零。因此 F₂ 系数下整个次数分布已在 Lean 中确定为

\[
H^n(K;\mathbf F_2)\cong
\begin{cases}
\mathbf F_2,&n=0,2,\\
\mathbf F_2^2,&n=1,\\
0,&n\ge3.
\end{cases}
\]

`TorusPerfectPairing.lean` 将实际杯积后接面迹得到线性映射

\[
D:H^1\longrightarrow\operatorname{Hom}_{\mathbf F_2}(H^1,\mathbf F_2),
\qquad D(a)(b)=\operatorname{trace}(a\smile b).
\]

单射性通过两个实际坐标生成元检测。对于任意线性泛函 f，选择坐标为 `(f(β),f(α))` 的实际上同调类，然后使用已经证明的杯积公式和坐标重构式验证 D(a)=f。`finiteCupDuality` 因而是实际 H¹ 到其线性对偶的 `LinearEquiv`；`finiteCupDuality_apply` 说明这个同构的求值确实是原杯积迹，而不是后来强加的另一个配对。

这给出了本有限复形的完整各次分类与一次完美杯积对偶，仍不代替一般闭流形的几何 Poincaré 对偶证明。

### 四、Eckmann–Hilton 与实际高阶同伦群

`Homotopy/EckmannHilton.lean` 的抽象部分只使用两种二元运算、同一个左右单位元及 interchange 公式。证明首先识别两种运算，再推出交换性和结合性。这个论证直接写在项目源码中，`horizontal_commutative` 的公理列表为空。

同文件的 `higher_homotopy_commutative` 则是透明复用项：对象是 mathlib 中真正的 `HomotopyGroup.Pi (n+2) X x`，交换性通过已有 `CommGroup` 实例获得。声明元数据将它标为 `mathlib-reuse`，从而不会把一行调用算成项目重新构造了整套高阶同伦群。

### 五、规范不变性与符号桥梁

旧的 `CharacteristicClasses/CechOne.lean` 使用完整一骨架和任意指定三角形集合，系数是任意交换群。它特别适合对称/反对称转移函数和回路 holonomy 的直接教学。三角形集合可以为空；三条边围成的回路并未强迫填充，因此库中确有非零 holonomy 和非平凡类的例子。

新的 `CharacteristicClasses/OrientationGauge.lean` 复用 `LowDegree` 的实际骨架和 H¹ 商，允许同时缺边、缺面。对顶点余链 `b` 定义

\[
a'_{ij}=b_i+a_{ij}-b_j.
\]

`gauge_related` 明确给出原像，`class_gauge_invariant` 证明该变换不改变商类。`class_zero_iff_trivializable` 则证明零类恰好等价于能在全部实际边上把转移数据化为零。

在 F₂ 系数下定义整数符号 `sign(0)=1`、`sign(1)=-1`。内核有限计算证明

\[
\operatorname{sign}(a+b)=\operatorname{sign}(a)\operatorname{sign}(b),
\quad\operatorname{sign}(a)^2=1.
\]

`transition_cocycle` 得到实际三角形上的乘法转移律；`transition_gauge` 得到局部框架反号的变换公式；`class_zero_iff_positive_frames` 证明零类恰好等价于可选框架使所有实际边上的符号为正。

这些结论形式化了有限取向符号系统的核心不变量。一般实向量丛的连续局部平凡化、`det gᵢⱼ` 的符号以及良覆盖比较还需几何构造，因此并未宣称一般 Stiefel–Whitney 类体系已经完成。

### 六、直接使用实际奇异同调的离散空间入口

`Homology/SingularDiscrete.lean` 引用固定 mathlib 源文件 `Mathlib/AlgebraicTopology/SingularHomology/Basic.lean`。`singularModule` 真正应用其 `singularHomologyFunctor`，以 `ModuleCat R` 中的 `R` 为系数对象。

对全不连通空间，`higher_isZero` 和 `zeroIsoDirectSum` 专门化现有定理，得到正次数消失及

\[
H_0(X;R)\cong\bigoplus_{x\in X}R.
\]

`finiteDiscreteH0Equiv` 将有限离散空间的结果转成有限坐标函数模，`pointH0Iso` 给出点的 H₀ 与系数模的同构，`point_higher_class_eq_zero` 和 `point_generator_nonzero` 则直接说明正次数类为零、非平凡系数下零次生成元非零。整个模块标为复用，不隐含任意道路分支版本的 H₀ 定理或一般同伦不变性已经由本项目证明。

### 计数与验收口径

`reports/lean-catalog.json` 按实际声明区分定理、定义和结构；自动生成的投影、递归器等不会被算成人工撰写条目。`role=core` 是重点声明筛选，`origin` 区分新增证明与 mathlib 复用。实际 `kind` 来自 Lean 环境并与源码库存核对。

一个定理的许多辅助引理不应自动换算成多个学校验收成果。相反，`h1Equiv` 虽在 Lean 中归类为定义，却携带两个逆关系的证明，是有实质内容的构造。评价应结合形式陈述、证明范围、来源和完整依赖链；单独的“声明数”只反映代码规模。

详尽的声明与源码位置以 `reports/lean-catalog.json` 为准，复现命令见 `LEAN-QUICKSTART.md`，五条中文路线见 `reports/lean-core-trails.json`。所有报告对应固定源码哈希；修改源码后应重新执行审计。
