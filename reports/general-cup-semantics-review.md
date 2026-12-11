# 一般杯积、上同调商与有限模型的独立语义审阅

本报告归档自第一轮（0.1.0）。当前版本的检查结果见 [第二轮数学审查](iteration-02-mathematical-review.json) 和 [质量验证](../docs/QA.md)。

## 结论与审阅边界

本次逐项阅读真实 Lean 定义、定理陈述及证明，没有发现会改变数学结论的语义缺陷。当前实现确实构造了有序单纯复形的普通、非约化上同调；任意次数 Alexander–Whitney 杯积通过实际余边界见证下降；分次交换性来自明确构造的 cup₁ 同伦。低次商与一般商之间、九顶点有限模型与一般商之间都有实际双向等价，有限配对也由实际杯积及总和坐标构成。

这些结论均限于源码声明的对象与条件。代码没有据此完成一般拓扑空间的奇异上同调比较、不同顶点排序的乘法比较、允许同一单纯形内顶点折叠的自然性，或一般流形的 Poincaré 对偶。有限模型的几何实现为环面的识别也不是这些 Lean 声明的结论。

本次仅作阅读、独立符号复算及文档修订，没有更改 Lean 源码。依据当前真实声明，更新了 COH-006/008 对任意次数构造的说明；COH-008 的自然语言证明状态仍为 outline，不把“一个模型中的 Lean 证明完成”改写成“一般拓扑空间证明已完整给出”。

## 核验快照

直接审阅的主文件位于 lean/TopoAtlas/Cohomology/：

| 主文件 | 实际审阅对象 |
|---|---|
| GeneralCup.lean | 列表交错微分、平方为零、AW 公式、Leibniz 与结合 |
| GeneralCohomology.lean | 实际有序复形、上循环、关系、商及任意次数下降 |
| CupOne.lean | 真实插入递归与全微分恒等式 |
| GradedCommutativity.lean | 子面消失、明确余边界、零次情形 |
| LowDegreeComparison.lean | 读写映射、关系兼容、双向逆及杯积比较 |
| TorusGeneralBridge.lean | 面支持一致、低骨架等式、商的运输与乘积相容 |

另外通读 GeneralOperations、GeneralNaturality、GeneralModule、TorusLinear、TorusPerfectPairing，并参考原低次及有限证书模块。

初次语义审阅对应13:07:04 UTC快照；文档定稿时再次核对的 reports/lean-verification.json 完整核验于 2026-12-10 13:19:12 UTC 结束，状态 verified。Lean 为 4.26.0，mathlib 固定提交为 2df2f0150c275ad53cb3c90f7c98ec15a56a1a67。报告的构建和审计退出码均为0，源码在审计过程中未改变，允许的公理依赖只有 propext、Classical.choice、Quot.sound。报告统计436个显式声明，其中261个 theorem、166个 def、9个 structure；该计数不是新数学定理数或学校验收口径。

本次独立重算上述11个主文件及支持文件的 SHA-256，全部与这个核验快照一致。该步骤只确认“读到的源码”与“已审计源码”为同一版本；编译证据仍来自实际构建/公理审计，数学含义则由下面的定义分析独立检查。

## 1. 商究竟是什么

### 实际数据结构

所有一般声明使用命名空间 TopoAtlas.Cohomology.General，而不是把文件名误当作命名空间。系数条件为任意交换含幺环 R，顶点有线性序。

RawCochain 是所有列表上的函数 List V → R。微分是明确的递归：

\[
\delta f([])=0,\qquad
\delta f(x::s)=f(s)-\delta(t\mapsto f(x::t))(s).
\]

delta_eq_face_sum 将它证明为交错删点和；delta_delta 直接证明其平方为零，没有把平方为零当作结构字段假定。

OrderedComplex 的实际单纯形必须严格递增，并对子列表封闭。Cycle K n 只要求在实际、长为 n+2 的列表上满足 δa=0。Related K n a b 的条件是存在原像 u，满足 u([])=0，且在实际、长为 n+1 的列表上 a−b=δu。H K n 是这个关系的商。

### 与普通单纯上同调的数学识别

令 S_n 为 K 的全部实际、长为 n+1 的列表，普通 n 上链为 Cⁿ=R^{S_n}。把 RawCochain 限制到 S_n 是满射：任意赋值都可在其它列表上补零。实际面的封闭性保证列表微分限制后就是通常的单纯上边界。

不在 S_n 上的值不会增加上同调类：related_of_agree 明确证明，只要实际 n 单纯形上的值相同，就用零原像得到等价。反过来，Related 的关系恰好在这些值上观察真正的上边界。n≥1 时原像只在长为 n 的列表上被使用，故 u([])=0 不排除任何合法的 n−1 上链。由此，限制映射在数学上把该商识别为通常的 Zⁿ/Bⁿ。

这是对定义的语义证明。GeneralModule.supportedQuotientEquiv 则实际形式化了当前上循环模一个支持上的边界子模与 H 的线性等价；它没有冒充与 mathlib 奇异上同调对象的外部比较同构。这里的边界子模也包含在相关支持上为零的无关列表值，并非只取所有列表函数空间中的字面 δ 像。

### 零次与空复形

因为 δu([x])=u([])=0，零次没有非零进入边界。related_zero_iff 和 h0_class_eq_iff 证明两个零次类相等，当且仅当它们在所有实际顶点上相等。一个只有单个顶点的复形因而保留 H⁰=R；unitClass_nonzero 在有顶点、系数环非平凡时给出实际不为零证明。

如果没有实际顶点，则每个非负次数的支持都为空，相关商为零，符合普通空复形上同调的约定。空列表是否被 K 接受不会增添负次上链群。

“支持上的商”只表示忽略非实际单纯形和错误长度的列表值，不表示有限支撑或紧支撑。对无限复形仍允许在全部实际单纯形上任意赋值；这是 Hom(自由链群,R) 所对应的普通上链。

## 2. 任意次数杯积下降及零次分支

cup p f g s 的真实定义是 f(s.take(p+1))·g(s.drop p)，即前 p 面和后 q 面在一个顶点处重叠的 AW 公式。GeneralCup.leibniz 对足够长的列表证明完整带符号公式；应用到 p,q 次上链时所需长度为 p+q+2，任何 p,q≥0 都满足长度前提。

cupCycle 使用实际子面封闭性证明乘积上闭。两变量改变的原像如下：

| 变化 | 正次数的实际原像 | 零次数处理 |
|---|---|---|
| a−a′=δu，a 为 p 次 | cup(p−1,u,b) | p=0 时实际顶点上的 a=a′，乘积已在支持上相等 |
| b−b′=δv，b 为 q 次 | (−1)^p cup(p,a,v) | q=0 时实际末顶点上的 b=b′，同样直接相等 |

两个原像在空列表都为零，分别使用 u([])=0 或 v([])=0。右变量的推导只用 (−1)^{2p}=1，不需要除以2，也不要求系数为域。

cup_respects_cohomology 合成两次真实关系，cupClass 通过 Quotient.map₂ 构造乘法。它不是在结构里预先存放“代表元无关”作为未证明前提。

GeneralOperations 实际证明两变量加法、数乘、结合和单位；GeneralModule 进一步提供实际 AddCommGroup、Module 及 cupBilinear。当前 API 按次数索引，不把这些声明误说成已经打包好的单一直接和 graded-ring 实例。

## 3. cup₁ 的公式、号数与边界

### 插入公式

将源码递归展开，在 p,q≥1、正确长度 p+q 的列表上，实际公式为

\[
\operatorname{cupOne}_{p,q}(f,g)[v_0,\ldots,v_{p+q-1}]
=\sum_{i=0}^{p-1}(-1)^{(p-1-i)(q-1)}
 f[v_0,\ldots,v_i,v_{i+q},\ldots,v_{p+q-1}]
 g[v_i,\ldots,v_{i+q}].
\]

系数环交换，所以递归中两个求值因子的相反书写顺序不改变这个表达式。p=0、q=0 或空列表时 cupOne 被定义为零。

不同教材可能给 cup₁ 采用不同总体号数；审阅检验的是本项目实际定义与其实际恒等式之间的一致性，而不是仅凭函数名称套用另一本书的公式。

### 完整同伦恒等式

源码 cupOne_homotopy 把第二次数写成 q+1。若在纸面上把实际第二次数记为 r≥1，其陈述为

\[
\begin{aligned}
\delta\operatorname{cupOne}_{p,r}(f,g)
={}&\operatorname{cupOne}_{p+1,r}(\delta f,g)
-(-1)^p\operatorname{cupOne}_{p,r+1}(f,\delta g)\\
&+(-1)^p(f\smile g)
-(-1)^{p+pr}(g\smile f).
\end{aligned}
\]

它在长为 p+r+1 的列表上成立，次数正确。cupOne_vanish_left/right 逐步证明各个求值确实落在实际、正确长度的子面上，因此上闭条件能消去前两项。对上循环得

\[
a\smile b-(-1)^{pr}b\smile a
=\delta\bigl((-1)^p\operatorname{cupOne}_{p,r}(a,b)\bigr).
\]

cupOne_nil 保证这个余边界原像在空列表为零，可以用于普通上同调关系。

例如 p=r=1 时，cupOne(a,b)[01]=a_{01}b_{01}。由三角形上的上闭关系，

\[
\delta\operatorname{cupOne}(a,b)[012]
=-a_{01}b_{12}-b_{01}a_{12}.
\]

所以是 −cupOne 给出 a∪b+b∪a 的原像，正好吻合奇数次数的分次交换号数。证明并不推出任意环中奇次平方都为零；它只推出二倍平方为零。

### 第二次数为零

cup_related_zero 独立处理 q=0。p>0 时，某张实际 p 单纯形的首尾顶点构成一条实际边，因为 K 对子列表封闭。闭零上链在该边两端值相同，故两种杯积已逐个实际单纯形相等。p=q=0 则只使用 R 的交换性。p=0、q>0 已包含在 cupOne_homotopy 的第一次数零分支中。

整个证明没有偷偷引入负次数，也没有通过增广把普通 H⁰ 的单位杀掉。cupClass_graded_commutative 对所有自然数 p,q 成立。

## 4. 低次模型与一般模型有真实等价

LowDegreeComparison.lowSkeleton K 的边、三角形、四面体分别由 K 的长2、3、4列表给出。需要的删面条件通过实际子列表证明；delta_pair、delta_triple、delta_quadruple 给出与原低次公式完全一致的交错微分。

readCycle1/2 是实际取列表值；writeRaw0/1/2 将顶点、边、面赋值按正确长度补零。两个方向都翻译余边界原像，并证明补零原像在空列表为零。之后 readH1/2、writeH1/2 才通过商定义。

read_write_H1/H2 与 write_read_H1/H2 是互逆证明。在一般方向，写回后错误长度的值可能变化，证明正确地使用 related_of_agree 忽略这些无关值，没有声称底层原始函数逐点恒等。

Comparison.h1Equiv、h2Equiv 是真实 Equiv；cup_comparison 证明一般 (1,1) 次杯积与原低次杯积相容。这里没有宣称所有次数都有与一个仅定义到低次的模型的比较。一般比较声明本身是 Equiv，不能仅凭两边有模结构把它叫 LinearEquiv；有限模型中的线性升级另有下面的实际证明。

## 5. 九顶点模型与对偶配对

### 支持与坐标没有被替换

TorusGeneralBridge.orderedComplex 由18个真实三角面及其全部子列表定义。edge_iff、triangle_iff、no_tetrahedron 分别核对边、三角面及无四面体。lowSkeleton_eq 是结构相等，不只是某几组维数相同。

concreteH1Equiv、concreteH2Equiv 先使用一般—低次比较，再沿真实骨架等式运输。generalH1Equiv、generalH2Equiv 随后与已经证明的有限坐标分类合成；前者的分类依赖生成树原像，后者依赖对偶树余边界原像。concrete_cup_comparison 及 general_cup_coordinates 把同一实际杯积送到

\[
B((x,y),(x',y'))=xy'+yx'.
\]

TorusLinear 单独证明加法、数乘相容，才构造 generalH1LinearEquiv 和 generalH2LinearEquiv。没有把坐标集合上的双线性公式直接当成原商上的线性同构。

### 真正的线性对偶同构

TorusPerfectPairing.generalCupPairing 定义为实际 cupBilinear 后接实际 H² 总和线性同构。coordinates_reconstruct 先证明每个原商中的类等于两个基类的线性组合。

给定线性泛函 ℓ，满射证明选择

\[
a=\ell([\beta])[\alpha]+\ell([\alpha])[\beta].
\]

由真实坐标配对公式与线性重构，B(a,b)=ℓ(b)。单射则用与两个实际基类的配对检测两个坐标。finiteCupDuality 是 H¹ 与其 Module.Dual 的实际 LinearEquiv；finiteCupDuality_apply 明确表示其值就是杯积后取 H² 坐标。

因此 COH-017 新增的泛函原像公式正确，且其配对不是预先假设的抽象非退化结构。但这仍是一个有限有序复形的代数对偶结论，没有补完一般流形基本类、帽积、局部定向系统和几何比较。

### H⁰ 与高次

generalH0LinearEquiv 对任意 CommRing R 成立：由实际8条生成树边证明每个闭零上链在9个顶点上常值，再以顶点0的评价给出同构，逆为常数类。

higher_class_eq_zero 对任意 R 和 n≥3 成立，因为实际单纯形至多有3个顶点，而 n 次支持需要至少4个顶点。支持为空后所有类相等；这里不能遗漏“商杀掉无关原始列表值”这一步。

COH-017 已按审阅建议把 TorusGeneralBridge 的范围明确限定为 H¹、H² 和 (1,1) 杯积，避免被误读成已建立所有次数或奇异模型比较。

## 6. 自然性的精确范围

GeneralNaturality.ComplexMap 具有顶点映射，并要求每张实际列表的映射仍是目标实际列表。目标列表严格递增，因此这样的映射在同一单纯形内不能折叠顶点，并须保持该单纯形的顶点顺序。

它无需在全部顶点上全局单射或严格递增：不共属任何单纯形的两个顶点可以重合。现有 delta_map、cup_map、pullback_related、cup_naturality、pullback_id、pullback_comp 真实证明了这一范围内的反变自然性。

允许折叠的单纯映射、改变顶点排序后带定向号数的比较以及一般连续映射需要另外的实现。文章已据此说明范围，没有把这些限制扩大成“所有单纯映射”。

## 7. 独立符号复算与文档处理

除逐式阅读之外，本次用独立整数系数表达式把 f、g 在不同列表上的求值视为独立符号，按交错删点公式及上面的闭式插入和展开并收集同类项。检查结果为：

| 检查 | 有限范围 | 结果 |
|---|---|---|
| δ² | 列表长度0至19 | 20组全部为零 |
| Leibniz | 0≤p,q≤7 | 64组全部恒等 |
| cup₁递归与闭式插入和 | 0≤p,q≤7 | 64组完全一致 |
| cup₁完整同伦公式 | 0≤p≤7，1≤q≤7 | 56组全部恒等 |
| 源码与核验快照哈希 | 上述11个文件 | 全部一致 |

符号复算使用精确整数系数抵消，不是浮点近似，也不是随机代入。它仍只是有限次数的辅助检查；所有次数的结论由实际 Lean 归纳证明承担，不能用这64或56组算例替代。

本次只落实了两类文档修订：COH-006 将“假设只做低次”的练习与项目当前任意次数状态分开，并明确单独的 (1,1) Leibniz 只能保证乘积上闭，商良定义还需平方为零及两个改变代表的原像公式；COH-008 将旧的“cup₁尚未完成”说明更新为实际完成范围，同时保留一般拓扑空间证明提纲及未完成比较任务。COH-017 的有限对偶、H⁰、高次消失和低次比较说明经独立审阅通过。

没有因声明数量、非零例子、有限枚举或一个漂亮的配对矩阵而扩大形式化完成范围。
