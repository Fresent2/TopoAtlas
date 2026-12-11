# 数学模型比较

每项指定两端的数学对象、保持的结构和仍需的比较。声明可定位到该次编译的源文件，中文证明可以从条目编号查读。

| 两端模型 | 条目 | 核验范围 |
|---|---|---|
| 严格有序与正规化退化闭包 | [COH-020](../content/entries/COH-020.md) | 已证等价 |
| 连续同伦与奇异链同伦 | [HOM-005](../content/entries/HOM-005.md) | 精确对应 |
| 弱递增顶点映射与严格杯积 | [COH-020](../content/entries/COH-020.md) | 特殊情形 |
| 两方向立方拼接与高阶群乘法 | [HTP-018](../content/entries/HTP-018.md) | 精确对应 |
| 实图册矩阵与有限神经取向类 | [CHR-018](../content/entries/CHR-018.md) | 附加条件 |
| 方格商与九点面表 | [DUA-015](../content/entries/DUA-015.md) | 特殊情形 |
| 实际旗标与反次数对偶块 | [DUA-016](../content/entries/DUA-016.md) | 已证等价 |
| 几何末顶点与基本类帽积 | [DUA-021](../content/entries/DUA-021.md) | 已证等价 |
| 整有序经纬线配对与模二配对 | [DUA-023](../content/entries/DUA-023.md) | 精确对应 |
| 仿射单纯与实际奇异上同调环 | [COH-018](../content/entries/COH-018.md) | 中文证明 |
| 有符号整对偶旗标与整数帽积 | [DUA-023](../content/entries/DUA-023.md) | 已证等价 |

## 严格有序与正规化退化闭包

等价的两端是同一严格支持复形及其退化闭包的循环商。零延拓与限制互逆，且在实际杯积上交换。

本比较的目标仍是退化闭包。

[`TopoAtlas.Cohomology.Normalized.comparison_cup`](../lean/TopoAtlas/Cohomology/NormalizedCup.lean#L59) · 第 59 行。

## 连续同伦与奇异链同伦

连续棱柱的仿射切块满足面与退化恒等式，以带交错号的和构造实际奇异链同伦。

标准奇异函子不同于三项有限链模型。

[`TopoAtlas.PrismGeometry.singular_homotopy_invariance`](../lean/TopoAtlas/Homology/PrismGeometry.lean#L198) · 第 198 行。

## 弱递增顶点映射与严格杯积

目标串退化时，前后面至少一项退化，拉回兼容余边界与杯积。

任意重排顶点尚需定向符号。

[`TopoAtlas.Cohomology.Normalized.FoldMap.cup_naturality`](../lean/TopoAtlas/Cohomology/NormalizedPullback.lean#L117) · 第 117 行。

## 两方向立方拼接与高阶群乘法

从真实有基广义环路的两个拼接运算和四象限互换，在相对同伦类得到乘法交换。

只在至少两个不同坐标的次数使用。

[`TopoAtlas.Homotopy.Geometry.homotopy_mul_comm`](../lean/TopoAtlas/Homotopy/GeometricInterchange.lean#L51) · 第 51 行。

## 实图册矩阵与有限神经取向类

取非空有限坐标基，实际 VectorBundleCore 的坐标变换给连续可逆矩阵；连通重叠使符号能沿神经边记录。

一般底空间须再比较覆盖细化与奇异上同调。

[`TopoAtlas.MatrixOrientation.BundleAtlas.vanishes_iff_positive_atlas`](../lean/TopoAtlas/CharacteristicClasses/BundleAtlas.lean#L75) · 第 75 行。

## 方格商与九点面表

枚举周期两种半格并查全部边与顶点链接；纸面以分片仿射双射及紧到 Hausdorff 证明同胚。

机器已核验组合数据，拓扑同胚尚待形式化。

[`TopoAtlas.PeriodicSurface.periodic_iff`](../lean/TopoAtlas/Duality/PeriodicSurface.lean#L21) · 第 21 行。

## 实际旗标与反次数对偶块

旗标边界由包含关系逐项抵消，原余链与对偶块的核、像和商比较得到零、一次、二次同构。

目标是块子空间，不能任意换成所有细分链。

[`TopoAtlas.PeriodicSurface.gridDualities`](../lean/TopoAtlas/Duality/EndDegrees.lean#L51) · 第 51 行。

## 几何末顶点与基本类帽积

九点模型中，逐面几何末顶点投影等于三个帽积矩阵。两侧链同伦逆在三次循环商上给线性同构。

本条专列模二曲面上的块同调图；整系数另由有向旗标和独立整数锥收缩验证。

[`TopoAtlas.GridCap.block_then_last_is_cap`](../lean/TopoAtlas/Duality/CapEndpoints.lean#L115) · 第 115 行。

## 整有序经纬线配对与模二配对

实际周期坐标给两个整上循环。带符号十八面基本链上的四个杯积评价依次为 0、1、−1、0，按系数约化得到模二配对。

这里的交错符号取决于所选的曲面定向。

[`TopoAtlas.IntegralCap.wind_closed`](../lean/TopoAtlas/Duality/IntegralCap.lean#L54) · 第 54 行。

[`TopoAtlas.IntegralCap.winding_pairing`](../lean/TopoAtlas/Duality/IntegralCap.lean#L61) · 第 61 行。

## 仿射单纯与实际奇异上同调环

仿射包含在骨架的相对生成元上为同构，取链锥经自由分裂得到收缩。限制在前后面上严格保乘积。

一般有限复形到其几何实现奇异上同调环的 Lean 比较未闭合。

## 有符号整对偶旗标与整数帽积

在固定九点曲面上，按实际整数关联数给每条旗标定向，经末顶点投影得到三个 AW 帽积矩阵。整映射锥收缩给两侧同伦逆，因此该帽积在全部次数的真实核与商上为同构。

一般闭组合曲面的自然整系数构造、几何实现与奇异理论的桥接仍待形式化。

[`TopoAtlas.IntegralCap.signed_last_vertex_is_cap`](../lean/TopoAtlas/Duality/IntegralFlags.lean#L38) · 第 38 行。

[`TopoAtlas.IntegralCap.capZeroDuality`](../lean/TopoAtlas/Duality/IntegralCap.lean#L121) · 第 121 行。

[`TopoAtlas.IntegralCap.capMiddleDuality`](../lean/TopoAtlas/Duality/IntegralCap.lean#L103) · 第 103 行。

[`TopoAtlas.IntegralCap.capTopDuality`](../lean/TopoAtlas/Duality/IntegralCap.lean#L139) · 第 139 行。

机器记录保存源文件 SHA-256。[模型比较记录](../reports/model-comparisons.json)

## 从面表到整同调的独立检验

九点曲面的一次和二次边界分别有八阶、十七阶行列式为负一的子式。前者取原图的一棵树，后者取定向对偶图的一棵树。列和为零同时给出秩的上界，故两个像均为本原子格。整同调在三次依次为 ℤ、ℤ²、ℤ，经纬线和绕行余链的评价矩阵为单位矩阵。完整论证与独立计算公开了实际取用的行和列。[面表证明](../content/entries/DUA-023.md) · [算术证据](../reports/iteration-02-arithmetic.json)
