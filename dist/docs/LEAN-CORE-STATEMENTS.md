# 核心证明的 Lean 陈述

形式类型来自本轮编译后的环境。源码行号与 SHA-256 对应该次发布，公理集合取完整传递依赖。

## T1 · 连续同伦怎样成为奇异链同伦

在有相应余幂和同调的预加性范畴内，给定系数对象与拓扑空间间的连续同伦。时间从每个标准单形的仿射坐标得到；链级消项来自有署名的 mathlib 移植。

`TopoAtlas.PrismGeometry.singular_homotopy_invariance`

```lean
∀ {X Y : TopCat} {f g : X ⟶ Y} {C : Type u} [inst : CategoryTheory.Category.{v, u} C]
  [inst_1 : CategoryTheory.Limits.HasCoproducts C] [inst_2 : CategoryTheory.Preadditive C] (A : C)
  [inst_3 : CategoryTheory.CategoryWithHomology C] (n : ℕ) (H : (TopCat.Hom.hom f).Homotopy (TopCat.Hom.hom g)),
  ((AlgebraicTopology.singularHomologyFunctor C n).obj A).map f =
    ((AlgebraicTopology.singularHomologyFunctor C n).obj A).map g
```

传递公理为 `Classical.choice`, `Quot.sound`, `propext`。[源文件第 198 行](../lean/TopoAtlas/Homology/PrismGeometry.lean#L198)

文件 SHA-256 为 `e7bc0963e209f98eda0184446cc117e1371b0b443184290236a347681b5926d8`。

改换成其他模型的链等价需要独立的比较。此路线认证标准奇异同调。 [分步阅读](https://fresent2.github.io/TopoAtlas/#/formal/singular-prism)

## T2 · 从上链乘法到真正的分次直和环

在闭于取子列表的有序复形上，先处理实际支持余循环的商，再装配有限支撑环。分次交换的符号只作用于齐次元。

`TopoAtlas.Cohomology.Total.gradedCupRing`

```lean
{V : Type u_1} →
  [inst : LinearOrder V] →
    {R : Type u_3} →
      [inst_1 : CommRing R] →
        (K : TopoAtlas.Cohomology.General.OrderedComplex V) →
          DirectSum.GRing fun n => TopoAtlas.Cohomology.General.H K n
```

传递公理为 `Classical.choice`, `Quot.sound`, `propext`。[源文件第 32 行](../lean/TopoAtlas/Cohomology/GradedRing.lean#L32)

文件 SHA-256 为 `a4ab56ce7bf3b77dd110275df849defa1c4fadd16ba123c699d9bd9debab37d8`。

退化闭包是从原有序复形生成的。一般拓扑空间上奇异杯积与这一乘法的比较仍需空间层面的证明。 [分步阅读](https://fresent2.github.io/TopoAtlas/#/formal/total-ring)

## T3 · 在真实立方环路上交换两种拼接

在 mathlib 的相对边界立方映射与同伦商上，沿两个不同的坐标轴实际定义合成。几何重参数化和同伦商复用 mathlib，双运算与群乘法的比较由项目装配。

`TopoAtlas.Homotopy.Geometry.homotopy_mul_comm`

```lean
∀ {N : Type u_1} {X : Type u_2} [inst : DecidableEq N] [inst_1 : TopologicalSpace X] {x : X} [inst_2 : Nontrivial N]
  (a b : HomotopyGroup N X x), a * b = b * a
```

传递公理为 `Classical.choice`, `Quot.sound`, `propext`。[源文件第 51 行](../lean/TopoAtlas/Homotopy/GeometricInterchange.lean#L51)

文件 SHA-256 为 `8deca00fa5e30954410d0f936b697c8a858b44ffb5eaaf7dd649f81aca6212df`。

此处证明交换性。具体空间的高阶同伦群的生成元及阶数需要其他方法。 [分步阅读](https://fresent2.github.io/TopoAtlas/#/formal/cube-interchange)

## T4 · 从真实向量丛图册到取向类

从 VectorBundleCore 的连续线性坐标变换写出可逆矩阵。符号按真实神经的边取值；三角形上的同一点见证余循环等式。

`TopoAtlas.MatrixOrientation.BundleAtlas.vanishes_iff_positive_atlas`

```lean
∀ {V : Type u_1} {I : Type u_2} {X : Type u_3} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : TopologicalSpace X]
  (Z : VectorBundleCore ℝ X (I → ℝ) V) [inst_3 : LinearOrder V]
  (connected : ∀ (i j : V), IsPreconnected (Z.baseSet i ∩ Z.baseSet j)) (axis : I),
  TopoAtlas.MatrixOrientation.BundleAtlas.firstOrientationClass Z connected =
      ⟦TopoAtlas.OrientationGauge.zeroCycle (TopoAtlas.MatrixOrientation.nerve Z.baseSet)⟧ ↔
    ∃ h,
      ∀ (i j : V),
        i < j →
          ∀ (x : ↑(Z.baseSet i ∩ Z.baseSet j)),
            0 <
              ↑(Matrix.GeneralLinearGroup.det
                  (h i * TopoAtlas.MatrixOrientation.BundleAtlas.transition Z i j x * (h j)⁻¹))
```

传递公理为 `Classical.choice`, `Quot.sound`, `propext`。[源文件第 75 行](../lean/TopoAtlas/CharacteristicClasses/BundleAtlas.lean#L75)

文件 SHA-256 为 `bc1309874ff7c06dea7d373a23c8c143c3e5381c7108d5988dd3cf3e92537899`。

余类属于给定图册的神经。到一般奇异 w₁ 的识别还要处理细化以及覆盖比较。 [分步阅读](https://fresent2.github.io/TopoAtlas/#/formal/bundle-atlas)

## T5 · 十八面基本链上的帽积与几何对偶

在同一份九点、二十七边、十八面的数据上构造有向面基本循环、几何对偶旗标与帽积。模二和整系数各有到原链的帽积、两侧同伦逆与三个次数的实际同构。

`TopoAtlas.GridCap.capMiddleDuality`

```lean
TopoAtlas.PeriodicSurface.gridSurface.cochainComplex.Homology ≃ₗ[ZMod 2] TopoAtlas.GridCap.primal.Homology
```

传递公理为 `Classical.choice`, `Quot.sound`, `propext`。[源文件第 72 行](../lean/TopoAtlas/Duality/CapDuality.lean#L72)

文件 SHA-256 为 `9e288272f9d459ecabe5bf2728f58d7c18b7f383756a54168d99e5628064e7ef`。

本轮两组系数证书限于这个定向的有限面表。任意闭组合曲面的整系数对偶构造、与圆周乘积的几何实现同胚和与奇异帽积的比较仍需独立证明。 [分步阅读](https://fresent2.github.io/TopoAtlas/#/formal/surface-cap)

### 同一曲面的整系数结论

下列类型直接指向整数线性等价、带符号旗标公式以及四个绕行杯积值。

`TopoAtlas.IntegralCap.capMiddleDuality`

```lean
TopoAtlas.IntegralCap.reversed.Homology ≃ₗ[ℤ] TopoAtlas.IntegralCap.chains.Homology
```

传递公理为 `Classical.choice`, `Quot.sound`, `propext`。[源文件第 103 行](../lean/TopoAtlas/Duality/IntegralCap.lean#L103)

文件 SHA-256 为 `20918979581ab73e8e3149f186d012edab67f121c35535294ba57c7fb58c7367`。

`TopoAtlas.IntegralCap.capZeroDuality`

```lean
↥(LinearMap.ker TopoAtlas.IntegralCap.reversed.d₂) ≃ₗ[ℤ] ↥(LinearMap.ker TopoAtlas.IntegralCap.chains.d₂)
```

传递公理为 `Classical.choice`, `Quot.sound`, `propext`。[源文件第 121 行](../lean/TopoAtlas/Duality/IntegralCap.lean#L121)

文件 SHA-256 为 `20918979581ab73e8e3149f186d012edab67f121c35535294ba57c7fb58c7367`。

`TopoAtlas.IntegralCap.capTopDuality`

```lean
((Fin 18 → ℤ) ⧸ LinearMap.range TopoAtlas.IntegralCap.reversed.d₁) ≃ₗ[ℤ]
  (Fin 9 → ℤ) ⧸ LinearMap.range TopoAtlas.IntegralCap.chains.d₁
```

传递公理为 `Classical.choice`, `Quot.sound`, `propext`。[源文件第 139 行](../lean/TopoAtlas/Duality/IntegralCap.lean#L139)

文件 SHA-256 为 `20918979581ab73e8e3149f186d012edab67f121c35535294ba57c7fb58c7367`。

`TopoAtlas.IntegralCap.signed_last_vertex_is_cap`

```lean
(∀ (t : Fin 18) (v : Fin 9),
    (∑ e,
        if
            v < (TopoAtlas.PeriodicSurface.edgeAt e).2 ∧
              (TopoAtlas.PeriodicSurface.edgeAt e).2 < (TopoAtlas.Cohomology.TorusExample.facets t).2.2 then
          TopoAtlas.IntegralCap.flag v e t
        else 0) =
      TopoAtlas.IntegralCap.Witnesses.cap2 t v) ∧
  (∀ (e a : Fin 27),
      (∑ t,
          if
              TopoAtlas.PeriodicSurface.edgeAt e =
                ((TopoAtlas.PeriodicSurface.edgeAt a).2, (TopoAtlas.Cohomology.TorusExample.facets t).2.2) then
            TopoAtlas.IntegralCap.segment a t
          else 0) =
        TopoAtlas.IntegralCap.Witnesses.cap1 e a) ∧
    ∀ (v : Fin 9) (t : Fin 18),
      (if v = (TopoAtlas.Cohomology.TorusExample.facets t).2.2 then TopoAtlas.PeriodicSurface.orientation t else 0) =
        TopoAtlas.IntegralCap.Witnesses.cap0 v t
```

传递公理为 `Classical.choice`, `Quot.sound`, `propext`。[源文件第 38 行](../lean/TopoAtlas/Duality/IntegralFlags.lean#L38)

文件 SHA-256 为 `d2fc2b5a477056c84f3f7426bada0decb4457819ca4aa7bcb83c644924530e1a`。

`TopoAtlas.IntegralCap.winding_pairing`

```lean
TopoAtlas.IntegralCap.cupTrace (TopoAtlas.IntegralCap.wind false) (TopoAtlas.IntegralCap.wind false) = 0 ∧
  TopoAtlas.IntegralCap.cupTrace (TopoAtlas.IntegralCap.wind false) (TopoAtlas.IntegralCap.wind true) = 1 ∧
    TopoAtlas.IntegralCap.cupTrace (TopoAtlas.IntegralCap.wind true) (TopoAtlas.IntegralCap.wind false) = -1 ∧
      TopoAtlas.IntegralCap.cupTrace (TopoAtlas.IntegralCap.wind true) (TopoAtlas.IntegralCap.wind true) = 0
```

传递公理为 `Classical.choice`, `Quot.sound`, `propext`。[源文件第 61 行](../lean/TopoAtlas/Duality/IntegralCap.lean#L61)

文件 SHA-256 为 `20918979581ab73e8e3149f186d012edab67f121c35535294ba57c7fb58c7367`。

## 第一轮可追溯说明（0.1.0）

以下记录对应原始发布时的数学范围与计数。本轮扩大或闭合的目标见前面的五条路线。

本手册从成功编译后的 Lean 环境报告生成，只列重点构造与定理。它与 `LEAN-SCOPE.md` 的数学解释互补：这里保留实际形式类型、参数、来源和源码位置，便于逐条审阅。

证据快照：`2026-12-10T13:19:12.662061+00:00`；Lean `4.26.0`；mathlib `2df2f0150c275ad53cb3c90f7c98ec15a56a1a67`。共收录 34 条核心声明；辅助定义与证明见 `reports/lean-catalog.json`。

### 如何阅读

- `theorem` 是命题证明，`definition` 可能是携带逆关系证明的等价构造、线性映射或真实商类型。定义不自动等于无数学内容。
- 下列代码块显示声明的**类型**，不是可直接单独编译的完整模块。完整实现位于对应源码。
- `⋯` 是 Lean 标准 pretty-printer 隐藏已经证明的参数（常见于次数重标），不是 `sorry` 或未完成证明。类型和证明的依赖仍从完整内核表达式提取。
- `project-new` 表示本项目编写 Lean 实现；不表示标准数学命题是新的研究成果。`mathlib-reuse` 明确表示透明复用固定版本已有结论。
- `special-case` 是相对于知识条目的一般拓扑语境而言；它不否认所列精确有限或代数对象上的结论已经完整证明。

### 1. `TopoAtlas.CechOne.class_gauge_invariant`

**Core theorem:** changing local frames does not change the class.

**类型与来源：** `theorem` · `project-new` · 知识条目的一种明确模型或特例。

**源码：** `TopoAtlas/CharacteristicClasses/CechOne.lean`，声明起始行 107。

**对应知识条目：** `CHR-005`。

**实际范围：** 任意交换群，完整一骨架及指定三角形集合；未填充的三角形保持缺失。覆盖和向量丛的几何比较未形式化。

```lean
∀ {V : Type u_1} {A : Type u_2} [inst : AddCommGroup A] {face : V → V → V → Prop} (a : TopoAtlas.CechOne.Cocycle face A)
  (b : V → A), TopoAtlas.CechOne.classOf (TopoAtlas.CechOne.gauge a b) = TopoAtlas.CechOne.classOf a
```

**传递公理：** `Quot.sound`, `propext`。

**源码 SHA-256：** `dd5985591da573f0ea7f94757adfbbb21427ba4e96f8b0cce09ca03a441cc988`。

### 2. `TopoAtlas.OrientationGauge.class_gauge_invariant`

**Core invariant:** frame changes preserve H¹ even when edges are missing.

**类型与来源：** `theorem` · `project-new` · 所列对象与映射内容精确覆盖。

**源码：** `TopoAtlas/CharacteristicClasses/OrientationGauge.lean`，声明起始行 61。

**对应知识条目：** `CHR-005`。

**实际范围：** 任意有序三骨架，允许缺边和缺三角形；规范变换在实际H¹商上处理。符号转换专用于F₂→整数±1；几何向量丛桥梁未形式化。

```lean
∀ {V : Type u_1} {R : Type u_2} [inst : LinearOrder V] [inst_1 : CommRing R]
  (K : TopoAtlas.Cohomology.LowDegree.ThreeSkeleton V) (a : TopoAtlas.Cohomology.LowDegree.Cycle1 K) (b : V → R),
  ⟦TopoAtlas.OrientationGauge.gauge K a b⟧ = ⟦a⟧
```

**传递公理：** `Classical.choice`, `Quot.sound`, `propext`。

**源码 SHA-256：** `660f11b271e7b7a30167cbabeea5cb450e203c70e6110ed41f7f5388023f7d1a`。

### 3. `TopoAtlas.OrientationGauge.transition_gauge`

**Core sign bridge:** reversing local orientations gives the usual conjugation law.

**类型与来源：** `theorem` · `project-new` · 所列对象与映射内容精确覆盖。

**源码：** `TopoAtlas/CharacteristicClasses/OrientationGauge.lean`，声明起始行 136。

**对应知识条目：** `CHR-005`。

**实际范围：** 任意有序三骨架，允许缺边和缺三角形；规范变换在实际H¹商上处理。符号转换专用于F₂→整数±1；几何向量丛桥梁未形式化。

```lean
∀ {V : Type u_1} [inst : LinearOrder V] (K : TopoAtlas.Cohomology.LowDegree.ThreeSkeleton V)
  (a : TopoAtlas.Cohomology.LowDegree.Cycle1 K) (b : V → ZMod 2) (i j : V),
  TopoAtlas.OrientationGauge.transitionSign K (TopoAtlas.OrientationGauge.gauge K a b) i j =
    TopoAtlas.OrientationGauge.sign (b i) * TopoAtlas.OrientationGauge.transitionSign K a i j *
      TopoAtlas.OrientationGauge.sign (b j)
```

**传递公理：** `Classical.choice`, `Quot.sound`, `propext`。

**源码 SHA-256：** `660f11b271e7b7a30167cbabeea5cb450e203c70e6110ed41f7f5388023f7d1a`。

### 4. `TopoAtlas.OrientationGauge.class_zero_iff_positive_frames`

Vanishing of the additive class is exactly consistent positive transition signs.

**类型与来源：** `theorem` · `project-new` · 所列对象与映射内容精确覆盖。

**源码：** `TopoAtlas/CharacteristicClasses/OrientationGauge.lean`，声明起始行 142。

**对应知识条目：** `CHR-005`。

**实际范围：** 任意有序三骨架，允许缺边和缺三角形；规范变换在实际H¹商上处理。符号转换专用于F₂→整数±1；几何向量丛桥梁未形式化。

```lean
∀ {V : Type u_1} [inst : LinearOrder V] (K : TopoAtlas.Cohomology.LowDegree.ThreeSkeleton V)
  (a : TopoAtlas.Cohomology.LowDegree.Cycle1 K),
  ⟦a⟧ = ⟦TopoAtlas.OrientationGauge.zeroCycle K⟧ ↔
    ∃ b,
      ∀ (i j : V),
        K.edge i j → TopoAtlas.OrientationGauge.transitionSign K (TopoAtlas.OrientationGauge.gauge K a b) i j = 1
```

**传递公理：** `Classical.choice`, `Quot.sound`, `propext`。

**源码 SHA-256：** `660f11b271e7b7a30167cbabeea5cb450e203c70e6110ed41f7f5388023f7d1a`。

### 5. `TopoAtlas.Cohomology.LowDegree.cup_skew_commutative`

Graded commutativity in degree one: `[a]∪[b] = -([b]∪[a])`.

**类型与来源：** `theorem` · `project-new` · 知识条目的一种明确模型或特例。

**源码：** `TopoAtlas/Cohomology/CupBilinearity.lean`，声明起始行 192。

**对应知识条目：** `COH-004`, `COH-006`, `COH-007`。

**实际范围：** 同一有序三骨架上的H¹/H²循环商类型与已构造的加法、数乘；证明(1,1)杯积双线性和一次分次交换性。

```lean
∀ {V : Type u_1} {R : Type u_2} [inst : CommRing R] [inst_1 : LinearOrder V]
  (K : TopoAtlas.Cohomology.LowDegree.ThreeSkeleton V) (a b : TopoAtlas.Cohomology.LowDegree.H1 K),
  TopoAtlas.Cohomology.LowDegree.cupClass K a b =
    TopoAtlas.Cohomology.LowDegree.smulH2 K (-1) (TopoAtlas.Cohomology.LowDegree.cupClass K b a)
```

**传递公理：** `Classical.choice`, `Quot.sound`, `propext`。

**源码 SHA-256：** `9d484e4002766b3201290a8c6231db09bb861b8e9bab7bc033f2822346878405`。

### 6. `TopoAtlas.Cohomology.LowDegree.SkeletonMap.cup_naturality`

**Naturality:** the constructed cup product commutes with simplicial pullback.

**类型与来源：** `theorem` · `project-new` · 知识条目的一种明确模型或特例。

**源码：** `TopoAtlas/Cohomology/CupNaturality.lean`，声明起始行 84。

**对应知识条目：** `COH-003`, `COH-004`, `COH-006`。

**实际范围：** 保持边、三角形及四面体的顶点映射。证明该有限维余链模型中的逆变自然性，不假设一般连续映射已转换为单纯映射。

```lean
∀ {V : Type u_1} {W : Type u_2} {R : Type u_4} [inst : CommRing R] [inst_1 : LinearOrder V] [inst_2 : LinearOrder W]
  {K : TopoAtlas.Cohomology.LowDegree.ThreeSkeleton V} {L : TopoAtlas.Cohomology.LowDegree.ThreeSkeleton W}
  (f : TopoAtlas.Cohomology.LowDegree.SkeletonMap K L) (a b : TopoAtlas.Cohomology.LowDegree.H1 L),
  f.pullbackH2 (TopoAtlas.Cohomology.LowDegree.cupClass L a b) =
    TopoAtlas.Cohomology.LowDegree.cupClass K (f.pullbackH1 a) (f.pullbackH1 b)
```

**传递公理：** `Classical.choice`, `Quot.sound`, `propext`。

**源码 SHA-256：** `0e7dad3e87ddde00ace0e3a852ca0350dc2d0005d6f23ef02f5aec43521ab52a`。

### 7. `TopoAtlas.Cohomology.General.cupOne_homotopy`

**Core cochain homotopy:** cup-one connects AW to its graded transpose. The second degree is q+1, and the full list has the corresponding degree+1 length.

**类型与来源：** `theorem` · `project-new` · 知识条目的一种明确模型或特例。

**源码：** `TopoAtlas/Cohomology/CupOne.lean`，声明起始行 55。

**对应知识条目：** `COH-004`, `COH-008`, `FND-012`。

**实际范围：** 任意交换环上的真实cup₁插入同伦。证明正第二次数的完整带符号同伦恒等式；p=0或第二次数0的cup₁定义为0，普通H⁰中心性由独立证明处理。

```lean
∀ {V : Type u_1} {R : Type u_2} [inst : CommRing R] (p q : ℕ) (f g : TopoAtlas.Cohomology.General.RawCochain V R)
  (s : List V),
  s.length = p + (q + 1) + 1 →
    TopoAtlas.Cohomology.General.delta (TopoAtlas.Cohomology.General.cupOne p (q + 1) f g) s =
      TopoAtlas.Cohomology.General.cupOne (p + 1) (q + 1) (TopoAtlas.Cohomology.General.delta f) g s -
            (-1) ^ p * TopoAtlas.Cohomology.General.cupOne p (q + 2) f (TopoAtlas.Cohomology.General.delta g) s +
          (-1) ^ p * TopoAtlas.Cohomology.General.cup p f g s -
        (-1) ^ p * (-1) ^ (p * (q + 1)) * TopoAtlas.Cohomology.General.cup (q + 1) g f s
```

**传递公理：** `Classical.choice`, `Quot.sound`, `propext`。

**源码 SHA-256：** `7ee96991c2ca5de206df4d873e51fd2d345b246c47c8c099f538e9c9c056cfae`。

### 8. `TopoAtlas.Cohomology.General.cup_respects_cohomology`

**Core arbitrary-degree descent:** cup is independent of both representatives.

**类型与来源：** `theorem` · `project-new` · 知识条目的一种明确模型或特例。

**源码：** `TopoAtlas/Cohomology/GeneralCohomology.lean`，声明起始行 182。

**对应知识条目：** `COH-004`, `COH-005`, `COH-006`。

**实际范围：** 对子列表封闭的严格有序复形，所有自然次数。循环和边界只在实际单形及正确长度上比较；原像空列表值为0，保证普通H⁰而非约化H⁰。未比较到一般奇异上同调。

```lean
∀ {V : Type u_1} {R : Type u_2} [inst : LinearOrder V] [inst_1 : CommRing R]
  (K : TopoAtlas.Cohomology.General.OrderedComplex V) (p q : ℕ) {a a' : TopoAtlas.Cohomology.General.Cycle K p}
  {b b' : TopoAtlas.Cohomology.General.Cycle K q},
  TopoAtlas.Cohomology.General.Related K p a a' →
    TopoAtlas.Cohomology.General.Related K q b b' →
      TopoAtlas.Cohomology.General.Related K (p + q) (TopoAtlas.Cohomology.General.cupCycle K p q a b)
        (TopoAtlas.Cohomology.General.cupCycle K p q a' b')
```

**传递公理：** `Classical.choice`, `Quot.sound`, `propext`。

**源码 SHA-256：** `4c3385fe94a34247fd403c52eb0284ba50e6a6af4af6b376582d2e297d2ad4b3`。

### 9. `TopoAtlas.Cohomology.General.h0_class_eq_iff`

**Ordinary H⁰ check:** classes are equal exactly when their values at vertices agree.

**类型与来源：** `theorem` · `project-new` · 知识条目的一种明确模型或特例。

**源码：** `TopoAtlas/Cohomology/GeneralCohomology.lean`，声明起始行 214。

**对应知识条目：** `COH-004`, `COH-005`, `COH-006`。

**实际范围：** 对子列表封闭的严格有序复形，所有自然次数。循环和边界只在实际单形及正确长度上比较；原像空列表值为0，保证普通H⁰而非约化H⁰。未比较到一般奇异上同调。

```lean
∀ {V : Type u_1} {R : Type u_2} [inst : LinearOrder V] [inst_1 : CommRing R]
  (K : TopoAtlas.Cohomology.General.OrderedComplex V) (a b : TopoAtlas.Cohomology.General.Cycle K 0),
  ⟦a⟧ = ⟦b⟧ ↔ ∀ (x : V), K.simplex [x] → ↑a [x] = ↑b [x]
```

**传递公理：** `Classical.choice`, `Quot.sound`, `propext`。

**源码 SHA-256：** `4c3385fe94a34247fd403c52eb0284ba50e6a6af4af6b376582d2e297d2ad4b3`。

### 10. `TopoAtlas.Cohomology.General.leibniz`

**Core arbitrary-degree identity:** the actual AW formula satisfies signed Leibniz. The list length bound ensures both required front faces exist.

**类型与来源：** `theorem` · `project-new` · 知识条目的一种明确模型或特例。

**源码：** `TopoAtlas/Cohomology/GeneralCup.lean`，声明起始行 110。

**对应知识条目：** `COH-004`, `COH-005`, `COH-007`。

**实际范围：** 任意交换环上的真实列表余链；δ证明等于带符号删顶点求和，并证明δ²=0、任意p的Leibniz及任意次数结合律。Leibniz明确要求所需前面存在的长度条件。

```lean
∀ {V : Type u_1} {R : Type u_2} [inst : CommRing R] (p : ℕ) (f g : TopoAtlas.Cohomology.General.RawCochain V R)
  (s : List V),
  p + 2 ≤ s.length →
    TopoAtlas.Cohomology.General.delta (TopoAtlas.Cohomology.General.cup p f g) s =
      TopoAtlas.Cohomology.General.cup (p + 1) (TopoAtlas.Cohomology.General.delta f) g s +
        (-1) ^ p * TopoAtlas.Cohomology.General.cup p f (TopoAtlas.Cohomology.General.delta g) s
```

**传递公理：** `Classical.choice`, `Quot.sound`, `propext`。

**源码 SHA-256：** `6f6aebbdf806815defd3073292034a8496da9d895035490ba99202a3618a4678`。

### 11. `TopoAtlas.Cohomology.General.supportedQuotientEquiv`

The supported setoid quotient agrees linearly with the usual submodule quotient.

**类型与来源：** `definition` · `project-new` · 知识条目的一种明确模型或特例。

**源码：** `TopoAtlas/Cohomology/GeneralModule.lean`，声明起始行 127。

**对应知识条目：** `COH-001`, `COH-004`, `COH-006`, `COH-007`。

**实际范围：** 同一实际支持循环商，沿已有加法和数乘构造AddCommGroup/Module R实例，杯积是真实双线性映射。显式边界子模等于商投影核，并与标准子模商线性等价；保留普通H⁰。

```lean
{V : Type u_1} →
  {R : Type u_3} →
    [inst : LinearOrder V] →
      [inst_1 : CommRing R] →
        (K : TopoAtlas.Cohomology.General.OrderedComplex V) →
          (n : ℕ) →
            (TopoAtlas.Cohomology.General.Cycle K n ⧸ TopoAtlas.Cohomology.General.boundarySubmodule K n) ≃ₗ[R]
              TopoAtlas.Cohomology.General.H K n
```

**传递公理：** `Classical.choice`, `Quot.sound`, `propext`。

**源码 SHA-256：** `7d90f67841651647333b7097de4a03ae31710bef6874d1f30a4d7a2cfc761f54`。

### 12. `TopoAtlas.Cohomology.General.cupBilinear`

The ordinary cup product, bundled as an actual bilinear map in all degrees.

**类型与来源：** `definition` · `project-new` · 知识条目的一种明确模型或特例。

**源码：** `TopoAtlas/Cohomology/GeneralModule.lean`，声明起始行 133。

**对应知识条目：** `COH-001`, `COH-004`, `COH-006`, `COH-007`。

**实际范围：** 同一实际支持循环商，沿已有加法和数乘构造AddCommGroup/Module R实例，杯积是真实双线性映射。显式边界子模等于商投影核，并与标准子模商线性等价；保留普通H⁰。

```lean
{V : Type u_1} →
  {R : Type u_3} →
    [inst : LinearOrder V] →
      [inst_1 : CommRing R] →
        (K : TopoAtlas.Cohomology.General.OrderedComplex V) →
          (p q : ℕ) →
            TopoAtlas.Cohomology.General.H K p →ₗ[R]
              TopoAtlas.Cohomology.General.H K q →ₗ[R] TopoAtlas.Cohomology.General.H K (p + q)
```

**传递公理：** `Classical.choice`, `Quot.sound`, `propext`。

**源码 SHA-256：** `7d90f67841651647333b7097de4a03ae31710bef6874d1f30a4d7a2cfc761f54`。

### 13. `TopoAtlas.Cohomology.General.ComplexMap.cup_naturality`

**Arbitrary-degree naturality:** ordered simplicial pullback preserves cup.

**类型与来源：** `theorem` · `project-new` · 知识条目的一种明确模型或特例。

**源码：** `TopoAtlas/Cohomology/GeneralNaturality.lean`，声明起始行 74。

**对应知识条目：** `COH-003`, `COH-004`, `COH-006`。

**实际范围：** 顶点映射必须将每个实际严格有序单形列表送为实际严格有序单形，因此不允许折叠同一单形中的顶点。此限制下证明所有次数杯积自然性；未宣称任意连续映射版本。

```lean
∀ {V : Type u_1} {W : Type u_2} {R : Type u_4} [inst : CommRing R] [inst_1 : LinearOrder V] [inst_2 : LinearOrder W]
  {K : TopoAtlas.Cohomology.General.OrderedComplex V} {L : TopoAtlas.Cohomology.General.OrderedComplex W}
  (f : TopoAtlas.Cohomology.General.ComplexMap K L) (p q : ℕ) (a : TopoAtlas.Cohomology.General.H L p)
  (b : TopoAtlas.Cohomology.General.H L q),
  f.pullback (p + q) (TopoAtlas.Cohomology.General.cupClass L p q a b) =
    TopoAtlas.Cohomology.General.cupClass K p q (f.pullback p a) (f.pullback q b)
```

**传递公理：** `Classical.choice`, `Quot.sound`, `propext`。

**源码 SHA-256：** `53dcf992ef8b1ef3367988e11ea8c8fbf77911b154fd1aba6b2176eb62be5493`。

### 14. `TopoAtlas.Cohomology.General.cupClass_associative`

**Arbitrary-degree associativity on actual cohomology classes.**

**类型与来源：** `theorem` · `project-new` · 知识条目的一种明确模型或特例。

**源码：** `TopoAtlas/Cohomology/GeneralOperations.lean`，声明起始行 119。

**对应知识条目：** `COH-004`, `COH-006`, `COH-007`。

**实际范围：** 同一实际有序复形的各次循环商，所有自然次数；已构造加法/数乘/次数重标并证明全次数杯积双线性、结合律、单位。未打包为单个分次直和环类型类。

```lean
∀ {V : Type u_1} {R : Type u_2} [inst : LinearOrder V] [inst_1 : CommRing R]
  (K : TopoAtlas.Cohomology.General.OrderedComplex V) (p q r : ℕ) (a : TopoAtlas.Cohomology.General.H K p)
  (b : TopoAtlas.Cohomology.General.H K q) (c : TopoAtlas.Cohomology.General.H K r),
  TopoAtlas.Cohomology.General.reindex K ⋯
      (TopoAtlas.Cohomology.General.cupClass K (p + q) r (TopoAtlas.Cohomology.General.cupClass K p q a b) c) =
    TopoAtlas.Cohomology.General.cupClass K p (q + r) a (TopoAtlas.Cohomology.General.cupClass K q r b c)
```

**传递公理：** `Classical.choice`, `Quot.sound`, `propext`。

**源码 SHA-256：** `68bbfa88264a62f4eb9a2f1f9414693d2b50e5c0d5d4f0f874854bd300fe9e6d`。

### 15. `TopoAtlas.Cohomology.General.cupClass_graded_commutative`

**Core graded-ring theorem:** all actual cohomology degrees satisfy the graded sign law. The proof uses an explicitly constructed cup-one boundary and separate ordinary H⁰ cases.

**类型与来源：** `theorem` · `project-new` · 知识条目的一种明确模型或特例。

**源码：** `TopoAtlas/Cohomology/GradedCommutativity.lean`，声明起始行 115。

**对应知识条目：** `COH-007`, `COH-008`。

**实际范围：** 实际严格有序复形，所有自然次数p、q。利用显式cup₁及实际子面闭性给出分次交换的原像，并单独处理普通H⁰。不是将交换律作为假设。

```lean
∀ {V : Type u_1} {R : Type u_2} [inst : CommRing R] [inst_1 : LinearOrder V]
  (K : TopoAtlas.Cohomology.General.OrderedComplex V) (p q : ℕ) (a : TopoAtlas.Cohomology.General.H K p)
  (b : TopoAtlas.Cohomology.General.H K q),
  TopoAtlas.Cohomology.General.cupClass K p q a b =
    TopoAtlas.Cohomology.General.reindex K ⋯
      (TopoAtlas.Cohomology.General.smulClass K (q + p) ((-1) ^ (p * q))
        (TopoAtlas.Cohomology.General.cupClass K q p b a))
```

**传递公理：** `Classical.choice`, `Quot.sound`, `propext`。

**源码 SHA-256：** `109433b612bc8290d847e859a2cf1b869aa0e72ddfa327c80f98555dcc9ce2de`。

### 16. `TopoAtlas.Cohomology.Comparison.cup_comparison`

**Cup comparison:** general AW descends to precisely the earlier (1,1) quotient product.

**类型与来源：** `theorem` · `project-new` · 知识条目的一种明确模型或特例。

**源码：** `TopoAtlas/Cohomology/LowDegreeComparison.lean`，声明起始行 223。

**对应知识条目：** `COH-004`, `COH-006`。

**实际范围：** 任意实际有序复形及其三骨架；构造一般列表模型与LowDegree在H¹、H²的双向逆，并证明(1,1)杯积相容。这是两种单纯余链表示之间的比较。

```lean
∀ {V : Type u_1} {R : Type u_2} [inst : LinearOrder V] [inst_1 : CommRing R]
  (K : TopoAtlas.Cohomology.General.OrderedComplex V) (a b : TopoAtlas.Cohomology.General.H K 1),
  TopoAtlas.Cohomology.Comparison.readH2 K (TopoAtlas.Cohomology.General.cupClass K 1 1 a b) =
    TopoAtlas.Cohomology.LowDegree.cupClass (TopoAtlas.Cohomology.Comparison.lowSkeleton K)
      (TopoAtlas.Cohomology.Comparison.readH1 K a) (TopoAtlas.Cohomology.Comparison.readH1 K b)
```

**传递公理：** `Classical.choice`, `Quot.sound`, `propext`。

**源码 SHA-256：** `88cd8457a12b74eb0cb65b52a0e57de49fe3bda8aa48b50ddcac1267937acec2`。

### 17. `TopoAtlas.Cohomology.LowDegree.leibniz11`

**Core chain-level identity:** signed Leibniz in bidegree `(1,1)`.

**类型与来源：** `theorem` · `project-new` · 知识条目的一种明确模型或特例。

**源码：** `TopoAtlas/Cohomology/LowDegreeCup.lean`，声明起始行 80。

**对应知识条目：** `COH-004`, `COH-005`, `COH-006`。

**实际范围：** 任意交换环和满足面闭合的有序三骨架；余链只在实际单形上比较。已构造(1,1)次杯积，尚非任意双次数全上同调环。

```lean
∀ {V : Type u_1} {R : Type u_2} [inst : CommRing R] (a b : TopoAtlas.Cohomology.LowDegree.C1 V R),
  TopoAtlas.Cohomology.LowDegree.delta2 (TopoAtlas.Cohomology.LowDegree.cup11 a b) =
    TopoAtlas.Cohomology.LowDegree.cup21 (TopoAtlas.Cohomology.LowDegree.delta1 a) b -
      TopoAtlas.Cohomology.LowDegree.cup12 a (TopoAtlas.Cohomology.LowDegree.delta1 b)
```

**传递公理：** `Quot.sound`, `propext`。

**源码 SHA-256：** `de3263ed4bbbb1f40d2adcc7c985de21d0433c59c01d072a755f7a13cd86e3cd`。

### 18. `TopoAtlas.Cohomology.LowDegree.cup_respects_cohomology`

**Core theorem:** the `(1,1)` cup product is independent of both cycle representatives. The bounding cochain is exhibited explicitly: `f ∪ b − a' ∪ g`.

**类型与来源：** `theorem` · `project-new` · 知识条目的一种明确模型或特例。

**源码：** `TopoAtlas/Cohomology/LowDegreeCup.lean`，声明起始行 204。

**对应知识条目：** `COH-004`, `COH-005`, `COH-006`。

**实际范围：** 任意交换环和满足面闭合的有序三骨架；余链只在实际单形上比较。已构造(1,1)次杯积，尚非任意双次数全上同调环。

```lean
∀ {V : Type u_1} {R : Type u_2} [inst : CommRing R] [inst_1 : LinearOrder V]
  (K : TopoAtlas.Cohomology.LowDegree.ThreeSkeleton V) {a a' b b' : TopoAtlas.Cohomology.LowDegree.Cycle1 K},
  TopoAtlas.Cohomology.LowDegree.Related1 K a a' →
    TopoAtlas.Cohomology.LowDegree.Related1 K b b' →
      TopoAtlas.Cohomology.LowDegree.Related2 K (TopoAtlas.Cohomology.LowDegree.cupCycle K a b)
        (TopoAtlas.Cohomology.LowDegree.cupCycle K a' b')
```

**传递公理：** `Classical.choice`, `Quot.sound`, `propext`。

**源码 SHA-256：** `de3263ed4bbbb1f40d2adcc7c985de21d0433c59c01d072a755f7a13cd86e3cd`。

### 19. `TopoAtlas.Cohomology.TorusExample.h1Equiv`

**Core finite-model theorem:** first cohomology is exactly two mod-two coordinates.

**类型与来源：** `definition` · `project-new` · 知识条目的一种明确模型或特例。

**源码：** `TopoAtlas/Cohomology/TorusCohomology.lean`，声明起始行 82。

**对应知识条目：** `COH-006`, `DUA-010`, `COH-017`。

**实际范围：** 同一有限复形的实际H¹/H²循环商。显式构造H¹≃F₂²、H²≃F₂并证明与加法/数乘相容。未隐含奇异比较同构。

```lean
TopoAtlas.Cohomology.LowDegree.H1 TopoAtlas.Cohomology.TorusExample.complex ≃ ZMod 2 × ZMod 2
```

**传递公理：** `Classical.choice`, `Quot.sound`, `propext`。

**源码 SHA-256：** `027adb64e28b5e7c08f8c9d14db49afc583786041342f9dbbc3f77a676ef1145`。

### 20. `TopoAtlas.Cohomology.TorusExample.h2Equiv`

**Core finite-model theorem:** second cohomology has exactly one mod-two coordinate.

**类型与来源：** `definition` · `project-new` · 知识条目的一种明确模型或特例。

**源码：** `TopoAtlas/Cohomology/TorusCohomology.lean`，声明起始行 152。

**对应知识条目：** `COH-006`, `DUA-010`, `COH-017`。

**实际范围：** 同一有限复形的实际H¹/H²循环商。显式构造H¹≃F₂²、H²≃F₂并证明与加法/数乘相容。未隐含奇异比较同构。

```lean
TopoAtlas.Cohomology.LowDegree.H2 TopoAtlas.Cohomology.TorusExample.complex ≃ ZMod 2
```

**传递公理：** `Classical.choice`, `Quot.sound`, `propext`。

**源码 SHA-256：** `027adb64e28b5e7c08f8c9d14db49afc583786041342f9dbbc3f77a676ef1145`。

### 21. `TopoAtlas.Cohomology.TorusExample.cupPairing_nondegenerate`

**Core finite-model duality:** every class annihilating all other classes is zero.

**类型与来源：** `theorem` · `project-new` · 知识条目的一种明确模型或特例。

**源码：** `TopoAtlas/Cohomology/TorusDuality.lean`，声明起始行 71。

**对应知识条目：** `COH-004`, `DUA-010`, `COH-017`。

**实际范围：** 同一有限复形的真实杯积迹配对。非退化性由商空间分类推出，未预设；不是一般流形Poincaré对偶。

```lean
∀ (a : TopoAtlas.Cohomology.LowDegree.H1 TopoAtlas.Cohomology.TorusExample.complex),
  (∀ (b : TopoAtlas.Cohomology.LowDegree.H1 TopoAtlas.Cohomology.TorusExample.complex),
      TopoAtlas.Cohomology.TorusExample.cupPairing a b = 0) →
    a = TopoAtlas.Cohomology.TorusExample.zeroClass1
```

**传递公理：** `Classical.choice`, `Quot.sound`, `propext`。

**源码 SHA-256：** `2967cc0677f8097e22c236fbdec7eeece40ab4b1c34c7daeca596fd58eac5449`。

### 22. `TopoAtlas.Cohomology.TorusExample.alpha_cup_beta_generator`

The product of the two coordinate generators is the generator of H².

**类型与来源：** `theorem` · `project-new` · 知识条目的一种明确模型或特例。

**源码：** `TopoAtlas/Cohomology/TorusDuality.lean`，声明起始行 116。

**对应知识条目：** `COH-004`, `DUA-010`, `COH-017`。

**实际范围：** 同一有限复形的真实杯积迹配对。非退化性由商空间分类推出，未预设；不是一般流形Poincaré对偶。

```lean
TopoAtlas.Cohomology.LowDegree.cupClass TopoAtlas.Cohomology.TorusExample.complex
    ⟦TopoAtlas.Cohomology.TorusExample.alpha⟧ ⟦TopoAtlas.Cohomology.TorusExample.beta⟧ =
  ⟦TopoAtlas.Cohomology.TorusExample.fundamentalDual⟧
```

**传递公理：** `Classical.choice`, `Quot.sound`, `propext`。

**源码 SHA-256：** `2967cc0677f8097e22c236fbdec7eeece40ab4b1c34c7daeca596fd58eac5449`。

### 23. `TopoAtlas.Cohomology.TorusBridge.general_cup_coordinates`

**Unified finite result:** the general AW product has the verified symplectic coordinate formula.

**类型与来源：** `theorem` · `project-new` · 知识条目的一种明确模型或特例。

**源码：** `TopoAtlas/Cohomology/TorusGeneralBridge.lean`，声明起始行 136。

**对应知识条目：** `COH-017`, `DUA-010`。

**实际范围：** 由18面所有子列表生成实际一般有序复形；证明其三骨架与已计算9顶点复形相等，组合H¹/H²等价并证明一般AW给出相同杯积坐标式。未加入几何同胚或奇异比较。

```lean
∀ (a b : TopoAtlas.Cohomology.General.H TopoAtlas.Cohomology.TorusBridge.orderedComplex 1),
  TopoAtlas.Cohomology.TorusBridge.generalH2Equiv
      (TopoAtlas.Cohomology.General.cupClass TopoAtlas.Cohomology.TorusBridge.orderedComplex 1 1 a b) =
    (TopoAtlas.Cohomology.TorusBridge.generalH1Equiv a).1 * (TopoAtlas.Cohomology.TorusBridge.generalH1Equiv b).2 +
      (TopoAtlas.Cohomology.TorusBridge.generalH1Equiv a).2 * (TopoAtlas.Cohomology.TorusBridge.generalH1Equiv b).1
```

**传递公理：** `Classical.choice`, `Quot.sound`, `propext`。

**源码 SHA-256：** `8edde0f2f2f7e0c455e35df0318e1f47cb97e9cc7329c75a1a92c8c183fb1479`。

### 24. `TopoAtlas.Cohomology.TorusBridge.generalH0LinearEquiv`

**Ordinary H⁰ classification:** the finite complex is connected and H⁰ is the coefficient ring.

**类型与来源：** `definition` · `project-new` · 知识条目的一种明确模型或特例。

**源码：** `TopoAtlas/Cohomology/TorusLinear.lean`，声明起始行 160。

**对应知识条目：** `COH-017`, `DUA-010`。

**实际范围：** 同一9顶点有序复形的完整各次模分类：任意交换环上H⁰≃R且n≥3消失；F₂系数下H¹≃ₗF₂²、H²≃ₗF₂。使用实际商运算，无几何同胚或奇异比较声明。

```lean
{R : Type u_1} →
  [inst : CommRing R] → TopoAtlas.Cohomology.General.H TopoAtlas.Cohomology.TorusBridge.orderedComplex 0 ≃ₗ[R] R
```

**传递公理：** `Classical.choice`, `Quot.sound`, `propext`。

**源码 SHA-256：** `2ae31024f29cb0c988fe2bf2128e5320e4adb6c225efc129d1e3cabafe86deb0`。

### 25. `TopoAtlas.Cohomology.TorusBridge.higher_class_eq_zero`

**All higher groups vanish:** degree n≥3 has only the zero cohomology class.

**类型与来源：** `theorem` · `project-new` · 知识条目的一种明确模型或特例。

**源码：** `TopoAtlas/Cohomology/TorusLinear.lean`，声明起始行 184。

**对应知识条目：** `COH-017`, `DUA-010`。

**实际范围：** 同一9顶点有序复形的完整各次模分类：任意交换环上H⁰≃R且n≥3消失；F₂系数下H¹≃ₗF₂²、H²≃ₗF₂。使用实际商运算，无几何同胚或奇异比较声明。

```lean
∀ {R : Type u_1} [inst : CommRing R] (n : ℕ),
  3 ≤ n → ∀ (a : TopoAtlas.Cohomology.General.H TopoAtlas.Cohomology.TorusBridge.orderedComplex n), a = 0
```

**传递公理：** `Classical.choice`, `Quot.sound`, `propext`。

**源码 SHA-256：** `2ae31024f29cb0c988fe2bf2128e5320e4adb6c225efc129d1e3cabafe86deb0`。

### 26. `TopoAtlas.Cohomology.TorusBridge.finiteCupDuality`

**Perfect finite cup duality:** H¹ of this actual complex is linearly isomorphic to its dual.

**类型与来源：** `definition` · `project-new` · 知识条目的一种明确模型或特例。

**源码：** `TopoAtlas/Cohomology/TorusPerfectPairing.lean`，声明起始行 72。

**对应知识条目：** `COH-017`, `DUA-010`。

**实际范围：** 同一有限复形F₂系数的真实一般杯积和面迹。通过显式构造任意线性泛函的杯积对偶类，证明H¹到其线性对偶的双射；不是预设完美配对或一般流形对偶。

```lean
TopoAtlas.Cohomology.General.H TopoAtlas.Cohomology.TorusBridge.orderedComplex 1 ≃ₗ[ZMod 2]
  Module.Dual (ZMod 2) (TopoAtlas.Cohomology.General.H TopoAtlas.Cohomology.TorusBridge.orderedComplex 1)
```

**传递公理：** `Classical.choice`, `Quot.sound`, `propext`。

**源码 SHA-256：** `584d43d8c0ff1feb1d6421a3655f3a0ccb6d419939f33a598559e7bae321c74a`。

### 27. `TopoAtlas.Duality.intersection_nondegenerate`

**Core linear-algebra theorem:** the intersection form has zero left radical.

**类型与来源：** `theorem` · `project-new` · 一般数学结论的一部分。

**源码：** `TopoAtlas/Duality/IntersectionForm.lean`，声明起始行 115。

**对应知识条目：** `DUA-009`。

**实际范围：** 任意交换环上的有限自由辛坐标模；直接证明配对非退化。该自由模与一般曲面同调的几何识别是独立任务。

```lean
∀ {R : Type u_1} {ι : Type u_2} [inst : CommRing R] [inst_1 : Fintype ι] [DecidableEq ι] (a : ι → R × R),
  (∀ (b : ι → R × R), TopoAtlas.Duality.intersection a b = 0) → a = 0
```

**传递公理：** `Classical.choice`, `Quot.sound`, `propext`。

**源码 SHA-256：** `71435eeab23433b098e68c7e89543f3128abbad08553262e981483f30f4f8401`。

### 28. `TopoAtlas.Examples.mobius_class_nontrivial`

The finite transition cocycle cannot be trivialized by changing local frames.

**类型与来源：** `theorem` · `project-new` · 知识条目的一种明确模型或特例。

**源码：** `TopoAtlas/Examples.lean`，声明起始行 32。

**对应知识条目：** `CHR-005`, `HOM-001`。

**实际范围：** 明确的有限F₂转移数据、零微分和零链复形例子。每个例子的完整参数以实际Lean陈述为准。

```lean
TopoAtlas.CechOne.classOf TopoAtlas.Examples.mobiusTransition ≠ TopoAtlas.CechOne.classOf TopoAtlas.CechOne.zero
```

**传递公理：** `Classical.choice`, `Quot.sound`, `propext`。

**源码 SHA-256：** `4ed03dbe8d5e0a82b48766823c0a878a6a225a2aab26a457ead3f31433cad0a2`。

### 29. `TopoAtlas.ThreeTerm.exact_iff_homology_eq_zero`

A proof-friendly characterization of exactness.

**类型与来源：** `theorem` · `project-new` · 所列对象与映射内容精确覆盖。

**源码：** `TopoAtlas/Foundations/ChainComplex.lean`，声明起始行 122。

**对应知识条目：** `FND-001`, `FND-004`, `FND-009`, `HOM-001`。

**实际范围：** 任意环上的三项模链复形；d₁∘d₂=0是链复形定义条件。同调由实际核、像及商模构造，未自动识别为奇异链复形。

```lean
∀ {R : Type u} [inst : Ring R] {C₂ : Type v} {C₁ : Type w} {C₀ : Type x} [inst_1 : AddCommGroup C₂]
  [inst_2 : _root_.Module R C₂] [inst_3 : AddCommGroup C₁] [inst_4 : _root_.Module R C₁] [inst_5 : AddCommGroup C₀]
  [inst_6 : _root_.Module R C₀] (C : TopoAtlas.ThreeTerm R C₂ C₁ C₀),
  C.boundaries = C.cycles ↔ ∀ (q : C.Homology), q = 0
```

**传递公理：** `Classical.choice`, `Quot.sound`, `propext`。

**源码 SHA-256：** `c4a4840cdfba31456aa48c952f859215fcc39e1dc72a26e1162474f447639ad2`。

### 30. `TopoAtlas.ThreeTerm.ChainMap.homotopic_induce_same_map`

**Core theorem:** chain-homotopic maps induce equal middle homology maps.

**类型与来源：** `theorem` · `project-new` · 所列对象与映射内容精确覆盖。

**源码：** `TopoAtlas/Homology/InducedMaps.lean`，声明起始行 123。

**对应知识条目：** `FND-002`, `FND-003`, `HOM-002`, `HOM-003`。

**实际范围：** 三项模链复形之间的链映射；同伦结论明确要求中间次数的链同伦方程。未构造连续同伦的奇异棱柱算子。

```lean
∀ {R : Type u_1} [inst : Ring R] {C₂ : Type u_2} {C₁ : Type u_3} {C₀ : Type u_4} {D₂ : Type u_5} {D₁ : Type u_6}
  {D₀ : Type u_7} [inst_1 : AddCommGroup C₂] [inst_2 : _root_.Module R C₂] [inst_3 : AddCommGroup C₁]
  [inst_4 : _root_.Module R C₁] [inst_5 : AddCommGroup C₀] [inst_6 : _root_.Module R C₀] [inst_7 : AddCommGroup D₂]
  [inst_8 : _root_.Module R D₂] [inst_9 : AddCommGroup D₁] [inst_10 : _root_.Module R D₁] [inst_11 : AddCommGroup D₀]
  [inst_12 : _root_.Module R D₀] {C : TopoAtlas.ThreeTerm R C₂ C₁ C₀} {D : TopoAtlas.ThreeTerm R D₂ D₁ D₀}
  (f g : C.ChainMap D) (h₀ : C₀ →ₗ[R] D₁) (h₁ : C₁ →ₗ[R] D₂),
  (∀ (x : C₁), f.f₁ x - g.f₁ x = D.d₂ (h₁ x) + h₀ (C.d₁ x)) → f.homologyMap = g.homologyMap
```

**传递公理：** `Classical.choice`, `Quot.sound`, `propext`。

**源码 SHA-256：** `81321f1e27d4b7ec73ecc8daf3369142c510768190b78b1fa484dcc7e0908889`。

### 31. `TopoAtlas.SingularDiscrete.finiteDiscreteH0Equiv`

For a finite discrete space, actual H₀ is the finite coordinate module.

**类型与来源：** `definition` · `mathlib-reuse` · 知识条目的一种明确模型或特例。

**源码：** `TopoAtlas/Homology/SingularDiscrete.lean`，声明起始行 56。

**对应知识条目：** `HOM-004`, `HOM-006`。

**实际范围：** 实际mathlib奇异同调函子，系数为ModuleCat R中的R。空间全不连通；正次数要求n≠0。H₀有限坐标另要求Fintype。

```lean
(R : Type u) →
  [inst : Ring R] →
    (ι : Type u) →
      [Fintype ι] →
        ↑(TopoAtlas.SingularDiscrete.singularModule R 0 (TopoAtlas.SingularDiscrete.discreteSpace ι)) ≃ₗ[R] ι → R
```

**传递公理：** `Classical.choice`, `Quot.sound`, `propext`。

**源码 SHA-256：** `4615396afc41ab2ac4194d7f6bf4e56df88ac1a6227cda5a29cd9ac5e0c12257`。

### 32. `TopoAtlas.SingularDiscrete.pointH0Iso`

The degree-zero singular homology of a point is isomorphic to its coefficient module.

**类型与来源：** `definition` · `mathlib-reuse` · 知识条目的一种明确模型或特例。

**源码：** `TopoAtlas/Homology/SingularDiscrete.lean`，声明起始行 63。

**对应知识条目：** `HOM-004`, `HOM-006`。

**实际范围：** 实际mathlib奇异同调函子，系数为ModuleCat R中的R。空间全不连通；正次数要求n≠0。H₀有限坐标另要求Fintype。

```lean
(R : Type u) →
  [inst : Ring R] →
    TopoAtlas.SingularDiscrete.singularModule R 0 (TopoAtlas.SingularDiscrete.discreteSpace PUnit.{u + 1}) ≅
      ModuleCat.of R R
```

**传递公理：** `Classical.choice`, `Quot.sound`, `propext`。

**源码 SHA-256：** `4615396afc41ab2ac4194d7f6bf4e56df88ac1a6227cda5a29cd9ac5e0c12257`。

### 33. `TopoAtlas.Homotopy.DoubleComposition.horizontal_commutative`

**Core theorem:** the common operation is commutative.

**类型与来源：** `theorem` · `project-new` · 所列对象与映射内容精确覆盖。

**源码：** `TopoAtlas/Homotopy/EckmannHilton.lean`，声明起始行 35。

**对应知识条目：** `HTP-010`。

**实际范围：** 抽象部分要求两种合成、共同单位及交换律。higher_homotopy_commutative单独复用mathlib的实际πₙ₊₂交换群实例。

```lean
∀ {A : Type u_1} (D : TopoAtlas.Homotopy.DoubleComposition A) (a b : A), D.horizontal a b = D.horizontal b a
```

**传递公理：** 空列表。

**源码 SHA-256：** `82eb85727035a04b15463dc2034fb1ca2941357bf265e068ca0040442f1a2ec6`。

### 34. `TopoAtlas.Homotopy.higher_homotopy_commutative`

Mathlib's verified commutativity of the `(n+2)`nd homotopy group. This theorem is a transparent reuse bridge, not an original project result.

**类型与来源：** `theorem` · `mathlib-reuse` · 所列对象与映射内容精确覆盖。

**源码：** `TopoAtlas/Homotopy/EckmannHilton.lean`，声明起始行 56。

**对应知识条目：** `HTP-011`。

**实际范围：** 抽象部分要求两种合成、共同单位及交换律。higher_homotopy_commutative单独复用mathlib的实际πₙ₊₂交换群实例。

```lean
∀ {X : Type u_1} [inst : TopologicalSpace X] (x : X) (n : ℕ) (a b : HomotopyGroup.Pi (n + 2) X x), a * b = b * a
```

**传递公理：** `Classical.choice`, `Quot.sound`, `propext`。

**源码 SHA-256：** `82eb85727035a04b15463dc2034fb1ca2941357bf265e068ca0040442f1a2ec6`。
