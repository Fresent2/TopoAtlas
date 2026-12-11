#!/usr/bin/env python3
"""Build the review inventory from explicitly authored declarations.

This scans declaration headings ONLY for inventory/source location. It does
not determine proof dependencies or assert verification. Those come solely
from Audit.lean's traversal of elaborated Lean expressions.
"""
from pathlib import Path
import re,json,sys
# Machine reports and redirected console output use UTF-8 on every platform.
for stream in (sys.stdout,sys.stderr):
 if hasattr(stream,'reconfigure'):stream.reconfigure(encoding='utf-8')
ROOT=Path(__file__).resolve().parents[1]
RULES={
 'Cohomology/GeneralModule':('cohomology',['COH-001','COH-004','COH-006','COH-007'],'special-case'),
 'Cohomology/TorusLinear':('cohomology',['COH-017','DUA-010'],'special-case'),
 'Cohomology/TorusPerfectPairing':('duality',['COH-017','DUA-010'],'special-case'),
 'Foundations/ChainComplex':('foundations',['FND-001','FND-004','FND-009','HOM-001'],'exact'),
 'Homology/InducedMaps':('homology',['FND-002','FND-003','HOM-002','HOM-003'],'exact'),
 'Homology/SingularDiscrete':('homology',['HOM-004','HOM-006'],'special-case'),
 'Cohomology/CupOne':('cohomology',['COH-004','COH-008','FND-012'],'special-case'),
 'Cohomology/GradedCommutativity':('cohomology',['COH-007','COH-008'],'special-case'),
 'Cohomology/TorusGeneralBridge':('cohomology',['COH-017','DUA-010'],'special-case'),
 'Cohomology/GeneralCup':('cohomology',['COH-004','COH-005','COH-007'],'special-case'),
 'Cohomology/GeneralCohomology':('cohomology',['COH-004','COH-005','COH-006'],'special-case'),
 'Cohomology/GeneralOperations':('cohomology',['COH-004','COH-006','COH-007'],'special-case'),
 'Cohomology/GeneralNaturality':('cohomology',['COH-003','COH-004','COH-006'],'special-case'),
 'Cohomology/LowDegreeComparison':('cohomology',['COH-004','COH-006'],'special-case'),
 'Cohomology/ProductDescent':('cohomology',['COH-005','COH-006','COH-007'],'conditional'),
 'Cohomology/LowDegreeCup':('cohomology',['COH-004','COH-005','COH-006'],'special-case'),
 'Cohomology/CupBilinearity':('cohomology',['COH-004','COH-006','COH-007'],'special-case'),
 'Cohomology/CupNaturality':('cohomology',['COH-003','COH-004','COH-006'],'special-case'),
 'Cohomology/TorusCertificates':('cohomology',['COH-006','DUA-010'],'special-case'),
 'Cohomology/TorusCohomology':('cohomology',['COH-006','DUA-010'],'special-case'),
 'Cohomology/TorusDuality':('duality',['COH-004','DUA-010'],'special-case'),
 'Cohomology/TorusCupExample':('cohomology',['COH-006','DUA-010'],'special-case'),
 'Homotopy/EckmannHilton':('homotopy',['HTP-010'],'exact'),
 'CharacteristicClasses/CechOne':('characteristic',['CHR-005'],'special-case'),
 'CharacteristicClasses/OrientationGauge':('characteristic',['CHR-005'],'exact'),
 'Duality/IntersectionForm':('duality',['DUA-009'],'partial'),
 'Examples':('examples',['CHR-005','HOM-001'],'special-case'),
}
SCOPES={
 'Cohomology/GeneralModule':'同一实际支持循环商，沿已有加法和数乘构造AddCommGroup/Module R实例，杯积是真实双线性映射。显式边界子模等于商投影核，并与标准子模商线性等价；保留普通H⁰。',
 'Cohomology/TorusLinear':'同一9顶点有序复形的完整各次模分类：任意交换环上H⁰≃R且n≥3消失；F₂系数下H¹≃ₗF₂²、H²≃ₗF₂。使用实际商运算，无几何同胚或奇异比较声明。',
 'Cohomology/TorusPerfectPairing':'同一有限复形F₂系数的真实一般杯积和面迹。通过显式构造任意线性泛函的杯积对偶类，证明H¹到其线性对偶的双射；不是预设完美配对或一般流形对偶。',
 'Foundations/ChainComplex':'任意环上的三项模链复形；d₁∘d₂=0是链复形定义条件。同调由实际核、像及商模构造，未自动识别为奇异链复形。',
 'Homology/InducedMaps':'三项模链复形之间的链映射；同伦结论明确要求中间次数的链同伦方程。未构造连续同伦的奇异棱柱算子。',
 'Homology/SingularDiscrete':'实际mathlib奇异同调函子，系数为ModuleCat R中的R。空间全不连通；正次数要求n≠0。H₀有限坐标另要求Fintype。',
 'Cohomology/CupOne':'任意交换环上的真实cup₁插入同伦。证明正第二次数的完整带符号同伦恒等式；p=0或第二次数0的cup₁定义为0，普通H⁰中心性由独立证明处理。',
 'Cohomology/GradedCommutativity':'实际严格有序复形，所有自然次数p、q。利用显式cup₁及实际子面闭性给出分次交换的原像，并单独处理普通H⁰。不是将交换律作为假设。',
 'Cohomology/TorusGeneralBridge':'由18面所有子列表生成实际一般有序复形；证明其三骨架与已计算9顶点复形相等，组合H¹/H²等价并证明一般AW给出相同杯积坐标式。未加入几何同胚或奇异比较。',
 'Cohomology/GeneralCup':'任意交换环上的真实列表余链；δ证明等于带符号删顶点求和，并证明δ²=0、任意p的Leibniz及任意次数结合律。Leibniz明确要求所需前面存在的长度条件。',
 'Cohomology/GeneralCohomology':'对子列表封闭的严格有序复形，所有自然次数。循环和边界只在实际单形及正确长度上比较；原像空列表值为0，保证普通H⁰而非约化H⁰。未比较到一般奇异上同调。',
 'Cohomology/GeneralOperations':'同一实际有序复形的各次循环商，所有自然次数；已构造加法/数乘/次数重标并证明全次数杯积双线性、结合律、单位。未打包为单个分次直和环类型类。',
 'Cohomology/GeneralNaturality':'顶点映射必须将每个实际严格有序单形列表送为实际严格有序单形，因此不允许折叠同一单形中的顶点。此限制下证明所有次数杯积自然性；未宣称任意连续映射版本。',
 'Cohomology/LowDegreeComparison':'任意实际有序复形及其三骨架；构造一般列表模型与LowDegree在H¹、H²的双向逆，并证明(1,1)杯积相容。这是两种单纯余链表示之间的比较。',
 'Cohomology/ProductDescent':'环上平方为零且满足无分次符号Leibniz法则的加法微分；这些是结构的显式假设，不能冒充一般整系数分次余链。',
 'Cohomology/LowDegreeCup':'任意交换环和满足面闭合的有序三骨架；余链只在实际单形上比较。已构造(1,1)次杯积，尚非任意双次数全上同调环。',
 'Cohomology/CupBilinearity':'同一有序三骨架上的H¹/H²循环商类型与已构造的加法、数乘；证明(1,1)杯积双线性和一次分次交换性。',
 'Cohomology/CupNaturality':'保持边、三角形及四面体的顶点映射。证明该有限维余链模型中的逆变自然性，不假设一般连续映射已转换为单纯映射。',
 'Cohomology/TorusCupExample':'明确列出的9顶点、27边、18面、无三维面的复形，系数F₂。几何实现与标准拓扑环面的同胚未形式化。',
 'Cohomology/TorusCertificates':'同一明确有限复形上的任意输入余链。外部程序仅给出候选系数；Lean核验生成树及双树原像恒等式。',
 'Cohomology/TorusCohomology':'同一有限复形的实际H¹/H²循环商。显式构造H¹≃F₂²、H²≃F₂并证明与加法/数乘相容。未隐含奇异比较同构。',
 'Cohomology/TorusDuality':'同一有限复形的真实杯积迹配对。非退化性由商空间分类推出，未预设；不是一般流形Poincaré对偶。',
 'Homotopy/EckmannHilton':'抽象部分要求两种合成、共同单位及交换律。higher_homotopy_commutative单独复用mathlib的实际πₙ₊₂交换群实例。',
 'CharacteristicClasses/CechOne':'任意交换群，完整一骨架及指定三角形集合；未填充的三角形保持缺失。覆盖和向量丛的几何比较未形式化。',
 'CharacteristicClasses/OrientationGauge':'任意有序三骨架，允许缺边和缺三角形；规范变换在实际H¹商上处理。符号转换专用于F₂→整数±1；几何向量丛桥梁未形式化。',
 'Duality/IntersectionForm':'任意交换环上的有限自由辛坐标模；直接证明配对非退化。该自由模与一般曲面同调的几何识别是独立任务。',
 'Examples':'明确的有限F₂转移数据、零微分和零链复形例子。每个例子的完整参数以实际Lean陈述为准。',
}
CORE={
 'TopoAtlas.Cohomology.General.supportedQuotientEquiv',
 'TopoAtlas.Cohomology.General.cupBilinear',
 'TopoAtlas.Cohomology.TorusBridge.generalH0LinearEquiv',
 'TopoAtlas.Cohomology.TorusBridge.higher_class_eq_zero',
 'TopoAtlas.Cohomology.TorusBridge.finiteCupDuality',
 'TopoAtlas.Cohomology.General.cupOne_homotopy',
 'TopoAtlas.Cohomology.General.cupClass_graded_commutative',
 'TopoAtlas.Cohomology.TorusBridge.general_cup_coordinates',
 'TopoAtlas.Cohomology.General.leibniz',
 'TopoAtlas.Cohomology.General.cup_respects_cohomology',
 'TopoAtlas.Cohomology.General.h0_class_eq_iff',
 'TopoAtlas.Cohomology.General.cupClass_associative',
 'TopoAtlas.Cohomology.General.ComplexMap.cup_naturality',
 'TopoAtlas.Cohomology.Comparison.cup_comparison',
 'TopoAtlas.ThreeTerm.ChainMap.homotopic_induce_same_map',
 'TopoAtlas.ThreeTerm.exact_iff_homology_eq_zero',
 'TopoAtlas.Cohomology.LowDegree.leibniz11',
 'TopoAtlas.Cohomology.LowDegree.cup_respects_cohomology',
 'TopoAtlas.Cohomology.LowDegree.cup_skew_commutative',
 'TopoAtlas.Cohomology.LowDegree.SkeletonMap.cup_naturality',
 'TopoAtlas.Cohomology.TorusExample.h1Equiv',
 'TopoAtlas.Cohomology.TorusExample.h2Equiv',
 'TopoAtlas.Cohomology.TorusExample.cupPairing_nondegenerate',
 'TopoAtlas.Cohomology.TorusExample.alpha_cup_beta_generator',
 'TopoAtlas.Homotopy.DoubleComposition.horizontal_commutative',
 'TopoAtlas.Homotopy.higher_homotopy_commutative',
 'TopoAtlas.CechOne.class_gauge_invariant',
 'TopoAtlas.Examples.mobius_class_nontrivial',
 'TopoAtlas.OrientationGauge.class_gauge_invariant',
 'TopoAtlas.OrientationGauge.transition_gauge',
 'TopoAtlas.OrientationGauge.class_zero_iff_positive_frames',
 'TopoAtlas.Duality.intersection_nondegenerate',
 'TopoAtlas.SingularDiscrete.finiteDiscreteH0Equiv',
 'TopoAtlas.SingularDiscrete.pointH0Iso',
}
RULES.update({
 'Compat/PrismIdentities':('homology',['HOM-005', 'HOM-023'],'partial'),
 'Compat/PrismCancellation':('homology',['HOM-005', 'HOM-023'],'partial'),
 'Homology/PrismGeometry':('homology',['HOM-005', 'HOM-023', 'FND-003'],'exact'),
 'Homology/SingularPrism':('homology',['HOM-004', 'HOM-005', 'HOM-019'],'special-case'),
 'Cohomology/GradedRing':('cohomology',['COH-004', 'COH-007', 'COH-019'],'exact'),
 'Cohomology/NormalizedPullback':('cohomology',['COH-003', 'COH-018', 'COH-020'],'special-case'),
 'Cohomology/DegenerateComparison':('cohomology',['COH-020', 'COH-001'],'equivalent'),
 'Homotopy/GeometricInterchange':('homotopy',['HTP-010', 'HTP-011', 'HTP-018'],'exact'),
 'CharacteristicClasses/MatrixOrientation':('characteristic',['CHR-002', 'CHR-005', 'CHR-017', 'CHR-018'],'special-case'),
 'CharacteristicClasses/OrientationCriterion':('characteristic',['CHR-005', 'CHR-017', 'CHR-018', 'CHR-019'],'special-case'),
 'Duality/SurfaceLinks':('duality',['DUA-008', 'DUA-015', 'COH-017'],'exact'),
 'Duality/PeriodicSurface':('duality',['DUA-015', 'DUA-017', 'COH-017'],'exact'),
 'Duality/FlagDuality':('duality',['DUA-006', 'DUA-007', 'DUA-016'],'special-case'),
 'Duality/BlockHomology':('duality',['DUA-005', 'DUA-008', 'DUA-016'],'special-case'),
})
SCOPES.update({
 'Compat/PrismIdentities':'单纯对象之间的组合棱柱数据及面与退化恒等式。复用 Fabian Odermatt 的后续 mathlib 实现。',
 'Compat/PrismCancellation':'在预加性范畴中把组合棱柱的交错和变成链同伦。固定库缺少这段消项，移植来源和许可见 THIRD-PARTY-NOTICES。',
 'Homology/PrismGeometry':'任意拓扑空间间的连续同伦，标准拓扑单形。系数对象所在的预加性范畴须有相应余幂与同调。全次数结论作用于 mathlib 的奇异同调函子。',
 'Homology/SingularPrism':'任意空间，直接构造零单形的连续棱柱，证明标准零次奇异同调映射相等。',
 'Cohomology/GradedRing':'交换环系数、对子列表封闭的严格有序单纯模型。有限支撑直和构成环；交换符号只对齐次元断言。',
 'Cohomology/NormalizedPullback':'允许折叠的单调顶点映射；每个非退化单形的像为支持单形或含重复顶点。正规化将退化项取零。',
 'Cohomology/DegenerateComparison':'实际严格复形的退化闭包，其正规化循环商与同一复形的有序余链上同调逐次等价。两方向均附代表元构造。',
 'Homotopy/GeometricInterchange':'带基点空间，至少两个立方坐标。在真实相对边界同伦类沿两坐标拼接，复用 mathlib 的代表元交换与同伦商。',
 'CharacteristicClasses/MatrixOrientation':'实可逆矩阵的行列式符号，有限秩；有序开覆盖，非空二重交连通，三重交满足转移方程。覆盖神经 H¹ 取 F₂。',
 'CharacteristicClasses/OrientationCriterion':'覆盖神经的取向类。逐图连续换标架比较要求图块连通；正转移等价判据要求可实现负行列式。三边未填面的秩一例子单列。',
 'Duality/SurfaceLinks':'指定九顶点18面模型：实际顶点链接、面的边和连通性，经穷举在内核验证。',
 'Duality/PeriodicSurface':'3×3 周期方格每格沿同向对角线剖分。定向基本链取整数；另列模二边界。几何实现与标准环面的同胚未进入本模型。',
 'Duality/FlagDuality':'有限二维关联数据上的模二重心标志链。每条边有两个端点和两个邻面，每个面角有两种细化；几何圆周链接在九点模型另证。',
 'Duality/BlockHomology':'重心标志链内实际对偶块的像子模。微分限制自标志边界，各次数链映射互逆，继而比较循环、边界和一维商。',
})
CORE.update(['TopoAtlas.PrismGeometry.simplicialPrism', 'TopoAtlas.PrismGeometry.chainHomotopy', 'TopoAtlas.PrismGeometry.singular_homotopy_invariance', 'TopoAtlas.PrismGeometry.homotopyEquivIso', 'TopoAtlas.PrismGeometry.contractible_higher', 'TopoAtlas.SingularPrism.homotopy_eq_H0', 'TopoAtlas.Cohomology.Total.gradedCupRing', 'TopoAtlas.Cohomology.Total.pure_graded_comm', 'TopoAtlas.Cohomology.Total.pullbackRing', 'TopoAtlas.Cohomology.Normalized.FoldMap.cup_naturality', 'TopoAtlas.Cohomology.Normalized.comparison', 'TopoAtlas.Homotopy.Geometry.interchange', 'TopoAtlas.Homotopy.Geometry.homotopy_mul_comm', 'TopoAtlas.MatrixOrientation.coverClass_positive_iff', 'TopoAtlas.MatrixOrientation.coverClass_change', 'TopoAtlas.MatrixOrientation.oddGluing_nonzero', 'TopoAtlas.SurfaceLinks.link_eq_hexagon', 'TopoAtlas.PeriodicSurface.periodic_iff', 'TopoAtlas.PeriodicSurface.oriented_cycle', 'TopoAtlas.PeriodicSurface.modTwo_fundamental_cycle', 'TopoAtlas.FlagDuality.Surface.boundary_dualTwo', 'TopoAtlas.FlagDuality.Surface.boundary_dualOne', 'TopoAtlas.FlagDuality.Surface.middleDuality'])
RULES['Duality/EndDegrees']=('duality',['DUA-008','DUA-015','DUA-016'],'special-case')
SCOPES['Duality/EndDegrees']='有限二维关联数据和由几何旗标给出的对偶块。在零次取真实核，在二次取真实余核；三种同构专门化至九顶点周期面表。'
CORE.update(['TopoAtlas.FlagDuality.Surface.zeroDuality','TopoAtlas.FlagDuality.Surface.topDuality','TopoAtlas.PeriodicSurface.gridDualities'])
RULES['CharacteristicClasses/BundleAtlas']=('characteristic',['CHR-001','CHR-002','CHR-004','CHR-018'],'special-case')
SCOPES['CharacteristicClasses/BundleAtlas']='mathlib 的真实 VectorBundleCore 实向量丛图册，以有限维坐标空间为纤维。对连通二重交取覆盖神经上的符号类；正标架判据要求有一根可反射的坐标轴。'
CORE.update(['TopoAtlas.MatrixOrientation.BundleAtlas.coverData','TopoAtlas.MatrixOrientation.BundleAtlas.vanishes_iff_positive_atlas'])
RULES.update({
 'Duality/CapWitnesses':('duality',['DUA-004','DUA-018'],'partial'),
 'Duality/GridCap':('duality',['DUA-004','DUA-008','DUA-017','DUA-018'],'special-case'),
 'Duality/CapDuality':('duality',['DUA-004','DUA-008','DUA-018'],'special-case'),
 'Duality/LastVertex':('duality',['DUA-006','DUA-016','DUA-018'],'special-case'),
})
SCOPES.update({
 'Duality/CapWitnesses':'指定九顶点实面表的二进制系数矩阵；这些只是线性代数的数据，使用这些数据的矩阵恒等式在 GridCap 中由内核另证。',
 'Duality/GridCap':'九顶点、27 边、18 面，系数 F₂。边界来自实际面表；帽积在每个面取前面、保留后面，并与十八面的基本循环配对。',
 'Duality/CapDuality':'同一有限闭组合曲面的普通模二链与余链；在实际一次循环模边界的商上，帽积诱导的映射有逆，双侧复合在链层同伦于恒等。',
 'Duality/LastVertex':'同一周期面表。每个重心取其单形的末顶点，把出现重复的旗标投影取零，三种对偶块的投影矩阵恰等于帽积矩阵。',
})
CORE.update(['TopoAtlas.GridCap.cap_from_faces','TopoAtlas.GridCap.cap_chain','TopoAtlas.GridCap.source_homotopy',
 'TopoAtlas.GridCap.target_homotopy','TopoAtlas.GridCap.capMiddleDuality','TopoAtlas.GridCap.last_vertex_dual_is_cap'])
RULES['Duality/CapEndpoints']=('duality',['DUA-004','DUA-016','DUA-018','DUA-021'],'special-case')
SCOPES['Duality/CapEndpoints']='在同一有限闭周期曲面的模二链上，帽积诱导零次核与二次余核同构，真实末顶点投影在中间商上的作用与帽积相容。'
RULES['Cohomology/NormalizedCup']=('cohomology',['COH-004','COH-020'],'special-case')
SCOPES['Cohomology/NormalizedCup']='取有序复形的退化闭包。前后面乘法在正规化循环商上定义；双向比较在所有双次数保持这一实际乘法。'
CORE.update(['TopoAtlas.GridCap.capZeroDuality','TopoAtlas.GridCap.capTopDuality','TopoAtlas.GridCap.block_then_last_is_cap',
 'TopoAtlas.Cohomology.Normalized.comparison_cup'])
RULES.update({
 'Duality/IntegralWitnesses':('duality',['DUA-017','DUA-023'],'partial'),
 'Duality/IntegralCap':('duality',['COH-010','DUA-018','DUA-021','DUA-023'],'special-case'),
 'Duality/IntegralFlags':('duality',['DUA-006','DUA-007','DUA-021','DUA-023'],'special-case'),
})
SCOPES.update({
 'Duality/IntegralWitnesses':'九点定向周期曲面的整数边界、正向帽积、逆与两侧链同伦的矩阵数据，运算关系在 IntegralCap 中独立检验。',
 'Duality/IntegralCap':'固定九点、27 边、18 张有符号面的普通整数单纯链。帽积由前面评价和后面保留定义；同伦逆经过整系数验证，适用于这个复形的三个实际同调商。',
 'Duality/IntegralFlags':'固定定向面表上的真实面旗标。带符号的重心对偶块由原胞腔的整数关联数确定，退化的末顶点像取零。',
})
CORE.update('TopoAtlas.IntegralCap.'+n for n in ['cap_from_faces','cap_chain','capMiddleDuality','capZeroDuality',
 'capTopDuality','winding_pairing','flag_cancellation','signed_last_vertex_is_cap'])
rows=[]
for path in sorted((ROOT/'lean/TopoAtlas').rglob('*.lean')):
 key=path.relative_to(ROOT/'lean/TopoAtlas').as_posix()[:-5]
 if key not in RULES: raise SystemExit(f'Lean mathematics module has no inventory scope: {key}')
 module,ids,coverage=RULES[key]
 scope=[]; pending_doc=''; in_doc=False; doc=[]
 lines=path.read_text(encoding='utf-8').splitlines()
 for i,line in enumerate(lines,1):
  if '/--' in line:
   in_doc=True;doc=[line.split('/--',1)[1]]
   if '-/' in doc[-1]:
    doc[-1]=doc[-1].split('-/',1)[0];in_doc=False;pending_doc=' '.join(x.strip() for x in doc).strip()
   continue
  if in_doc:
   if '-/' in line:
    doc.append(line.split('-/',1)[0]);in_doc=False;pending_doc=' '.join(x.strip() for x in doc).strip()
   else:doc.append(line)
   continue
  if re.match(r'^(?:noncomputable\s+)?section(?:\s|$)',line):scope.append(None);continue
  m=re.match(r'^namespace\s+([\w.]+)',line)
  if m:scope.append(m.group(1));continue
  if re.match(r'^end(?:\s|$)',line):
   if scope:scope.pop()
   continue
  m=re.match(r'^(?:noncomputable\s+)?(theorem|lemma|def|abbrev|structure|inductive|instance)\s+([^\s(:{]+)',line)
  if not m:continue
  kind,name=m.groups()
  if kind=='instance' and not re.match(r'^[A-Za-z_][A-Za-z_0-9]*$',name):continue
  decl='.'.join([s for s in scope if s]+[name])
  row={'id':decl,'declaration':decl,'source':path.relative_to(ROOT/'lean').as_posix(),'line':i,
       'module':module,'kind':'theorem' if kind in ('theorem','lemma') else kind if kind in ('structure','inductive') else 'definition',
       'knowledge_ids':list(ids),'origin':'project-new','coverage':coverage,'status':'unverified',
       'description':pending_doc,'assumptions':SCOPES[key],
       'role':'core' if decl in CORE else 'support-theorem' if kind in ('theorem','lemma') else 'support-definition',
       'origin_note':'本项目编写的Lean定义或证明；project-new不表示该数学结论是新的研究定理。'}
  if decl.endswith('higher_homotopy_commutative'):
   row.update(origin='mathlib-reuse',knowledge_ids=['HTP-011'],coverage='exact')
  if key=='Homology/SingularDiscrete':
   row.update(origin='mathlib-reuse')
  if key in ['Cohomology/TorusCupExample','Cohomology/TorusCertificates','Cohomology/TorusCohomology','Cohomology/TorusDuality']:
   row['knowledge_ids'].append('COH-017')
  if row['origin']=='mathlib-reuse':
   row['origin_note']='对固定mathlib版本中现有证明、同构或实例的透明复用与专门化；不计作重新证明整个拓扑结果。'
  if key.startswith('Compat/'):
   row.update(origin='mathlib-reuse',origin_note='Apache-2.0：从 mathlib 提交 48f5779f0c61dc046c4ee2132be9ceec2302cabb 移植的显式数学构造，按本项目锁定版本适配。')
  if key=='Cohomology/DegenerateComparison' and name!='comparison':row['coverage']='partial'
  if key=='Cohomology/NormalizedCup' and name=='comparison_cup':row['coverage']='equivalent'
  if key in ('Duality/GridCap','Duality/CapDuality','Duality/LastVertex'):row['knowledge_ids'].append('DUA-021')
  rows.append(row);pending_doc=''
(ROOT/'reports/lean-selected.json').write_text(json.dumps(rows,ensure_ascii=False,indent=2)+'\n', encoding='utf-8', newline='\n')
print(f'Inventory: {len(rows)} explicit declarations. Verification is not inferred from source text.')
