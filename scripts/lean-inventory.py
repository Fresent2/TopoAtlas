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
rows=[]
for path in sorted((ROOT/'lean/TopoAtlas').rglob('*.lean')):
 key=path.relative_to(ROOT/'lean/TopoAtlas').as_posix()[:-5]
 if key not in RULES: continue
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
  m=re.match(r'^namespace\s+([\w.]+)',line)
  if m:scope.append(m.group(1));continue
  if re.match(r'^end(?:\s|$)',line):
   if scope:scope.pop()
   continue
  m=re.match(r'^(?:noncomputable\s+)?(theorem|lemma|def|abbrev|structure)\s+([^\s(:{]+)',line)
  if not m:continue
  kind,name=m.groups(); decl='.'.join(scope+[name])
  row={'id':decl,'declaration':decl,'source':path.relative_to(ROOT/'lean').as_posix(),'line':i,
       'module':module,'kind':'theorem' if kind in ('theorem','lemma') else 'structure' if kind=='structure' else 'definition',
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
  rows.append(row);pending_doc=''
(ROOT/'reports/lean-selected.json').write_text(json.dumps(rows,ensure_ascii=False,indent=2)+'\n', encoding='utf-8', newline='\n')
print(f'Inventory: {len(rows)} explicit declarations. Verification is not inferred from source text.')
