# 第三方组件与资料来源

TopoAtlas 的原创程序、中文讲解与原创 SVG 按根目录 `LICENSE` 发布。以下第三方文件保留其原作者声明和许可。项目不把第三方软件或教材中的定理视为原创研究成果。

## 随包分发的前端与构建组件

| 组件 | 固定版本 | 用途 | 许可与来源 |
|---|---|---|---|
| KaTeX | 0.19.1 | 构建时数学排版及离线字体 | MIT；`vendor/katex/LICENSE`；[官方仓库](https://github.com/KaTeX/KaTeX) |
| Marked | 18.4.1 | Markdown 编译 | MIT；`vendor/marked/LICENSE`；[官方仓库](https://github.com/markedjs/marked) |
| Cytoscape.js | 3.35.1 | 可交互的知识图与证明依赖图 | MIT；`vendor/cytoscape/LICENSE`；[官方仓库](https://github.com/cytoscape/cytoscape.js) |
| @cfworker/json-schema | 4.1.1 | 结构化知识数据的 JSON Schema 校验 | MIT；`vendor/json-schema/LICENSE`；[官方仓库](https://github.com/cfworker/cfworker) |

下载的包版本、原始包 SHA-256 与来源记录在 `vendor/manifest.json`。其中 JSON Schema 包的 npm 归档没有附带根目录许可证，随包的 `LICENSE` 从其官方仓库补入。成品 `dist/` 中的运行资源来自这些固定文件；整个项目压缩包保留完整许可证。

字体由固定的 KaTeX 发布包提供，位于 `vendor/katex/dist/fonts/`；许可证保留在 `vendor/katex/LICENSE`。本项目没有从在线字体服务加载字体，也没有在网站启动时从 CDN 获取代码。

四幅含映射符号 `↦` 的 SVG 内嵌同一发布包的 `KaTeX_Main-Regular.woff2`，仅为 U+21A6 提供字形，以免缺少数学字体的系统显示方框。SVG 的数学布局与图形由项目绘制；内嵌字体保留 KaTeX 的来源与许可证，不能因此将该字体称为原创资产。

## Lean 与 mathlib

Lean 工具链版本在 `lean/lean-toolchain` 中固定，mathlib 与其传递依赖在 `lean/lake-manifest.json` 中固定。发布包交付本项目的 Lean 源码、依赖锁文件及审计报告，不包含庞大的工具链、`.lake` 下载缓存或 mathlib 源码副本。

首次复现 Lean 证明需要按 `docs/LEAN-QUICKSTART.md` 获取依赖。Lean 与 mathlib 的许可证分别由其上游项目维护：

- [Lean 4 官方仓库](https://github.com/leanprover/lean4)
- [mathlib4 官方仓库](https://github.com/leanprover-community/mathlib4)

网站的声明目录区分项目实现与 `mathlib-reuse` 桥接。复用 mathlib 已有定理的包装声明不记为独立原创数学结果。

## 教材、讲义与数学说明

知识条目是围绕项目学习路径重新组织的中文解释、证明与计算。文末和目录元数据分别记录教材、章节及官方访问地址，统一书目位于 `content/references/bibliography.json`。

项目没有打包整本教材、受版权保护的扫描件或学院原始申报 PDF；引用教材的数学思想与定理并不意味着其原文属于本项目。配图为项目自行绘制的 SVG，几何与代数含义在图注中说明。

主要来源包括 Allen Hatcher 的 *Algebraic Topology* 与 *Vector Bundles and K-Theory*、Haynes Miller 的代数拓扑讲义、Bott–Tu 的 *Differential Forms in Algebraic Topology*，以及 Lean 和 mathlib 官方文档。准确章节定位以每篇条目所列的参考为准。

## mathlib 的棱柱消项引理

Fabian Odermatt，Apache License 2.0。兼容文件中保留版权标记。上游两个模块的来源为 [simplicial homotopies](https://github.com/leanprover-community/mathlib4/blob/48f5779f0c61dc046c4ee2132be9ceec2302cabb/Mathlib/AlgebraicTopology/SimplicialObject/Homotopy.lean) 和 [alternating-sum cancellation](https://github.com/leanprover-community/mathlib4/blob/48f5779f0c61dc046c4ee2132be9ceec2302cabb/Mathlib/AlgebraicTopology/SimplicialObject/ChainHomotopy.lean)。本版移植了单纯同伦结构、函子作用和交错和证明，改写集合指标不交与计数步骤以适配固定工具链。许可证全文位于 vendor/mathlib-backport/LICENSE。几何棱柱两条仿射坐标映射及其与锁定版奇异同调的连接见 TopoAtlas/Homology/PrismGeometry.lean。

## Three.js

The torus uses three 0.180.0 by the Three.js Authors, distributed under the MIT License. The local browser bundle contains the renderer, camera, geometry and materials used by the star atlas. The complete license is in `vendor/three/LICENSE`. The package and published bundle checksums are recorded in `vendor/manifest.json`. Rebuild with `scripts/vendor-three.mjs` using three 0.180.0 and esbuild 0.25.10.
