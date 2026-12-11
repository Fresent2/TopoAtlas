# 第二轮实测与复验

数学内容、编译、公理、界面和发布包各保留独立记录。本文对应 0.2.0。第一轮原 ZIP 的输入摘要和对照计数见 [基线](../reports/iteration-02-baseline.json)。

| 检查对象 | 实际依据和复验入口 |
|---|---|
| 六卷数学 | [逐项审查与开放问题](../reports/iteration-02-mathematical-review.json)，[十一项模型比较](../reports/model-comparisons.json)，[已补齐的二十一篇逐项复核](../reports/proof-review-cases.json)，运行 `python scripts/check-iteration-02.py` |
| 定向与模二计算 | `python scripts/cap-certificates.py --check` 和 `python scripts/integer-cap-certificates.py --check` 再生成两组系数的链同伦候选，与 Lean 源码比较；内核对固定矩阵逐项计算 |
| 主构建及公理 | [编译摘要](../reports/lean-verification.json)，[真实公理输出](../reports/lean-axioms.log)，执行 `python scripts/lean-audit.py` |
| 干净项目复验 | [独立重编译](../reports/lean-independent-verification.json)；锁定的外部依赖缓存复用，项目编译输出从空目录开始 |
| 数学验收 | `python scripts/acceptance.py` 从源码摘要、最近成功构建、实际类型和证明依赖生成候选及传递闭包 |
| 静态站点 | `npm run validate`、`npm test`、`npm run build`、`node scripts/check-release.mjs`；[静态门禁](../reports/static-release-validation.json) |
| 实际浏览器 | [浏览器检查记录](../reports/browser-qa.json)。可在独立 Chromium 配置中运行 `python scripts/browser-smoke.py --help` |
| 最低 Node 版本 | [固定 Windows x64 发行版实测记录](../reports/node-minimum-version.json) |
| 正式压缩包 | [发布附件及独立回执](https://github.com/Fresent2/TopoAtlas/releases/tag/iteration-02)。回执含归档摘要、文件数、独立重建、HTTP 资源及 Lean 核验结果 |

## 数学证据的读法

740 条显式声明包括 392 条定理。五个核心声明的传递公理限于 propext、Classical.choice、Quot.sound。重新生成报告时，锁文件、源码、审计脚本和 mathlib checkout 必须与固定快照一致。独立负例分别覆盖未完成证明、额外公理、不透明替代、缺失声明、锁文件不符、声明种类不符与审计期间修改源码。七个错误样本均被拒绝。`python scripts/check-lean-release.py` 还能逐边对照 68,300 条真实编译器依赖，并检查 52 个项目模块都由默认构建目标导入。[独立核验与拒绝记录](../reports/lean-independent-verification.json) · [九个核心结论的实际类型与公理输出](../reports/lean-core-print.log)

中文数学审查包括系数与定向、紧性、边界与支撑、区别同胚与同伦等价、链级和商级陈述，并另用整数与模二算例核对。机器证据可重复执行；本轮教学试用提供了空白记录与评分标准，尚无参与者或学院签署。[教学试用](TEACHING-PILOT.md)

## 界面复验

知识图谱检查桌面、390 像素触控和“减少动态效果”。在隔离配置中实测 WebGL2 绘制、自动旋转、播放暂停、真实点选、800% 缩放、全屏、双指缩放、语义关系和一层/两层过滤，同时覆盖强制关闭 WebGL 的 Canvas 路径。自动化使用真实 Chromium 和软件 WebGL，手机尺寸为模拟视口。浏览器记录列出实际运行的项目与平台。

Chrome 与 Edge 的实际桌面浏览均验证了滚轮缩放、键盘旋转、实体点选、运行中丢失 WebGL 上下文后的恢复，以及整系数帽积源文件下载。打印折叠中的文章也会生成完整页面，并在退出后恢复原小节。

网站构建检查数学编号、文献、图像替代文本、KaTeX 解析、源码下载、六卷与整书的内部锚点。静态交付的源码、数据和证据均接受散列及内容对照。可在不同浏览器中从同一份 JSON 恢复读者的笔记和进度。

21 篇旧纲要与 24 篇新写的完整证明均记录了数学条件、论证和边界。网站发布回归在隔离副本中逐一损坏图像、源码或公开验收数据，检查七种错误都会被拒绝。可运行 `python scripts/test-release-gate.py --archive 文件.zip --report 回归.json`。[逐篇数学复核](../reports/proof-review-cases.json) · [七项门禁回归](../reports/static-release-regression.json)

## 独立解压

在归档以外提供的 SHA-256 文件核对 ZIP，给新目录执行下列命令。固定依赖目录应含审核通过的 mathlib checkout；Windows 使用目录联接，工具链可通过 LEAN_BIN_DIR 指定。

```sh
python scripts/verify-package.py --archive TopoAtlas-Iteration-02.zip --destination "复验 目录" --report TopoAtlas-Iteration-02.verification.json --lean-packages /path/to/lean/.lake/packages
```

此命令先按包内清单逐文件验算，使用独立目录重建网站并通过真实 HTTP 服务读取资源，再从空的项目编译目录重建 Lean，核对全部声明、公理和依赖图。完成时间、实际执行范围和退出码均记入回执。
