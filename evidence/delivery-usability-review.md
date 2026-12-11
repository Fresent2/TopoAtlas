# 交付易用性独立审阅

本报告归档自第一轮（0.1.0）。当前版本的检查结果见 [第二轮数学审查](iteration-02-mathematical-review.json) 和 [质量验证](../docs/QA.md)。

**审阅时间：2026-12-10 14:00–14:02 UTC。** 本报告是发布前的文档与源码只读核对，不是新的运行测试或真实学生试用。

## 范围与结论

逐项读取 README.md、start.cmd、start.sh、package.json、docs/USER-GUIDE.md、docs/QA.md、docs/RELEASE-NOTES.md、NEXT-ITERATION-PROMPT.md、scripts/pack-release.py、scripts/verify-package.py；以 START.html、scripts/serve.mjs、当前界面和机器报告交叉核对。

发现一处精确导航错误，已先报告根代理并获得同意后修正。除此之外，指定文件的启动路径、完成度与验收口径一致。未修改启动、构建、打包或数学源码；未重跑测试。

## 唯一修正

docs/QA.md 第5节原本要求在“核心声明”中查 generalH1LinearEquiv。但 COH-017 的8项核心结论中没有该声明，它位于全部110条关联中。

现明确：在“核心结论”中查看 finiteCupDuality；查 generalH1LinearEquiv 时切换“全部关联”。这与当前 role=core 分类及真实按钮行为一致。

## 一致性核对

| 项目 | 结果 |
|---|---|
| 解压后入口 | 进入解压得到的 TopoAtlas 根目录，npm start 对应 scripts/serve.mjs，默认服务 dist/，地址为127.0.0.1:4173；README明确保持启动窗口和Ctrl+C退出 |
| Node版本 | README、用户指南、发布说明与package.json一致要求20.11或更新；最低版本运行验证由另一代理独立完成，本报告不重复或预判其结果 |
| Windows启动 | start.cmd先切UTF-8代码页，再通过带引号的%~dp0切到自身目录；检测node后直接运行服务，避免依赖当前工作目录；源码为无BOM的UTF-8 |
| macOS/Linux启动 | start.sh以带引号的脚本路径定位项目根目录；README使用sh start.sh，无需用户先修改执行权限 |
| HTML入口 | START.html指向dist/index.html；README和QA均明确file://按静态文件设计，但本轮浏览器策略阻止导航，未记为实测通过 |
| 指南入口 | 侧栏“使用指南”指向实际dist/guide.html；源码指南保留于docs/USER-GUIDE.md；20/90分钟是建议学习安排 |
| 笔记迁移 | 指南说明同浏览器/网址的本地存储、JSON导出导入、收藏/已读合并和同条目导入文本覆盖，未声称云同步 |
| 数量口径 | 当前审计为436个显式声明=261个定理+166个定义+9个结构；文档没有把436说成436条定理或新的研究成果，项目实现与mathlib复用分开 |
| 实际学习者试用 | QA明确五名真实学习者未招募、未执行；发布说明和下一轮任务一致保留为待执行，指南没有冒充试用记录 |
| 打包边界 | 单一TopoAtlas根目录；包含源码、dist、文档和证据，排除.lake/工具链缓存等；内部SHA256SUMS不自哈希，ZIP自身摘要保存在外部 |
| 验包边界 | verify-package独立解压、清单核对及网站重建；默认不执行Lean编译或浏览器；--verify-only只做最终归档检查，不被描述成再次完成全套编译 |
| 时长要求 | 正式打包要求工作记录completed、发布记录released且满足180分钟；--candidate明确是演练用途，不能充当最终交付 |

## 此时尚未定稿的记录

审阅时 reports/RELEASE.json 仍为 candidate，reports/work-session.json 为 in-progress，符合最低结束时间尚未到达的状态。当前独立解压演练报告已通过，但使用的是Node v24.22.3；Node20兼容结论须以另一代理最终报告为准。

最终发布仍需沿既定流程重新构建，纳入此次QA文字修正和最后的文档说明，再生成最终发布记录与压缩包。本报告不把候选包、只读核对或原生Windows/macOS尚未执行的端到端操作标记为最终实测。

## 未扩大的范围

没有新增数学完成度主张；436/261口径不等于学院验收证明规模。没有声称真实五人试用、file://实测、移动真机或另一证明内核验收。既有数学语义审核、浏览器证据、独立Lean重建与包复验各自保留独立报告。
