# TopoAtlas · 代数拓扑知识图志

六卷中文专著把定义、完整证明与算例连接到具体的 Lean 源文件。可以从一篇文章开始，也可以从一个严格命题倒查它的构造、依赖和适用范围。

[在线阅读](https://fresent2.github.io/TopoAtlas/) · [进入动态环面星图](https://fresent2.github.io/TopoAtlas/#/graph) · [查看形式化验收](https://fresent2.github.io/TopoAtlas/#/acceptance) · [下载本轮完整 ZIP](https://github.com/Fresent2/TopoAtlas/releases/download/iteration-02/TopoAtlas-Iteration-02.zip)

## 第二轮交付

| 数学知识库 | 数学形式化 |
|---|---|
| 144 篇，涵盖基础、同调、上同调、同伦、示性类与对偶六卷 | 固定 Lean 4.26.0，740 条经内核检查的显式声明，其中 392 条为定理 |
| 87 篇完整证明，32 篇完整算例，144 篇附练习与答案 | 五条第二轮核心证明导学与五条第一轮导学 |
| 90 幅原创图，11 条研读路线，406 条有方向和类型的知识联系 | 104 个数学验收候选，94 项已在标注范围内核验，10 项保留待证明命题与障碍 |

从 [奇异同调的同伦不变性](https://fresent2.github.io/TopoAtlas/#/formal/singular-prism) 可沿连续同伦走到各次同调映射相等。从 [九点曲面的帽积](https://fresent2.github.io/TopoAtlas/#/formal/surface-cap) 可沿面旗标和对偶块走到模二及整系数的帽积同构。每条导学都标明系数、模型与边界。[本轮数学成果](docs/ITERATION-02-MATHEMATICAL-RESULTS.md) · [模型比较](docs/MATHEMATICAL-COMPARISONS.md)

## 本地运行

完整解压 ZIP。在 Windows 双击 **start.cmd**，或在项目根目录执行下列命令。需 Node.js 20.11 或更新版本，运行和构建依赖已随包提供。

```sh
npm start
```

打开 [本地网站](http://127.0.0.1:4173/)。需要其他端口可用 `npm start -- --port 4180`。macOS/Linux 也可运行 `sh start.sh`。直接打开 `START.html` 或 `dist/index.html` 可进入离线版，`dist/reading.html` 和 `dist/volumes/` 下的六卷讲义适合连续阅读与打印。引用的外部教材链接需要联网。

知识图谱以三维环面表示六卷的条目。拖拽旋转，点击星点定位，滚轮、双指或按钮缩放至 800%，还可全屏。选点后相机固定，动点沿真实关系移动。支持暂停、系统“减少动态效果”及 Canvas 回退。证明依赖图从被引用的声明指向引用者，下载的 Lean 原始图保留从声明到依赖的导出方向。

![动态环面星图的桌面实测画面，六卷星点分布在同一环面上](reports/browser-screenshots/iteration-02/desktop-overview.webp)

收藏、笔记及进度保存在当前浏览器。换设备、端口或从本地切换到在线版前，可在“我的阅读”导出 JSON，再在新地址导入。[学生使用指南](docs/USER-GUIDE.md)

## 构建与复验

```sh
npm run validate
npm test
npm run build
node scripts/check-release.mjs
```

数学文章在 `content/entries/`，属性、文献和图分别在 `content/catalog/`、`content/references/` 和 `content/figures/`。网站源代码在 `src/`，发布结果在 `dist/`。本地编译 Lean 可运行 `verify-lean.cmd` 或在 `lean/` 执行 `lake build`。从完整 ZIP 新装工具链和依赖的步骤见 [Lean 复验指南](docs/LEAN-QUICKSTART.md)。

```sh
python scripts/lean-audit.py
python scripts/acceptance.py
python scripts/lean-clean-verify.py
python scripts/check-lean-release.py
```

证明目录、编译日志、依赖、公理白名单和独立复验结果保存在 `reports/`。正式 ZIP 附 SHA-256、打包清单和独立解压复验记录。独立重编译复用固定版本的第三方依赖，项目模块从空编译目录开始。[测试范围](docs/QA.md) · [核心 Lean 类型](docs/LEAN-CORE-STATEMENTS.md) · [验收口径](docs/FORMALIZATION-ACCEPTANCE.md)

项目代码和中文内容沿用仓库许可。第三方软件另见 [许可证与致谢](THIRD-PARTY-NOTICES.md)。新增正文遵循 [内容约定](CONTENT-CONTRACT.md)。下一轮可从 [接续任务](NEXT-ITERATION-PROMPT.md) 开始。
