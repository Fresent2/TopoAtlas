# TopoAtlas Lean 库：复现与验证

本目录包含可实际编译的 Lean 4 证明源码。网站中的“已验证”状态来自本项目执行 Lean 编译器、读取已编译环境并检查证明公理的报告，不从页面标记或正则匹配推定。

## 固定版本

- Lean：`leanprover/lean4:v4.26.0`。
- mathlib：提交 `2df2f0150c275ad53cb3c90f7c98ec15a56a1a67`（v4.26.0）。
- 完整传递依赖固定在 `lean/lake-manifest.json`。

仓库保留源码和锁文件；下载压缩包不携带 `.lake` 缓存或 Lean 工具链二进制。这些缓存体积很大，且不构成项目原始贡献。

## 标准安装与编译

先按照 [Lean 官方安装说明](https://lean-lang.org/install/) 安装 Lean 工具链管理器 elan，并确保 `lake` 在 PATH 中。进入源码根目录：

```bash
cd lean
lake update
lake exe cache get
lake build
```

`lake update` 根据本仓库固定的 mathlib commit 取得依赖；首次安装需要网络。`lake exe cache get` 下载相同版本的已编译 mathlib 缓存。缓存下载成功后，项目自身的证明仍由 `lake build` 编译检查。若不使用缓存，构建全部依赖需要更多时间和内存。

不要在复现实验时随意升级 `lean-toolchain` 或 mathlib commit。库接口可能随版本变化；迁移应作为单独修改重新执行全部审计。

## 重建网站使用的证明清单

需要 Python 3.11 或更高版本（脚本仅使用标准库）。在项目根目录执行：

```bash
python3 scripts/lean-audit.py
```

如果 Lean 未放入 PATH，可显式给出已有工具链的 `bin` 目录：

```bash
LEAN_BIN_DIR=/absolute/path/to/lean/bin python3 scripts/lean-audit.py
```

该命令按顺序执行：

1. 核对实际Lean版本、lakefile与manifest中的mathlib提交、依赖checkout的提交及清洁状态，并记录源码/审计输入初始哈希。
2. 从源码建立“待审计”的人工命名声明清单，只记录名称、源文件和知识条目映射。
3. 执行 `lake build`。
4. 执行 `lake env lean Audit.lean`，从实际 Lean 环境读取类型、证明表达式、直接依赖和传递公理。
5. 核对实际内核声明种类，并确认源码、审计脚本和依赖checkout在整个过程中保持不变；只有编译与审计均成功，才输出 `verified` 状态、源码 SHA-256 和新的机器报告。

任何非零退出码都表示该次验证未成功，`lean-last-attempt.json` 会记录 `failed` 状态。旧报告不应被拿来证明修改后的源码。审计过程中修改源码也会被拒绝，必须在稳定工作区重新执行。

## Windows、macOS 与编码约定

本轮实际编译、独立重建和负例测试在 **Linux x86_64** 完成。原生 Windows 与 macOS 没有在本轮运行端到端验收，因此不将代码层面的兼容处理称作已完成这两个平台的运行测试。

四个 Python 脚本统一使用显式 UTF-8 读写；生成文本固定 LF 换行，机器报告的相对路径一律使用 `/`，不会因 Windows 路径分隔符改变证据键。Lean、Git 与 Python 子进程使用参数列表启动，工具路径通过 `shutil.which` 查找。该标准库函数在 Windows 根据 `PATHEXT` 处理 `.exe` 等可执行文件扩展名，见 [Python 3.11 官方文档](https://docs.python.org/3.11/library/shutil.html#shutil.which)。

Windows PowerShell 下，安装 Python 3.11 或更高版本、Git 与固定 Lean 工具链后，可在项目根目录运行：

```powershell
py -3 scripts/lean-audit.py
```

如果工具链目录尚未加入 PATH：

```powershell
$env:LEAN_BIN_DIR = "C:\path\to\lean\bin"
py -3 scripts/lean-audit.py
```

普通审计脚本不额外建立目录符号链接。下面的**独立重建**脚本为避免复制大体积依赖缓存，需要建立一个目录符号链接。原生 Windows 若未允许该操作，脚本会明确停止并提示使用 WSL，或在系统允许的情况下开启 Developer Mode；不会把未执行的重建标为通过。Windows 的该权限条件见 [Python `os.symlink` 官方说明](https://docs.python.org/3.11/library/os.html#os.symlink)。Linux/WSL 中可以使用前文的 `python3` 命令；macOS 的同版本工具链仍需在对应机器上实际验证。

## 不复用项目编译缓存的独立重建

在已有同版本依赖缓存的条件下，可以运行：

```bash
python3 scripts/lean-clean-verify.py
```

该脚本建立独立临时目录，只复制已审计项目源码、锁文件和审计脚本。它复用固定版本的依赖包缓存，**不复制项目自己的 `.olean`**，随后重新构建所有项目模块并重新导出实际声明。源码哈希、形式类型、传递公理及直接依赖必须与发布快照一致。

随后脚本只在临时目录中建立预期失败的验证夹具，分别检查未完成证明、额外公理、不透明替代、未解析声明、锁文件冲突、库存/内核声明种类冲突，以及审计中编辑源码是否被拒绝。夹具不会进入项目 `lean/` 源码，负例日志中的错误是预期的拒绝证据。所有负例通过的含义是“均已拒绝”，不是这些无效声明通过了数学验证。

输出 `reports/lean-independent-verification.json`、独立构建/公理日志和 `lean-negative-*.log`。命令默认清理临时目录；排查失败时可传 `--keep-stage` 保留。它仍复用了相同版本的 Lean 与 mathlib，不声称独立实现了另一套证明内核。

## 产物

| 文件 | 用途 |
|---|---|
| `reports/lean-build.log` | 实际构建输出 |
| `reports/lean-axioms.log` | 元程序导出与核心定理 `#print axioms` 输出 |
| `reports/lean-verification.json` | 固定版本、开始结束时间、退出码、声明数、公理检查、源码哈希 |
| `reports/lean-catalog.json` | 声明、完整形式陈述、源码位置、知识条目映射和当前证明范围 |
| `reports/lean-dependencies.json` | 从表达式遍历得到的直接类型/证明依赖图 |
| `reports/lean-core-trails.json` | 五条中文证明导学路线 |
| `reports/lean-torus-certificates.json` | 有限复形的显式证书数据；本文件本身不是证明 |
| `reports/lean-independent-verification.json` | 无项目缓存的独立重编译及预期拒绝测试结果 |
| `docs/LEAN-CORE-STATEMENTS.md` | 核心声明的实际类型、范围、来源与源码哈希 |

依赖图中的原始边方向是 **声明 → 被使用的声明**。展示层可以反转箭头表达“先修到结论”，但不得改变数据语义。数学概念之间的教学依赖与 Lean 常量依赖是不同图。

## 信任边界

允许的逻辑基础仅为 Lean 常用的 `propext`、`Classical.choice`、`Quot.sound`。审计会读取实际环境中的传递公理；不是仅仅检查代码里有没有出现某个字符串。项目不使用 `sorry`、新增公理或 `native_decide` 充当数学证明。

`decide` 用于有限对象的内核计算；环等式使用会生成证明项的代数策略。外部 Python 可以生成有限矩阵的候选系数，Lean 仍然对任意输入余链核验所得恒等式。生成器和数值报告不进入数学信任基础。

固定版本的 mathlib 本身及 Lean 内核、编译器、底层硬件仍是通常的复现环境。上述检查不等价于独立重写整个证明内核，也不声称实现了所有拓扑学比较定理。

形式陈述使用 Lean 标准 pretty-printer；`⋯` 表示隐藏已完成的证明参数，例如 `p+q=q+p` 的次数重标证明，并非未完成证明。完整源码与依赖导出仍包含对应的实际证明。
