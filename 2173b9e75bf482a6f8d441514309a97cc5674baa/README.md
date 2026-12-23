# 恢复固定时间片研究和验收证据

**P6.1 以历史审阅范围收束。** 新上下文能从远端材料接续数学研究。已验证同一物理机上的独立下载、隔离重建和两步证明，尚未验证物理换机。P6.4 仅完成准备，正式合并仍为 **NOT READY**。

| 角色 | 精确版本 |
|---|---|
| 远端比较基准 | `2b22c85444be823e052204b37bd1d9298de13c69` |
| 远端研究起点 | `f919e7f61f1fae4f7d07147ffc618a57dd9202ae` |
| 远端证据起点 | `b69f52c3292e2a958bca31bde1a04c6713e31c1b` |
| 载体测试首次登记 | `1417c54a68450431cf1f49effdad0f97b712866d` |
| 成果与实验方案 | `2173b9e75bf482a6f8d441514309a97cc5674baa` |

[远端引用](logs/branches) · [开发提交](logs/revisions) · [改动路径](logs/changes) · [最终工作区验证](logs/final-check)

## P6.2 能从哪里继续

[新读者的盲读记录](review/reader.md)从 AGENTS、Skills、Roadmap、知识索引和论文索引重建了 GMT、Ilmanen 和 KAWA 的进展。读者在首次读钟后 42 秒内定位到固定时间片和半平面反例。这是查找时间。独立新上下文没有继承先前聊天记录，指引只提供了目标和资料位置。所有实验时刻均用执行环境 UTC 时钟。

- 读者发现消失平面示例和 KAWA 平移论证的交接说明落后于证明。开发树已区分单位线性公开定理、任意正整数线性测试和未完成的仿射平移。KAWA 已完成紧图上的平移估计，还需讲义背景范数的比较。更新后的 [82 份 Markdown 抽查](logs/linkcheck)覆盖 2,221 个可解析的本地行内链接，其中 733 个行号范围。未穷尽 Markdown 语法、标题锚点和外部网址。
- [独立恢复](slice/HANDOFF.md)从 GMT-stack `6d830a85434f518f8bd2530f71eeeea850a550eb` 的 [14.6.2](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/content/gmt-foundations/brakke-flow.tex#L24-L29) 及测试 `FixedTimeSlice.lean` 继续。16:06:40 开始，16:06:57 定位，16:09:19 前重放旧测试，16:10:08 首次通过新证明。16:10:46 加强统一半径的量词。覆盖所有时间端点，证明像集可数可求长，紧材料空间上还可测且归一化面积有限。[载体审阅](review/slice.md)包含球面实例和多重覆盖边界。
- 第一次接续后单独制作 [Git 快照](handoff/checkpoint.bundle)，含完整证明前缀与[短交接](handoff/receive/RESUME.md)，提交 `5add7ee93f56201e39d7fdb7827ec9896fe3961b`。这是本轮的本地中断模拟。第二个新上下文只接收远端基线与该快照的独立克隆，共用本轮重建的依赖。16:11:38 开始，15 秒后重放前缀，114 秒后得到[新步骤](handoff/new/RECOVERY.md)。这两个数字不含初次准备和独立审阅。
- [整合测试](clients/Integrated.lean)的 `exists_ambient_slice_plane` 调用前缀和原有材料切平面结果。只要求所选时刻位置映射单射，在像上连续的环境 Borel 平面场逐点给出微分像。单点区间和空材料流形亦可用。时间逐点存在不能推出时空联合可测。[独立审阅](review/ambient.md)及[严格重放和公理](logs/extra2)覆盖注册测试。只在测试间使用 `import all`。正式维护位置为开发树 `test/LeanGeometryTests/SliceRectifiability.lean`，未新增主库公开 API。
- **下一个证明缺口** 是嵌入的面积公式。当前图测度以位置推前的诱导面积为底测度。将其直接换成像上的 Hausdorff 测度，[原证明失败](logs/wrong-area)。这个失败只表明当前推导不足。一般浸入可重叠计重。嵌入的重数一、单位吹起和整条 14.6.2 仍未完成。沿开发树 `roadmap/gmt-and-mcf.md` 的 M1 继续。

### 远端已有与本机补救的区别

- 原基线中 `docs/knowledge-map.md` 两段 Lean 及 `roadmap/research-planning.md` 的第一边缘例子分别抽出[重放](logs/extra)并[核查](logs/extra2)。后续索引可见性检查不逐段执行 Markdown。
- 原索引说明了最小二乘的秩下降和冗余参数。原机 P2.6 练习的 [RankDrop](clients/RankDrop.lean) 与 [Redundant](clients/Redundant.lean) 完整证明来自本机 `p26b/restore/Finished.lean` 与 `p26c/sim/Study/drafts/least-squares/Redundant.lean`。本轮在隔离环境中另行重放和留存，未计入远端独立恢复。保留了最小距离从 1 跳到 0 的反例和满射预合成不要求参数族连续的实际用途。
- 历史静态平面试验的 [4,546 个传递依赖名](logs/flat-deps.log)从 P6-A 原目录补录。同目录 flat.json、构建、客户和反例日志与[原记录](../research/flat/flat.json)逐字节相同。另一次 P5 查询也有相同输出。此项仅有事后内容对照。[外部四份源码](logs/flat-sources)按原锁从远端取回并核对摘要。
- 临时会话、未选入交接包的草稿和仅有口头描述的尝试无法保证恢复。没有可枚举的完整聊天清单，未声称已找回所有旧工作。一次性性能调试及与现有成果重复的过程稿未纳入。

## P6.3 恢复条件与可信边界

1. 从 GitHub 获取完整源码和证据历史，核对指定提交。新 HOME、工具链、缓存与包目录独立于旧工作区。[官方 Lean 4.36.0 发行摘要及提交](logs/release)和[15 个 Git 依赖](logs/git-pins)各自核对。依赖选择见[临时配置](fresh/subset.toml)。仅省去目标闭包之外的 FormalPapers，原 manifest 和仓库配置不变。Starter 使用项目内 Mathlib 小配置。
2. Starter 下载 2,624 份官方归档，[扩大范围](logs/mathget)新增 732 份，另为[球面](logs/sphere)增加 11 份。首次以错误搜索路径直接运行 Starter 会[找不到 Gaussian](logs/wrong-path)。应单独用 `lake -f examples/starter/mathlib.toml` 的环境和输出。已准备依赖后重新离线构建。
3. [第二轮隔离构建](logs/cold)使用 Bubblewrap 的独立进程和网络命名空间、空 HOME、空临时目录及源码导出。旧工程、旧工具链、旧验收目录不可见。使用新下载的只读上游和工具链，共享宿主内核及系统软件。清空视图中本库、OpenGACompat 和 TauCeti 的构建输出，重编 87 个 TauCeti、1 个兼容模块、15 个主库模块（含单独的 Starter 高斯模块）和 3 个测试。16:12:02 至 16:14:11 包括重放。严格验证 Starter、固定切片、单位与双重平面、半平面边缘。证书 9、10、20、23 的 Lean 客户端输出与原文逐字节一致。[运行命令](fresh/recovery.sh)使用严格选项。其余证书没有在这个环境中全部重编。
4. [静态独立复核](review/ev/README.md)覆盖 b69f52c 的 487 项 Git 文件，四个版本的 44 份主库证书及两份 Starter 报告。历史版本之间范围重叠。末版 26 份主库证书对应 106 项，另有 Starter。逐份删除 44 次及 19 份旧证混入均由固定范围核对拒绝。旧脚本若按剩余评审反推范围会漏项。恢复检查先锁定 Git 树和独立的主张清单。[原先缺失的章节](logs/external)按指定版本另取，在一次性副本恢复了最早清单的 254/254 项。[两份 PaperLib 文件](logs/upstream)与原批摘要匹配。保留[来源摘要](logs/sources.sha256)，未重新分发第三方文献。
5. [断点负例](logs/handoff)显示截短 120 字节仍可通过 `git bundle verify`，实际克隆失败。核对可信摘要、真实克隆、精确版本和数学重放各有作用。开发树全库检查另用原机已准备环境，保留[严格构建、七项独立检查和索引记录](logs/final-check)。旧证书继续只对原提交有效。未据此签发新证书、确认完整构建来源或真实 GitHub CI。

## P6.4 题面和对照

[题面](protocol/Target.lean)只作 [Lean 类型检查](logs/Target.lean.out)。[独立重建](protocol/independent.md)与[题面复核](protocol/review.md)先后进行。正式执行以 `2173b9e` 的 `roadmap/agent-workflow.md` 中 P6.4 一节为准，`protocol/draft` 保留被审原文。锁定的 Tau Ceti 中未找到同一入口。[后续候选文件](logs/upstream-screen)中两条私有引理涉及闭球及全域局部有限条件。未求解基准题或计入效率收益。GMT-stack 的定义允许 Hausdorff 可测，此试验按实际载体应用选 Borel 集，局部有限只要求基点邻域。起跑前核对作者认可的精确题面和可比环境。

## 在另一台机器上复核

下列命令只作用于临时副本。先从独立渠道确认外部 bundle 的摘要，令 `B` 为该 bundle 的绝对路径。恢复时须固定历史引用。原机的本地 `main` 与远端基准不同，不能以同名分支代替提交。`review/ev/audit.py` 是这次试验的历史快照，脚本依赖和检查范围见[复核报告](review/ev/README.md)。下列第一段不需要 Lean。

```bash
set -euo pipefail
t=$(mktemp -d)
cd "$t"
git init -q code
git -C code bundle verify "$B"
git -C code fetch -q "$B" 'refs/heads/*:refs/heads/*' refs/remotes/origin/main:refs/remotes/origin/main
git -C code fsck --full --strict --no-dangling
s=f919e7f61f1fae4f7d07147ffc618a57dd9202ae
e=b69f52c3292e2a958bca31bde1a04c6713e31c1b
h=2173b9e75bf482a6f8d441514309a97cc5674baa
test "$(git -C code rev-parse refs/remotes/origin/main)" = 2b22c85444be823e052204b37bd1d9298de13c69
test "$(git -C code rev-parse refactor/architecture-and-workflow)" = "$h"
git -C code checkout -q --detach "$s"
git -C code update-ref refs/remotes/origin/evidence/p6 "$e"
mkdir evidence all
git -C code archive "$e" | tar -xC evidence
git -C code archive evidence/p6 | tar -xC all
(cd evidence && sha256sum --quiet -c SHA256SUMS)
(cd all && sha256sum --quiet -c SHA256SUMS)
cp -R "all/$h/review" .
python3 -B review/ev/audit.py >observed
cmp observed "all/$h/review/ev/audit.log"
cmp review/ev/record-map.tsv "all/$h/review/ev/record-map.tsv"
git clone -q -c advice.detachedHead=false "all/$h/handoff/checkpoint.bundle" checkpoint
test "$(git -C checkpoint rev-parse HEAD)" = 5add7ee93f56201e39d7fdb7827ec9896fe3961b
git -C checkpoint fsck --full --strict
cmp checkpoint/SliceRectifiability.lean "all/$h/slice/SliceRectifiability.lean"
git -C code checkout -q --detach "$h"
cmp code/test/LeanGeometryTests/SliceRectifiability.lean "all/$h/clients/Integrated.lean"
```

按该提交的 README 和依赖说明准备全工程。不要用入门配置运行更新。完成依赖准备后，接续上面的同一终端。

```bash
cd "$t/code"
lake build --wfail +LeanGeometryTests.SliceRectifiability
lake env lean -DautoImplicit=false -DwarningAsError=true "$t/all/$h/protocol/Target.lean"
```

首次下载和隔离细节见 [Lean 发行校验](fresh/release.sh)、[依赖获取](fresh/fetch.py)、[入口提取](fresh/scope.py)、[定向准备](fresh/expand.sh)、[命名空间](fresh/isolate2)与[隔离构建](fresh/cold.sh)。它们和交接脚本是保留原路径的实验记录，包含本机临时内存盘名。移机时优先使用上面两段命令。按需复做隔离实验时需另设空目录和本机可用的临时存储，先审阅要运行的代码。开发树无需安装这些脚本。证据分支保留原审阅意见，第一份交接说明的本地链接已转到对应 Git 版本。
