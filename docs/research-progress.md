# 几何分析研究进度

截至 2026-12-03，此 checkout 已登记的本地文献定理为 **0 项**。第一阶段交付 Mathlib 和 Qin 各两个几何端点。四个真实下游用例都经 `import LeanGeometry` 调用原定理。本轮没有新增本地公开数学结果或数学桥接。

## 第一阶段 · 几何公共接口

PR 基线为 `dec193a9667f12b12db1bf480d620c8570bd59ee`。开始时工作树干净，库内有两个建库样例；逐项检查未跟踪文件和项目目录，未发现 Huisken1990 文件。基础构建为 1151 jobs，测试为 1152 jobs，均通过。原有声明、Skills 及技术规范保留原版。

| 来源与端点 | 已核对的对象与适用范围 | 已验证的使用方式 |
| --- | --- | --- |
| Mathlib · `norm_tangentSpace_vectorSpace` | 实内积空间上的标准切丛度量及切空间到环境空间的自然同构 | 将环境范数上界传给切向量 |
| Mathlib · `CovariantDerivative.torsion_leviCivitaConnection_eq_zero` | 有限维模型、C² 流形、C¹ 切丛度量，挠率取 ∇ₓY − ∇ᵧX − [X,Y] | 对给定点与两条切向量求挠率值 |
| Qin · `DifferentialGeometry.metric_inner_self_nonneg` | C∞ 实流形、显式光滑度量、任意点与切向量 | 将非负性传给 Mathlib 的 `Real.sq_sqrt`，恢复度量二次型 |
| Qin · `CovariantDerivative.trivial_apply` | 一般非平凡赋范域上的平凡向量丛，任意截面和点，采用全域流形导数 | 将协变导数改写为 `mvfderiv` 后沿给定切向量求值 |

独立复核对照了固定源码、意义相关的定义与 `#check @` 参数；未开展论文定理冻结审计。上述四个几何端点及辅助引理 `Real.sq_sqrt` 的 `#print axioms` 各为 `[propext, Classical.choice, Quot.sound]`。两个既有结果的公理见下表。[实际应用与七项 assert_no_sorry](../test/LeanGeometryTests.lean) · [声明的精确类型和源链接](upstreams.json)

**版本与重建。** 项目沿用 Lean 4.35.0 与原有九个 Git pin。独立依赖变更 `3084b050856dd8c98371593fea8c460ed48c9ff3` 增加官方 Qin 及仓内相对路径包 `QinCompat`。原版叶模块的失败、源码迁移补丁与许可证可从同一版本取得。实际解析的 10 个 Git 包全部与锁定 SHA/URL 匹配，工作树干净。[完整锁](../lake-manifest.json) · [原版失败和构建方式](qin-integration.md)

| 检查 | 本轮结果 |
| --- | --- |
| `lake build --wfail`、`lake test`、`lake test --wfail` | 正式库 2920 jobs，测试 2921 jobs，均通过 |
| 单文件与公理 | 两个主题入口和测试文件独立编译通过；从仅导入根入口和测试工具的探针读取公理，七项断言通过 |
| 空目录重建 | 仅复制发布所需的源码和配置，无旧 `.lake`。官方缓存取得 2896 项；根库和测试再次通过。一次 Git HTTP 503 经原命令重试恢复 |
| 独立下游 | 仅声明一个 LeanGeometry Git 依赖，从空目录解析 manifest。普通构建完成 2923 jobs，执行几何调用、五个公理检查和断言。嵌套相对路径包由 Lake 定位 |
| Skills 与模块 | `python3 .agents/scripts/verify_repository.py` 验证 12 个 Skills；项目库、测试和适配包 Lake 配置的模块检查通过。与 PR 基线比较，`.agents/`、`AGENTS.md` 无差异 |

架构 Skill 的额外全树扫描在原始基线与本轮均返回 1，唯一诊断为 <code>.agents/skills/lean-orchestrator/scripts/StmtCheckDriver.lean: not a module (the first token after comments must be `module`)</code>。该文件是 Skills 自带的独立标准输入驱动。正式构建及其导入链均不依赖它。

**下一轮。** 从一个实际消费点选择曲率或测地线端点，先检查已有 Mathlib API，再核对秦库相应文件的传递依赖。涉及浸入和面积时，先选定诱导度量、平均曲率符号和 Hausdorff 归一化，再决定所需桥接。OpenGA、TauCeti、ShortTime 与 Scott 两库仍是候选，其构建与公理核查未运行；GMT-stack 用作文献索引。[知识图](knowledge-map.md) · [架构](architecture.md)

## 建库基线

两个既有样例用于复现构建、检查公共导入和读取公理依赖。样例可从 `import LeanGeometry` 访问。

| Lean 声明 | 验证内容 | `#print axioms` |
| --- | --- | --- |
| [LeanGeometry.undoUnitHorizontalTranslation](../LeanGeometry/Smoke.lean) | 整数格点横移一步再移回原处 | `propext` |
| [LeanGeometry.dist_le_two_mul_of_mem_closedBall](../LeanGeometry/ClosedBall.lean) | 同一闭球内两点的距离不超过两倍半径 | `propext`、`Classical.choice`、`Quot.sound` |

在仓库根目录运行 `lake build --wfail` 和 `lake test` 可复现编译与接口测试。分别执行 `lake env lean LeanGeometry/Smoke.lean` 和 `lake env lean LeanGeometry/ClosedBall.lean` 可重查上表的公理输出。[接口测试](../test/LeanGeometryTests.lean)

## 文献结果的记录格式

每个文献结果在此文件中建立一条可追溯记录。陈述审计可标记为待审、已确认或待复审，证明状态可标记为待证明、已编译或已复核。

| 字段 | 记录内容 |
| --- | --- |
| 研究目标与来源 | 数学问题，文献版本、精确页码和定理或公式编号 |
| Lean 声明 | 模块路径、完整导出名及对应的提交或 PR |
| 陈述审计 | 假设、定义、量词和常数依赖的核对结果，审阅者与审阅记录 |
| 证明与依赖 | 证明状态，关键 Mathlib 引理及项目内前置结果 |
| 验证证据 | 构建和测试命令、实际公理列表及证明复核意见 |
| 开放问题 | 与原文的差异、未完成的证明义务以及下一步 |
