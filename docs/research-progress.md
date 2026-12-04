# 几何分析研究进度

截至 2026-12-03，**第一阶段基线**登记的本地文献定理为 **0 项**。该阶段交付 Mathlib 和 Qin 各两个几何端点，四个下游用例均经 `import LeanGeometry` 调用原定理。该阶段没有新增本地公开数学结果或数学桥接。

**PR #3 交付的文献结果为 2 项**，分别是 Huisken（1990）的定理 3.1（普通流的单调公式）和推论 3.2（重标度流的单调公式）。第三条 Lean 声明 `rescaledArea_derivative_of_ordinary` 将 3.2 直接应用于按式 (3) 重标度的普通流，归入推论 3.2。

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

## Huisken 单调公式 3.1 和 3.2 已冻结

基线为 `898f3384407755fd54a62463bb320c46bb654e89`。来源为 Huisken，*Asymptotic behavior for singularities of the mean curvature flow*，JDG 31 (1990)，285–299 页。普通速度见 285 页 (1)，法向约定见 286 页，时空重标度与速度见 287 页 (3)–(4)，定理 3.1 见 288 页，证明与推论 3.2 见 289 页。所供 PDF 的 SHA-256 为 `af9d6ef507e0a0cc47267538c4959a469bea64e6672b85d0d9554994448d334e`。

### Huang 已确认冻结的声明

Huang 已确认冻结以下三条完整 Lean 声明，包括隐式参数和类型类。三个导出均在 `LeanGeometry.Huisken1990.SmoothHypersurfaceFlow` 下。前两条分别对应原文定理 3.1 和推论 3.2，第三条是 3.2 对按式 (3) 重标度的普通流的直接应用。[声明源码](../LeanGeometry/Huisken1990/NativeMonotonicity.lean#L87) · [公开接口测试](../test/LeanGeometryTests.lean#L73)

已审数学源码提交的 Git 树为 `3baf8e232748adc05bc9b4c507ad4e57ab1a3b71`。本次交付限于 3.1–3.2 及其几何桥接。3.4、3.5、5.4 和全部探索草稿均在交付范围之外。[已审提交 861fb94](https://github.com/FilSid/LeanGeometry/commit/861fb94e29f9d377ccf6d051668b56624c356646)

| 导出 | 量词与含义 |
| --- | --- |
| `gaussianArea_derivative` | 任意开放光滑时间域 U，普通速度 −Hν，每个属于 U 且 t < t₀ 的 t。原点中心，热核前因子为 (4π(t₀−t))^(−n/2)。 |
| `rescaledArea_derivative` | 任意满足 (4) 的重标度流，每个 s ∈ U。权重 exp(−‖F‖²/2)，耗散为 (H−⟨F,ν⟩)²。 |
| `rescaledArea_derivative_of_ordinary` | 给定普通流和 T、s，仅需 t = T−exp(−2s) ∈ U。以 λ = 1/√(2(T−t)) 构造 λF、其诱导面积和 λ⁻¹H，在 3.1 中取热核终时 t₀ = T 得 3.2。 |

材料流形非空、紧致、Hausdorff，采用全欧氏空间为模型的无边界光滑结构与 Borel 测度结构。环境空间为实欧氏 (n+1) 维空间。输入为光滑浸入族、全局光滑单位法向、由切空间上的迹表征的光滑标量平均曲率及材料速度。曲率向量为 −Hν。原文 n≥1，本声明对任意自然数 n 成立。导数是开放正则时间域中内点的双侧导数。单侧初始时刻的右导数需要单独陈述。核终时 t₀ 可任取。两条恒等式都无需奇点存在性或 Type I 曲率界。

289 页将重标度演化方程引作 (3)，其速度实际列在 287 页 (4)。推论左侧积分域印作 M̃ₜ，代码按求导变量和两侧的面积元取 M̃ₛ。平方的标量形式由 F⊥ = ⟨F,ν⟩ν 和 ‖ν‖ = 1 得到。

### 几何实现与验证

`exists_materialCoordinates` 从流形图中选出有限光滑开覆盖。`MaterialCoordinates.inducedMeasure` 在材料流形上拼接密度 √det(g) 的推前测度。换图利用欧氏 Jacobian 的绝对值。自交时不同材料点分别计入。`inducedMeasure_eq_withDensity` 与 `integral_inducedMeasure_eq_areaRatio` 在任意正则参考切片上给出实际移动面积的换元。[诱导测度](../LeanGeometry/Huisken1990/InducedMeasure.lean) · [测度比较](../LeanGeometry/Huisken1990/MeasureComparison.lean)

`toCompactFlowAtlas` 构造图上光滑单位分解、切向梯度、曲率迹与材料面积。`areaRatio_derivative` 由 Gram 行列式求导得到 ∂ₜJ = (nk−H²)J。`closedFirstVariation` 从逐图紧支集分部积分和重叠处分割梯度之和为零得到。`PaperRescaling` 证明面积按 λⁿ 缩放。`ScaledCurvature` 证明缩放保持浸入、λ⁻¹H 等于任意材料切基的法向导数迹、实际速度满足 (4)。[切片构造](../LeanGeometry/Huisken1990/SliceAtlas.lean) · [重标度](../LeanGeometry/Huisken1990/PaperRescaling.lean) · [重标度曲率](../LeanGeometry/Huisken1990/ScaledCurvature.lean)

独立审阅对照印刷页 285–289 及已编译源码，复核三个公开入口和几何桥接。复核源文件的 SHA-256 前缀为 `NativeMonotonicity 4b26a253e325`、`PaperRescaling 257d8a5f61d2`、`ScaledCurvature 1f5ed3262ed9`。

发布前使用 Lean 4.35.0 从空的项目构建目录重编译。`lake build --wfail` 通过（3197 个作业），`lake test` 通过。从 `import LeanGeometry` 重跑审阅包中的 `roots.lean`、`interfaces.lean`、`no-sorry.lean`、`axioms.lean`，四项均返回 0，输出与冻结记录逐字节一致。仓库的公开接口测试逐项核对了三个根声明的完整类型。123 项公开声明全部通过 `assert_no_sorry`。三个根各自的 `#print axioms` 均只列出 `propext`、`Classical.choice`、`Quot.sound`。

## 2026-12-04 · 四个上游库的公共入口预验

本次以 `e8367c7ddc15fb73f74bdcc9293b9f5e4f796b31` 为基线。修改前库构建 3197 个作业、测试 3198 个作业，均通过。依赖变更单独提交于 `95c6ebb315364a400a4c6e901684d4fcaa027021`。保留 Lean 4.35.0、项目原有 Mathlib 与 Qin 提交。四个上游经过实际调用的声明共六项，五个新增测试分别检查下表中的应用。此次本地新增文献定理和数学桥接均为 0，既有两项 Huisken 文献成果按上节登记。

| 来源 | 实际应用及边界 |
| --- | --- |
| OpenGA | 先由紧参数域得二维参数面积有限，再以质量公式推出参数化 varifold 质量有限。自交按参数重数计。转成像集 Hausdorff 积分仍需面积公式。 |
| TauCeti | 对浸入把诱导度量的对角值化为环境速度的范数平方；对固定端点的曲线变分计算中心曲线的能量导数。正式匹配 tag 缺外在平均曲率及高维 varifold 第一变分。 |
| ShortTime | 对算子线段使用统一先验估计和起点满射，对每个给定右端项得到终点算子的一个原像。上游短时间存在主定理及 MCF 的抛物性归约另待验证。 |
| EllipticRegularityLean | 对正维空间中非空紧集令 B=A，由 Brunn–Minkowski 得到 A+A 的体积下界。Scott 的 A-free-measures 保留来源索引。 |

四库的固定来源、原生与实际环境、数学声明及公理分项登记。两处旧式模块由 Git 对象在本地构建目录内准备。ShortTime 的原生代码未查得再分发授权；其配方和 CI 共同保证本仓库与 Actions 缓存均不发布该源树。[架构与选择](architecture.md) · [固定版本和验证索引](upstreams.json) · [数学假设、符号和文献](knowledge-map.md)

| 验证 | 实际结果 |
| --- | --- |
| 根项目干净构建 | 从空目录、提交所需文件和锁重建。官方 Mathlib 缓存取得 3184 项。14 个 Git 依赖逐项核对 URL、HEAD 与工作树，3 个仓内包均通过相对路径解析。`lake build --wfail` 通过，3288 个作业。 |
| 公共入口与回归 | `lake test --wfail` 与 `lake test` 均通过，3289 个作业；`lake env lean test/LeanGeometryTests.lean` 通过。共 14 个实际应用，包含原 Qin、Mathlib 和 Huisken 用例。首次合并测试中 `∞` 同时可解释为光滑阶数和扩展非负实数；明确写为 `(⊤ : ℝ≥0∞)` 后通过。 |
| 公理 | 从仅导入根入口与审计工具的探针逐项执行项目测试所列的 28 个 `assert_no_sorry` 与 `#print axioms`。所有结果属于标准三项的子集；四库六个端点各自确为 `[propext, Classical.choice, Quot.sound]`。 |
| 独立 Lake 消费者 | 在无预置 manifest 的另一项目获取本库。复制公共接口测试为消费方模块，仅导入 `LeanGeometry` 与 `Mathlib.Util.AssertNoSorry`。默认 `lake build --wfail` 通过，3291 个作业，28 项公理检查通过。首次解析提示三个仓内兼容包没有各自的 manifest，实际依赖由根锁和相对路径解析。 |
| Skills 与冻结状态 | `python3 .agents/scripts/verify_repository.py` 通过，12 个 Skills 的元数据、脚本与本地链接完整。17 个 Huisken 文件和原测试文件内容逐字节保留。 |

下一项最小几何任务是选定一条具体需要的浸入或面积接口，再在同一载体上对照度量、Jacobian 和重数。若目标转向 TauCeti 的高维第一变分，先在含目标的兼容正式 tag 重试；当前较新 nightly 的共同前置模块在基线缺少 `Mathlib.Algebra.Order.Star.Projection`。在分发 ShortTime 移植源码或二进制之前，仍须澄清其自有实现的授权。
