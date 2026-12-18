# 几何分析研究进度

截至 2026-12-03，**第一阶段基线**登记的本地文献定理为 **0 项**。该阶段交付 Mathlib 和 Qin 各两个几何端点，四个下游用例均经 `import LeanGeometry` 调用原定理。该阶段没有新增本地公开数学结果或数学桥接。

**PR #3 交付的文献结果为 2 项**，分别是 Huisken（1990）的定理 3.1（普通流的单调公式）和推论 3.2（重标度流的单调公式）。第三条 Lean 声明 `rescaledArea_derivative_of_ordinary` 将 3.2 直接应用于按式 (3) 重标度的普通流，归入推论 3.2。

## P1.2 · Local GMT and Brakke flow

The [source comparison](../papers/GMT-stack/README.md#local-gmt) records
the working conventions, Lean declarations, proof directions and open
questions. The [implementation and tests](https://github.com/FilSid/LeanGeometry/commit/38a18a57cb7302696ceb62136a5ed9ebf26cf32f)
use narrow imports. The root interface and historical Ilmanen declarations are unchanged.

- **Statement review.** A separate review against GMT-stack at `6d830a85`
  and PaperLib at `91adefe6` checked the sign of first variation, tangent
  normalization and the quantifiers on slices, slabs and endpoints. The
  source comparison records representative and integrability choices.
  The review covers these interfaces. Proposition 14.6.2 remains open.
- **Proof checks.** Tau Ceti vague convergence on continuity sets connects
  unit blow-ups to PaperLib cones. Tests cover [double planes](../test/LeanGeometryTests/TangentPlane.lean),
  the [half-plane edge](../test/LeanGeometryTests/TangentConeCompat.lean)
  and [mass jumps in both directions](../test/LeanGeometryTests/BrakkePlane.lean).
  Lean 4.36.0 passed `lake build --wfail`, `lake test --wfail`, the starter,
  PaperLib import test, DLS checks and the Ilmanen and Q-valued audits.
- **Axioms.** Each of the 69 new public theorems returned
  `[propext, Classical.choice, Quot.sound]` under `#print axioms`.
  The [library audit](../test/independent/LibraryAxioms.lean) found only
  these axioms across 23,901 declarations including 14,947 private
  declarations in 1,534 modules.
- **Next.** Prove existence of unit tangents almost everywhere for
  rectifiable carriers under the required measure hypotheses. The
  [smooth comparison](../roadmap/gmt-and-mcf.md#first-joint-theorem)
  also needs the area identification and the time-dependent transport
  formula. Existence of the singular decomposition is a separate goal.

## 工具链记录

[Lean 4.36.0 迁移](toolchain-migration-v4.36.0.md)单独登记依赖、回归和公理证据；工具链升级不计入新证明的文献结果。下面的旧版构建记录保留原版本。

[PaperLib 原生依赖审计](paperlib-integration.md)登记首批七个模块、十条上游声明的调用、接口差异和公理检查。本次接入不增加本库已证明的文献结果数。平凡联络统一由 TauCeti 定义，`I` 和 `M` 改用命名参数。本库保留 Qin 在一般非平凡赋范域和 C¹ 流形上的光滑性证明。下文 Qin 的构建记录保留迁移前的验证结果。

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

**第一阶段结束时的计划。** 从一个实际消费点选择曲率或测地线端点，先检查已有 Mathlib API，再核对秦库相应文件的传递依赖。涉及浸入和面积时，先选定诱导度量、平均曲率符号和 Hausdorff 归一化，再决定所需桥接。当时 OpenGA、TauCeti 与 Scott 两库均处于源码调查阶段，其构建与公理核查尚未运行；GMT-stack 用作文献索引。[知识图](knowledge-map.md) · [架构](architecture.md)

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

## 2026-12-04 · 三个上游库的公共入口

基线为 PR #3 合入后的 `e8367c7ddc15fb73f74bdcc9293b9f5e4f796b31`。基线严格构建 3197 个作业，测试 3198 个作业，均通过。三库新增六个上游端点和五个匿名测试。第 3.1 定理与第 3.2 推论仍是本地文献定理计数中的两项。[应用测试](../test/LeanGeometryTests.lean) · [冻结声明记录](#huisken-单调公式-31-和-32-已冻结)

| 上游 | 实际使用范围 |
| --- | --- |
| OpenGA | 在紧参数域上先证明二维参数面积有限，再以质量公式得参数化 varifold 的质量有限。自交按参数重数计。 |
| TauCeti | 由诱导度量得到浸入速度平方；由固定端点曲线变分公式计算中心曲线能量的一阶导数。两项均来自正式匹配 tag。 |
| EllipticRegularityLean | 用 Brunn–Minkowski 得到紧集与自身的 Minkowski 和的体积下界。另从命题 1.21 的完整提供者得到零高斯均值紧支光滑函数的加权 L² 能量估计。 |

依赖配置独立提交于 `6abd6f1b920ce0ac0302a31e833beeeea67bd787`。本轮仍用 Lean 4.35.0 和 Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`。根 manifest 共 13 个 Git 依赖和两个仓内相对路径包 QinCompat、OpenGACompat。TauCeti、Scott 直接导入锁定版本的原模块；OpenGA 的七文件模块补丁在本地构建目录应用。依赖、兼容改动与各声明的文献定位、假设、测试和公理分别记录。[架构与版本](architecture.md) · [知识图](knowledge-map.md) · [来源与验证](upstreams.json)

| 项目验收 | 本轮结果 |
| --- | --- |
| `lake build --wfail` | 正式库通过，3322 个作业。 |
| `lake test --wfail` | 公共入口测试通过，3323 个作业。既有 Qin、Mathlib 和 Huisken 结果随同回归。 |
| 外部 Lake 消费者 | 从根入口运行三库调用及公理断言，通过，3325 个作业。 |
| 公理 | 从根入口对 28 项声明分别运行 `assert_no_sorry` 与 `#print axioms`。三库的六个端点各自只含 `propext`、`Classical.choice`、`Quot.sound`，其他声明的输出也在允许的集合内。 |

可进一步研究二维参数曲面质量与像集 Hausdorff 面积之间的公式。TauCeti 的外在平均曲率与 varifold 第一变分仍待兼容的模块版本和单独验证；Gaussian Poincaré 的固定欧氏测度估计与 Huisken 的移动诱导面积具有不同前提。

## Ilmanen（1995）· 修正版定理 3

本节形式化 Tom Ilmanen 的 *Singularities of Mean Curvature Flow of Surfaces* 初稿第 6 页定理 3，证明使用第 5–6 页的式 (9)–(10) 和第 9–10 页的径向截断计算。[公开对照版](https://arxiv.org/pdf/2601.21133v1#page=6)

印刷式 (10) 写作任意 \(\varepsilon>0\)。由带权曲率积分改为单位球上的积分需要 \(1-\varepsilon\ge0\)。取 \(R=2\)，以平坦开圆盘适当嵌入开球，则 \(|A|=|H|=0\)、\(g=0\)、\(c'=1\)、\(D'=1\)。印刷式在 \(\varepsilon=13\) 的右端为 \(-8\pi/13\)。修正版使用 \(0<\varepsilon\le1\)，保留原常数和分支项。

设二维材料面光滑浸入到欧氏开球 \(B_R\) 且对该开球适当，\(R>1\)。积分在材料原像上，以诱导 Gram 面积计重。取 \(D'=\sup_{0<s\le R}\mu(B_s)/(\pi s^2)\)，\(c'\) 为材料域中遇到 \(B_1\) 的连通分支数。采用下述封帽亏格约定，有限值式为

\[
(1-\varepsilon)\int_{B_1}|A|^2\,d\mu
\le \int_{B_R}|H|^2\,d\mu+8\pi g-8\pi c'
+\frac{24\pi D'R^2}{\varepsilon(R-1)^2}.
\]

公开的 `correctedLocalCurvatureEstimate_of_smoothImmersion` 直接取进入开球的适当浸入及其内蕴三阶光滑性和微分单射性，适用于任意光滑二维材料面，包括空面。声明使用实际诱导面积、两种曲率、面积比、亏格与分支数，并把有限的 \(8\pi c'\) 移到左边，允许右端的非负项取无穷。原有 `RelativeImmersedSurfaceSlice` 入口仍可使用。其中 `correctedLocalCurvatureEstimate` 是有限均曲率能量及面积比、亏格上界下的实数积分形式，`finite_components_meeting_innerBall` 证明分支项是实际有限计数。[普通浸入入口](../LeanGeometry/Ilmanen1995/SmoothMaterialLocalCurvatureEstimate.lean) · [原图册入口](../LeanGeometry/Ilmanen1995/RelativeLocalCurvatureEstimate.lean) · [精确下游类型与空、非空实例](../test/LeanGeometryTests/IlmanenSmoothImmersion.lean)

### 式 (9) 与封帽亏格

对紧致正规截面 \(P\)，记实际载体和实际流形边界的连通分支数为 \(c(P)\) 与 \(b(P)\)。\(\chi(P)\) 是以二元域为系数的奇异同调 Euler 特征。每条边界圆封盘为 Euler 特征添一，因此按式 (9) 采用 \(g(P)=(2c(P)-b(P)-\chi(P))/2\)。该定义保留不可定向分支的半整数亏格，并按分支合计。实际切片定理将 \(-4\pi\chi(P)\) 化为 \(-8\pi c(P)+8\pi g(P)+4\pi b(P)\)，边界曲率项为对同一截面弧长测度的 \(2\int k_g\,ds\)，其中 \(k_g\) 取内指余法向符号。[原文式 (9)](https://arxiv.org/pdf/2601.21133v1#page=5) · [实际截面恒等式](../LeanGeometry/Ilmanen1995/RegularBallExteriorCurvatureIdentity.lean)

对一般材料域 \(U\)，本项目将两倍封帽亏格 `materialTwiceCappedGenus 2 U` 定义为其中所有紧致 \(C^2\) 子面的 \(\max(0,2c-b-\chi)\) 在扩展自然数中的上确界。每个子面的载体包含于 \(U\)，带实际边界，且其包含映射为 \(C^2\)。这个延拓提供式 (10) 所需的统一正规截面亏格上界。扩展估计代入 \(U\) 为原开外球的材料域，并用 \(4\pi\) 乘两倍亏格。[定义及截面比较](../LeanGeometry/Ilmanen1995/CompactSurfaceGenus.lean) · [扩展值估计](../LeanGeometry/Ilmanen1995/RelativeLocalCurvatureEstimate.lean)

此处交付的式 (9) 适用于证明中使用的正规球截面。任意紧浸入曲面的通用式 (9) 仍未独立登记。封帽亏格采用上面的 Euler 定义，尚未独立证明它与贴盘之后的闭曲面分类描述等价。

### 证明与验证范围

材料图上的三阶正则性用于逐片 Gauss–Bonnet，内蕴光滑性也给出平方距离的二阶光滑性。普通浸入入口在非空情形从原流形的图中选取可数覆盖，按真实 Gram 密度拼接质量，并用换图等式比较同一浸入的曲率。在空情形，诱导面积是空载体上的唯一测度，两种曲率积分、面积比、分支计数及奇异同调 Euler 亏格均为零。适用范围包括任意余维、自交及非紧材料域。相对适当性保证严格内球的闭原像紧致。证明在截断邻域内等距的辅助浸入上复用有限材料网格。正规截面的 Gauss–Bonnet、逐分支 Fenchel 界与带权估计使用同一个物理径向 coarea 测度。将截断估计中的面积和曲率平方积分传回原浸入后，再穷尽原开外球。

本分支的文献定理范围为修正版定理 3。独立复核核对原式的积分域、面积归一化、Euler 亏格、\(c'\)、系数和参数范围，并核验内蕴光滑性到平方距离的 Lean 证明。Qin 兼容层从现有固定提交生成奇异 Euler 特征和简单多边形三角剖分所需模块，沿用仓库的来源及许可证记录。[Qin 兼容构建](qin-integration.md) · [许可与来源](../compat/qin/NOTICE)

在初次发布提交 `527c031ceb5ce0db8a92e8aa5d0b26a1d7246ff4`，三个公开结果的传递源码导入闭包含 574 个 `LeanGeometry.Ilmanen1995` 模块。沿三个结果的已编译类型和证明项递归追踪常量，包括项目定义、定理体及归纳类型的生成声明，其中 **502 个 Ilmanen 模块**含被实际引用的常量。其余 **72 个 Ilmanen 模块**随源码导入闭包编译，属于这个版本的模块级构建范围。

以 `dfd9412437572533f7bc7ae4dc8ab44e1c74235e` 为基线，清空项目和仓内兼容层的构建产物后，Lean 4.35.0 的 `lake --rehash build --wfail` 通过（4,571 个作业）。`lake test` 与 `lake test --wfail` 均通过。独立的 `import LeanGeometry` 探针复查三个发布声明的精确类型及 `assert_no_sorry`。三个声明的 `#print axioms` 各只列出 `propext`、`Classical.choice` 和 `Quot.sound`。解析到的 13 个 Git 依赖均符合基线锁文件。

C1 复核后的普通浸入入口补齐了空材料面的量词。可单独运行只导入公开入口、核对完整声明并调用两个实例的测试。库测试同时执行 `assert_no_sorry`，覆盖原入口、新入口及其面积和曲率定义。

```sh
lake --rehash build --wfail
lake test
lake test --wfail
lake env lean -DautoImplicit=false -DwarningAsError=true test/LeanGeometryTests/IlmanenSmoothImmersion.lean
```

本次复验使用 Lean 4.35.0。清空项目及仓内兼容层的构建产物后，严格构建通过 4,575 个作业。普通和严格测试各通过 4,577 个作业，单导入下游测试也通过。对新增模块、修改的曲率模块、测试实例及受影响根声明共 99 个内核常量检查传递公理，结果均在 `propext`、`Classical.choice`、`Quot.sound` 之内。13 个 Git 依赖与原锁一致。

## De Lellis–Spadaro · Q-valued functions

[PR #6](https://github.com/FilSid/LeanGeometry/pull/6), contributed by Yijie Miao,
introduced a standalone partial formalization. The implementation now lives in
`LeanGeometry/GMT/QValued/` under `LeanGeometry.QValued` and is built by the
root Lean/Mathlib toolchain. The matching metric and intrinsic Sobolev
definitions are shared by its paper-specific results, not duplicated.

[Source-to-declaration map, attribution, and exclusions](../papers/DeLellisSpadaro-QValuedFunctionsRevisited/README.md) ·
[Public-entry tests](../test/LeanGeometryTests/QValued.lean).

The port preserves all 28 proof/support modules and their statements. Besides
module/namespace moves, the only source adaptations are two Mathlib 4.35
theorem spellings in one interval norm calculation and explicitly binding the
previously auto-bound radial target type `Z`. No root dependency revision
changed. On Lean 4.35.0, `lake build LeanGeometry.GMT.QValued --wfail` passed
and a transitive audit of all 335 package declarations (155 private) found no
axioms outside `propext`, `Classical.choice`, and `Quot.sound`.

### 2026-12-12 · DLS 区间极小解与小球收缩

基线 `5ffad9f7ffd6`，证明和测试版本 `83d3b94a9d55`。沿用 Lean 4.35.0 与原有依赖锁定。对照 [arXiv:0803.0060v4](https://arxiv.org/abs/0803.0060v4) 及[作者勘误](https://www.math.ias.edu/delellis/sites/math.ias.edu.delellis/files/Errata_memo3.pdf) §2.1 和第 (14) 条。声明位于 `LeanGeometry.QValued`，见[逐条索引](../papers/DeLellisSpadaro-QValuedFunctionsRevisited/README.md)和[公共入口测试](../test/LeanGeometryTests/QValuedInterval.lean)。

| 原文范围 | 证明及陈述核对 |
| --- | --- |
| 定义 0.5–0.7、定理 0.8–0.9，pp. 3–4 | 有界实区间，a < b。对所有距离探针取连续代表的端点迹。由命题 1.2 得到子区间的积分控制，再由 `interval_energy_gap` 配方得到精确能量。以 `isIntervalDirMinimizing_iff_trace_comparison` 核实比较类覆盖所有同迹 Sobolev 代表。任意两个端点的最小能量是 G²/(b−a)，允许两端相同。 |
| 定理 1.7，p. 12 | 有序乘积空间中取所有包含给定像集的塌缩中心闭球的逆像之交。最近点投影保持置换对称性，从而同一延拓对每个中心都保留公式 (1.8) 的半径界。数据集非空。实直线上精确保留原 Lipschitz 常数，一般源的延拓系数仍依赖目标维数。 |
| 引理 3.7，pp. 36–37、勘误 §2.1 | 从已有的 Hirsch 径向收缩证明移植并加强。同点严格不等式导致 0 < 0。即使分开两点，原环带公式在 5/4 与 7/4 也保持距离。`dls_lemma_3_7_uniform_of_separation` 在 0 < r 且 4r < s(T) 时先选一个收缩映射，对每个 ε > 0 再选 δ > 0。勘误使用 8r < s(T)。没有从逐对严格缩短直接推断逐点严格梯度下降。 |
| 命题 3.5、3.6，pp. 36–37 | 区间最大值原理由测地线三角等式与校正收缩推出。由 `dls_double_separation_constant_le` 和严格聚类估计，在原 α(Q) 下取得 8r < s(S)，补足 (3.12)–(3.13) 单独不能推出的正余量。小球内分块的匹配距离平方精确相加，故区间上的两个因子都极小。Q ≥ 2 时包括塌缩中心。Q = 1 的常值例排除了两个正重数的拆分。 |
| 定义 0.10、定理 0.11、命题 3.22 的一维步骤，pp. 4、49–52 | 任意维数得到奇点集相对闭性及连续映射的 (3.55) 下半连续性。区间上利用最优配对的换位不等式，证明仿射分支在内点相遇则恒同，端点允许相遇。若均值为零且存在内部全重数点，则能量为零。未证明二维吹起极限的存在或分类。 |
| 引理 3.23，pp. 49–50、勘误第 (14) 条 | 用 Mathlib 的 `HarmonicOnNhd` 表述调和性。实区间上拉普拉斯算子为二阶导数，调和函数是仿射函数，故在有界区间上自动具有有限能量。按连续端点极限取代表后，逐支加上调和函数仍极小。 |

**验证与审阅。** `lake build LeanGeometry.GMT.QValued --wfail`、`lake build --wfail`、`lake test --wfail` 均通过。测试从 `import LeanGeometry` 调用，含双值端点 2⟦0⟧ 和 ⟦0⟧+⟦1⟧ 的单位区间例，验证能量为 1 且无内部奇点。本次新增或公开的 113 个接口含 103 条定理和 10 个定义，包括辅助结果与移植。另复查命题 1.6 的两个入口和引理 3.8。116 项 `assert_no_sorry` 和 `#print axioms` 的公理均为 `propext`、`Classical.choice`、`Quot.sound`。独立临时探针对全部 49 个主题文件和总入口运行 `Lean.collectAxioms`，共检查 535 个声明，其中 233 个私有，未发现其他公理。

本轮由独立代理交叉核对声明与原文，复核后补入任意同迹竞争者的比较及内部碰撞的端点限制。证明由 Lean 检查。合作仓库维护者尚未审阅该版本。下一步为一般有界 Lipschitz 域上的迹、紧性和 Dirichlet 极小解存在性。定理 0.11 的奇点计数与维数界、定理 0.12 和命题 5.1 仍待完成。

### 2026-12-12 · DLS 定理 0.8 的高维变分迹、紧性与边界值

基线 `9790520c72ca`，证明与测试版本 `2f89bf246a4f`。依据 [De Lellis–Spadaro, arXiv:0803.0060v4](https://arxiv.org/abs/0803.0060v4) 第 3–4、25、30–31、59–60 页和[作者勘误 §1](https://www.math.ias.edu/delellis/sites/math.ias.edu.delellis/files/Errata_memo3.pdf)。[原文与 Lean 对照表](../papers/DeLellisSpadaro-QValuedFunctionsRevisited/README.md#theorem-08-in-arbitrary-positive-source-dimension) · [公共入口测试](../test/LeanGeometryTests/QValuedDirichlet.lean)

**已经证明的高维结论。** 任意正维欧氏空间的有界开集、任意重数、有限维实赋范目标空间，给定任意内蕴 W¹,² 映射 g。`dls_dirichlet_exists` 给出同一变分迹类中的极小元。对每个构型 T，要求 G(f,T) − G(g,T) 属于 W¹,²₀，即在 W¹,² 范数下能由光滑紧支函数逼近。每个 T 可有自己的例外零测集。所有 W¹,² 竞争者都有唯一能量，能量按原文取各坐标最小导数上界的平方积分之和，无 1/2 因子。定义和比较类分别见 [DLSFixedTrace](../LeanGeometry/GMT/QValued/DLSFixedTrace.lean) 与 [DLSDirichlet](../LeanGeometry/GMT/QValued/DLSDirichlet.lean)。

| 核对项 | 证明和范围 |
| --- | --- |
| 定义 0.5–0.7、2.9 | `dls_probe_w1p` 把分布偏导数组装成 TauCeti 的实值 W¹,² 元素。`hasZeroProbeTrace_sub_iff` 利用弱导数唯一性识别值和梯度。`sameSobolevTrace_of_continuousOn_closure` 证明闭包连续代表若边界逐点相同，就在同一变分迹类。 |
| 命题 2.10、2.11 与 4.6 中存在性证明所需的紧性 | `dls_probe_norm_bound` 用零迹 Poincaré 不等式控制范数。`dls_zero_trace_ball_compact` 用 Hilbert 对偶、弱紧性和 TauCeti 的零迹 Rellich 定理得到紧像。`dls_metric_compactness` 对可数稠密探针作对角抽取，再由闭球紧性及一致可积性得到匹配距离的强 L² 收敛。`dls_fixed_trace_closed` 保持变分迹。`dls_fixed_trace_compactness` 仅需同一变分迹和一致能量上界，极限能量至多为原序列的下极限。 |
| 勘误 §1 和公式 (2.21) | `dls_energy_lsc` 先沿逼近能量下极限的子列，同时抽取所有坐标的 L² 弱极限界。固定 T 后才用 `dls_weak_probe_closed` 对偏导再次抽取。由 `dls_errata_weak_limit_bound` 得到与 T 无关的共同上界。再用 `dls_weak_sum_sq_le` 得下半连续性。极限的 Sobolev 正则性由证明得到。 |
| 定义 0.7、命题 2.10 和公式 (4.11) 的边界值层面 | 取 ∂Ω 上的 (m−1) 维 Hausdorff 测度。实值迹用内球交集上的平均极限表示，另以 `HasMeanTrace` 表达绝对偏差均值趋零。`HasSobolevTrace.unique` 证明几乎处处唯一。`dls_boundary_reconstruction` 在可数稠密族上同时取内侧极限，得到可测的 Q 值边界映射。假设实值迹存在后，`HasSobolevTrace.metric_mean` 和 `HasSobolevTrace.lipschitz_trace` 给出匹配距离平均收敛和实值 Lipschitz 测试函数的平均迹。 |
| 定理 0.8 的边界值形式 | [dls_zero_mean_trace](../LeanGeometry/GMT/QValued/DLSZeroBoundary.lean) 只需实值迹存在。对 w ∈ W¹,²₀，选择紧支逼近 φₙ 使 n·abs(w−φₙ) 的 W¹,² 范数至多为 2⁻ⁿ。级数和在边界的有限平均极限迫使 w 的平均迹为零。由此 `dls_dirichlet_attains_trace` 保证变分极小元取给定边界值。加入下述反向逼近后，[DLSBoundaryCompactness](../LeanGeometry/GMT/QValued/DLSBoundaryCompactness.lean) 中的 `isDirMinimizing_iff_trace_comparison`、`dls_boundary_trace_closed`、`dls_boundary_compactness` 和 `dls_dirichlet_of_zero_approximation` 对原文边界比较类成立。 |

**版本 `2f89bf246a4f` 留下的两个标量命题，已在下方版本 `99968cd783ff` 证明。**

1. `ScalarTraceExists Ω` 要求每个实值 W¹,² 函数具有 L² 边界值，且在几乎每个边界点 y，Ω ∩ B(y,r) 上相对该边界值的绝对偏差均值随 r 下降到零而趋零。
2. 每个满足上述平均零迹的实值 W¹,² 函数都属于 W¹,²₀。反方向已经在第 1 项条件下证明。TauCeti 的半空间与全局 Lipschitz 上图域迹核结果还需局部化并与此平均值定义对接。

在该版本中，这两项是 Lean 声明和测试的显式前提。命题 2.10 关于 ξ 的嵌入刻画、一般 p 的迹理论、命题 2.11 与 4.6 的全套嵌入、定理 0.9 及后续高维正则性仍待推进。

**临界紧性订正。** 命题 2.11(iii) 和备注 4.7 写出的临界 Hölder 紧性在 m = Q = 1、p = 2 已有反例。取正整数 k，函数为 min(kx,1/k)。函数一致趋零，弱导数平方积分为 1，临界半范数恒为 1。`dls_endpoint_no_subsequence_open` 排除在 (0,1) 上按临界 Hölder 范数收敛的子列，闭区间版亦已证明。实值情形的 `dls_interval_subcritical_compact` 从函数和导数上界的一致 L² 界得到同一个子列，对每个 0 < β < 1/2 都在相应 Hölder 范数下收敛。端点的连续估计仍成立。高维变分存在性证明未使用临界 Hölder 紧性。

**验证与复核。** 固定 Lean 4.35.0 和原依赖锁。新增 22 个模块，含 82 条公开定理、13 个定义。`lake build LeanGeometry.GMT.QValued --wfail`、`lake build --wfail`、`lake test --wfail` 依次通过 3,359、5,191、5,201 个作业。公共入口测试包括平面单位圆盘上的双值数据 x ↦ ⟦x₁⟧ + ⟦x₂⟧、原序列 liminf、不预设极限正则性、显式标量条件和端点修正。95 项 `assert_no_sorry` 及 `#print axioms` 逐项通过，均为 `[propext, Classical.choice, Quot.sound]`。临时 `Lean.collectAxioms` 探针对 71 个主题文件和总入口检查了 741 个声明，其中 300 个私有，未检出其他公理。两轮独立代理复核分别检查勘误的量词次序、能量比较类及边界重构、级数支配论证。联编时发现的局部实例重名已修复。仓库维护者尚未审阅，本记录保留上述条件与缺口。

### 2026-12-12 · PR #14 合并核验

Yijie Miao 的 [#14](https://github.com/FilSid/LeanGeometry/pull/14) 以 `5ffad9f7ffd6` 为基线。独立检查了 [`dc787845496c`](https://github.com/FilSid/LeanGeometry/commit/dc787845496c6f5eb01f174b62a6e38ef4df0e82)，[合并提交](https://github.com/FilSid/LeanGeometry/commit/6e2d99a161cc95397d7edd10a06c60618922a6a8) 与该提交的 Git 文件树均为 `742a38fd925c4a57473540e23e2492585aa8a842`。本次核验覆盖 Lean 声明、证明、依赖和[论文索引](../papers/DeLellisSpadaro-QValuedFunctionsRevisited/README.md)中列明的范围。未能直接取得论文 v4 和勘误 PDF，原文逐条比对沿用上文贡献者记录。

| 入口 | 独立核验结果 |
| --- | --- |
| [区间迹](../LeanGeometry/GMT/QValued/DLSIntervalTrace.lean#L92) | 竞争者可取任意同迹 Sobolev 代表。区间长度为正，允许两端相同。相同端点的极小能量为零。 |
| [固定变分迹](../LeanGeometry/GMT/QValued/DLSDirichlet.lean#L93) | 正维欧氏空间、有界开集、任意重数、有限维实赋范目标和 W¹,² 数据。每个距离探针差须属 W¹,²₀。由 Sobolev 成员资格推出每个竞争者有唯一能量。弱极限的公共导数界在选探针前取得。 |
| [边界比较](../LeanGeometry/GMT/QValued/DLSBoundaryCompactness.lean#L116) | 取到边界迹需要标量平均迹存在性。比较所有同边界值映射还需平均零迹推出 W¹,²₀。#14 合并时这两步仍待证明，后续由 [#16 的标量迹定理](../LeanGeometry/GMT/QValued/DLSSobolevTrace.lean#L54-L76)补齐。 |
| [临界反例](../LeanGeometry/GMT/QValued/DLSEndpointCounterexample.lean#L79) | 逐项核对了单值距离探针的导数界、函数平方积分至多为 1、导数平方积分等于 1。固定迹变分证明只用强 L² 紧性。 |

Lean 4.35.0 下 `lake build --wfail`、`lake test --wfail`、`lake test` 和 [PR CI](https://github.com/FilSid/LeanGeometry/actions/runs/48930559998) 通过。分别只导入 `LeanGeometry` 与 `LeanGeometry.GMT.QValued` 的独立调用通过。回归用例已纳入[区间测试](../test/LeanGeometryTests/QValuedInterval.lean)与[变分测试](../test/LeanGeometryTests/QValuedDirichlet.lean)。

`lake env leanchecker -v LeanGeometry.GMT.QValued` 重放 72 个模块。逐项调用 `Lean.collectAxioms` 检查 741 条记录，其中 300 条私有。两个既有模块都生成了 `pairingCost.eq_1`，按名称去重后共 740 项。另在独立进程中遍历定义、证明和类型引用的 58,339 个不同常量，公理并集为 `propext`、`Classical.choice`、`Quot.sound`。

### 2026-12-12 · DLS 定理 0.8 在有界 Lipschitz 开集上的证明

基线 `dc787845496c`，证明与测试版本 `99968cd783ff`。对照 [De Lellis–Spadaro, arXiv:0803.0060v4](https://arxiv.org/abs/0803.0060v4) 引言的域约定、定义 0.5–0.7 与定理 0.8（第 2–4 页）、命题 2.10–2.11（第 25 页）、§2.3.2（第 30–31 页）、公式 (4.11)（第 59 页）及[作者勘误 §1](https://www.math.ias.edu/delellis/sites/math.ias.edu.delellis/files/Errata_memo3.pdf)。[论文对照表](../papers/DeLellisSpadaro-QValuedFunctionsRevisited/README.md#theorem-08-in-arbitrary-positive-source-dimension) · [完整声明和证明](../LeanGeometry/GMT/QValued/DLSTheorem08.lean) · [从公共入口调用的测试](../test/LeanGeometryTests/QValuedTrace.lean)

**数学结论**　任意正维欧氏空间中的有界 Lipschitz 开集 Ω，给定任意 Q 值 Sobolev 映射 g ∈ W¹,²，存在与 g 同迹的 Dirichlet 能量极小映射 f。对每一个与 g 同迹的 W¹,² 竞争者 v，Dir(f, Ω) ≤ Dir(v, Ω)。这里的唯一性结论仅涉及几乎处处意义下的迹和每个映射的能量。

**声明审核**　`LeanGeometry.QValued.dls_theorem_0_8` 的三个输入是 `IsDLSLipschitzDomain Ω`、`IsBounded (Ω : Set X)` 和 `MemMetricSobolev Ω 2 g`。源空间 X 为 `Source (n+1)`，n 为自然数，覆盖所有正维数。[域定义](../LeanGeometry/GMT/QValued/DLSTraceChartGeometry.lean) 允许每个边界点自行选邻域、平移、正交坐标和 Lipschitz 常数，仅在该邻域的切向投影上要求图函数满足 Lipschitz 条件。目标 E 为有限维实赋范空间，涵盖论文的欧氏目标。重数 Q 任意。边界测度为限制在 frontier 上的余维一 Hausdorff 测度。结论给出 f、共同边界值 a 和能量 D。每个竞争者 v 可另选边界代表 b，只需 b 与 a 在边界几乎处处相等。`dls_dirichlet_of_trace` 以给定迹的一个 Sobolev 延拓为输入，对每个同迹的 Sobolev 竞争者同时给出其能量和比较不等式。

| 证明环节 | Lean 依据 |
| --- | --- |
| 平坦边界与局部图 | [dls_flat_slices](../LeanGeometry/GMT/QValued/DLSFlatSlices.lean) 通过反射和光滑逼近控制法向切片偏差。[dls_cylinder_differentiation](../LeanGeometry/GMT/QValued/DLSTraceCylinder.lean) 推出柱体之间可测集上的均值收敛。体积保持的双 Lipschitz 图与[双向测度估计](../LeanGeometry/GMT/QValued/DLSTraceChartMeasure.lean) 将结论移到物理球与域的交集。 |
| 两个标量结果 | [IsDLSLipschitzDomain.scalarTraceExists 和 scalarTraceKernel](../LeanGeometry/GMT/QValued/DLSSobolevTrace.lean) 由紧边界上的截断与拼接得到 L² 迹存在。零迹函数局部拉回半空间，应用 TauCeti 的迹核定理，再将光滑紧支逼近拼回原域。反向用已有 `dls_zero_mean_trace`。 |
| 经典迹算子与定义 0.7 | [dlsScalarTrace](../LeanGeometry/GMT/QValued/DLSTraceOperator.lean) 是有界线性算子。其核为 W¹,²₀，对闭包连续代表取边界限制。全空间延拓和稠密性给出唯一性。由常数 1 的迹得到边界测度有限。`dls_sobolev_trace_iff_probes` 将球平均定义与每个 T 的实值迹等式等同，各 T 可有单独的例外零测集。 |
| 紧性及极小性 | `trace_exists`、`sameTrace_iff`、`trace_closed` 和 `trace_compactness` 证明 p = 2 的迹存在、唯一、同迹判别、弱序列闭性及固定迹下的能量有界序列紧性。`minimizing_iff` 识别比较类。另由[标量紧嵌入](../LeanGeometry/GMT/QValued/DLSTraceRellich.lean) 得到 [IsDLSLipschitzDomain.rellich](../LeanGeometry/GMT/QValued/DLSRellich.lean)。不固定迹时，一致能量界与到某一固定构型的 L² 距离界给出强 L² 收敛子列，极限属于 W¹,²，能量至多为原序列的下极限。 |

**验证**　沿用 Lean 4.35.0 及原依赖锁，新增 17 个模块、56 条公开定理、10 个公开定义和 1 个结构。`lake build LeanGeometry.GMT.QValued --wfail`、`lake build --wfail` 和 `lake test --wfail` 分别通过 3,405、5,235 和 5,246 个作业。公共入口测试覆盖两个标量结论、算子核、无固定迹紧性、一般欧氏目标的逐探针迹等式和比较，以及单位圆盘上双值边界数据 x ↦ ⟦x₁⟧ + ⟦x₂⟧。新增 67 项 `assert_no_sorry` 和 `#print axioms` 均通过。`DLSTraceChart` 结构不依赖公理，其余 66 项均为 `[propext, Classical.choice, Quot.sound]`。运行 `lake env lean test/independent/QValuedAxioms.lean` 可[复查所有已导入的 Q 值模块](../test/independent/QValuedAxioms.lean)。本次对含总入口在内的 89 个模块检查了 989 个声明，其中 450 个私有，未检出其他公理。

**复核与范围**　独立代理对照论文复查了域条件、迹的量词和竞争者范围，并核对勘误要求的共同导数界在固定 T 以前选取。另一次复核检查了截面估计、均值极限和图测度转换。Lean 检查已通过，尚无维护者人工审阅或作者对声明的确认。本次结论覆盖定理 0.8。命题 2.10 的一般 p 及 ξ 刻画、命题 2.11 和 4.6 的其他指数、定理 0.9 等高维正则性结果仍待推进。临界 Hölder 紧性按上条记录的反例和订正单独处理。

### 2026-12-12 · 圆周分解、Sobolev 微分、增长估计和最大值原理

数学代码与公共入口测试见 `b210bfa`。[逐项索引](../papers/DeLellisSpadaro-QValuedFunctionsRevisited/README.md#circle-data-metric-gradients-and-interior-estimates) 沿用 arXiv:0803.0060v4 和作者勘误。以下为 Lean 检验情况，尚待独立复核与作者确认。

- 命题 1.5 在闭角区间上使用首尾相同的连续代表，证明不可约分解、支撑与覆盖刻画以及参数化计数。区间外统一延为零。引理 1.8 的范数球面版兼含上确界范数的立方体，欧氏立方体的常数仍需核对。
- 定理 2.4、命题 2.20、4.1–4.3 覆盖公共梯度界、稠密探针上确界、内蕴度量完备性、嵌入与能量识别。嵌入和失真常数在源维、域、指数与函数之前选定。命题 2.10、4.5 补齐 p = 2 时的经典迹判据，一般指数另行处理。
- 命题 2.14、4.8 按每个球心和几乎处处半径的增长条件证明。由可数探针重建同一个本质极限代表，对所有内球得到 C(m,α,δ)√A 的估计。截断径向幂排除对 α 一致的常数，偏心锥排除仅同心球的解读。式 (4.5) 在两点计数测度下有反例，订正为先按分片选取函数再取整体范数。均已实现反例及订正。
- 命题 3.5 对任意正维有界 Lipschitz 开集成立，允许半径为零。把勘误的收缩与标量超额距离配对，证明 `dls_joint_energy_le`。极小性、零迹和 Poincaré 不等式给出域内界。引理 4.10、4.11 已给出可分 Banach 等距嵌入和带权积分估计。

验证时使用当前工作区与原依赖锁，`lake build --wfail` 和 `lake test --wfail` 通过。公共入口 148 个断言均通过 `assert_no_sorry` 与 `#print axioms`。同期工作区包含正在推广的一般 p 标量辅助结果，`lake env lean test/independent/QValuedAxioms.lean` 在 124 个模块内检查了 1,377 个声明，含 635 个私有声明，仅依赖 `propext`、`Classical.choice`、`Quot.sound`。定理 0.8 再次通过。后续需处理 3.6 的能量分解、一般 p 及正则性与奇异集的其余步骤。

### 2026-12-12 · 延拓、紧嵌入和极小映射分裂

代码与测试 `16ab560`，[逐项声明和范围](../papers/DeLellisSpadaro-QValuedFunctionsRevisited/README.md#uniform-extension-compactness-and-decomposition)。来源仍为 arXiv:0803.0060v4。以下项目均经 Lean 核验，尚待独立审阅与作者确认。

- 定理 1.7 的 `dls_theorem_1_7` 用有界重叠球覆盖和单纯形延拓得到 C(m,Q)，在选目标维数前固定常数。非空数据下同时保持所有塌缩中心球界，系数为 1。引理 1.8 的欧氏立方体版本已经覆盖拓扑边界，尚有 √m 因子。
- 命题 2.11(i–ii)、4.6 的 `dls_proposition_4_6` 在 1 ≤ p ≤ m、1 ≤ q < ∞、1/p − 1/m ≤ 1/q 时给出连续嵌入，严格不等式时给出强收敛子列。标量推广保留原 p = 2 入口。p > m 的连续与次临界紧嵌入另行处理。
- 命题 3.6 的 `dls_proposition_3_6` 使用原分解常数与 3.5，将边界小球估计传到域内。分裂能量界由双探针和 4.2 得到。合并的竞争者允许支撑重合。由比较得到分别极小和能量等式，结论对 Q ≥ 2 成立，Q = 1 的正重数障碍已在区间部分说明。

`lake build --wfail`、`lake test --wfail` 通过，新增 54 个公开声明从入口检查预期类型或依赖，均通过 `assert_no_sorry` 与 `#print axioms`。独立审计 `test/independent/QValuedAxioms.lean` 在 138 个模块中检查 1,517 个声明，含 707 个私有声明，仅出现三项标准公理。

## De Lellis–Spadaro 的全指数迹、逼近与圆周能量

代码版本 `2c46395`，对应 arXiv:0803.0060v4 第 2.2 节、第 3 章引理 3.12、第 4.2 节。[声明及源码链接](../papers/DeLellisSpadaro-QValuedFunctionsRevisited/README.md#all-exponents-approximation-and-circle-energy)。

- 命题 2.5 和 4.4 使用极大函数截断、延拓及内蕴度量。两区间反例说明，若要求 Lipschitz 常数不超过 λ，则一般有界 Lipschitz 开集上的式 (2.9) 需保留 p 依赖。已证系数为 $4^m C^p$。式 (4.6) 的纯梯度估计在不连通域上失效，已证连通域上的订正版和例外集衰减。
- 命题 2.10 和 4.5 的迹存在唯一性、嵌入刻画、式 (4.11) 已覆盖 $1≤p≤∞$。有限指数用半空间切片、图册及稠密性，无穷指数用本质上界。已核对与原有定理 0.8 的算子一致。弱闭性需按指数另核。
- 命题 2.11(iii) 与备注 4.7 的订正版包含所有 $p>m$。保留临界 Hölder 估计，借助 Ascoli 定理和插值在每个较小正指数得到同一收敛子列，临界紧性反例仍适用。
- 引理 3.12 已证圆周能量的 $1/Q$ 因子、复幂根分支及 Jacobian 换元。圆盘内部的弱导数识别继续进行。
- `lake build --wfail`、`lake test --wfail`、146 项公开声明的 `assert_no_sorry` 和 `#print axioms` 通过。`test/independent/QValuedAxioms.lean` 检查 167 个模块的 1,896 条声明，含 894 条私有声明，公理仅 `propext`、`Classical.choice`、`Quot.sound`。形式证明已由 Lean 检查，独立对照原文及作者冻结确认待办。

## De Lellis–Spadaro 的近似微分、弱闭性、流形估计与调和重心

代码版本 `2b9cedf`，对应 arXiv:0803.0060v4 第 2.2、3.3、3.6、4.2 节。[定理名、常数和源码](../papers/DeLellisSpadaro-QValuedFunctionsRevisited/README.md#approximate-differentials-trace-closure-and-harmonic-splitting)。

- 2.7、2.8、2.17 及备注 2.18–19 已通过。密度一点上的近似微分按标记唯一，给出分支能量和正交基不变性。2.8 中复合后两张重合的分支需有相同微分，交叉分支反例已证。
- 定义 2.9 用匹配距离的强 Lᵖ 收敛和最小梯度的 Lᵖ 范数一致有界表述。2.10、4.5 中同指数固定迹类的弱闭性在 $1<p≤∞$ 已证，使用薄边界层的梯度 L¹ 估计。p = 1 的分段线性函数列反例同时覆盖印刷的 W¹,² 类和同指数类。
- 2.12 和 4.9 在连通、闭包紧的 Lipschitz 黎曼域上，使用图册、黎曼体积、正交标架及有限覆盖拼接。另有 proper 度量下的有界版本。一般不完备流形仅度量有界的反例在处理。
- 3.12 的弱导数、内部能量、实际边界迹与圆周能量已合并。3.23 的重心极小性来自正交分解，Weyl 引理给出调和代表，Green 恒等式证明 W¹,² 调和平移保持极小性。单位圆盘平移到圆心 1 后，$z^{-3}$ 的范数不可积，否定全局问题中无条件的调和平移。
- `lake build --wfail`、`lake test --wfail`、153 条公开声明的 `assert_no_sorry` 和 `#print axioms` 通过。独立审计 205 个模块中 2,431 条声明，含 1,191 条私有声明，公理仅 `propext`、`Classical.choice`、`Quot.sound`。独立文献复核与作者冻结确认待办。下一步为变分、球面切片、插值和比较估计。

## 2026-12-12 · DLS 二维圆盘比较与黎曼域假设

代码版本 `09cd1b6`。按 arXiv:0803.0060v4 的命题 3.10 和式 (3.19)、(3.27)，
`dls_proposition_3_10_planar` 在任意圆盘、正重数和正目标维数下给出
$D(B_r)\le QrD(\partial B_r)$。输入含球内极小性、同一映射的能量、迹与弧长能量。
`dls_planar_competitor` 分解圆周环路，对每个展开分量去平均后径向填充，
由 Wirtinger 不等式和引理 3.12 控制能量。还需嵌入一般域的几乎处处球面切片，
并处理高维严格改进。

按命题 2.12、4.9 的有限内禀直径和相对边界局部图解释，
`dls_poincare_bounded_counterexample` 在不完备的二维尖点流形上构造反例。
坐标弱导数用相对紧坐标片，函数与导数取全局可积性。相对紧情形和 proper
环境的证明见前项。`dls_toSphere_eq_smul_riemannianVolume` 给出极坐标方向
测度与单位球面黎曼体积的正有限比例关系。

`lake build --wfail`、`lake test --wfail`、93 个公开声明的占位与公理检查通过。
`test/independent/QValuedAxioms.lean` 覆盖 220 个模块、2,712 个声明，
含 1,343 个私有声明。只出现 `propext`、`Classical.choice`、`Quot.sound`。
数学陈述独立审阅和作者确认尚待完成。

## 2026-12-12 · DLS 一阶变分、球面积分与频率

代码版本 `7b96882`。依据 arXiv:0803.0060v4 第 33–46 页及勘误第 9、12、13 项。
`dls_inner_variation`、`dls_outer_variation` 和 `dls_proposition_3_2`
从极小性证明命题 3.1、3.2。秩一剪切、目标变分、径向原函数测试与极坐标
积分给出 (3.3)、(3.5)–(3.7)。`IsDirMinimizing.mono` 利用零延拓与拼接
局部化。`dls_ae_planar_boundary_energy` 给出几乎处处圆周上的迹和切向能量。

`dls_hasDerivAt_height` 和 `dls_zero_of_height_eq_zero` 在连续代表下逐半径成立。
`dls_theorem_3_15` 给出零球或者频率非负、局部绝对连续、单调不减和有限零尺度极限。
`dls_frequency_derivative` 保留勘误第 13 项的因子 2 并刻画等号。
`dls_corollary_3_18` 和 `dls_log_height_derivative` 覆盖 (3.42)–(3.44)
的内部半径，正高度假设下能量估计另需 $I(t)>0$。外端点的迹及定理 0.9
的连续代表衔接待完成。非零常值极小映射给出严格正性的反例。单值恒等映射
验证 (3.22) 应为切向能量的两倍，(3.41) 在半径 2 时缺少归一化因子。
完整齐次性等价命题另行处理。

`lake build --wfail`、`lake test --wfail`、151 个新增公开声明的
`assert_no_sorry` 与 `#print axioms` 均通过。独立审计覆盖 262 个模块、
3,248 个声明，含 1,692 个私有声明。只出现 `propext`、`Classical.choice`
和 `Quot.sound`。独立数学陈述审阅与作者确认尚待完成。

## Q 值映射的球面限制与齐次性

`69c0521` 证明了任意正维数的球面切片上界、环域插值 2.15 和 4.12 的结论、二维 3.9 与 0.9 的最优指数，以及正高度条件下的 3.16 与订正后的 (3.41)。4.12 采用外在嵌入方法，勘误中的独立内蕴路线仍待验证。高维 3.10 的径向延拓给出了非严格系数。全仓严格构建和测试通过，新增 147 项公开声明检查。独立审计覆盖 304 个模块中的 4,004 个声明，只用三项标准公理。尚待独立数学审阅与作者确认。

## Q 值映射的高维能量比较与极小映射紧性

`a71d4ee` 证明了推论 2.16、命题 3.20，以及固定目标维数下的高维 3.10、3.9 和 0.9。3.10 的系数严格小于 $1/(m-2)$。当前证明中的高维指数可能依赖目标维数，原文的统一指数仍需补证。严格构建与测试通过，新增 65 项公开检查。独立公理审计覆盖 326 个模块、4,435 个声明，只用三项标准公理。尚待独立数学审阅与作者确认。

## Q 值映射的切映射与统一球面估计

`7d35373` 证明了 3.19 的连续代表版及规范代表版，包含极限频率、局部一致收敛、齐次性、每个有界开集上极小性及单位球能量归一。3.18 覆盖闭球连续且高度正的外端点，3.24 已证平移对称性。球面高阶矩与小直径比较的常数已与目标维数无关。严格构建与测试通过，新增 75 项公开检查。独立审计覆盖 342 个模块的 4,812 个声明，只用三项标准公理。尚待独立数学审阅与作者确认。

## Q 值函数的统一正则性、柱状降维及平面满重集

提交 `99914c5` 对应 De Lellis–Spadaro v4 的定理 0.9、3.9、命题 3.10、引理 3.24 及命题 3.22 平面情形。公开入口见[论文对照表](../papers/DeLellisSpadaro-QValuedFunctionsRevisited/README.md)。
`dls_pinch_energy` 只在分裂失去恒等性的区域插值，结合球面尾部控制后，`dls_proposition_3_10_uniform` 的严格比较常数和 `dls_theorem_0_9` 的指数均先于目标维数选定。`dls_theorem_3_9_endpoint` 证明原文在 m=2、Q=1 时的两个要求矛盾，`dls_theorem_3_9` 包含指数 1。
`dls_lemma_3_24` 由柱状能量和长柱比较证明降维后的极小性。`dls_proposition_3_22_planar` 用重心消去、两次放大与平移不变性维数界证明平面满重集二择一。一般维数的满重集估计及奇异集估计还需单独证明。

已通过 `lake build --wfail`、`lake test --wfail`、117 项公开声明的占位证明及公理检查。独立检查包含 366 个模块的 5,482 项声明，含 3,410 个私有声明，公理仅有 `propext`、`Classical.choice`、`Quot.sound`。陈述已自查，独立数学复核及作者确认仍待完成。

## Q 值函数的满重集、奇异集及二维分支

提交 `0a37643` 完成命题 3.22 和定理 0.11，补齐推论 3.18 的外球面迹，并推进命题 5.1、5.2。[论文对照表](../papers/DeLellisSpadaro-QValuedFunctionsRevisited/README.md)列出各项公开声明、原文位置及范围。
`dls_dimH_of_tangents` 结合开覆盖与紧性，把切映射零点集的维数界传给原映射。每次在平移对称子空间外放大，极限增加一个独立方向。继而用实调和函数的解析性和按重数分裂证明 `dls_theorem_0_11`。第 5 章已得到有理齐次次数、复幂分解、支撑分离与 5.2 缺少中心条件的反例。整数次数、无零分支且有至少三种非零分支时的线性单射性，以及订正后的收敛率、切映射唯一性与奇点孤立性仍待补。

严格构建与测试通过，90 项公开检查和 394 个模块的 6,009 项声明（含 3,818 项私有声明）只使用三项标准公理。独立代理复核 `99914c5` 的 0.9、3.9 及本批 3.22 维数递推，核实指数先于 n 选择、外测度迭代无需预设局部有限性。原文及代码的完整独立复核和作者确认仍待完成。

## Q 值函数的欧氏立方体延拓与多值卷绕

提交 `124076c` 的 `dls_lemma_1_8` 给出与定义域、目标维数都无关的延拓常数，式 (1.9) 同时对所有重合中心成立且因子可取 1。面投影权重由截断后平方和确定，变化上界与面数无关。对每张选取避开所有点对距离的加权半径，消除参考面的不连续选择。`dls_formula_3_41_trace` 补全推论 3.16 的迹版本。`dlsRoll_energy_trace` 把引理 3.12 推广到多值输入，按可数个局部等距集比较展平前后的能量并由密度极限传递迹，为定理 0.12 准备竞争映射。见[论文对照表](../papers/DeLellisSpadaro-QValuedFunctionsRevisited/README.md)。

整库构建、测试、71 项公开声明检查通过，独立审计覆盖 409 个模块的 6,270 项声明，含 3,992 项私有声明，只发现三项标准公理。陈述已自查，独立数学复核及作者确认仍待完成。

## 多值映射的内蕴插值与二维收敛速度

提交 `12364fc` 在柱体上证明勘误命题 E.1 的插值估计，再由角向 Poincaré 估计和两种环层构造证明 4.12 的内蕴版本。此证明避开勘误指出的剖分问题，无需另用 E.2。命题 5.2 在中心值为重数 Q 的零点、能量为正时，给出频率、归一化高度和能量的幂次误差，并处理了外圈的迹。此前已证明平移恒等映射反驳仅要求正能量的版本。

通过整库严格构建、测试及 79 个公开声明的公理检查。独立审计覆盖 434 个模块的 6886 个声明，其中私有 4502 个。人工逐条复核及作者确认仍待完成。

## 二维齐次分类与分支提升

提交 `d49afcf` 的 `dls_proposition_5_1` 给出命题 5.1 的完整分类。整数次数下，从任意两支减去共同调和平均，构造同迹的椭圆形变双值竞争映射，利用倒距离积分控制分支点附近的能量，再取一阶变分。由各差映射保角及零重心推出所有非零系数单射。另证幂映射下能量倍乘和分支提升的极小性。

整库严格构建和测试通过。54 个新增公开声明已检查。独立检查覆盖 450 个模块的 7393 个声明，包括 4933 个私有声明，仅依赖三项标准公理。另一名代理对照原文核过 5.1 的量词、互素、重数及支撑分离，并复核 1.8 的常数顺序和半径控制。该代理参与过 1.8 的实现，仍需独立人工复核及作者确认。

## 二维切映射唯一性与孤立奇点

提交 `561252b` 从几乎处处的齐次性导出 5.1 的连续代表元分类，证明 (3.61)、5.3 和 0.12。标量坐标的径向误差和弱测试给出所有正半径趋零的唯一极限。重心归零后，用幂映射提升分离各分支，再以重数归纳证明孤立性。`dls_theorem_0_12` 无需预先指定连续代表元。命题 5.2 的完整订正版另证非零中心时频率与能量极限均为零，三组误差仍受幂次控制。

严格构建和测试通过，公开入口检查 70 个声明。独立审计涵盖 468 个模块、8110 个声明，其中私有 5540 个，仅有三项标准公理。代理复核了 1.8、3.1、3.2、5.1 的代表元约定、5.2 的正极限条件，以及 5.3 的整盘能量条件与 (3.51) 归一化。独立人工审阅和作者确认仍待完成。

## 逐项清单及公共入口验证

提交 `ed99870` 补齐 2.15、2.16、4.12 的一维版本，给出逐点边界值与 Sobolev 迹，并将 0.11 写成适用于任意源维的条件结论。[逐项清单](../papers/DeLellisSpadaro-QValuedFunctionsRevisited/Checklist.md) 和 [独立测试](../test/independent/DLSMain.lean) 对照 47 条编号结果。该测试通过公共入口按预期类型调用引言 0.4、0.8、0.9、0.11 和 0.12，并检查 86 个不同声明。

Lean 4.35.0 严格构建、测试及独立检查通过，覆盖 474 个模块、8227 个声明，其中私有 5644 个。另一名代理复核 0.4、0.8 以及第二章的量词，指出球面在源维为一时需要单独处理。其余代理复核了 0.11、0.12 和 4.12 的代表元约定。使用球面投影构成的 Parseval 标架定义弱导数，未另证与所有流形图册版本等价。尚无独立人工签核。

## 勘误 E.2 的立方体延拓

提交 `0c2c3ea` 包含 `dls_lemma_E_2` 和 `dls_lemma_E_2_counterexample`。第一条给出源维至少二、任意正边长的立方体延拓，兼顾真实迹、点态边值和式 (9)。第二条证明一维情形需要排除。立方体边界 Sobolev 空间通过全局径向图定义，导数、面上 Gram 行列式和面积 Jacobian 单独验证，未另证与逐面图册定义的空间等价。

Lean 4.35.0 下严格构建和测试通过，新增 39 个公开声明的检查通过。独立检查覆盖 482 个模块、8476 个声明，包括 5838 个私有声明，仅有三项标准公理。人工复核及作者确认待完成。

## 2026-12-12 · DLS 的 47 项核对表和 Lean 4.36.0 复验

`6c02e45` 接入上游 `892ba9c` 的工具链和原有 15 个锁定包。与引言独立对读时发现 0.9 的测试限定源维数至少为 2。版本 `da62a93` 将 [0.9 与 3.9](../LeanGeometry/GMT/QValued/DLSUniformComparison.lean) 推广到全部正维。一维取指数 1/2，径向不等式左侧为零，右侧由 `dls_ball_energy_ac` 和 `dlsSheetEnergy_nonneg` 得到非负性，仍由内部球上的估计拼出连续代表。

[47 项对照](../papers/DeLellisSpadaro-QValuedFunctionsRevisited/Checklist.md)与 12 月 12 日清单编号逐一相符。[独立测试](../test/independent/DLSMain.lean)从公共入口按预期类型调用 0.4、0.8、0.9、0.11 和 0.12，对共 86 个声明执行 `assert_no_sorry` 与 `#print axioms`。其他条目在此文件中按声明名检查。另汇总常规 Q 值映射测试中的 1,845 个不同声明复核公理。

`lake build --wfail`（12,652 个任务）、`lake test --wfail`、`lake test`、依赖锁和 12 个项目技能的检查均通过。[模块审计](../test/independent/QValuedAxioms.lean)遍历 482 个模块的 8,473 个声明，其中私有声明 5,838 个。依赖的公理合计只有 `propext`、`Classical.choice` 和 `Quot.sound`。此前 4.35.0 记录按原版本保留。

审阅时请重点核对表中的订正、代表元的选取、球面和立方体边界的坐标约定及 5.1 的单射性论证。尚未另证与任意图册定义之间的等价性。人工逐条复核与作者确认仍待完成。

## 2026-12-12 · DLS 的混合指数和一维补充

版本 `c717120` 依据第二轮独立对读修订 2.10、3.18、3.19、3.22 和 3.24。第 1、2 章的复核指出式 (2.10) 把固定迹类的指数写为 2，而定义 2.9 的收敛指数为 p。[固定迹结论](../LeanGeometry/GMT/QValued/DLSWeakTraceExponent.lean) `dls_proposition_2_10_mixed` 对 p ≥ 2 成立。[反例](../LeanGeometry/GMT/QValued/DLSMixedTrace.lean) `dls_mixed_trace_counterexample` 取 p = 4/3 和截断的 $|x|^{1/3}$。极限保留迹 1，但不属于 $W^{1,2}$。

第 3、5 章的复核指出放大定理没有排除一维。现将式 (3.44) 的指数改为实数减法，避免维数为 1 时自然数减法截断。由 `dls_radial_exponent_uniform` 和能量比极限，`dls_theorem_3_19`、`dls_representative_blowup`、`dls_lemma_3_24` 均覆盖任意正源维。[一维满重集](../LeanGeometry/GMT/QValued/DLSLineRigidity.lean)使用中心化切映射的对称维数上界。另以一维极小元排除把 (3.19) 扩展到区间，以二维恒等映射检验勘误 (12) 的求导变量。第 4 章复核保留 4.8 的球心及指数依赖、流形局部标架和边界参数化的约定。尚未另证与任意图册定义的等价性。

[清单](../papers/DeLellisSpadaro-QValuedFunctionsRevisited/Checklist.md)仍对应 47 个编号。[引言测试](../test/independent/DLSMain.lean)按类型验证五个结论，对共 96 个不同名称检查证明和公理。另对常规测试中的 1,853 个 Q 值声明执行 `assert_no_sorry` 和 `#print axioms`。Lean 4.36.0 上 `lake build --wfail`（12,658 个任务）、`lake test --wfail`、`lake test`、依赖和技能检查通过。[模块审计](../test/independent/QValuedAxioms.lean)覆盖 485 个模块、8,530 个声明（含 5,885 个私有声明），仅用三项标准公理。上述对读属于辅助复核，尚待数学同行审核与作者确认。

## 2026-12-12 · DLS 3.15 的端点与第 4 章的证明依赖

版本 `30e22ee` 继续对照 arXiv v4 第 12–14、45、55–68 页和勘误 §3。引言复核检查了 0.8 的同迹竞争者、0.9 的指数量词顺序、0.11 与 0.12 的奇异集定义。第 3、5 章复核确认了 3.19 的全空间极小性和单位能量、5.1 的单射与支撑条件、5.2 的订正及 5.3 的全尺度收敛，同时指出 3.15 只写出了局部绝对连续性。第 1、2、4 章复核查出了 4.9 对外在嵌入的间接依赖。

[闭区间频率定理](../LeanGeometry/GMT/QValued/DLSFrequencyClosed.lean) `dls_theorem_3_15_closed` 保留 3.15 的零映射分支。另一分支中，从球内极小性得到 Sobolev 迹，经 `dls_corollary_3_18_trace` 确定外端极限。单调性给出导数的区间可积性，原函数与导数的积分相差常数，由此将频率绝对连续地延拓到 $[0,R]$。零端取极限频率，外端取 $R D(R)/H_{\rm tr}(R)$。[类型测试](../test/LeanGeometryTests/QValuedFrequencyClosed.lean)直接展开了外端值。频率一般仅非负，原文严格正的表述仍由非零常值例子排除。

[1.7](../LeanGeometry/GMT/QValued/DLSWhitneyExtension.lean) 现在利用匹配度量的完备性延拓到数据的闭包，使 4.4 不再间接依赖单纯锥回缩。[2.12](../LeanGeometry/GMT/QValued/DLSPoincareProper.lean#L30) 与 [4.9](../LeanGeometry/GMT/QValued/DLSPoincareRiemannian.lean#L140) 对每个距离函数应用标量不等式，再用 `dls_intrinsic_poincare_of_probes` 的有限网论证。两项修改均保持公开陈述不变。[独立依赖测试](../test/independent/DLSIntrinsic.lean)在 Q 值模块内沿类型和证明项递归检查第 4 章与勘误的 14 个入口，含私有引理。它确认 4.9 用到了距离探针，且这些入口没有用到测试所列的五个嵌入和回缩模块。同一程序能识别 2.4 使用的 Almgren 嵌入。

完整构建（Lean 4.36.0，12,660 个任务）、两种测试模式、依赖锁与项目技能校验均通过。[主定理检查](../test/independent/DLSMain.lean)覆盖引言五项完整类型和 97 个具名声明，另核查了常规测试的 1,854 个 Q 值声明。[模块审计](../test/independent/QValuedAxioms.lean)覆盖 486 个模块、8,532 个声明（含 5,886 个私有声明），仅用 `propext`、`Classical.choice`、`Quot.sound`。上述复核属于辅助检查，仍待数学同行审阅和作者确认。流形及边界的坐标约定同前。

## 2026-12-12 · PR #16 的边界迹、正则性与平面奇点

Yijie Miao 的 [#16](https://github.com/FilSid/LeanGeometry/pull/16) 在 #6、#14 的基础上推进了 Dirichlet 问题和奇异集的证明。整合保留截至 [`63b636e`](https://github.com/FilSid/LeanGeometry/commit/63b636e28eeb00a123a4b27de174a496d8d58773) 的全部 43 个原始提交，沿用 [#13 合并后](https://github.com/FilSid/LeanGeometry/commit/78e4a62e19a60a3b5507458d657141bb7fd056fb) 的 Lean 4.36.0、PaperLib 和 18 个锁定包。

**陈述复核。** [47 项清单](../papers/DeLellisSpadaro-QValuedFunctionsRevisited/Checklist.md)沿用贡献者的编号对应记录。本次另对照了 [v4 与作者勘误](../papers/DeLellisSpadaro-QValuedFunctionsRevisited/README.md#source-map)的关键段落，页码按正文印刷页计。以下列出影响使用的条件和项目订正。

| 原文位置 | 核对结果 |
| --- | --- |
| 第 4 页，0.7–0.12 | [`dls_theorem_0_8`](../LeanGeometry/GMT/QValued/DLSTheorem08.lean#L88) 对有界 Lipschitz 开集上的 W¹,² 数据给出同迹极小元。边界按余维一 Hausdorff 测度几乎处处比较。[综合用例](../test/LeanGeometryTests/QValuedIntegration.lean)对同一个平面极小元调用 0.9、0.11、0.12，得到 1/Q 阶内部 Hölder 正则性以及奇点的可数性、离散性与内部局部有限性。 |
| 第 12、25、59 页，1.7、2.10 与 4.5 | [延拓常数](../LeanGeometry/GMT/QValued/DLSWhitneyExtension.lean#L88)在目标维数之前选取。固定迹的弱闭性须区分同指数 p > 1 与[固定二次能量类的 p ≥ 2 结论](../LeanGeometry/GMT/QValued/DLSWeakTraceExponent.lean#L53)。[p = 1](../LeanGeometry/GMT/QValued/DLSTraceCounterexample.lean) 的例子改变了迹，[p = 4/3](../LeanGeometry/GMT/QValued/DLSMixedTrace.lean) 的例子保留迹但极限的二次能量无穷。 |
| 第 45、53 页，(3.42)、(3.61) | 按勘误 §4 (12)，积分变量为 s 时使用 2I(s)/s。闭区间频率在外端取[由内球平均定义的 Sobolev 迹](../LeanGeometry/GMT/QValued/DLSFrequencyTrace.lean)。[用支撑点数刻画奇点](../LeanGeometry/GMT/QValued/DLSRegularSupport.lean#L138)时取 Dirichlet 极小元的连续代表。 |
| 第 69–71 页，5.1–5.3 | 正总能量不足以推出 D₀ > 0，见[平移恒等映射](../LeanGeometry/GMT/QValued/DLSRateCounterexample.lean#L64)。[项目对 5.2 的订正](../LeanGeometry/GMT/QValued/DLSRateZero.lean#L172)为 D₀ = αH₀ ≥ 0，严格为正当且仅当中心值是 Q 重零点。[5.3 的全尺度收敛](../LeanGeometry/GMT/QValued/DLSRateTangent.lean#L103)要求连续的平面 Dirichlet 极小元、正总能量和零中心值。 |

**证明与接口。** 0.12 的证明使用 `dls_theorem_5_3` 和 [`dls_proposition_5_1_expansion`](../LeanGeometry/GMT/QValued/DLSBranchClassification.lean)。[5.1 的完整单射分类](../LeanGeometry/GMT/QValued/DLSPairConformal.lean#L107)另有证明。[边界重构](../LeanGeometry/GMT/QValued/DLSBoundaryReconstruction.lean#L69-L110)保留原来的 L² 名称和参数顺序，一般指数证明使用 `dls_boundary_reconstruction_all`。两种调用均有类型测试。[CI](../.github/workflows/lean.yml)在常规测试和 PaperLib 客户端检查后分别运行主定理、公理和内蕴证明依赖检查。

**整合版本的本地验证。** 依赖锁和项目技能检查、`lake build --wfail`（12,824 个任务）、`lake test --wfail`、`lake test` 及[八份独立检查](../test/independent)均通过。与 `78e4a62` 相比，4,413 个非内部名称的来源模块、定理标记、宇宙参数、类型指纹和公理集合均相同。与未修订的整合版本相比，一般指数版仅改名，另补回旧接口。

- [引言与清单](../test/independent/DLSMain.lean)覆盖 97 个不同名称。对常规测试中的 1,855 个不同 Q 值声明另行运行了 `#print axioms`。
- [模块审计](../test/independent/QValuedAxioms.lean)检查 486 个模块中的 8,533 条声明记录（含 5,886 条私有记录）。独立遍历类型与证明的传递依赖共涉及 86,493 个常量，两种检查均只见 `propext`、`Classical.choice`、`Quot.sound`。
- [内蕴依赖检查](../test/independent/DLSIntrinsic.lean)覆盖第 4 章与勘误的 14 个入口。另跨模块遍历得到 63,887 个常量，未触及所列的五个嵌入和回缩模块，且能检出 2.4 对 Almgren 嵌入的使用。

**复核范围。** 尚未独立逐条复核全部 47 项或取得作者确认。球面及立方体边界采用指定参数化，流形估计使用局部标架。与独立图册定义的等价性仍待证明。

## GMT-stack 14.4.4：终点高斯密度（本地初验）

来源固定为 GMT-stack 提交 `6d830a85434f518f8bd2530f71eeeea850a550eb`：[定义 14.1.1](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/content/gmt-foundations/mean-curvature-flow.tex#L4-L10)、[核与定理 14.4.3](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/content/gmt-foundations/mcf-monotonicity.tex#L16-L52)、[推论 14.4.4](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/content/gmt-foundations/mcf-monotonicity.tex#L54-L64)。基线 `52ec66ab5804641ad639c48a3a669b42d657a81f`，基线树 `70b997516d3f43fdeba91cd12a06f1805faa8f52`，初始工作树干净。UTC 开始时间 2026-12-05 16:15:12；检出 `research/gmt-stack-gaussian-density`；沿用 Lean 4.35.0 和现有锁文件。

主声明 `LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow.exists_gaussianDensity` 直接对原流的 `inducedArea` 和 `backwardGaussian n t₀ (position (t,p)-y) t` 积分，在 `t ↑ t₀` 给出 `∃ L : ℝ, 0 ≤ L ∧ Tendsto … (𝓝[<] t₀) (𝓝 L)`。`exists_gaussianDensity_radius` 是 `r ↓ 0` 时 `t=t₀-r²` 的直接积分版本；`gaussianRatio_monotoneOn` 给出正半径单调性。`Huisken1990.SmoothHypersurfaceFlow.radius_limit_iff` 在任意实函数上证明时间与半径单侧极限双向等价。源定义、半径互逆及端点边界、坐标曲率与材料重数详见[来源索引](../papers/GMT-stack/README.md)。

独立声明初审逐项核对：

| 绑定项 | 分类 | 来源和含义 |
| --- | --- | --- |
| `n` | SOURCE | 超曲面维数，环境为 `ℝ^(n+1)`。 |
| `P`、拓扑和 charted space | TYPING | 固定材料流形及坐标载体。 |
| `IsManifold … ∞ P` | STANDING | 光滑无边界流形。 |
| `CompactSpace P`、`T2Space P` | STANDING | 闭流形的紧致、Hausdorff 约定。 |
| `MeasurableSpace P`、`BorelSpace P` | TYPING | 实际面积测度和积分。 |
| `U`、`hU` | SOURCE/TYPING | 开时间域与其光滑性；主结果仅用 `(a,t₀)`。 |
| `A : GeneralSmoothFlow n P U` | SOURCE | 光滑浸入；其正规材料图中法向速度是逆 Gram Hessian 迹的法向投影。允许切向速度，不选全局法向。 |
| 图 `c`、光滑性、开嵌入、光滑左逆、坐标点 | TYPING | 对正规材料图全称量化；光滑逆排除 `x ↦ x³` 之类退化伪坐标。 |
| `y` | SOURCE | 任意空间中心。 |
| `a`、`t₀`、`a < t₀`、`Ioo a t₀ ⊆ U` | SOURCE | 有非空的终时左侧正则区间；不要求终时属于 `U`。 |
| 单调性、积分恒等式、平移保持面积、终时光滑 | 无输入项 | 这些不是结构字段或主定理前提；前两者在证明中建立。 |

审计分类中未发现 EXCESS 绑定项。流结构的曲率是图上法 Hessian 的迹，已证明正规换图相容；与另一套 native 联络曲率定义的桥接未单独形式化。诱导测度按所选有限材料覆盖的 Gram 密度构造、自交按材料重数计数；未新增不同覆盖定义或像集 Hausdorff 面积之间的全局相等定理。源区间 `[a,t₀)` 缩到 `(a,t₀)` 对左极限无损；从仅在半开区间定义的源对象到 Lean 全实轴总函数的转换未单独实现。包括初始切片的半径单调声明要求 `Ico a t₀ ⊆ U` 且 `U` 开，因而在 `a` 左侧要求延拓；半径极限本身不要求该延拓。

一般流证明以时间局部的 Gram 面积输运为起点，在有限材料图上使用实际速度和正交曲率向量，证明高斯通量的局部平方恒等式；从属单位分解和闭第一变分消去通量，得到非正导数。高斯核非负，故单调函数有有限非负左极限。没有把这些推论加入流假设。旧带全局法向流的任意中心导数则通过已证明的第一变分平移桥接得到。

最终 `lake env lean -E warning test/independent/GaussianAxioms.lean` 公理审计于 16:47:00 UTC 通过，列出新增的 57 个公开定义、结构及定理，全部输出为标准三项 `propext`、`Classical.choice`、`Quot.sound`，无 `sorryAx` 或自定义公理；具体声明、路径和原始输出见[公理记录](gmt-stack-gaussian-density-axioms.txt)。静态检查正式新增模块无 `sorry`、自定义 `axiom` 或 `constant`。独立声明与源码初审已执行；在 C1 提交时，候选提交后的独立审查尚待进行，不将初审当作独立审查验收。其后独立审查指出的 TERRA-B01 及修复见下节。

`lake build --wfail` 首次全仓通过时间为 2026-12-05 16:45:04 UTC，共 5,041 个作业（包含固定的本地 `QinCompat` 路径依赖编译）；没有更新工具链或锁文件。`lake test --wfail` 首次于 16:45:26 UTC 因新增旧接口测试的定义展开类型不匹配失败；将该测试改为可定义相等的 `change` 后，于 16:45:55 UTC 通过（5,044 个作业）。仅 `import LeanGeometry` 的独立调用 `lake env lean -E warning test/independent/GaussianDensityPublic.lean` 于 16:46:28 UTC 通过，无警告，直接检验原核公式、任意中心、真实诱导面积、时间及半径极限和尺度单调性。推送时间由交付报告记录；环境未提供可核实的 token 或费用用量。

## TERRA-B01：半开流的真实初始切片与闭端尺度

独立审查指出 C1 `6da37b65a48a334afd0674a578b818b670ce43c1` 的端点缺口：前一节的旧 `GeneralSmoothFlow.gaussianRatio_monotoneOn` 和有符号流对应声明都要求开放的 `U` 包含 `[a,T)`，故要求 `a` 左侧也存在光滑 MCF。本节的半开入口替代这项源对应，不改变上述旧声明；前一节关于这个限制的记述保留为 C1 的历史状态。TERRA-B02 的旧/新流单向桥和重复属于非阻断事项，本轮未处理。

`GeneralInitialFlow n P a T` 继承 `(a,T)` 上的真实一般浸入 MCF，另外要求初始切片浸入，以及实际位置和空间微分在 `[a,T)` 上的单侧联合连续。这些是源单侧光滑蕴含的几何正则，不是高斯面积连续、积分恒等式或单调性假设。`GeneralInitialFlow.of_contMDiffOn` 由实际半开时空域上的 `ContMDiffOn` 与初始切片浸入构造上述结构；材料图中受限时空微分经 `uniqueDiffOn_Ico` 及切片链式法则给出空间微分连续。任何 `t<a` 的函数值、光滑性、浸入或流方程均不受约束，也不要求终时光滑。

`GeneralInitialFlow.tendsto_gaussianArea_initial` 证明真实 Gaussian 面积在 `a` 右趋于实际初始切片的 `inducedArea a` 上积分。证明在初始切片固定 Gram 参考测度，先由初始浸入得密度正、有限，再由图中的空间微分连续得面积比连续；`integral_inducedMeasure_eq_areaRatio` 将每个实际切片的诱导面积换到该参考测度，紧材料空间上的参数积分连续给出右极限。`gaussianRatio_monotoneOn` 直接消费此右极限和 C1 内部非增定理，将半径范围扩为 `Ioc 0 (Real.sqrt (T-a))`；`gaussianRatio_le_initialArea` 将最大半径对应的时间 `T-(√(T-a))²=a` 代入，明确比较真实初始面积。调用者只给 `A`、任意空间中心、`a<T` 以及尺度范围；不提供右连续、换测度或单调性。

独立陈述及证明初审核对上述生产者被实际消费、端点包含、真实 Gram 测度以及无左侧假设。材料测度按浸入重数计算；与像集 Hausdorff 测度的另行等价定理仍未提供，源对象子类型到 Lean 全函数的转换亦未单独包装。具体声明、源码对应与旧有符号流范围见[来源索引](../papers/GMT-stack/README.md)。

UTC 工作开始 `2026-12-05 16:59:31`；基线为 C1，基线树 `c269d322b39d1262aba7378869544c6701e2102c`。固定工具链与锁文件未改。`lake build --wfail` 于 17:06:09 通过（5,047 作业）；`lake test --wfail` 于 17:06:38 通过（5,050 作业）。仅导入 `LeanGeometry` 的 `lake env lean -E warning test/independent/InitialGaussianPublic.lean` 于 17:08:45 通过，直接以最大半径调用单调定理，并验证最大半径对应初始切片、半开流构造及显式核比较。新增 23 个公开声明及结构构造器和 4 个投影共 28 项通过 `lake env lean -E warning test/independent/InitialGaussianAxioms.lean`，仅有标准三项公理；C1 的 57 项也重新核查通过。完整新增声明、公理输出见[记录](gmt-stack-initial-axioms.txt)。环境没有可核实的 token 或费用用量。候选提交与推送的 UTC 时间由交付报告记录；C2 独立审查尚待进行。

## MCF 主题入口

以 PR #10 后主分支为基线。公开导入拆为 `LeanGeometry.MeanCurvatureFlow` 及 `Monotonicity`、`Density`、`Gaussian` 三个主题模块。Gaussian 叶模块的原定义和证明原样迁移，旧路径转发；完全限定名与证明范围不变。其他 Lean 源码仅调整直接导入。此变更不登记任何新的文献定理。

单独的模块客户端分别检查主题导入下的任意空间极点精确导数、半开流最大半径及旧导入下的投影、点记号和高斯核展开。[导入说明](architecture.md#mcf-的公共入口与依赖) · [公开测试](../test/LeanGeometryTests.lean)

## 2026-12-13 · Ilmanen 定理 1、2、4 的阶段证明

基线为 `3c10786a2b51eedcb78de251fd66b17dc396a35d`。沿用 Lean 4.36.0 和该提交的依赖锁。复用已合入的材料面积、曲率与正规球切片。原有定理 3 的文件保持不变。[环带估计的两条中间结论](../LeanGeometry/Ilmanen1995/ProperAnnularKernel.lean)分别在正规截面完成几何估计并按原 coarea 核加权。这使时间切片可以仅在环带吸收混合项。下列结果均为阶段证明，三条文献定理仍在进行中。

### 定理 4 的式 (11)

对照 [初稿第 6 页](https://arxiv.org/pdf/2601.21133v1#page=6) 和[第 11 页的直接证明](https://arxiv.org/pdf/2601.21133v1#page=11)。[原生流入口](../LeanGeometry/Ilmanen1995/NativeIntegralCurvature.lean)的 `integral_curvature_of_smooth_proper_flow` 取同一材料面上、在含闭时间窗的开集内联合光滑且各时浸入的映射。闭窗内时间导数等于由诱导度量计算的平均曲率向量。初始同心开球面积比有有限上界 D。假设整个闭窗到环境的映射适当，初始材料面的两倍封帽亏格有限。亏格 g 取 `materialTwiceCappedGenus ∞ univ` 的一半，沿用紧子面上的 Euler 亏格上确界约定。

令 E 为从 t−r² 至 t 的开球 Bᵣ(y) 内实际 |A|² 材料积分的时间积分再除以 r²。证明 E ≤ 8πg + CD，并得到对每个 ε > 0 有 (1−ε)E ≤ 8πg + CD/ε。C = 16π exp(1) + 416π exp(1/4)，与 ε 无关。[空间估计](../LeanGeometry/Ilmanen1995/ProperAnnularCurvature.lean)只在过渡环带吸收混合项，保留内球完整系数。这是对印刷证明的改进。半径缩放后面积项为 24r⁻²μ(B₂ᵣ)。在 [时空证明](../LeanGeometry/Ilmanen1995/SpacetimeIntegralCurvature.lean) 中，平均曲率项和面积项分别使用 8 和 96 倍的高斯球增长常数。真实曲率来自[同一面积核](../LeanGeometry/Ilmanen1995/ProperGaussianCurvature.lean)，与时空开球柱积分相等，时间采用 (t−r²,t]，两端对时间积分均为零测。未要求调用方提供正规切片剖分、时刻面积比或耗散界。

`integral_curvature_of_compact_flow` 对紧材料面自动消去适当性。两个原生入口均允许空面，且仅在给定光滑域内使用原流。[环带判据](../LeanGeometry/Ilmanen1995/AnnularFlowProper.lean)说明逐片适当加局部时间一致的环带 |H| 界也足够。一般非紧流的逐片适当是否足够尚未证明。当前结论保留开时间邻域内的光滑浸入、固定材料面和有限亏格，未据此登记原文全范围。

### 定理 1 的给定吹起与共同选片

对照[初稿第 20–22 页](https://arxiv.org/pdf/2601.21133v1#page=20)。[任意弱面积吹起](../LeanGeometry/Ilmanen1995/EveryWeakAreaBlowup.lean)的 `IsWeakAreaBlowupAt.exists_radon_weakStaticSurfaceShrinker` 识别给定的 ν。存在 Radon 联合测度 W 满足弱静态收缩子方程，质量为 ν₋₁，所有负时刻 νₜ 均为 ν₋₁ 的 √(−t) 面积膨胀。

[共同选片入口](../LeanGeometry/Ilmanen1995/WeakBlowupConcentration.lean)的 `exists_concentrating_slices_with_projection_covers_of_convergent_zoom` 对任意给定的正缩放序列及其所有负时刻的弱面积收敛，给出严格递增 σ 与实际缩放 scales ∘ σ。在 τⱼ → −1 的物理切片上再按 1/√(−τⱼ) 归一化，同一子列实现联合极限、局部收缩缺陷趋零、|H|² 与 |A|² 两种曲率测度收敛。从初始所有中心面积比界 D 取 C = 4π exp(1/4)D，若 G 控制两倍封帽亏格，则 |A|² 极限在闭球 B̄ᵣ(0) 上至多 4πG + 96C + 18Cr²，给出大原子数界。低于原子阈值的支撑点具有[有限分片投影覆盖](../LeanGeometry/Ilmanen1995/SelectedGaussProjectionCovers.lean)。基底排除了接缝圆盘和裁剪球面投影，底域分支上的覆盖数可以大于一。

上述入口用时空适当、非空材料面的相容可数图册，全域可测代表和原图上的光滑流条件。整数近似片、正密度与非零静止切极限均不足以推出极限整数可整流性。仍缺整数闭性、图分解、共形分支浸入和去掉例外集的微分同胚。第 21 页 (iii) 的大球为开球，删去的小球为闭球，右侧材料域由原像等号定义。印刷的 +1 与第 22 页选片窗冲突，沿用 −1。二维密度按 πr² 归一化。此处的再次归一化切片与 (iii) 的原缩放流切片仍须作半径对应。

### 定理 2 的局部接触和穿孔方程

对照[初稿第 27–28 页](https://arxiv.org/pdf/2601.21133v1#page=27)。[嵌入圆盘接触](../LeanGeometry/Ilmanen1995/EmbeddedSheetContact.lean)从两张不交连通圆盘作为相域边界、相域按体积收敛推出一个缺失的交叠象限。正则开侧可局部嵌套，`tangent_eq_of_embedded_disk_limits` 识别接触处切平面。[穿孔方程延拓](../LeanGeometry/Ilmanen1995/WeakShrinkerPointRemoval.lean)由二次质量界消去孤立点的截断误差。`surfaceVarifoldFirstVariation_eq_half_drift_of_dominated_sheet` 可用完整极限的有限密度及单片质量支配导出所需增长控制。仍需从嵌入初值构造这些片和相域、证明共同选侧与收敛、质量支配及穿孔方程，并完成强最大值原理和正则性。目标是支撑光滑，不含单重性或光滑收敛。

### Lean 4.36 迁移与验证

从第 50 轮的 4.35 证明移植了 145 个独立库模块，并将两个公开的中间引理移至一个新模块。名称、常数、量词和直接导入路径的逐项复核见 [S51-M1 移植核对](ilmanen-migration.md)。移植时更新了平面投影空间紧性的类型推断、可数不交并的求和、严格导数和扩展范数等调用。[使用端测试](../test/LeanGeometryTests/IlmanenFlow.lean)仅导入 `LeanGeometry`，含任意给定弱面积吹起、同一子列的结论、接触条件、空材料及紧材料的实例。

```sh
python3 scripts/check_dependency_lock.py
lake build --wfail
lake test
lake test --wfail
lake env lean -DautoImplicit=false -DwarningAsError=true test/LeanGeometryTests/IlmanenSmoothImmersion.lean
lake env lean -DautoImplicit=false -DwarningAsError=true test/LeanGeometryTests/IlmanenFlow.lean
lake env lean -DwarningAsError=true test/independent/IlmanenFlowAxioms.lean
```

基线严格构建通过 12,824 个作业，移植后严格构建通过 13,146 个作业。两次普通和严格测试、单导入使用端检查均通过。测试套件为 28 个流相关声明执行 `assert_no_sorry`。[独立公理检查](../test/independent/IlmanenFlowAxioms.lean)逐项打印其公理并检查整个 Ilmanen 导入链。`sheetSide` 无公理依赖，其余 27 项仅使用 `propext`、`Classical.choice`、`Quot.sound`。新模块单独检查了 1,660 个编译常量，全部 Ilmanen 模块检查了 724 个模块的 11,526 项声明（含 6,278 个私有声明），均在此三项以内。这些统计包含辅助证明和编译器生成项。迁移后的独立文献复核待进行。

## 2026-12-13 · Ilmanen 的局部耗散、投影图及接触比较

本阶段从 `e5193b7f2cea1d15e5dc74c5c9a7c43f769710fd` 继续。下列结果推进定理 1、2、4。三个完整文献结论均待证明。

### 定理 4 之前的局部可积性

[初稿第 6 页](https://arxiv.org/pdf/2601.21133v1#page=6) 写的是光滑且适当浸入，没有在该行明定时空映射的适当性。为处理非紧材料面，先独立证明一个适用于任意光滑浸入流的预算。令 0 ≤ t < T，材料速度恰为平均曲率向量 H，取
w(s,x) = exp(−‖F(s,x)−y‖²/(4(T−s)))。若初始面积在每个同心开球 Bᵣ(y) 中不超过 Dπr²，则

```text
∫ w(t) dμₜ + (1/2) ∫₀ᵗ ∫ w(s) |H|² dμₛ ds ≤ 4πTD.
```

[公共入口](../LeanGeometry/Ilmanen1995/NativeParticleDissipation.lean) `meanCurvature_dissipation_of_initial_area_ratio` 取原流、开时间邻域的光滑性、浸入、速度方程及初始面积比。无需亏格、逐片适当性、时空适当性或正时间的面积估计。材料可空。结论同时给出任一固定开球内时空 |H|² 非负积分有限。

- [逐点证明](../LeanGeometry/Ilmanen1995/ParticleGaussianDissipation.lean)使用实际 Gram 因子 J 的导数 J′ = −|H|²J。设 τ = T−s，用 ‖F−y+τH‖² ≥ 0 控制交叉项，得到 (wJ)′ ≤ −wJ|H|²/2。
- [材料积分](../LeanGeometry/Ilmanen1995/MaterialParticleDissipation.lean)用固定的可数可测分割处理图重叠，再用 Tonelli 交换时间和材料积分。不同材料点投到同一像点时仍分别计入。
- [初始和球内估计](../LeanGeometry/Ilmanen1995/ParticleGaussianBounds.lean)在初始时刻调用二维高斯面积界，并在固定球柱上用 w 的正下界去掉权重。T 的因子随整个时间窗变化，尚不足以在任意小尺度得到式 (11)。下一步需在只有逐片适当性时证明归一化高斯的时间积分公式并消去每片上的散度项。已验证的式 (11) 仍以时空适当为前提。

### 定理 1 的局部图和联合标记

对照[初稿第 20–22 页](https://arxiv.org/pdf/2601.21133v1#page=20)的选片与层分解。[投影图证明](../LeanGeometry/Ilmanen1995/ProjectionDiskGraphs.lean)中，`HasSelectedGaussProjectionCovers.diskGraphs` 直接使用给定缩放序列选片结论的最后一项。对避开全部接缝圆盘及裁剪球面投影的任一开底盘，按中心纤维编号提升，得到穷尽该材料原像的 m 张互不相交的 C² 参数片和 C² 法向高度。每张图都覆盖整个底盘，m 倍盘面积不超过相应的诱导面积。允许 m = 0 或 m > 1。这里的互不相交指材料原像。尚缺统一尺度的底盘、孔洞周围的延拓和极限正则性。

[标记识别](../LeanGeometry/Ilmanen1995/PlanarStationaryMarks.lean)中，`mark_gradient_eq_zero` 分别作用于平稳联合测度与弱静态收缩子。若 C² 函数在开集内的质量支撑上为零，则每个相应联合支撑点的平面投影消去其梯度。对平稳测度，已知质量支撑包含于给定二维仿射平面时，`IsStationarySurfaceVarifold.eq_map_of_support_subset_affinePlane` 识别完整联合测度。尚缺支撑的平坦性、极限整数可整流性及分支浸入。

### 定理 2 的相域与强比较

[初稿第 27–28 页](https://arxiv.org/pdf/2601.21133v1#page=27)的局部接触论证分两种坐标情形。

- [不同坐标中的图](../LeanGeometry/Ilmanen1995/MaterialSheetPhases.lean)由图高几乎处处收敛推出有限体积开窗内下图相域的对称差体积趋零。对同一嵌入的两个不交连通材料片，若在连通窗内分别恰好表示两张图，则 `tangent_eq_of_embedded_graph_limits` 证明正则接触点的切平面相同。
- [共同坐标中的比较原理](../LeanGeometry/Ilmanen1995/ShrinkerGraphMaximum.lean)从 t = −1 的方程 Δu − D²u[Du,Du]/(1+|Du|²) + (u−Du·x)/2 = 0 出发，用指数屏障及二阶极小值判别证明有序 C² 解在预连通开域内一点接触即处处重合。[嵌入片极限](../LeanGeometry/Ilmanen1995/EmbeddedShrinkerGraphLimits.lean)的 `eqOn_of_ae_embedded_shrinker_graph_limits` 还从近似嵌入的材料片不交和图高几乎处处收敛推出极限有序，允许各时上下次序变化。

仍需从实际吹起得到这些图、共同正交坐标和收敛，推出经典图方程，处理分支点并证明整个支撑的光滑性。

### 验证与复核

沿用上一节的 Lean 4.36.0、18 个锁定包和验证命令。严格构建通过 13,166 个作业，普通和严格测试均通过。[新增的使用端测试](../test/LeanGeometryTests/IlmanenFlowLocal.lean)只导入 `LeanGeometry`。可单独运行下列命令复核使用端和传递公理。

```sh
lake env lean -DautoImplicit=false -DwarningAsError=true test/LeanGeometryTests/IlmanenFlowLocal.lean
lake env lean -DwarningAsError=true test/independent/IlmanenFlowAxioms.lean
```

新增 30 项 `assert_no_sorry` 及相应 `#print axioms` 均通过。9 个新增模块单独检查了 132 个编译常量。完整检查覆盖 733 个 Ilmanen 模块的 11,658 项声明，其中 6,366 项为私有声明。传递公理仅有 `propext`、`Classical.choice`、`Quot.sound`。上述检查包含编译器生成项。独立文献复核待进行。

## 2026-12-14 · Ilmanen R53，移植复核与定理 4 的逐时刻适当性

基线为 [R52](https://github.com/FilSid/LeanGeometry/commit/f033c9db3ead20591d95fa4820be4c47d3771b08)。本轮沿用 Lean 4.36.0（`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`）及 18 个锁定依赖，Mathlib 为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。核对的是署有 1995 Preliminary Version 的 37 页扫描件，SHA-256 为 `1b073f62d053297751be7bccc9da768fb29d717bd941f4773870b0ef22fcaf06`。页号沿用原文页码。定理 4 的直接证明在第 11 页，已更正 R51 的引用（S51-D1）。

### S51-M1 · 声明、假设与适用范围

已从交接备份在 C2 上恢复 R50，核对 128 个文件散列及 9 段补丁的合并散列，得到树 `cf9457abaefe8c218223a21763122ad5551f5ecf`。原作者 R50 的提交号仍无独立证据。详见[复原边界、28 项验收声明和复跑命令](ilmanen-migration.md)及[992 行对照](ilmanen-migration.tsv)。三版源码按各自锁定环境构建、测试并复跑公理客户端。独立重新导出所得清单与存档逐字节相同。

在追踪的项目定义和锁定上游接口范围内，未发现迁移新增数学前提或缩小结论适用范围。R50 两条**公开**引理保留全名和总入口可见性，但直接导入原定理 3 文件的客户端需补 `ProperAnnularKernel`。本轮没有修改定理 3。此处记录作者复核，独立审查另计。

### I4-01 · 从逐片适当性得到尺度一致的曲率估计

原文第 1 页 (1)、第 2 页 (2)、第 3 页 (6)、第 5 页 (7)–(9)、第 6 页定理 4 的 (11)，以及第 11 页的证明。第 6 页的圆柱时间区间确为 **[t−r²,t)**。以下各名称的共同前缀是 `LeanGeometry.Ilmanen1995`，从 `import LeanGeometry` 调用。

**对象与量词。** 取固定的无边界光滑二维材料流形 M，Hausdorff、第二可数，模型空间 ℝ × ℝ。E 是任意有限维实内积空间，M、E 取 Borel 可测结构。给定 F ∶ ℝ × M → E，在 [0,T) × M 上联合 `ContMDiffOn … ∞`。在每个 s ∈ [0,T)，空间映射 Fₛ 的流形微分单射且 Fₛ 适当。每个材料点的时间导数在 0 < s < T 满足 ∂ₛF = H，H 为第二基本形式的全迹。本轮结论不需要闭时间窗上的联合适当性、材料紧性、统一的曲率界、正时间面积增长或预给的时间可积性。

令 μₛ 为 `smoothFlowArea F hF s`，用原生图册的 Gram 密度计量。球的积分在 Fₛ 的原像上做。原文第 2 页取诱导度量的面积。对一个中心 y，初值输入是 D ≥ 0 且每个 q > 0 均有 μ₀(F₀⁻¹B_q(y)) ≤ Dπq²。由 (6) 取当前中心即可，多张材料片重合时保留重数。Cₐ = 4π exp(1/4)，C = 16π exp(1) + 104 Cₐ，与流、中心、半径、时间、亏格、ε 和环境维数无关。

| 公开声明与原文 | 结论 |
| --- | --- |
| [`smoothFlowArea_eq_lintegral_fiber_card`](../LeanGeometry/Ilmanen1995/SlicewiseArea.lean) · 第 2–3 页 | 对光滑域内任一适当浸入切片，每个纤维有限，其基数可测。在任意 Borel 集 B 上，μₛ(Fₛ⁻¹B) 等于归一化二维 Hausdorff 测度对材料原像数的积分。用到 `ProperImmersedSurfaceSlice.surfaceVarifoldMass_eq_withDensity_fiber_card`。本项不要求速度方程。 |
| [`gaussian_mass_and_dissipation_of_slicewise_proper_flow`](../LeanGeometry/Ilmanen1995/SlicewiseFlowDissipation.lean) · (2)、(6) 的估计后果 | 0 ≤ a ≤ b < T，极点时间 τ > b。写 wₛ = exp(−‖Fₛ−y‖²/(4(τ−s)))。则 ∫ w_b/(4π(τ−b)) dμ_b ≤ D，且 ∫ w_b dμ_b + ½ ∫_{(a,b]} ∫ wₛ‖H‖² dμₛ ds ≤ 4π(τ−a)D。只证所用不等式，不宣称完整的 (2) 求导恒等式。 |
| [`area_and_meanCurvature_of_slicewise_proper_flow`](../LeanGeometry/Ilmanen1995/SlicewiseCylinderBounds.lean) · 二维 (7)、(8) | 0 < r，0 ≤ t−r²，t ≤ T。每个 s ∈ [0,T)、R > 0 的 B_R(y) 面积 ≤ CₐDR²。对每个 0 < R ≤ 2r，在 B_R(y) × [t−r²,t) 上 ∫∫ ‖H‖² ≤ 16π exp(1)Dr²。取 R = r 得二维 (8)。这两项都无需亏格界。 |
| [`integral_curvature_of_slicewise_proper_flow`](../LeanGeometry/Ilmanen1995/SlicewiseIntegralCurvature.lean) · (11) | 加上材料面两倍封帽亏格有限，g 为该数除以 2。对上述任意圆柱，`smoothFlowBallEnergy F hF y r` 在 [t−r²,t] 时间可积。记 Q 为其时间积分乘 r⁻²，则 Q ≤ 8πg + CD，且每个 ε > 0 均有 (1−ε)Q ≤ 8πg + CD/ε。 |

**非紧性和端点。** [原生几何](../LeanGeometry/Ilmanen1995/SlicewiseNativeGeometry.lean)把逐片的面积、H、|A|² 与同一材料映射对应。时间可测性由图册表示和可分解为可数个有限核之和的面积核推出。下面三步解释为何可以去掉 R51 的时空适当性。

1. 在材料图中令 z = Fₛ−y，u = τ−s，ρ = wₛ/(4πu)，J 为 Gram 面积密度。用 J′ = −‖H‖²J 得 (ρJ)′ = (ρ/u − ρL)J，其中 L = ⟨z,H⟩/(2u) + ‖z‖²/(4u²) + ‖H‖² ≥ 0。[公共图册的积分分解](../LeanGeometry/Ilmanen1995/MaterialParticleDissipation.lean)在端点和两个非负时间积分中使用同一个可数不交细分，经 Tonelli 得[归一化平衡式](../LeanGeometry/Ilmanen1995/NormalizedParticleBalance.lean)。
2. [逐片第一变分](../LeanGeometry/Ilmanen1995/SlicewiseGaussianVariation.lean)只在固定 s 使用紧支撑径向场 max(0,1−δ‖z‖²)³ ρz/(2u)。由 H 的法向性配方，再令 δ 从正侧趋于零，得到 ∫ρ/u ≤ ∫ρL。右端可以无穷大。先以 R52 的无归一化粒子耗散控制左端的时间积分有限，再从平衡式[消去有限项](../LeanGeometry/Ilmanen1995/SlicewiseGaussianMass.lean)，避免对两个无穷量作减法。
3. [零时刻的右极限](../LeanGeometry/Ilmanen1995/OneSidedParticleMass.lean)用 s = v² 的复合证明空间 Gram 密度的连续性。粒子不等式只对原时间的正子区间应用。由此控制从 0 到 c 的无归一化质量，在 c > 0 起算的归一化估计中令 c ↓ 0，τD/(τ−c) 趋于 D。取固定极点 t+r²，双倍球中 w ≥ exp(−1)，下端为 t−r² 时剩余极点时间恰为 2r²。取上端 b ↑ t 得 (8)，不使用终时切片。再在[单片空间可积性及平均估计](../LeanGeometry/Ilmanen1995/SlicewiseCylinderEnergy.lean)中使用 `ProperImmersedSurfaceSlice.annular_curvatureEstimate_radius`。其中双倍球面积项为 24/r² 倍，贡献至多 96 CₐD。保留原公共常数 C。先有非负积分的有限上界及可测性，才转为实积分。时间端点是零测集。

**适用范围与剩余问题。** I4-02 的初始单侧光滑性、终时圆柱已覆盖。`F` 在域外可以任意取值。原文第 6 页未明定有限亏格。实值 (11) 使用 `materialTwiceCappedGenus ∞ univ ≠ ⊤`，即对所有紧光滑子曲面 S，取 [2c(S)−h(S)−χ(S) 的正部之上确界](../LeanGeometry/Ilmanen1995/CompactSurfaceGenus.lean)作为两倍亏格。c、h 分别计连通分支与边界分支，χ 由模 2 奇异同调计算，对应第 5 页 (9) 的 Euler 关系。在该有限约定之外，本轮没有证明 |A|² 的时间可积性，也没有用 ∞ 的自然数截断解释原文。亏格的不同拓扑定义之间的一般等价性未在这里另立定理。定理 1 的整数可整流性、分支浸入与穿孔耗竭，定理 2 从实际吹起到经典图及支撑正则性的连接仍待证明。这些均不在本轮验收范围内。

### R53 复验

可在固定提交的仓库根目录依次运行

```sh
git rev-parse HEAD
lean --version
lake --version
python3 scripts/check_dependency_lock.py
python3 .agents/scripts/verify_repository.py
lake build --wfail
lake test --wfail
lake test
for test in IlmanenFlow IlmanenFlowLocal IlmanenSlicewise IlmanenStationaryPlane; do
  lake env lean -DautoImplicit=false -DwarningAsError=true "test/LeanGeometryTests/$test.lean"
done
lake env lean -DwarningAsError=true test/independent/IlmanenFlowAxioms.lean
```

[总入口客户端](../test/LeanGeometryTests/IlmanenSlicewise.lean)只导入 `LeanGeometry`，核对四条完整结论、t = T = r² 的端点调用以及由所有中心的带重数 Hausdorff 面积界调用 (11)。[非空非紧例子](../test/LeanGeometryTests/IlmanenStationaryPlane.lean)另用 Mathlib 的复平面保体积等价。在 [0,1) 内取静止平面，域外令位置恒零。证明空间满秩、逐片适当、速度方程、μₛ = volume 和初始球面积恰为 πq²，实调高斯估计取得归一化质量 ≤ 1。此例未假定平面的封帽亏格，也未声称由它验证 (11) 的亏格条件。

锁定工具链下严格构建 13,186 个作业，两种测试与四个客户端通过。四项新增 `assert_no_sorry` 和各自的 `#print axioms` 通过。62 个显式根声明中 `sheetSide` 无公理依赖，其他 61 个均为 `propext`、`Classical.choice`、`Quot.sound`。[独立公理客户端](../test/independent/IlmanenFlowAxioms.lean)遍历 743 个模块的 11,800 项声明（其中 6,504 项私有，含编译器生成项），传递依赖没有超出该白名单。

[与 R52 的兼容性复查](ilmanen-migration.md#r52-之后的兼容性复查)覆盖 5,256 个既有非私有常量，类型与定义指纹保持不变，新增上述四条定理。`exists_nativeFlowCharts`、`material_particle_gaussian_dissipation`、`meanCurvature_dissipation_of_initial_area_ratio` 均沿用原公开接口。S51-M1 的 634 条总入口调用再测通过。上述为作者工作区的检查，独立文献复核和远端 CI 按固定提交另行记录。

## 2026-12-15 · Ilmanen R54，定理 1 的可整流切平面与空间第一变分

基线为 [R53 合并提交](https://github.com/FilSid/LeanGeometry/commit/7aa492605e31baf0dd695fd102c39222d966473a)。沿用 R53 记录的 37 页 1995 Preliminary Version 扫描件、Lean 4.36.0 和全部 18 个依赖锁。对应第 2–3 页 (3)–(6) 和第 3–4 页定理 1，第 11–12 页 §2 的局部可整流性及 (15)–(16)，第 14–15 页的重标度与引理 8，第 20–23 页 §4 的定理 1 和 (21) 取极限的步骤。本轮只处理弱极限的几何识别。下表和正文中的模块、声明均在 `LeanGeometry.Ilmanen1995` 下。

**原文与约定。** 第 11 页的切测度公式印作 λ⁻ᵏ μ(x + A)，第 14 页的重标度有 λA。本库沿用第 2、14 页的变换，在二维取 r⁻² μ(x + rA)，收敛按连续紧支撑实函数测试。第 21 页首行印作 lim ν(Bᵣ(x)) 且 tₖ → 1。本轮按第 3 页的单位球体积、第 11 页的切平面倍数和第 22 页 tⱼ ∈ [−1−τⱼ,−1]，取开球比 ν(Bᵣ(x))/(πr²) 及时间 −1。这是本文的解释，未取得作者勘误。正尺度极限指 r ↓ 0 的整个滤子，不对任意 Borel 集主张逐集收敛。

### 从给定吹起识别实际的切平面

[`IsWeakAreaBlowupAt.exists_rectifiable_weakStaticSurfaceShrinker`](../LeanGeometry/Ilmanen1995/EveryWeakAreaBlowup.lean) 的源流条件与原来的 `IsWeakAreaBlowupAt.exists_radon_weakStaticSurfaceShrinker` 相同，后者现由前者推出。量词如下。

* M 为以 ℝ × ℝ 为模型的无边界光滑二维材料流形，Hausdorff、局部紧、第二可数。E 为第二可数有限维实内积空间。两者取 Borel 结构。给定可数开图覆盖，逆图光滑且有全域可测代表，过渡映射 C²。T > 0，开时间域 I 含 [0,T)。联合可测的 F 在这些图中于 I 上联合 C²、空间秩为 2，在 [0,T) 含 0 满足材料速度等于平均曲率向量。对每个 0 ≤ b < T 要求 [0,b] 上的时空映射 (s,m) ↦ (s,F(s,m)) 适当。
* 在 [0,T) 上 μₛ 为图中的 Gram 面积，D ≥ 0，所有中心、所有 q > 0 的初始材料球面积 ≤ Dπq²。任取 y 和任一 `IsWeakAreaBlowupAt` 给出的 ν，同一列正尺度趋于零，在每个 t < 0 的源时刻最终落入 [0,T)，空间面积弱收敛到给定的 Radon 测度 νₜ。这个输入不含切平面、自相似性、曲率或可整流性。
* 由原有 `exists_radon_weakStaticSurfaceShrinker_of_prescribed_zoom_with_unit_defect` 对该列抽取实际归一化浸入切片。逐时用弱极限唯一性识别 νₜ。得到联合位置与平面测度 W，满足弱静态方程，空间质量 μ = ν₋₁，所有 t < 0 有 νₜ = (√(−t))² (x ↦ √(−t)x)₊ μ。下面两个几何结论对同一个 W、同一组 νₜ 成立。此步不要求亏格界，也没有把平面存在性加到源流假设中。

[**`HasSurfaceTangentGraph`**](../LeanGeometry/Ilmanen1995/RectifiableLowDefectLimit.lean) 给出 Borel 集 A ⊆ spt μ、可测实密度 θ 和可测平面场 τ ∶ A → G(E,2)。A 具有满 μ 测度。A 与 spt μ 均可数二维可整流。记 σ = ℋ²⌞A = ℋ²⌞spt μ，它在紧集上有限。每个 x 的归一化开球极限为 θ(x) ≥ 0，恰在 spt μ 上为正。μ = θσ，W 是 μ 在 x ↦ (x,τ(x)) 下的图测度。每个 x ∈ A 有唯一的支撑强切平面 τ(x)。空间和带平面标记的重标度分别弱收敛到 θ(x) 倍的该平面面积和其固定标记提升。σ 几乎处处的面积密度为 1，且 τ 给出原有定义 `HasApproximateSurfaceTangent` 的近似切平面。`exists_surfaceTangentGraph_of_vague_unit_defect` 也可独立应用于实际适当浸入切片序列，只需联合弱收敛到紧集上有限的弱静态 W，且每个 R > 0 上 `defectLIntegral 1 R` 趋零。

[**`HasRectifiableShrinkerEvolution`**](../LeanGeometry/Ilmanen1995/SpatialShrinkerEvolution.lean) 给出联合可测场 P(t,x)。每一 t < 0 的膨胀联合测度恰为 νₜ 的平面图，νₜ 几乎每点处的空间和联合切测度系数均为 θ(x/√(−t)) > 0。令 Hₜ(x) = −(x−P(t,x)x)/(2(−t))，则 Hₜ 可测、法向、局部平方可积。对每个 C¹ 紧支撑向量场 Y 有 ∫ div_P Y dνₜ = −∫ ⟨Hₜ,Y⟩ dνₜ。对每个有符号 C¹ 紧支撑空间函数 φ，令 A(t) = ∫φ dνₜ，R(t) = ∫ (Dφ[Hₜ] − φ‖Hₜ‖²) dνₜ。逐时证明可积性和 A′(t) = R(t)。`HasRectifiableShrinkerEvolution.intervalIntegral_mass` 在每个 u ≤ v < 0 给出 R 连续、区间可积及 A(v) = A(u) + ∫ᵤᵛ R(t) dt。由法向性得到 (16) 的空间测试项，对非负测试也成立。这里没有形式化任意退化 Brakke 流的 −∞ 约定。

### 证明路径和公开辅助结果

| 模块 | 公开声明和关键步骤 |
| --- | --- |
| [StrongTangentOfLowDefect](../LeanGeometry/Ilmanen1995/StrongTangentOfLowDefect.lean) | `HasStrongSurfaceTangent` 要求邻近支撑点的所有割线都有任意小的相对法向分量。`ae_strongSurfaceTangent_of_vague_unit_defect` 对 W 几乎处处证明它。对平面可数基的每个元素，取限制后的空间质量，按 Radon–Nikodym 导数的正下界分层。Besicovitch 微分控制余集。坏割线会在移动球心产生正的重标度质量，与静态切极限的径向性矛盾。 |
| [MeasurableStrongTangent](../LeanGeometry/Ilmanen1995/MeasurableStrongTangent.lean) | `HasStrongSurfaceTangent.projection_eq_of_vague_rescale`、`HasStrongSurfaceTangent.unique_of_weakStaticShrinker` 将支撑锥约束传给非零平稳切极限，再由平面支撑识别标记。`exists_measurable_strongTangent_of_vague_unit_defect` 在满测度 Borel 子集上对第一投影取可测逆，得到实际联合测度的图表示。 |
| [StrongTangentProjectionPatches](../LeanGeometry/Ilmanen1995/StrongTangentProjectionPatches.lean) | `exists_countable_projection_patches_of_strong_tangent` 对任意 K > 1 给出可数 Borel 分片，每片有正交投影且逆映射 K-Lipschitz。`isCountablySurfaceRectifiable_of_strong_tangent` 应用已有的参数平面定义。 |
| [FlatStationaryTangent](../LeanGeometry/Ilmanen1995/FlatStationaryTangent.lean) | `IsStationarySurfaceVarifold.mass_eq_plane_of_support_subset` 从平面内各中心的齐次性推出平移不变性，再用 Haar 唯一性。`SurfacePlane.area`、`SurfacePlane.area_ball`、`SurfacePlane.isFiniteMeasureOnCompacts_area` 校准面积。`HasStrongSurfaceTangent.vague_tendsto_plane_of_weakStaticShrinker`、`HasStrongSurfaceTangent.vague_tendsto_area_of_weakStaticShrinker` 由任意尺度序列的子列识别得到全极限。 |
| [WeakLimitHausdorffArea](../LeanGeometry/Ilmanen1995/WeakLimitHausdorffArea.lean) | `support_area_of_vague_unit_defect` 由移动中心下界和 Vitali 覆盖给出支撑面积局部有限及 σ ≪ μ。`IsWeakStaticSurfaceShrinker.mass_absolutelyContinuous_area` 用修正单调性在有界中心得统一上界，从而 μ ≪ ℋ²。 |
| [StrongTangentAreaDensity](../LeanGeometry/Ilmanen1995/StrongTangentAreaDensity.lean) | `ae_unit_area_density_of_strong_tangent` 分别在投影平面和环境空间微分，得到 K⁻² 与 K² 的夹逼，令 K ↓ 1。再用测度微分识别 θ 为 Radon–Nikodym 导数。 |
| [DilatedTangentGraph](../LeanGeometry/Ilmanen1995/DilatedTangentGraph.lean) 和 [SpatialShrinkerEvolution](../LeanGeometry/Ilmanen1995/SpatialShrinkerEvolution.lean) | `HasSurfaceTangentGraph.exists_dilated_tangent_field`、`HasSurfaceTangentGraph.exists_rectifiableShrinkerEvolution` 对正尺度作变量代换，沿图拉回积分。所需的域外默认平面在源流端由实际归一化切片提供。区间公式复用 `continuousOn_weakShrinkerDilatedVarifold_mass_rate` 和微积分基本定理。 |

**剩余桥梁。** 本轮的实值 θ 尚未证明为几乎处处正整数。尚需把第 22–23 页的曲率集中、局部片层与极限正则性连到同一 W，构造离散例外集及适当满射共形分支浸入，证明参数式 (5)、例外集外逐点的纤维计数、穿孔耗竭与亏格结论。当前源流端还保留开时间域、零时刻速度和联合适当性，未从 R53 的单侧逐片条件推出它们。本条以已给吹起为输入，未将它登记为一般 Brakke 紧性或定理 1 全文的证明。定理 2、3、4 未作修改。

### R54 复验

从仓库根目录运行 R53 的复验命令，在五个总入口客户端中加入 [IlmanenRectifiable](../test/LeanGeometryTests/IlmanenRectifiable.lean)。

```sh
git rev-parse HEAD
lean --version
lake --version
python3 scripts/check_dependency_lock.py
python3 .agents/scripts/verify_repository.py
lake build --wfail
lake test --wfail
lake test
for test in IlmanenFlow IlmanenFlowLocal IlmanenSlicewise IlmanenStationaryPlane IlmanenRectifiable; do
  lake env lean -DautoImplicit=false -DwarningAsError=true "test/LeanGeometryTests/$test.lean"
done
lake env lean -DwarningAsError=true test/independent/IlmanenFlowAxioms.lean
```

新客户端核对总入口的源流调用、两个切测度极限、支撑与面积、图表示、第一变分和区间公式。另对 ℝ × ℝ 到 ℂ 的静止平面，取 T = 1、D = 1、中心 0，构造所有前提和实际吹起见证，证明返回的 W ≠ 0 且 θ 处处为 1。此例检验非真空性，一般结论没有限制为平面。

锁定环境的 `lake build --wfail` 通过 13,204 个作业。两种测试和五个总入口客户端通过。23 项新增公开声明均有 `assert_no_sorry`，逐项 `#print axioms` 均为 `propext`、`Classical.choice`、`Quot.sound`。[传递审计](../test/independent/IlmanenFlowAxioms.lean)覆盖 752 个模块共 11,905 项声明，其中私有 6,576 项，含编译器生成项，结果未超出该白名单。以上是本地作者检查，独立复核和远端 CI 按本轮固定提交另行记录。

## 2026-12-15 · Ilmanen R55，定理 1 的逐点整数密度和空间切极限

基线为 [R54 合并提交](https://github.com/FilSid/LeanGeometry/commit/f97389c789d1268180ca3b391d428f4a82c1ec71)。[R54 研究提交](https://github.com/FilSid/LeanGeometry/commit/c07d24e1dc70a64eec544a95f4eef0211604fbcf) 经独立审查、[研究分支 CI](https://github.com/FilSid/LeanGeometry/actions/runs/49440245047) 和 [PR #19](https://github.com/FilSid/LeanGeometry/pull/19) 的 [CI](https://github.com/FilSid/LeanGeometry/actions/runs/49448498304) 复核。审查接受了 R54 的实值密度、切平面和质量等式，另列 S54-01 源流适用范围、S54-02 整数性与纤维数、S54-03 极限正则性及 S54-04 弱流框架。本轮集中处理 **S54-02 的整数性**。沿用 R53 的扫描件、工具链与依赖锁，未改动定理 2、3、4。

### 数学陈述与文献范围

1995 Preliminary Version 第 2–3 页 (3)–(6)、第 11–12 页 §2 的局部可整流性、第 14–15 页引理 8、第 20–21 页定理 1 精确版 (i)–(iii)、第 21–25 页证明的 (21)–(24)。以下声明共同前缀为 `LeanGeometry.Ilmanen1995`。采用 R54 记载的二维密度和负时间约定。第 22 页以 ε₃ 为原子阈值，(22) 要求球能量严格小于 ε²。单凭原子质量 < ε₃、ε ≤ ε₃ 无法对任意这类 ε 推出 (22)。本轮给出对每个 ε > 0 都可用的集合 Qε，原子阈值与球估计均用 ε²。没有假定 ε₃ 的值，也未得到作者对这些印刷问题的澄清。

[**`exists_integral_slices_of_convergent_zoom`**](../LeanGeometry/Ilmanen1995/IntegralWeakAreaBlowup.lean) 取 R54 相同的材料流、图册、测度、D、终时 T 和中心 y，另取第 3 页的逐片光滑性和有限亏格。具体地说，M 是以 ℝ × ℝ 为模型的 Hausdorff、局部紧、第二可数无边界光滑流形，E 是第二可数有限维实内积空间，二者均取 Borel 结构。图册有可数开覆盖、光滑逆图和全域可测逆图代表、C² 过渡。F 联合可测，在含 [0,T) 的开时间域 I 上图中联合 C² 且空间微分秩 2。在 [0,T) 上逐片光滑，材料速度等于平均曲率全迹向量，μₛ 是材料域 Gram 面积，(s,m) ↦ (s,F(s,m)) 在各 [0,b] 上适当，0 ≤ b < T。初始面积在任意中心任意半径 q > 0 的开球内 ≤ Dπq²，D ≥ 0。G 是两倍材料封帽亏格的任意自然数上界。可取 `materialTwiceCappedGenus ∞ univ` 本身的有限值。

给定任意正尺度列趋于零和沿它的面积弱吹起 ν。对每个 t < 0 要求 νₜ 正则、紧集上有限，相应源时刻最终在 [0,T)，且 (3) 的面积推前弱收敛到 νₜ。结果沿给定列抽取。另一个入口 `IsWeakAreaBlowupAt.exists_integral_weakStaticSurfaceShrinker` 直接接受 `IsWeakAreaBlowupAt` 的存在见证，返回相同的几何结论。两个入口都未预设联合极限、曲率界、亏损趋零、整性或局部片层。

* 同一个 W 满足弱静态方程，空间质量是 ν₋₁，保持 R54 的 `HasSurfaceTangentGraph` 和 `HasRectifiableShrinkerEvolution`。W 满足原有的 `IsIntegralSurfaceVarifold`。每个 t < 0，νₜ 是以 √(−t) 膨胀的联合测度的空间质量，膨胀后的联合测度也是整数可整流的。
* [`HasIntegralPlaneTangents`](../LeanGeometry/Ilmanen1995/IntegralPlaneTangents.lean) 适用于 W 和所有这些膨胀。写 θ 为 −1 的密度，θₜ(x) = θ(x/√(−t))。对每个 x ∈ spt νₜ，**整个** r ↓ 0 极限 νₜ(Bᵣ(x))/(πr²) 为 θₜ(x)，它是正整数。任一正尺度列趋零，都有严格子列使带平面标记的空间放大弱收敛到正则测度 V。任一这样的极限都满足 `IsIntegralPlaneSum V (θₜ x)`。存在有限个互异的过零二维线性平面 P，各有正整数 nₚ，V = ∑ nₚ P.markedArea，θₜ(x) = ∑ nₚ。这里 [`SurfacePlane.markedArea`](../LeanGeometry/Ilmanen1995/MarkedPlaneDisk.lean) 为平面上的归一化 ℋ² 在 z ↦ (z,P) 下的推前。此结论包括曲率原子所在的点。没有得到跨子列的方向唯一性。
* 在 −1，[上半连续性](../LeanGeometry/Ilmanen1995/IntegerDensityNeighborhoods.lean)和整数性给出支撑中相对开稠密的局部常密度点集。密度 1 的点均在其中。[`planes_of_spatial_limit`](../LeanGeometry/Ilmanen1995/SpatialLimitPlanes.lean) 在同一收敛列上得到支撑到这些平面之并的双向局部 Hausdorff 收敛。密度取相对局部最小值时，`flat_spatial_limit_of_local_min` 和 `eventually_flat_of_local_min` 给出每个切极限为单张全重数平面，并且每个足够小的尺度都有一个平面同时逼近紧窗内两侧的支撑及任意预先给定的有限组联合测试。该平面可随尺度变化。

### 选片与集中

[`HasConvergingMaterialSlices`](../LeanGeometry/Ilmanen1995/ConvergingMaterialSlices.lean) 记录同一严格子列 σ，令 kⱼ = scales(σ(j))。返回 sⱼ < 0 趋于 −1，uⱼ = T + kⱼ² sⱼ ∈ (0,T)。切片 Sⱼ 的位置恰为 (F(uⱼ,·)−y)/kⱼ，面积恰为 kⱼ⁻² μ_{uⱼ}。不再附加归一到 −1 的空间伸缩。它们有统一的球面积界 Cr²，其中 C = `gaussianBallGrowthConstant` D。联合测度、空间质量和 |A|² 面积测度分别弱收敛到 W、ν₋₁ 和正则 Λ。材料像在每个紧窗中双向逼近 N = spt ν₋₁，即每一侧与窗的交最终包含在另一侧整个集合的任意给定开邻域厚度内。各固定球上以剩余时间 −sⱼ 计的无权平方残量积分趋零。本条未断言 (21) 的全空间高斯加权收敛。

[`HasCurvatureConcentrationSet`](../LeanGeometry/Ilmanen1995/ClosedDiscreteConcentration.lean) 给出 spt Λ ⊆ N，Qε = {x ∣ Λ{x} ≥ ε²} 是 N 中的闭离散集。先选定 σ、s、S、Λ，再任取 ε > 0。对 R ≥ 0，Λ 的半径 R 闭球质量和其中集中点个数乘 ε² 均 ≤ 4πG + 96C + 18CR²。令 g = G/2，`HasCurvatureConcentrationSet.ncard_ball` 推得 R > 0 时开球内个数 ≤ ((96C+1)/ε²)(R²+1+16πg)。对只依赖 n、D 的固定正容差，前因子也只依赖 n、D。对每个紧集 K ⊆ B_R ∖ Qε，有统一的 0 < r ≤ ε/R 和 b < ε²，对所有 x ∈ K，闭球仍在该差集内，且球上的 Λ 质量与最终所有 Sⱼ 的曲率能量都严格小于 b。对每个 x ∈ N ∖ Qε，在 δ > 0、0 < a < b、2√(b²+2δb) < 1 下还得到 R52 的 `HasSelectedGaussProjectionCovers`，现用于这些未归一化的 Sⱼ。
### 证明和适用范围核对

1. [材料投影](../LeanGeometry/Ilmanen1995/WeightedProjectionGradient.lean)在位置范数 ≤ 5、与固定平面 P 的投影算子距离 ≤ ρ ≤ 1/8 的紧片上工作。正交投影的雅可比下界为 (1−ρ)²。在投影纤维上对光滑截断求和。适当性和局部逆给出有限性与 C¹ 正则性，分支上的 Gauss 映射导数受第二基本形式控制。半径 3 投影盘上梯度的 L¹ 范数至多为过渡区上 Cχ(2·𝟙_{‖x‖≥4} + 16|A|) 的面积积分。非整数区域的投影面积也由过渡区面积控制。[盘上振荡](../LeanGeometry/Ilmanen1995/DiskSheetOscillation.lean)用线段积分、换元和 Fubini 给出单位盘的 L¹ 估计。`exists_nat_of_vague_flat_limit_of_bounded_curvature` 用这组估计和上下两个面积界，排除有曲率预算的光滑片列趋于非整数重数的平面。
2. [`exists_immersed_family_of_vague_tangent`](../LeanGeometry/Ilmanen1995/IntegralFlatTangent.lean) 在每个给定空间切极限处再放大实际材料片。先在固定半径令逼近指标趋于无穷，再令半径趋零。二维 |A|² 能量尺度不变。半径 5 闭球上总能量有界，远离零点的任一紧集上的能量趋零。在小中心球内用面积趋小、在球外用能量趋小，两次 Cauchy–Schwarz 得 |A| 的 L¹ 范数趋零。这里允许 Λ{x} > 0。
3. 切极限平稳且中心球质量精确为 πθ(x)R²，所以几乎每个标记 (z,P) 满足 Pz = z，中心球面零测。这排除了投影靠近中心而位置处于外截断区的质量。[径向投影计数](../LeanGeometry/Ilmanen1995/RadialProjectionCount.lean)的梯度趋零。单位开球中出现的每种方向，其任意小角邻域在固定柱中至少有 π 的质量，故只有有限种。逐一隔离标记后，[投影盘计数](../LeanGeometry/Ilmanen1995/IsolatedMarkDisk.lean)在单位盘上给出整倍 Lebesgue 测度，径向性将其提升为带标记的整倍平面盘。对任意半径重做并比较重叠部分，[拼成整平面之和](../LeanGeometry/Ilmanen1995/FinitePlaneSum.lean)。`isIntegralPlaneSum_of_vague_spatial_tangent` 以中心球的精确质量计算重数和。再在满测 Borel 载体上用这些整数和 R54 的近似切平面建立 `IsIntegralSurfaceVarifold`，由正伸缩的换元传给所有负时间。
4. 由 R52 的 `exists_concentrating_slices_with_projection_covers_of_convergent_zoom` 取得同列归一化极限。对趋于 1 的因子 √(−sⱼ) 作[逆变换](../LeanGeometry/Ilmanen1995/UndoTimeNormalization.lean)，紧支撑上控制移动测试函数。支撑收敛的一侧用开球的正质量，另一侧用[移动材料点处的低亏损面积下界](../LeanGeometry/Ilmanen1995/LowDefectHausdorff.lean)。集中球的统一半径与严格余量由紧性和闭集弱收敛上界给出。另对 W 的[移动中心空间放大](../LeanGeometry/Ilmanen1995/MovingCenterDensity.lean)用修正面积比传递下界。若中心是密度的局部最小点，则每个极限支撑点处的小球都必须看到全部重数和，排除了不同的平面。
5. `ProperImmersedSurfaceSlice.lintegral_projected_fiber_card_bounds` 提取上下界并保留原调用。`parabolicSurfaceVarifoldRescale_dilated` 和 `integral_sub_abs_le_of_continuous_compact_control` 从私有辅助引理移为公共接口，后者的空间条件放宽为 Hausdorff 的 Borel 空间。原有公开结论无需新增前提。

**尚缺的几何连接。** (i) 目前约束的是给定正阈值的曲率集中点。尚未构造分支浸入，无法认定上述集合包含所需的分支值。(ii) 的右边已经逐点得到正整数，左边要求极限浸入在 N ∖ Q 上的原像数。投影纤维数和整平面重数都不能替代它。还需第 23 页 (23) 的局部光滑图、(24) 的片层粘合、参数式 (5)、穿孔延拓、(iii) 的微分同胚及亏格传递。R54 的源流条件和弱解适用范围仍然保留。本轮未完成定理 1。

### R55 复验

```sh
git rev-parse HEAD
lean --version
lake --version
python3 scripts/check_dependency_lock.py
python3 .agents/scripts/verify_repository.py
lake build --wfail
lake test --wfail
lake test
for test in IlmanenFlow IlmanenFlowLocal IlmanenSlicewise IlmanenStationaryPlane IlmanenRectifiable IlmanenIntegralBlowup IlmanenCrossing; do
  lake env lean -DautoImplicit=false -DwarningAsError=true "test/LeanGeometryTests/$test.lean"
done
lake env lean -DwarningAsError=true test/independent/IlmanenFlowAxioms.lean
```

[`IlmanenIntegralBlowup`](../test/LeanGeometryTests/IlmanenIntegralBlowup.lean) 从总入口展开任意负时间、每个支撑点、任意收敛子列的结论，检查同列选片、有限亏格形式的计数和 (22)、单位密度平面逼近，并排除重数 3/2 的平面。[`IlmanenCrossing`](../test/LeanGeometryTests/IlmanenCrossing.lean) 在 ℂ² 中构造不交并材料面，像为两张垂直复坐标平面。常值片列有实际面积、零曲率和零残量。调用 `exists_integral_tangent_graph_of_vague_unit_defect` 并验证原点密度为 2、无单个强切平面，任意尺度列都有整数平面和的子列极限，无法用一个带权平面表示。这个例子验证联合片列入口，没有为该材料面的全部紧子曲面另证封帽亏格界。

作者工作区通过依赖锁和 12 个 Skills 核验、13,286 个作业的严格构建、严格与普通测试和上述七个独立总入口调用。113 项新增公开声明均有 `assert_no_sorry` 及 `#print axioms`。198 项显式根中 `sheetSide` 不依赖公理，其余 197 项均只依赖 `propext`、`Classical.choice`、`Quot.sound`。传递审计含私有项和编译器生成项，覆盖 793 个模块的 12,177 项声明，其中 6,705 项私有，未超出同一白名单。独立数学审查和远端 CI 按本轮固定提交另行记录。

## 2026-12-15 · Ilmanen R56，定理 1 的源流、负时间吹起和加权选片

基线为 [R55 合并提交](https://github.com/FilSid/LeanGeometry/commit/44d1454ec155d1f7c9edbd079689d444e5cd8b4e)。[R55 研究提交](https://github.com/FilSid/LeanGeometry/commit/4a6dc8d7a93dd28cad2756dfb702d903888c7316) 通过了独立数学复核、[研究分支 CI](https://github.com/FilSid/LeanGeometry/actions/runs/49456689548) 和 [PR #20](https://github.com/FilSid/LeanGeometry/pull/20) 的 [CI](https://github.com/FilSid/LeanGeometry/actions/runs/49464681223)。复核接受整数密度和切平面和这一阶段，独立读取内核声明，113 项公开增量的依赖闭包为 82,172 项。S55-01 指出源流延拓、整体可测及闭窗联合适当性，S55-03 指出 (21) 的权和选片方向。本轮处理这两处相接的源流到实际切片的缺口，保留原接口。S55-02 的排印疑点与 S55-04 的光滑正则性和参数化仍有未决内容。定理 2、3、4 没有改动。

### 原文和主入口

沿用 R53 所记的 37 页 Preliminary Version。参照印刷页 1–5 的 (1)、(3)、(5)、(6)，11–12 的 (15)、(16) 与引理 7，14–17 的引理 8、(18)–(20)，20–22 的定理 1 精确版及证明第 1、2 步。以下均在 `LeanGeometry.Ilmanen1995` 下。

* [SlicewiseIntegralBlowup](../LeanGeometry/Ilmanen1995/SlicewiseIntegralBlowup.lean) 的 `exists_integral_blowup_of_slicewise_proper_flow` 从**任意**正尺度列趋零出发，返回严格递增子列和全部负时间的同一面积极限族。量词为先选子列，再对每个 t < 0 收敛。进入合法物理时间的下标允许依赖 t。
* 同文件的 `exists_integral_slices_of_slicewise_convergent_zoom` 固定已经给定的共同尺度列和每个负时间的正则面积极限。返回的 W 在 −1 时刻有这个指定质量，选片使用给定列的子列。`IsWeakAreaBlowupAt.exists_integral_slices_of_slicewise_proper_flow` 从原有弱吹起谓词恢复见证和上述结论。二者都没有假定 W、极限的自相似性、整数性、任一正则点或切锥分类。
* [SlicewiseAreaBlowup](../LeanGeometry/Ilmanen1995/SlicewiseAreaBlowup.lean) 的 `weak_area_blowup_of_reference_limit_of_slicewise_proper_flow` 与 [SlicewiseIntegralReference](../LeanGeometry/Ilmanen1995/SlicewiseIntegralReference.lean) 的 `exists_integral_slices_of_slicewise_reference_limit` 说明只给 −1 时刻的面积极限也足以构造其余负时间及同列选片。前者和 `exists_weak_area_blowup_of_slicewise_proper_flow` 只需一个中心的初始面积界，不需亏格。

### 适用范围和参数

|项目|核对结果|
|---|---|
|流形与正则性|M 是非空、Hausdorff、第二可数、以 ℝ × ℝ 为无边界模型的光滑曲面，E 是有限维实内积空间。两者使用 Borel 结构。非空用于选图和给出一个实际平面。允许非紧、多分支和自交，结论容许空极限。|
|源流|T > 0。全函数 F 在 [0,T) × M 上 `ContMDiffOn ∞`，这包括 0 处的单侧光滑性。每个合法时间的空间微分单射且该片适当。(1) 使用材料速度等于全迹平均曲率向量，只在 (0,T) 需要。没有窗口外光滑、可测、浸入或逐闭窗联合适当的参数，也没有证明它们会自动成立。|
|面积与常数|`smoothFlowArea F hF` 按材料 Gram 面积定义，在每个时刻按位置推前，重合片保留重数。D ≥ 0 且初始所有中心、所有正半径的开球质量 ≤ Dπr²。G 是自然数，控制 `materialTwiceCappedGenus ∞ univ`，按 R53 约定控制所有紧光滑子曲面的封帽 Euler 亏损。C = 4π exp(1/4) D，B(R) = 4πG + 96C + 18CR²。|
|吹起|y 任意。k > 0 时物理时间 T + k²t，空间坐标 (F−y)/k，材料面积乘 k⁻²。第 11 页切测度及第 21 页密度沿用 R55 说明，分别用 x + rA 和除以 πr²。第 15 页 (c) 的显示式写 −1 并标 t < 0，按同页证明末行将核与 νₜ 同在 t 求值。尤其有 −1 与 ν₋₁ 的公式。第 21 页的选片极限按相邻论证取 −1。这些读法未获作者勘误确认。|

### 实际结论和证明链

1. [SlicewiseGaussianDefect](../LeanGeometry/Ilmanen1995/SlicewiseGaussianDefect.lean) 的 `gaussian_window_of_slicewise_proper_flow` 对 0 ≤ a ≤ b < T、任意极点时间 τ > b 给出 Z(b) 加全空间高斯平方亏损的时间积分 ≤ Z(a)。`gaussian_defect_of_slicewise_proper_flow` 另给 τ = T 时 (0,T) 的有限总积分。证明沿材料点做非负积分平衡，逐片用紧支撑第一变分和截断极限，单独还原零时刻。`tangentPlane_val_eq_native` 比较图微分的像，`measurable_gaussianDefectLIntegral_of_native_slices` 由原生材料场和面积核证明时间可测性。无穷积分没有通过取实部变成零来取得上界。
2. [SlicewiseMassOscillation](../LeanGeometry/Ilmanen1995/SlicewiseMassOscillation.lean) 对高斯加正、负两个紧扰动。用归一化紧测试除以固定高斯，在常数项中吸收梯度。任给 ε > 0，归一化测试振幅由 c(Z(a)−Z(b)) + εD(b−a)/(T−b) 控制。`normalized_area_moving_of_slicewise_proper_flow` 对最终留在任意紧负时间窗的移动时刻给出同一归一化极限，不需要先抽取逐时子列。
3. [GaussianBlowupDensity](../LeanGeometry/Ilmanen1995/GaussianBlowupDensity.lean) 的 `HasGaussianBlowupDensity` 把原流趋向 T 的左极限 d ∈ [0,D] 与每个 νₜ 的中心高斯积分联系起来。对所有 t < 0、所有 z、所有 s > t，∫ρ_{z,s}(·,t) dνₜ ≤ d。用较宽高斯控制无穷远的尾项，再比较移动极点在固定早期片的积分。[GaussianAreaDensity](../LeanGeometry/Ilmanen1995/GaussianAreaDensity.lean) 对开球质量作层饼积分，得到微观高斯极限等于面积密度，不需方向唯一。
4. `HasIntegralGaussianBlowup` 包含 R55 的整数带标记平面和与 R54 的几何切向图和演化。所有负时刻的面积族可测，对每个正尺度再作抛物伸缩都不变。支撑上**每点**的正整数密度介于 1 和 d 之间。[ShrinkerFirstVariationMeasure](../LeanGeometry/Ilmanen1995/ShrinkerFirstVariationMeasure.lean) 在相对紧 Borel 局部给出向量测度 −Hνₜ，其全变差为同一 Radon 测度 |H|νₜ 的限制。[ShrinkerBrakkeEquality](../LeanGeometry/Ilmanen1995/ShrinkerBrakkeEquality.lean) 的 `positive_test_domain` 验证 (16) 后正值域的切测度、绝对连续性和带权平方可积条件，`brakke_equality` 给出带法向投影的 (16) 等式，适用于所有紧支撑 C¹ 空间测试。这里的 H 是由切平面决定的 −x⊥/(2(−t))。
5. [GaussianBlowupSelection](../LeanGeometry/Ilmanen1995/GaussianBlowupSelection.lean) 的 `HasGaussianBlowupSelection` 给出同一列实际切片 Sⱼ。以 eⱼ = 1/(j+1) 记误差，uⱼ ∈ (−1−eⱼ,−1]。原尺度 Sⱼ 的 (21) 全空间高斯平方亏损 < eⱼ，趋于零。所有 0 ≤ R ≤ j+1 的原点闭球曲率能量同时 < B(R)+eⱼ。这里先取极限曲率测度 Λ，再借半径变量上的紧性和连续上界回到选片，得到显式误差，未复现作者的 δ(j)/τⱼ 取法。面积、带切平面测度、曲率能量、像集的局部 Hausdorff 极限以及远离大原子的投影覆盖都保留在同一列。对每个 ε > 0 分别取 Λ 单点质量 ≥ ε² 的 Qε。先取极限、选片，再选择阈值。

### 验收与尚缺内容

```bash
lean --version
lake --version
python3 scripts/check_dependency_lock.py
python3 .agents/scripts/verify_repository.py
lake build --wfail
lake test --wfail
lake test
for test in IlmanenFlow IlmanenFlowLocal IlmanenSlicewise IlmanenStationaryPlane \
  IlmanenRectifiable IlmanenIntegralBlowup IlmanenCrossing IlmanenSlicewiseBlowup; do
  lake env lean -DautoImplicit=false -DwarningAsError=true "test/LeanGeometryTests/$test.lean"
done
lake env lean -DwarningAsError=true test/independent/IlmanenFlowAxioms.lean
for test in PaperLibImports DLSMain QValuedAxioms DLSIntrinsic; do
  lake env lean -DwarningAsError=true "test/independent/$test.lean"
done
```

[调用测试](../test/LeanGeometryTests/IlmanenSlicewiseBlowup.lean) 从原始输入取出同列收敛、逐点整数、投影等式和加权窗估计。[静止复平面](../test/LeanGeometryTests/IlmanenStationaryPlane.lean) 在 [0,1) 外取零，直接构造全负时间非零面积吹起、d = 1 和原尺度 (21) 选片。另保留规范的有限亏格前提，验证总入口在此例上返回每点密度 1 和所有阈值下的空集中集。没有把平面上所有紧子曲面的封帽亏格上界登记为已证。

本地严格构建 13,346 项作业，严格与普通测试、8 个总入口客户端、四份额外独立检查均通过。42 个新增公开声明全部加入 `assert_no_sorry` 与显式公理检查。240 个显式根中 `sheetSide` 无公理依赖，其余 239 项及 823 个模块共 12,512 项声明（含 6,989 项私有）通过传递公理审计，仅见 `propext`、`Classical.choice`、`Quot.sound`。本轮独立复核及 GitHub CI 按固定 SHA 另记。

**界限。** 本轮完成上述光滑、逐片适当的半开流从 (1)、(6) 到负时间极限和 (21)–(22) 选片的部分。未处理任意 Brakke 源流的全实轴紧性，也未把一般流的 −∞ 约定定义成全域算子。Qε 的计数和闭离散性仍只针对集中集。第 23–27 页的盘分解、(23) 光滑图、(24) 相容拼接、跨穿孔延拓、极限 proper 满射共形分支浸入、(ii) 的纤维计数与 (iii) 的微分同胚及亏格传递仍缺失。定理 1、2、4 仍未完整形式化。

## 2026-12-15 · Ilmanen R57，定理 1 的相对密度极小点与弱图方程

基线为 [R56 合并提交](https://github.com/FilSid/LeanGeometry/commit/4bc3016ebf15122ac4edd2afcaee5a2f28ccdce6)。[研究提交](https://github.com/FilSid/LeanGeometry/commit/0561f1f109c61f7424cae30c736e95fc568482d7) 的独立复核、[分支 CI](https://github.com/FilSid/LeanGeometry/actions/runs/49473392976) 与 [PR #21](https://github.com/FilSid/LeanGeometry/pull/21) 的 [CI](https://github.com/FilSid/LeanGeometry/actions/runs/49481665227) 见相应记录。新 GPT‑6.3 Astra Ultra 审查对话在研究 SHA 独立核对原文、42 项公开增量的 901 个外层参数、内核依赖闭包 82,216 项常量及两项额外调用，阶段通过。S56-01 至 S56-04 分别保留非空源面和属约定、负时间光滑来源、高斯和局部变分范围、同阈值选片的界限。S56-05 要求补上从完整极限到局部图的几何连接，本轮处理其中相对极小点的部分。按 S56-06 校正 R56 的两处记录，第 14–17 页为 (18)–(19)，(20) 在第 19 页。R56 的总出口将 d ∈ [0,D] 与 `HasGaussianBlowupDensity` 并列给出，单独的谓词没有 D 参数。独立复验附带的 (20) 全开窗探针未计入 R56 的公开出口。

### 原文和证明范围

原件为 R53 所记的 Preliminary Version。对应印刷页 20–21 定理 1 精确版，页 22–23 证明第 2 步，尤其 (23) 前的弱 (5)、图表示与正则性。沿 S55-04 只推进参考切片上的局部图。这里直接处理**整个支撑**在相对密度极小点附近的图，允许重数大于一。原文先拆开逼近曲面上的盘，再分别研究它们的极限。因此下面的集合不能径直换成原文 N ∖ Q。定理 2、3、4 没有改动。

下列声明均在 `LeanGeometry.Ilmanen1995`。写 μ = `surfaceVarifoldMass W`，N = spt μ，θ(x) = lim μ(Bᵣ(x))/(πr²)。一般入口采用局部有限的弱静态自收缩子 W 及 R55 的 `HasIntegralPlaneTangents W θ`。后者包含每个支撑点的正整数密度、全半径密度极限与带标记平面和的子列断言。作图部分不需要对原始流另加界。将曲面面积和标记写回 W 时使用 R54 已证的 `HasSurfaceTangentGraph W A θ τ`。

* [LocalC1HalfGraph](../LeanGeometry/Ilmanen1995/LocalC1HalfGraph.lean) 的 `IsWeakStaticSurfaceShrinker.exists_c1_half_graph_of_local_min` 对每个 x ∈ N 假定某个邻域内 N 上 θ ≥ θ(x)。得到一个二维线性子空间 L、x 的环境开邻域 U、以 πₗx 为心的开圆盘 Ω 和 F : L → E。F 在 Ω 上为正交投影 πₗ 的右逆，F(Ω) **等于** N ∩ U，密度恒为 θ(x)，F 是 2-Lipschitz 的 C¹ 浸入。导数有统一的 1/2-Hölder 界，线性近似的余项 ≤ K‖b−a‖³ᐟ²。邻域半径与 K 未按 (23) 的 ε、r 量化。
* [DenseShrinkerGraphs](../LeanGeometry/Ilmanen1995/DenseShrinkerGraphs.lean) 的 `IsWeakStaticSurfaceShrinker.exists_weak_graph_of_local_min`、`dense_weak_graphs` 给出 `HasWeakShrinkerGraphAt W θ x`。在实数对坐标中，它包含实际参数图 G、左逆 p、常正整数权、半 Hölder 导数、弱向量方程和两个测度等式。`HasWeakShrinkerGraphAt.unique_tangent` 给出每个这样的点的唯一强切平面与全尺度带标记和平面面积收敛。相对极小、局部常密度与这种带权图的存在在 N 上等价。
* [GaussianBlowupGraphs](../LeanGeometry/Ilmanen1995/GaussianBlowupGraphs.lean) 的 `HasIntegralGaussianBlowup.dense_weak_graphs` 接受 R56 同一组数据，μ = ν(−1)。存在环境开集 O，N ∩ O 在 N 中稠密且包含所有密度一点；对 x ∈ N，x ∈ O 当且仅当上述图存在，x ∉ O 当且仅当任意小球里都有密度更低的支撑点。`weak_graphs_of_mass_lt_two` 另证若共同高斯质量 d < 2 则 N 上处处有图且密度为 1。没有将 d < 2 用作一般入口的条件。
* [WeakShrinkerChart](../LeanGeometry/Ilmanen1995/WeakShrinkerChart.lean) 的 `IsWeakStaticSurfaceShrinker.weak_shrinker_chart` 在 V 上对**任意**紧支撑 C¹ 参数向量场 Z，tsupport Z ⊆ V，证明
  ∫ div_G Z dρ = (1/2)∫ ⟨G⊥,Z⟩ dρ，
  其中 ρ 为 Gram 面积元在 V 上的限制，两侧被积函数分别可积。散度用 `chartTangentDivergence`，法向用 `chartNormalPosition`。由投影 p 和在 G(tsupport Z) 上恒一的光滑截断构造环境场，在整片 V 上拉回等于 Z，故切向导数也相等。用 [ProjectedGraphArea](../LeanGeometry/Ilmanen1995/ProjectedGraphArea.lean)、[MarkedProjectedGraph](../LeanGeometry/Ilmanen1995/MarkedProjectedGraph.lean) 将 μ|U 与 W|{q | q.1 ∈ U} 精确写成 θ(x) 乘以 G 和位置–切平面图的面积推前，消去同一正因子。没有将参数域外的任意延拓当成正则图。

### 作图证明路线

1. [MovingBallRatios](../LeanGeometry/Ilmanen1995/MovingBallRatios.lean) 与 [MovingPlaneLimits](../LeanGeometry/Ilmanen1995/MovingPlaneLimits.lean) 同时移动支撑中心和正尺度并取极限。相对极小与修正单调比给出每个极限支撑中心的精确二次球质量。缩放的漂移消失，极限平稳。[UniformStationaryDisks](../LeanGeometry/Ilmanen1995/UniformStationaryDisks.lean) 用单调等号迫使平面标记固定支撑点之差，再用平移不变性和 Haar 唯一性识别平面面积。[UniformPlaneApproximation](../LeanGeometry/Ilmanen1995/UniformPlaneApproximation.lean) 给出紧窗的双侧逼近和有限组联合测试。
2. [AffineHeightTest](../LeanGeometry/Ilmanen1995/AffineHeightTest.lean) 在径向场上加梯度修正，抵消仿射高度的一阶交叉项。对 φ = (1−‖z−y‖²/R²)₊²，用层积分算出中心极限中的 1/3。由 [AffineHeightMeanValue](../LeanGeometry/Ilmanen1995/AffineHeightMeanValue.lean) 的 `affine_mean_value` 及正负两侧平移，控制仿射高度与截断平均的误差。[ScalarHeightImprovement](../LeanGeometry/Ilmanen1995/ScalarHeightImprovement.lean)、[ScalarHeightIteration](../LeanGeometry/Ilmanen1995/ScalarHeightIteration.lean) 将半径按 s² 缩小、相对高度按 s 改进，求和得到修正法向与所有中间尺度的 3/2 次余项。
3. [LocalNormalControl](../LeanGeometry/Ilmanen1995/LocalNormalControl.lean) 与 [PositiveSurfaceDirections](../LeanGeometry/Ilmanen1995/PositiveSurfaceDirections.lean) 同时控制割线与正切锥。[TangentPlaneLift](../LeanGeometry/Ilmanen1995/TangentPlaneLift.lean) 从二维切方向构造投影的线性逆。[OpenSurfaceProjection](../LeanGeometry/Ilmanen1995/OpenSurfaceProjection.lean) 在紧局部片上最小化投影距离平方，若极小值非零则存在严格下降的正切方向，由此得到整个开盘。[GraphTaylorRegularity](../LeanGeometry/Ilmanen1995/GraphTaylorRegularity.lean) 从统一余项推出导数的半 Hölder 界。

### 验收与尚缺内容

沿用 R56 的锁、严格构建、严格测试、普通测试、八个总入口客户端与传递公理审计命令。另运行

```bash
lake env lean -DautoImplicit=false -DwarningAsError=true test/LeanGeometryTests/IlmanenGraphLocus.lean
```

[总入口调用](../test/LeanGeometryTests/IlmanenGraphLocus.lean) 直接从 R56 的逐片适当半开流及指定尺度列获得共同极限、开稠密图、秩二、面积和弱方程，完整保留初始全中心面积比和规范有限亏格假设。[双平面测试](../test/LeanGeometryTests/IlmanenCrossing.lean) 从实际切片构造两例。重合的两张平面处处给出重数二的图。两张正交平面在原点也有密度二却没有这种单图，去掉原点后处处给出重数一的图。两例的曲率能量都为零。这也解释仅凭远离集中原子不能推出**整个**支撑的一张图。

### 首版独立复核及修正

[首版](https://github.com/FilSid/LeanGeometry/commit/992883f9d7c38a0740fbd5f7c65926970dad44dc) 由新 GPT‑6.3 Astra Ultra 审查对话在独立检出中核对原文、38 项手写导出的 559 个外层参数、实现与入口测试。S57-01、S57-02 接受上述局部图和弱方程的证明范围。S57-05 的附加探针从指定弱吹起接入同一 ν(−1)，同时保留了源面的非空条件和有限属约定。S57-06 报告严格构建、严格与普通测试、九个客户端及 12,777 项声明的独立检查均通过，38 个新声明的依赖闭包含 56,990 项常量，公理均在白名单内。

* **S57-03。** `stationary_of_moving_limit` 只承诺实值测试等式，不能从这种 `VagueMeasureTendsto` 本身推出任意目标测度局部有限。独立 Lean 反例取 W = 0 和无穷点质量，实 Bochner 积分在不可积时总化为零。保留原等式接口并注明限制，新增 `IsWeakStaticSurfaceShrinker.integrable_stationary_of_moving_limit`。对紧集有限的 V、收敛的中心与正趋零尺度，结论同时含全部紧支撑 C¹ 场的散度可积和零第一变分。`flat_of_moving_limit` 使用这一版，所需局部有限性由原有的 V.Regular 给出。抽列时已构造正则极限。没有给源流增加任何条件。公开客户端直接调用并验证两项结论。
* **S57-04。** 已注明 `surfaceHeightCutoff` 的圆盘归一化要求正半径。零半径在 Lean 中给出常数一，所有用到积分估计的证明均在正半径下进行。

本地锁与项目 Skills 核对通过。严格构建共 13,404 项作业，严格与普通测试、9 个总入口客户端和四项额外独立检查均通过。39 项本轮公开声明均已作 `assert_no_sorry` 和 `#print axioms` 检查。279 个显式根中 `sheetSide` 无公理依赖，另有 278 项及 851 个模块的 12,778 项声明（含 7,210 项私有声明）通过传递审计，公理限于 `propext`、`Classical.choice`、`Quot.sound`。独立数学复核与 GitHub CI 按固定 SHA 另记。

**界限。** 本轮没有证明图补集为零测集或离散集。尚缺一般点的盘分解和单张极限、从弱方程到光滑 (5)、(23) 的定量估计和 (24) 的相容拼接、跨穿孔的共形延拓、极限 proper 满射分支浸入、(ii) 的纤维计数以及 (iii) 的穿孔耗竭和亏格传递。定理 1、2、4 仍未完整形式化。

## 2026-12-15 · Ilmanen R58，定理 1 的弱图内点正则性及逐点自收缩方程

基线为 [R57 合并提交](https://github.com/FilSid/LeanGeometry/commit/5fa05de83a293a9819ba6cd8df293cd668a400d7)。[研究提交](https://github.com/FilSid/LeanGeometry/commit/473ae04e12803429a5bb8ef717ef6f530de08426) 的独立复核、[分支 CI](https://github.com/FilSid/LeanGeometry/actions/runs/49494086862) 与 [PR #22](https://github.com/FilSid/LeanGeometry/pull/22) 的 [CI](https://github.com/FilSid/LeanGeometry/actions/runs/49504184335) 见相应记录。独立对话在首版提出的 S57-03、S57-04 已按上述修订 SHA 复核通过，原 38 项类型兼容，累计 39 项公开声明、577 个外层参数已检查。新可积版本排除了无穷标记原子反例，独立复验还沿编译后证明体追到两个高斯入口。审查者核验 851 个模块、12,778 个声明的内核依赖闭包包含 92,998 项常量，公理仅为三项白名单。沿 S57-02 更正一处文字，R57 从参数测试场构造环境场时在 `WeakShrinkerChart.lean` 第 72 行取得的截断为 C¹，足以保证环境场 C¹。R57 记录中「光滑截断」应据此理解。本轮补齐 S57-05 中单张弱图的内点正则性。

### 对应原文与公开结论

沿用 R53 所记的 Preliminary Version，对应开篇的 (1)、(5)、印刷第 11 页的 (15)、第 20–21 页的定理 1 精确版及第 23 页证明第 2 步。推进从图上弱 (5) 到光滑 (5) 的环节，并检验 (23) 中各项在小尺度上的行为。下述图仍限于 R57 的相对密度极小点。定理 2、3、4 没有改动。

* [SmoothShrinkerChart](../LeanGeometry/Ilmanen1995/SmoothShrinkerChart.lean) 的 `IsWeakShrinkerChartOn.smooth_of_projected` 在任意有限维实内积空间中，输入开集 V 上的 C¹ 投影图 G、导数一致的半 Hölder 界以及对所有紧支撑 C¹ 参数向量场的弱恒等式。输出同一个 G 在 V 上 `ContDiffOn ℝ ∞`，且**每个** z ∈ V 都有 `chartShrinkerResidual 1 G frame 0 z = 0`，即全迹平均曲率向量加 G 的法向分量的一半等于零。左逆投影是秩二和椭圆性控制的来源。未假定存在二阶导数或强方程。
* [SmoothGraphLocus](../LeanGeometry/Ilmanen1995/SmoothGraphLocus.lean) 的 `HasWeakShrinkerGraphAt.smooth`、`IsWeakStaticSurfaceShrinker.exists_smooth_graph_of_local_min` 保留 R57 的同一常正整数权、支撑交开集、参数面积、位置与切平面联合测度、弱方程，增加上述光滑性和逐点方程。`HasIntegralGaussianBlowup.dense_smooth_graphs` 把这一结论用于 R56 的实际 ν(−1)。在其支撑 N 上具有这种图当且仅当邻域内没有密度更低的支撑点，得到相对开稠密集，包含所有密度一点。由 `smooth_graphs_of_mass_lt_two`，共同高斯质量 d < 2 时覆盖整个 N。
* [SmallTangentGraphs](../LeanGeometry/Ilmanen1995/SmallTangentGraphs.lean) 的 `HasSmoothShrinkerGraphAt.tangent_graph` 在实际切平面 L = range DG(px) 上给出同一法向高度 H，H(0)=DH(0)=0。任给 η > 0，所有充分小的 r > 0 和每个 s ∈ [r/4,r/2] 都有开域 Bᴸ_{s/2} ⊆ Ω ⊆ Bᴸ_s，x + a + H(a) 的像恰为 N ∩ B_s(x)，包含在原来的常权图内。对独立的 a,b,c ∈ Ω，有 |H(a)|/r + ‖DH(b)‖ + r‖DH(c)‖² ≤ η，另有 r‖D²H(c)[v,w]‖ ≤ η‖v‖‖w‖。这里分别检查了原件 (23) 印出的平方项和第 26 页使用的二阶控制。证明使用局部逆函数、切空间恒等式及两次中值估计。**可用半径依赖点和 η**，没有从指定的 (22) 半径推出 C(n,D)ε^γ₁ 的一致估计。
* [SmoothShrinkerEvolution](../LeanGeometry/Ilmanen1995/SmoothShrinkerEvolution.lean) 的 `HasIntegralGaussianBlowup.smooth_patch_evolution` 给出同一图在 t < 0 的时空光滑演化 Fₜ = √(−t) G。逐时有实际支撑及面积限制等式、正整数权、剩余时间 −t 的自收缩方程以及 ∂ₜFₜ 的法向投影等于平均曲率。这个自相似参数一般带切向速度，源流采用的材料方程仍按 R56 的约定。

### 证明路线

1. 写 L = DG，J = √det(LᵀL)，g⁻¹ = (LᵀL)⁻¹，A = Jg⁻¹。对固定 x 和常向量 v，取弱测试 φ(v − (L(x)p)ᵀv)，其中 pG = id。[CenteredShrinkerVariation](../LeanGeometry/Ilmanen1995/CenteredShrinkerVariation.lean) 给出标量 u = ⟨v,G⟩ 的通量 A(y)(Du(y)−Du(x))，源项是 J(y)⟨v,N(y)−L(x)pN(y)⟩/2，其中 N 为位置的法向分量。冻结系数后，误差为两个增量的乘积，避免在 C¹ 阶段微分 A。
2. [SurfaceSmoothingProfiles](../LeanGeometry/Ilmanen1995/SurfaceSmoothingProfiles.lean) 构造光滑径向核 K 和势 ψ，满足 ψ′=b/2 和 2b+2sb′=K(s)−4K(4s)。[FrozenChartVariation](../LeanGeometry/Ilmanen1995/FrozenChartVariation.lean) 在二次型 ‖L(x)z‖² 下用势做紧支撑测试，将相邻二进尺度平均之差写为冻结方程的积分。[InteriorChartDifferences](../LeanGeometry/Ilmanen1995/InteriorChartDifferences.lean) 分大、小尺度求和。半径 ρ 上通量误差为 O(ρ^(s−1))、源项减常量为 O(ρ^(s−2)) 时，得到 k 阶混合差分的 O(ρ^s) 控制，k−1 < s < k，k 取 2 或 3。核质量严格正，积分和极限在局部统一控制。
3. [InteriorChartRegularity](../LeanGeometry/Ilmanen1995/InteriorChartRegularity.lean) 用差商的可求和余项恢复一阶或二阶 Fréchet 导数及 Hölder 界。[ShrinkerGraphSecondDerivatives](../LeanGeometry/Ilmanen1995/ShrinkerGraphSecondDerivatives.lean) 先取 s=7/4，后取 s=5/2，逐坐标把原图从 C¹,¹ᐟ² 提升到 C¹,³ᐟ⁴ 再到 C²,¹ᐟ²。
4. [StrongChartEquation](../LeanGeometry/Ilmanen1995/StrongChartEquation.lean) 分部积分后用连续性由几乎处处推到每点。中心通量中的一阶差在中心为零，消去正 J 得到 gⁱʲDᵢⱼG = −(G−DG·x)/2。[PointwiseShrinkerEquation](../LeanGeometry/Ilmanen1995/PointwiseShrinkerEquation.lean) 对该向量式取正交法向投影，得到 (5)。
5. [MixedSurfaceVariation](../LeanGeometry/Ilmanen1995/MixedSurfaceVariation.lean) 通过平移、分部积分及在参数积分下求导，证明 ∫Dᵢφ Dᵥg = ∫Dᵥφ Dᵢg，只需两个 C¹ 函数且测试紧支撑在开集内。[WeakChartDerivative](../LeanGeometry/Ilmanen1995/WeakChartDerivative.lean) 将其用于系数乘测试和一阶偏导，得到导数满足的弱方程。由同一冻结估计取得三阶导数。此后 [HigherChartRegularity](../LeanGeometry/Ilmanen1995/HigherChartRegularity.lean) 逐点微分，用线性方程的逐阶估计与对 G、DG 的光滑复合归纳到任意阶。

### 验收与未完成部分

沿用 R56、R57 的所有锁定检查、构建、测试、客户端和传递公理审计，另运行

```bash
lake env lean -DautoImplicit=false -DwarningAsError=true test/LeanGeometryTests/IlmanenSmoothGraphs.lean
```

[公开客户端](../test/LeanGeometryTests/IlmanenSmoothGraphs.lean) 从原流和给定尺度列直接提取负时间光滑图、真实支撑与重数、面积、秩和法向速度，另检查切平面估计。[双平面测试](../test/LeanGeometryTests/IlmanenCrossing.lean) 保留重合和交叉两例的弱图检查，并验证对应的光滑图断言。两张正交平面在原点没有整支撑单图，去掉原点后局部有光滑单图。

本地锁与项目 Skills 核对通过。严格构建共 13,480 项作业，严格与普通测试、10 个总入口客户端和四项额外独立检查均通过。11 项本轮公开声明均已作 `assert_no_sorry` 和 `#print axioms` 检查。290 个显式根中 `sheetSide` 无公理依赖，另有 289 项及 888 个模块的 13,429 项声明（含 7,840 项私有声明）通过传递审计，公理限于 `propext`、`Classical.choice`、`Quot.sound`。独立数学复核与 GitHub CI 按固定 SHA 另记。

**界限。** 未证明 N 的这一开稠密部分具有满测度，也未从一般 (22) 小能量切片分离各张材料盘。高密度交叉点仍需分别处理不同单张极限。第 23 页指定尺度的 (23)、第 24 页 (24) 的相容拼接、第 25–27 页的穿孔和共形延拓、全局 proper 满射分支浸入、(ii) 的纤维计数和 (iii) 的耗竭微分同胚与亏格传递仍需证明。定理 1、2、4 均未完整形式化。

### 首版独立复核与 S58-04

[首版](https://github.com/FilSid/LeanGeometry/commit/c3310a50638f62d8823d654694c0981aef7bdad3) 的独立 GPT‑6.3 Astra Ultra 审查先核对原文和 11 项公开声明的 142 个外层参数，并在分离检出中重跑严格构建、两种测试、十个客户端及公理审计。S58-01 至 S58-03、S58-05 和 S58-06 接受上述阶段范围，独立探针还从任给弱极限取回同一个 ν、d 和 θ。独立审查覆盖本轮 37 个模块中 651 项含辅助项的声明，直接遍历全目录的传递依赖共 93,985 项，只见三项白名单公理。

**S58-04。** 首版 `IlmanenSmoothGraphs` 的首例实际使用了同一极限的高斯质量和密度，但其结论仅保留 d ≤ D 和局部图等性质，单看类型无法排除 D ≥ 2 时任选 d = D 导致小质量前提不成立。现将 `HasGaussianBlowupDensity m y T ν d` 和同一 W、θ 的 `HasSurfaceTangentGraph W A θ τ` 都列在测试结论内。公开定理和证明未变。本修正按新提交全量复核。

## 2026-12-15 · Ilmanen R59–R62，定理 1 的材料分支嵌入与各单张极限

基线为 [R58 合并提交](https://github.com/FilSid/LeanGeometry/commit/c40563b9f6907f20db4fece463f3e2858ca047ad)。[研究提交](https://github.com/FilSid/LeanGeometry/commit/4810e68d6e32c821b1a9965ae65e49738898e8da) 的独立复核、[分支 CI](https://github.com/FilSid/LeanGeometry/actions/runs/49524829156) 与 [PR #23](https://github.com/FilSid/LeanGeometry/pull/23) 的 [CI](https://github.com/FilSid/LeanGeometry/actions/runs/49535596447) 见相应记录。S58-04 已在修订 SHA 复核关闭。独立审查还将修订后的首个客户端原样改名，单从其类型证明了对给定 ν 的 d、θ 的唯一性以及真正的高斯质量小于 2 时的光滑性。37 个源码模块与首版逐文件相同，11 项接口和另写的 6 项探针全部重跑通过，888 个模块、13,429 个声明的直接审计闭包共 93,985 项，公理仅三项白名单。单图之外仍需处理不同极限片。

本次研究检查点从 R58 继续。R59 至 R62 是同一个数学问题的连续证明步骤，按步骤记录预检时能得到的结论与局限。全部增量以同一个提交作正式验收、独立审查和交付。各步骤所列命令均在最终树上复验，最终范围以 R62 为准。

### R59，定理 1 的正则截面与材料分支计数

#### 原文位置与量词

沿用 R53 所记的 Preliminary Version，对应第 18 页推论 11、第 20–21 页定理 1 精确版、第 22–23 页证明第 2 步从 (22) 到选取 sₖ 及分解材料分支的环节。这里直接用材料拓扑、曲率和通量计数。定理 2、3、4 没有改动。

* [GaussianBlowupCuts](../LeanGeometry/Ilmanen1995/GaussianBlowupCuts.lean) 的 `HasIntegralGaussianBlowup.regular_material_cuts` 接受 R56 同一次构造给出的极限与 `HasGaussianBlowupSelection`，包括曲率测度弱极限 Λ 的正则性。对每个充分小的 ε > 0，取同一 (22) 集 Qε（按 R55 采用 ε² 原子阈值）。对任意 p ∈ spt ν(−1) ∖ Qε，存在正整数 m = θ(p)，使得对每个充分小的 a > 0、每个充分靠后的 i，存在 rᵢ ∈ (a,2a) 满足平方距离的正则值条件及下列精确计数。对应原文尺度 R = 4a。序号下限可依赖 a，半径可依赖 i。p 无需是密度的局部极小点。
* [RegularAnnularCuts](../LeanGeometry/Ilmanen1995/RegularAnnularCuts.lean) 的 `ProperImmersedSurfaceSlice.HasMaterialCutTopology` 对 A = Fᵢ⁻¹(闭球)、B = Fᵢ⁻¹(球面) 给出实际光滑紧子曲面及恰为 B 的边界，A 和 B 的连通分支集有限且基数均为 m，χ(A) = m，边界包含诱导分支双射。这里 Fᵢ 是第 i 个材料近似的位置映射，χ 是仓库的模二同调欧拉示性数。因此总 `cappedGenusDefect` 为零。所有计数均在参数曲面上进行，容许像重合或相交。
* [MaterialCutsAtDensity](../LeanGeometry/Ilmanen1995/MaterialCutsAtDensity.lean) 的 `regular_cuts_of_vague_density` 适用于一般光滑 proper 近似，只用 varifold 与曲率测度的 vague 收敛、空间质量在 p 的全半径 πr² 归一化极限 m > 0 为整数、L ≥ 16(m+1) 及 Λ{p} < π/(16L³)。[MaterialCutMass](../LeanGeometry/Ilmanen1995/MaterialCutMass.lean) 用紧区间与单调性给出对所有中间半径一致的面积下界。[ScaledRegularCut](../LeanGeometry/Ilmanen1995/ScaledRegularCut.lean) 把结果从单位尺度搬回同一材料子集。流的应用以共同高斯质量 d 控制 m，取 L = 16(max(d,0)+1)。

#### 计数证明

1. [CompactOpenCurvatureEnergy](../LeanGeometry/Ilmanen1995/CompactOpenCurvatureEnergy.lean) 的 `pi_le_two_integral_secondFundamentalSq_of_compact_open` 将浸入限制到任一非空紧开材料部分，运送真实面积和第二基本形式，再让质量与曲率估计的半径趋于无穷，得 π ≤ 2∫|A|²。下文 |A| 指第二基本形式的范数。
2. 设 c,b 为闭截面和球面分支数。[RegularBallComponentEuler](../LeanGeometry/Ilmanen1995/RegularBallComponentEuler.lean) 的 `euler_le_components_of_regular_ball_of_small_energy` 在开球曲率能量小于 π/2 时给出 χ ≤ c。具体地，若三角片子族的每条边都有配对，则由边接触分类及二维去有限点的局部连通性得到非空紧开部分，矛盾。逐次去掉自由边，用剩余边两端的模二差和每个分支一处的值恢复顶点染色，从而得到欧拉上界。同一能量排除完全不触及球面的分支，故边界分支到截面分支满射，c ≤ b。
3. 记 ρ = |F−p|，g = |∇ρ|。[RegularBallEulerFlux](../LeanGeometry/Ilmanen1995/RegularBallEulerFlux.lean) 从有向测地曲率估计 |gκ_g−1/r| ≤ |A| 和 Gauss–Bonnet 得 ∫球面 g/r ≤ 2πχ + ∫闭球 |A|²/2 + ∫球面 |A|/g。[RegularBallFluxIdentity](../LeanGeometry/Ilmanen1995/RegularBallFluxIdentity.lean) 用径向原函数乘 F−p 做第一变分测试，经 Fubini 与 coarea 得几乎处处 r∫球面 g = ∫闭球(2+⟨H,F−p⟩)。
4. `exists_regular_cut_of_annular_bounds` 在 1 < ρ < 2 的面积小于 π(3m+1)、L ≥ 16(m+1)、L³∫闭球₂ |A|² < π/16、每个 1 < r < 2 的闭球面积至少 π(m−1/4)r² 时，选取同时满足正则性、通量恒等式及边界积分小的 r。[SmallBoundaryCostSelection](../LeanGeometry/Ilmanen1995/SmallBoundaryCostSelection.lean) 使用带 r 权重的 coarea 平均。Fenchel 给出 b ≤ m，通量下界与有向曲率估计给出 m ≤ χ，故 m = χ = c = b，且满射是双射。

#### 验收与边界

沿用 R56–58 的锁、构建、测试、公开客户端和传递公理审计，增加

```bash
lake env lean -DautoImplicit=false -DwarningAsError=true test/LeanGeometryTests/IlmanenMaterialCuts.lean
```

[公开客户端](../test/LeanGeometryTests/IlmanenMaterialCuts.lean) 从原流和给定尺度列直接提取同一选片的结论，另检查零亏格缺陷与分支双射。[双平面测试](../test/LeanGeometryTests/IlmanenCrossing.lean) 在重合和横截两种情形都给出原点处两个材料分支。

**此步留下的问题。** 计数尚未构造各分支的盘微分同胚，也未证明每支的嵌入性、近单位面积界、各自不消失的弱极限及光滑图。第 23 页 (23) 在指定尺度的统一估计、第 24 页 (24) 相容拼接、穿孔延拓、全局共形分支浸入、(ii) 纤维数及 (iii) 耗竭与亏格传递仍待证明。定理 1、2、4 均未完整形式化。

### R60，定理 1 的材料面积比、局部重数及密度一点的嵌入截面

#### 对应原文与结论

沿用 R53 所记的 Preliminary Version，针对第 18 页推论 11、第 20–21 页定理 1 精确版、第 22 页 (21)–(22)、第 23 页第 2 步首个面积界和选取嵌入分支的问题。θ 继续用 πr² 归一化。第 23 页首个不等式的右边按原件写作 (1+Cε^γ)ρ²，这里写清通常欧氏面积的 π 因子。定理 2、3、4 的结论和调用方式没有改动。

* [EmbeddedUnitCuts](../LeanGeometry/Ilmanen1995/EmbeddedUnitCuts.lean) 的 `HasIntegralGaussianBlowup.approximation_interior` 从同一个 R56 极限与选片出发。任取 p ∈ spt ν(−1) 及 η > 0，有正整数 m = θ(p)。对每个充分小的 a > 0，所有充分靠后的 i，所有 z ∈ 闭球ₐ(p)，同一材料切片的 **全部** 原像数 ≤ m，对每个 0 < s ≤ a 均有 μᵢ(Bₛ(z)) < π(m+η)s²。此处 μᵢ 是实际位置推前的 Gram 面积，包含重数。若 m = 1，位置映射在闭球逆像上是闭嵌入。这个结论也适用于曲率原子。没有要求 z 属于支撑或小球包含在闭球内。
* 同文件的 `HasIntegralGaussianBlowup.embedded_material_cuts` 取 R59 的同一个 Qε。在 Qε 外 **且 θ(p) = 1** 的点，任给 δ > 0，对充分小的 a 和其后充分靠后的 i，存在 rᵢ ∈ (a,2a) 同时给出正则值、`HasMaterialCutTopology` 的一分支一边界 χ = 1、闭嵌入以及所有 z ∈ 闭球ᵣᵢ(p)、0 < s ≤ rᵢ 的全切片面积界 π(1+δ)s²。δ 给定后可以继续缩小尺度。这里没有把 ε 与指定半径上的幂律误差等同。

#### 证明与声明核对

1. [MaterialVarifoldFirstVariation](../LeanGeometry/Ilmanen1995/MaterialVarifoldFirstVariation.lean) 提取 `firstVariation_immersedMaterialSurfaceVarifold_of_compact_preimage`。原证明只需要 F 连续和当前测试场支撑的逆像紧。原 proper 版本由此直接推出。通过 R59 的开集图册与面积限制，[OpenMaterialVariation](../LeanGeometry/Ilmanen1995/OpenMaterialVariation.lean) 的 `firstVariation_on_open` 将等式限制到材料开集 U，要求 U ∩ F⁻¹(tsupport Y) 紧。切平面和平均曲率逐图核对，允许 U 内外的像相交。
2. [ImmersedSurfaceAreaMultiplicity](../LeanGeometry/Ilmanen1995/ImmersedSurfaceAreaMultiplicity.lean) 的 `tendsto_normalized_mass_on_open` 在 U ∩ F⁻¹(闭球ᴿ(y)) 紧、R > 0 时，将原局部单张密度证明限制到 U 内的有限个原像。由紧性，充分小球看不到这些图以外的部分。得到极限恰为 U 内原像基数。两个底层文件的原定理保留完整旧类型。
3. [TruncatedReciprocalTest](../LeanGeometry/Ilmanen1995/TruncatedReciprocalTest.lean)、[ReciprocalDivergence](../LeanGeometry/Ilmanen1995/ReciprocalDivergence.lean) 将截断倒数场光滑到 C¹，在内球获得常数项，在外球边界场与一阶导数均为零。用法向性与配方吸收曲率误差。[OpenMaterialMassRatio](../LeanGeometry/Ilmanen1995/OpenMaterialMassRatio.lean) 的 `mass_ratio_on_open` 对 0 < s ≤ R、0 < η ≤ 1 给出
   (1−η) μᵁ(Bₛ)/s² ≤ μᵁ(Bᴿ)/R² + ∫ᵁ_{Bᴿ}|H|²/(16η)，两球同心，全迹曲率和面积均限制到该材料开集。令 s ↓ 0，[LocalMultiplicityCriterion](../LeanGeometry/Ilmanen1995/LocalMultiplicityCriterion.lean) 的 `local_multiplicity_bound` 在左边得到 (1−η)π 乘 U 内的原像数，`injOn_of_local_mass_bound` 得到低于两张时的单射判据。
4. [FixedResidualComparison](../LeanGeometry/Ilmanen1995/FixedResidualComparison.lean) 的 `HasConvergingMaterialSlices.unit_defect` 用时刻趋于 −1 和固定球上的面积上界将 (21) 换到固定剩余时间 1，保留同一列材料映射。[ApproximationInteriorMass](../LeanGeometry/Ilmanen1995/ApproximationInteriorMass.lean) 的 `uniform_interior_mass_of_defect` 利用全半径密度和 vague 收敛取得稍大外球的面积上界，用局部缺陷与外球面积控制 ∫|H|²。选择内外半径的固定小比例，在所有移动中心上应用第 3 步。以严格小于 m+1 的归一化上界和整数性排除额外原像，最后用紧性得到闭嵌入。

#### 验收与界限

沿用 R56–59 的锁、构建、测试、公开入口和传递公理审计，增加

```bash
lake env lean -DautoImplicit=false -DwarningAsError=true test/LeanGeometryTests/IlmanenEmbeddedCuts.lean
```

[公开客户端](../test/LeanGeometryTests/IlmanenEmbeddedCuts.lean) 由逐片 proper 的实际流提取上述结论，并单独检验材料部分的局部重数界。[双平面测试](../test/LeanGeometryTests/IlmanenCrossing.lean) 在完全重合两张平面上验证同一中心限制到左张时密度一，全体材料密度二。

**此步留下的问题。** m > 1 时整体面积界带系数 m，还没有分解为 m 个各有近单位上界的分支。需证明选定分支向内延伸、取极限时不消失、各自解弱 (5) 及形成光滑图。当前结果也未构造盘微分同胚、给出指定尺度的 (23) 或 (24) 相容拼接。跨穿孔的共形延拓、全局 proper 满射分支浸入、(ii) 的纤维数和 (iii) 的耗竭及亏格传递仍未完成。定理 1、2、4 均未完整形式化。

### R61，定理 1 的嵌套截面与任意重数下的逐分支嵌入

#### 原文和数学结论

对应 Preliminary Version 印刷页 20–21 定理 1 精确版，页 22–23 证明第 2 步，从 (22) 到 (23) 之前的分支分解、嵌入和小球面积上界。继续使用 R56 的同一原始逼近列，R59 的模二拓扑结论和 R60 的局部质量比较。只推进定理 1。下述符号均属于 `LeanGeometry.Ilmanen1995`，材料切片结果在 `ProperImmersedSurfaceSlice` 下。

[GaussianBlowupComponents](../LeanGeometry/Ilmanen1995/GaussianBlowupComponents.lean) 中 `HasIntegralGaussianBlowup.embedded_components` 同时接受 R56 的极限和选片结果、曲率极限 Λ 的正则性。每个充分小的 ε > 0 对应同一集中集 Qε = {x ∈ spt ν(−1) | Λ{x} ≥ ε²}。对每个 p ∈ spt ν(−1) ∖ Qε，有 m = θ(p) 为正整数和以下结论。

* 任给 η > 0，对所有充分小的 a > 0，所有充分晚的 i，至少有一个合格半径 a < r < 2a。对于**每一个**这样的合格半径，记 X 为第 i 片的位置映射，Dᵣ = X⁻¹(B̅ᵣ(p))。Dᵣ 具有 R59 的 `HasMaterialCutTopology`，特别有恰好 m 个连通分支。每个分支 c 在材料面上的点集 C = `materialComponent c` 满足 X|C 是闭嵌入。它对任意 z ∈ B̅ᵣ(p)、0 < s ≤ r 都满足
  area(C ∩ X⁻¹(Bₛ(z))) < π(1+η)s²。
  两个不同 C 的像可以相交或重合。η 之后才选择小尺度，不能固定 (22) 中的尺度后再任意降低误差。
* [CoveringMaterialCut](../LeanGeometry/Ilmanen1995/CoveringMaterialCut.lean) 的 `IsCoveringMaterialCut` 定义合格性。除半径范围、正则性与拓扑外，若 0 < s ≤ a 且全片 Bₛ(p) 面积 ≥ π(m−1/8)s²，则从 X⁻¹(Bₛ(p)) 到 Dᵣ 的包含在连通分支上满射。它由 `covering_cuts_of_vague_density` 在小原子条件下构造，不作为源流假设。对每个固定 s 该覆盖在尾列上成立，尾列允许依赖 s。
* [NestedMaterialCuts](../LeanGeometry/Ilmanen1995/NestedMaterialCuts.lean) 的 `HasNestedMaterialCuts` 另给出任意第二尺度 0 < b ≤ a/2 的结论。对充分晚的同一 i，两尺度各有合格半径，任意一对合格截面的包含诱导连通分支双射。由 [GaussianBlowupNestedCuts](../LeanGeometry/Ilmanen1995/GaussianBlowupNestedCuts.lean) 的 `nested_cuts_of_vague_density` 及 `HasIntegralGaussianBlowup.nested_material_cuts` 得到。前者只需光滑切片、标记及曲率测度的模糊收敛、正整数中心球密度和 L ≥ 16(m+1)、Λ{p} < π/(16L³)，不要求自收缩。后者取 L = 16(max(d,0)+1)，使用 R56 中 m ≤ d。
* [CenterComponentDensity](../LeanGeometry/Ilmanen1995/CenterComponentDensity.lean) 的 `HasNestedMaterialCuts.component_mass` 还使用固定剩余时间 1 的局部亏损平方积分趋零。对每个充分小的固定外尺度 a，任给 u < π < v，对每个充分小的 R > 0，充分晚的 i 上的所有合格 r 和所有 C 的 B_R(p) 内面积在 (uR²,vR²) 内。这里所取的内球半径为 R，外截面半径为 r。没有互换 R → 0 与 i → ∞ 两个极限。

#### 证明要点

1. 在外尺度归一到 1 的切片上，R59 的选半径证明给出正则 1 < r < 2 且曲率上界函数 κ = (|A|+1/r)/|∇ρ| 的整圈积分 < 2π(m+1/2)，ρ 为径向距离。需能在未知分支上分别使用通量公式。[CountableMaterialPatches](../LeanGeometry/Ilmanen1995/CountableMaterialPatches.lean) 用可数基有限并和适当性，把任意闭截面的紧开闭分拆延伸至略大的有理半径。[SimultaneousMaterialFlux](../LeanGeometry/Ilmanen1995/SimultaneousMaterialFlux.lean) 对这些可数种材料开片同时用 R60 的第一变分及余面积公式。因此对几乎处处 r 和**所有**这种分拆，片内 ∫(2+⟨H,X−p⟩) 等于边界的 r∫|∇ρ|。
2. 若某分支漏掉达到上述面积门槛的内球，去掉它后的其余部分 仍含整个内球。[CoreMaterialWork](../LeanGeometry/Ilmanen1995/CoreMaterialWork.lean) 用 η = 1/L 的质量比较和 |H|² ≤ 2|A|² 推出该部分面积 ≥ π(m−1/4)r²，径向通量严格大于 (2πm−π)r²。其边界已消耗超过 2πm−π 的 κ 积分。漏掉的分支按 R59 含有整条边界分支。[BoundaryComponentFenchel](../LeanGeometry/Ilmanen1995/BoundaryComponentFenchel.lean) 的 `RadialCoareaKernel.two_pi_le_integral_majorant_on` 在可测部分上再给出至少 2π，矛盾。由此得到内球覆盖。相同有限基数把嵌套截面之间的满射提升为双射。
3. 任取小 δ > 0，在每个外分支中用覆盖选取像落在 B_{δR}(p) 的材料点。由 R60 的局部重数界及趋零亏损给出 B_R(p) 上接近 πR² 的逐分支下界。各分支在这个内球上严格分割材料面积，总质量又接近 mπR²，故同时得到上界。[EmbeddedCutComponents](../LeanGeometry/Ilmanen1995/EmbeddedCutComponents.lean) 的 `HasNestedMaterialCuts.embedded_interior` 用变中心比较得到任意 b > π 的 `IsEmbeddedMaterialPart`。将比较系数同时控制在 2π 以内排除同分支双点，紧性给出闭嵌入。再固定较大外尺度，限制到其中的较小截面分支，得到 `HasNestedMaterialCuts.embedded_components`。

#### 复验与缺口

沿用 R60 的锁、构建、测试、总入口调用及传递公理检查，另执行

```bash
lake env lean -DautoImplicit=false -DwarningAsError=true test/LeanGeometryTests/IlmanenComponents.lean
```

[总入口](../test/LeanGeometryTests/IlmanenComponents.lean) 从逐片 proper 源流、全中心初始面积比界、规范有限属及指定尺度列得到完整的分支命题。[双平面调用](../test/LeanGeometryTests/IlmanenCrossing.lean) 在重合和正交相交两例均从实际切片得到两个材料分支分别嵌入和小球面积上界。

**此步留下的问题。** 此处尚未构造闭盘微分同胚，也未取各分支的联合极限。仍须证明极限单张的非消失、弱 (5) 与正则性、(23) 指定尺度的定量结论、(24) 相容拼接、穿孔延拓、全局 proper 满射共形分支浸入、(ii) 的纤维计数和 (iii) 的耗竭及亏格传递。定理 1、2、4 均未完成。

### R62，定理 1 的单张极限、弱 (5) 和局部重数计数

#### 对应原文

原件印刷页 20–21 定理 1 精确版，页 23 证明第 2 步的分支列、半径和逐张测度收敛、弱 (5)、面积上界及支撑覆盖，页 24 开头的集合收敛。仍只推进定理 1。这里 θ 采用 R53 说明的 πr² 归一化。原文页 23 的小球上界省略 π，Lean 使用单位重数平面的实际面积 πr²。下列名称位于 `LeanGeometry.Ilmanen1995`，涉及材料切片的引理多在 `ProperImmersedSurfaceSlice`。

[GaussianUnitComponents](../LeanGeometry/Ilmanen1995/GaussianUnitComponents.lean) 的 `HasIntegralGaussianBlowup.unit_component_limits` 采用 R56 同一极限 W、ν 和原始选片 S、Λ 及 Λ 正则性。对每个充分小的 ε > 0 给出集中集 Qε = {x ∈ N | Λ{x} ≥ ε²}，其中 N = spt ν(−1)。对每个 p ∈ N ∖ Qε，令 m = θ(p)，这是正整数。任给 η > 0，对每个充分小的 a > 0，存在 s ∈ [a,2a] 和 m 个正则带标记测度 Vⱼ。取 r = 4a 则截面半径区间对应页 23 的 [r/4,r/2]。**没有固定原文 (22) 已选的 r**，a 仍可依 p 和 η 缩小。

* [UnitComponentLimits](../LeanGeometry/Ilmanen1995/UnitComponentLimits.lean) 的 `HasEmbeddedComponentSequence S p a s η V` 给出同一严格子列 φ、正则半径 tᵢ ∈ (a,2a) 且 tᵢ → s，以及每片按 Fin m 标号的实际材料闭分支 Aᵢⱼ。这些是 Xᵢ⁻¹(B̅_{tᵢ}(p)) 的**全部**连通分支，Xᵢ 是 S_{φ(i)} 的位置映射。每张在整片上闭嵌入，具有 R61 的逐张小球界。每个标记测度 `partVarifold` 先限制 Gram 面积，再按真实位置和切平面推前。它们沿 φ 同时模糊收敛至 Vⱼ。选取可依赖 p、η、a，尚未对一族球同时对角化。
* `HasLocalUnitComponents W θ p s V` 令 μⱼ = `surfaceVarifoldMass (V j)`，Nⱼ = spt μⱼ。每个 Nⱼ 都含 p，且 Nⱼ ⊆ B̅ₛ(p)。对每个 z ∈ Bₛ(p) ∩ Nⱼ，μⱼ(Bᵣ(z))/(πr²) 的全半径极限为 1。对每个 z ∈ Bₛ(p) 及 0 < ρ ≤ s，有 μⱼ(B_ρ(z)) ≤ π(1+η)ρ²，见 [LimitComponentBalls](../LeanGeometry/Ilmanen1995/LimitComponentBalls.lean) 的 `support_subset`、`mass_le`。这里闭球支撑和上界使用上述两个结论包中的序列数据。
* [WeakComponentLimit](../LeanGeometry/Ilmanen1995/WeakComponentLimit.lean) 的 `IsWeakStaticSurfaceShrinkerOn` 要求紧集有限。各 Vⱼ 对支撑紧含于 Bₛ(p) 的所有环境 C¹ 向量场 Y，满足 δVⱼ(Y) = (1/2)∫⟨x⊥,Y(x)⟩ dVⱼ(x,P)。`integrable` 明证两项可积。[UnitComponentArea](../LeanGeometry/Ilmanen1995/UnitComponentArea.lean) 的 `HasLocalUnitComponents.area` 给出 μⱼ|Bₛ = H²|(Nⱼ ∩ Bₛ)，`marked_area` 给出同一区域在 R54 原有可测切平面场 τ 上的精确推前。
* [LocalComponentSum](../LeanGeometry/Ilmanen1995/LocalComponentSum.lean) 的 `IsLocalComponentSum` 给出 W = ∑ⱼ Vⱼ + R，其中 R 为正测度且在 Bₛ(p) 上为零。特别地，限制到**开球**的带标记测度精确相加，支撑在开球内恰好相并，且每个 z ∈ Bₛ(p) 满足 θ(z) = #{j | z ∈ Nⱼ}，包括交叉、重合及支撑外点。该等式只数这组局部标签。若 ν(−1) 不给极限球面质量，`HasEmbeddedComponentSequence.sum_of_sphere_null` 还给出 ∑ⱼ Vⱼ = W|{q | q.1 ∈ Bₛ(p)}。总入口未要求此零球面条件，当前不借此声称闭球边界无质量。

#### 证明和原流接入

1. [LabeledMaterialCuts](../LeanGeometry/Ilmanen1995/LabeledMaterialCuts.lean) 与 [ComponentCompactness](../LeanGeometry/Ilmanen1995/ComponentCompactness.lean) 在每片上按连通分支精确分解标记测度。用总测度的紧集上一致界，对 m 个标签和截面外余项共同抽列。极限开球中任意紧集最终落在截面内部，故余项在那里消失。由 [MaterialPartVariation](../LeanGeometry/Ilmanen1995/MaterialPartVariation.lean) 的内部第一变分，标记测试误差由总亏损平方积分与 Y 的二次矩的平方根之积控制。通过 R60 固定剩余时间 1 的亏损趋零，得到逐张弱方程。
2. R61 的中心质量下界在每个固定内球上给出所有分支的正质量，用紧内球传到极限，故没有标签消失。对任一内部支撑点 z，每个固定小球最终遇到相应材料分支。在离 z 小于 δρ 的像点应用 R60 的局部重数界及小球内 ∫|H|² < δ²，得该分支在 B_ρ(z) 上的下界 ((1−δ)π−δ/16)(1−δ)²ρ²。[ComponentDensityLower](../LeanGeometry/Ilmanen1995/ComponentDensityLower.lean) 先令片序趋于无穷，再缩小观察半径，对任意小 δ 得下密度至少一。
3. [NestedUnitLimits](../LeanGeometry/Ilmanen1995/NestedUnitLimits.lean) 中 `HasNestedMaterialCuts.exists_unit_limits` 实际采用 d = min(η,1/(m+1))，使 md < 1。固定 z，若 k 个支撑经过它，总极限球密度是整数 n，于是 k ≤ n ≤ k(1+d) < k+1。[IntegerWeightBalance](../LeanGeometry/Ilmanen1995/IntegerWeightBalance.lean) 将每项归一化球质量截到其目标指示函数的值，总余差趋零，遂逐项得到完整极限。借 Besicovitch 微分和 R54 的单位 Hausdorff 面积密度识别每张的权。每个 Vⱼ ≤ W，所以标记也来自同一切平面场。
4. [EmbeddedPartArea](../LeanGeometry/Ilmanen1995/EmbeddedPartArea.lean) 在每个嵌入闭分支上用可数原生图分割，证明其推前面积就是 H²|Dᵢⱼ，其中 Dᵢⱼ = Xᵢ(Aᵢⱼ)。[LabeledImageLimits](../LeanGeometry/Ilmanen1995/LabeledImageLimits.lean) 的 `IsComponentLabeling.image_limits` 对上述任意一组见证同时给出这种面积的模糊收敛以及开球内紧窗的双向 Hausdorff 收敛。具体地，任给紧集 K ⊆ Bₛ(p) 和 δ > 0，充分晚时 K ∩ Dᵢⱼ 落入 Nⱼ 的 δ 邻域，K ∩ Nⱼ 也落入 Dᵢⱼ 的 δ 邻域。上极限方向用实际材料点的序列与面积下界，下极限方向用正极限质量。未对整个闭球边界作 Hausdorff 断言。

#### 验收和后续

沿用 R61 的依赖锁、严格构建、严格和普通测试、公开客户端、传递公理检查，新增

```bash
lake env lean -DautoImplicit=false -DwarningAsError=true test/LeanGeometryTests/IlmanenUnitComponents.lean
```

[公开客户端](../test/LeanGeometryTests/IlmanenUnitComponents.lean) 从逐片 proper 半开流、初始全中心面积比界、规范有限属界及指定尺度列获得上述结果，另检验内部双向集合收敛和两个可积测试。[双平面测试](../test/LeanGeometryTests/IlmanenCrossing.lean) 在无总支撑单图的正交交点仍得到两张单位密度极限，重合例则在球内每个支撑点恰好计两张。

**S62-02 补验。** [首次检查点](https://github.com/FilSid/LeanGeometry/commit/a03ebdb020678164088c98936a64463327b716ff) 的主声明直接给出标记模糊收敛。修订后的声明注释指明无权面积与双向局部 Hausdorff 收敛使用 `IsComponentLabeling.image_limits`。新增客户端从给定同一 ν 的弱吹起和原流出发，明确保留相同 k、W、S、Λ，在每个合格尺度的一条严格子列和同一套分支标签上同时读回这三种收敛、嵌入和面积比界。四项新客户端也在结论中保留 Λ.Regular。没有改变公开声明及其证明。

本地锁与项目 Skills 核对通过。严格构建共 13,610 项作业，严格与普通测试、14 个总入口客户端和四项额外独立检查均通过。59 项本轮公开声明均已作 `assert_no_sorry` 和 `#print axioms` 检查。349 个显式根中 `sheetSide` 无公理依赖，另有 348 项及 953 个模块的 14,451 项声明（含 8,794 项私有声明）通过传递审计，公理限于 `propext`、`Classical.choice`、`Quot.sound`。独立数学复核与 GitHub CI 按固定 SHA 另记。

**仍缺。** 下一步需把 R57–58 的作图与内点正则性局部化到各 Vⱼ。还有闭盘微分同胚、指定尺度的 (23) 估计、跨球的共同子列和 (24) 兼容性、从标签构造全局曲面、跨穿孔的共形延拓、proper 满射分支浸入、(ii) 全局纤维数、(iii) 穿孔耗竭和亏格传递。定理 1、2、4 仍未完整形式化。定理 3 未改动。

## Tosatti 的 KAWA 讲义

[独立子包](../papers/Tosatti-KAWA/)使用 Lean 4.36.0 和 KAWA 命名空间。根库使用 Lean 4.35.0。子包与 [QinBridge 扩展](../papers/Tosatti-KAWA/QinBridge/)有各自的 Lake 入口、依赖锁和测试。

[逐项清单](../papers/Tosatti-KAWA/docs/Checklist.md)覆盖 52 项编号证明性命题，15 项原结论已证，1 项有反例和完整订正，17 项部分完成，19 项尚未完成。引理 2.1 的[存在性、唯一性和连通性条件](../papers/Tosatti-KAWA/QinBridge/KawaQin/Potential.lean)以及[命题 6.4 的两个方向](../papers/Tosatti-KAWA/QinBridge/KawaQin/CalabiYau.lean)均有公开调用测试。单常数唯一性的连通性差异按反例及订正计一次。

[验证报告](../papers/Tosatti-KAWA/docs/Verification.md)列出构建、独立调用和传递公理核查。一般短时存在、独立于终时的局部高阶估计以及流的延拓仍是定理 3.1 的主要缺口。另见[勘误审阅](../papers/Tosatti-KAWA/docs/Errata.md)。

[后续证明](../papers/Tosatti-KAWA/docs/NewResults.md)在不假设丰沛性的前提下，证明了体积增长次数等于典范类的数值维数。猜想 6.3 仍缺与 Kodaira 维数的等式。定理 3.1 在正阶导数界下得到终时正定性，定理 5.2 的收敛部分已归约到正阶中点估计。[扩展库核查](../papers/Tosatti-KAWA/scripts/ExternalReplay/)分开记录了分段内核重放和源码重新编译。
