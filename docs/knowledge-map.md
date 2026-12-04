# 按数学目标查找声明

下表的“已调用”指测试从 `import LeanGeometry` 应用该声明并通过公理检查。已阅读候选源码、已在实验中编译、已进入项目公共 API 是三个不同的状态。完整 Lean 参数、固定 Git 链接、许可证和验证结果可按声明名在 [upstreams.json](upstreams.json) 中查找。

## Mathlib 几何端点

| 数学目标 | 固定来源与上游声明 | 条件、调用与状态 |
| --- | --- | --- |
| 把环境空间的范数上界转到切空间 | Mathlib `norm_tangentSpace_vectorSpace`。[声明与度量构造](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/Riemannian/Basic.lean#L96-L131) | 实赋范加法交换群 `F` 带实内积，以自身为流形模型。任意点 `x` 和切向量 `v`，纤维以原内积度量，故切范数等于经 `NormedSpace.fromTangentSpace x` 送回 `F` 的范数。无需有限维或完备性。测试用等式传递任意实上界。上游复用，已调用。 |
| 求 Levi-Civita 联络在两个切向量上的挠率 | Mathlib `CovariantDerivative.torsion_leviCivitaConnection_eq_zero`。[构造及定理](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/LeviCivita.lean#L356-L406) | 有限维实赋范模型空间 `E`、拓扑图模型 `H` 和带角模型 `I`；`M` 为带相应图册的拓扑空间且是 C² 流形，切丛带与拓扑相容的 RiemannianBundle 度量，其对底点的依赖为 C¹。定理给整个挠率张量场等于零；在可微场上的符号为 ∇ₓY − ∇ᵧX − [X,Y]。测试重写张量后在任意点及任意两向量处取值。上游复用，已调用。 |

两个 Mathlib 用例均为匿名 `example`。[应用和断言](../test/LeanGeometryTests.lean)

## Qin 的度量与平凡丛联络

`QinCompat` 在构建目录从官方 Git pin 生成两个经过模块可见性补丁的叶模块。类型、名称与证明取自下面链接的 Qin 源码。两个例子只导入项目根入口和测试工具；正式库构建和公共测试均通过。两条 Qin 声明及配合使用的 `Real.sq_sqrt` 均通过 `assert_no_sorry`，各自的 `#print axioms` 为 `propext`、`Classical.choice`、`Quot.sound`。[版本与实验](qin-integration.md) · [下游测试](../test/LeanGeometryTests.lean)

| 数学目标与上游声明 | 完整数学前提与约定 | 公共入口中的实际使用 |
| --- | --- | --- |
| 由纤维二次型计算切向量长度的平方。`DifferentialGeometry.metric_inner_self_nonneg`。[Qin 度量及声明](https://github.com/qinz1yang/differential-geometry/blob/13c41a632efb8fbf93101c8a20f2a9214ab33240/DifferentialGeometry/Geometry/Metric/Basic.lean#L9-L41) | 实赋范模型 `E`、拓扑图模型 `H`、带角模型 `I`、带相应图册的 C∞ 流形 `M`。`SmoothRiemannianMetric I M` 即 Mathlib 的显式光滑纤维度量。其连续对称双线性形式在非零向量上正定，单位次水平集 von Neumann 有界，随底点光滑。对所有 `x`、`v`（含零），`g.inner x v v ≥ 0`。允许无限维。[度量结构](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/VectorBundle/Riemannian.lean#L245-L252) | `Imports.Riemannian` 公开 `QinCompat.Geometry.Metric.Basic`。测试把该定理的非负结论传给 Mathlib 的 `Real.sq_sqrt`，得到 `(Real.sqrt (g.inner x v v)) ^ 2 = g.inner x v v`。[平方根引理](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Real/Sqrt.lean#L176-L177) |
| 将平凡丛联络作用于给定方向。`CovariantDerivative.trivial_apply`。[Qin 的构造与求值公式](https://github.com/qinz1yang/differential-geometry/blob/13c41a632efb8fbf93101c8a20f2a9214ab33240/DifferentialGeometry/Geometry/Connection/Trivial.lean#L11-L35) | 非平凡赋范域 `𝕜`、其上的赋范模型 `E` 与纤维 `F`，带角模型 `I`，底空间 `M` 具相应图册。对任意截面 `σ : M → F` 和点 `x`，`∇σ(x)` 与 `mvfderiv σ x` 是同一个 `TangentSpace I x →L[𝕜] F`。使用上游的全域导数约定，求值公式无需额外正则性。`mvfderiv` 取流形导数并将靶切空间自然识别为 `F`。[导数定义](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/MFDeriv/NormedSpace.lean#L599-L610) | `Imports.Bundles` 公开 `QinCompat.Geometry.Connection.Trivial`。测试以该声明重写联络，再在任意 `v : TangentSpace I x` 上求值。 |

本轮直接使用上游声明，没有新增数学桥接。Qin 的度量作为显式参数，Mathlib 的 Levi-Civita 构造从切丛度量实例取值。今后确有跨库调用时，应指定同一纤维内积并核对其所需的底点正则性。

## 曲线能量、参数面积与分析端点

下列各项均直接使用上游数学声明。主题入口由根模块公开导出，测试只导入根入口和审计工具。每项声明的完整 Lean 类型、实际环境、构建与公理检查可按声明名检索。[Riemannian 入口](../LeanGeometry/Imports/Riemannian.lean) · [GMT 入口](../LeanGeometry/Imports/GMT.lean) · [PDE 入口](../LeanGeometry/Imports/PDE.lean) · [测试](../test/LeanGeometryTests.lean) · [验证索引](upstreams.json)

| 入口与目标 | 数学前提及归一化 | 上游端点与实际调用 |
| --- | --- | --- |
| Riemannian · TauCeti，浸入诱导度量。Lee，*Introduction to Riemannian Manifolds*，第 2 章。 | 有限维实赋范模型上的带角 C¹ 流形，目标为实内积空间。对任意正则阶 `n : WithTop ℕ∞`，映射 `f` 为 C^(n+1)，且每点的 `mvfderiv I f x` 单射。对源切向量 `v,w`，诱导内积等于目标内积 ⟨df(v),df(w)⟩。 | `TauCeti.inducedRiemannianMetric_inner`。测试取 `w=v`，用 `real_inner_self_eq_norm_sq` 得到目标速度的范数平方。[官方 tag 的声明与构造](https://github.com/TauCetiProject/TauCeti/blob/040e460d13a512f97280ca701265d75f71114490/TauCeti/Geometry/Manifold/Riemannian/Induced.lean#L46-L95) |
| Riemannian · TauCeti，曲线能量第一变分。do Carmo，*Riemannian Geometry*，第 9 章 §2 命题 2.4。 | 有限维实模型上的 C² 流形，切丛具有黎曼度量、C¹ 向量丛结构和 C¹ 度量。二参数族在每个 `(0,t)`、`t ∈ uIcc a b` 处为 C²，两个端点分别在变分参数 0 的邻域内固定。任意实数 a、b，能量为有向积分 ½∫ₐᵇ‖γ′‖²。 | `TauCeti.Manifold.IsFixedEndpointVariation.hasDerivAt_energy`。以 `.deriv` 得到中心曲线能量导数等于 −∫ₐᵇ⟨V,Dₜγ′⟩，其中 V 是变分场，协变加速度取该度量的 Levi-Civita 联络。[官方 tag 的第一变分](https://github.com/TauCetiProject/TauCeti/blob/040e460d13a512f97280ca701265d75f71114490/TauCeti/Geometry/Manifold/Riemannian/FirstVariation.lean#L296-L303) |
| GMT · OpenGA，参数曲面的面积与 varifold 质量。Simon，*Introduction to Geometric Measure Theory*，第 2、8 章。 | 对 C¹ 映射 `f : EuclideanSpace ℝ (Fin 2) → E`，其中 E 是实内积空间，紧致参数域 K 上的面积有限。构造 varifold 还取有限维 Borel 环境 E、可测切平面提升 P，要求 P 在面积 Jacobian 非零处等于微分的像。其质量是参数域上对 `(fderiv ℝ f x).toLinearMap.normDet` 的非负积分，参数重数保留。 | `OpenGA.Varifold.finite_area_of_isCompact hf hK` 提供构造所需的有限面积。测试再以 `OpenGA.Varifold.mass_ofParametrization` 重写质量并应用同一有限性定理。在一般像集上改写为 Hausdorff 测度积分还需面积公式。[上游构造与两个声明](https://github.com/CloK-Lab/OpenGA/blob/91145620382c5e7d138ebaa77f921b316161b95d/OpenGALib/GeometricMeasureTheory/Varifold/Parametrization.lean#L33-L106) |
| GMT · EllipticRegularityLean，Minkowski 和的体积。Armstrong、Kuusi、Loher，*Elliptic Regularity*，手稿第 7 页定理 1.3 式 (1.5)。 | 正整数 d，`A,B ⊂ PDE.Vec d` 均非空紧致。坐标为 `Fin d → ℝ`，取乘积 Lebesgue 测度，量值在 ℝ≥0∞，幂指数是实数 1/d。凸性和正体积均非前提。 | `PDE.brunn_minkowski` 给出 vol(A)^(1/d) + vol(B)^(1/d) ≤ vol(A+B)^(1/d)。测试令 B=A，得到 vol(A+A)^(1/d) ≥ 2·vol(A)^(1/d)。这里 A+A 是逐点 Minkowski 和。[声明](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/Ch1Statements/BrunnMinkowski.lean#L12-L16) · [手稿](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/manuscript/ellipticregularity.pdf) |
| PDE · ShortTime，线性算子的连续性方法。上游论文引理 `lem:continuity`，引 Gilbarg–Trudinger 定理 5.2。 | 实 Banach 空间 X 和实赋范空间 Y，连续线性算子 T₀、T₁，实常数 C。对所有 s∈[0,1] 和 x∈X，统一有 ‖x‖ ≤ C‖((1−s)T₀+sT₁)x‖，且 T₀ 满射。C 无符号假设，Y 无完备性假设。 | `ShortTime.surjective_of_continuity T₀ T₁ C h onto` 给出 T₁ 满射。对某个几何 PDE 使用它时，仍需选空间和算子，并证明统一估计和起点满射。[声明](https://github.com/micah541/parabolic-short-time-lean/blob/7b15b01b2d957ffa977396b3d555ad37b27cb515/ShortTime/Linear/Continuity.lean#L56-L60) · [文献](https://github.com/micah541/parabolic-short-time-lean/blob/7b15b01b2d957ffa977396b3d555ad37b27cb515/paper/main.tex#L1311-L1318) |

ShortTime 的技术验证范围为本地生成的 `ShortTimeCompat.Linear.Continuity`。Lake 从官方 Git pin 获取源，仓内配方只处理模块和导入可见性。ShortTime 的 NOTICE 说明 Qin、Mathlib 及指定 vendor 片段的许可；尚未查得覆盖 ShortTime 自有 Lean 源、其移植版本或预编译件再分发的项目许可证。这里记录的本地构建与公开声明测试不授予此类再分发权。[本地构建配方](../compat/shorttime/) · [上游 NOTICE](https://github.com/micah541/parabolic-short-time-lean/blob/7b15b01b2d957ffa977396b3d555ad37b27cb515/NOTICE)

## Huisken 1990 已冻结的本地结果

Huisken，JDG 31 (1990)，原文第 288–289 页。作者确认的三个导出位于 `LeanGeometry.Huisken1990.SmoothHypersurfaceFlow`。普通速度为 −Hν 的流使用 `gaussianArea_derivative`（定理 3.1）；方程 (4) 的重标度流使用 `rescaledArea_derivative`（推论 3.2）；对普通流按式 (3) 重标度后可应用 `rescaledArea_derivative_of_ordinary`。三者是既有本地证明。曲率标量 H 按迹取值，面积取材料浸入的诱导测度，自交处按材料重数累计。TauCeti 的曲线能量、OpenGA 的二维参数面积和 Scott 的体积不等式各用自己的载体；本轮没有新增它们到 Huisken 接口的等价证明。[冻结声明及量词](../LeanGeometry/Huisken1990/NativeMonotonicity.lean#L87-L156) · [陈述与公理审阅记录](research-progress.md#huisken-单调公式-31-和-32-已冻结) · [合入记录](https://github.com/FilSid/LeanGeometry/pull/3)

## 建库样例依赖

| 本地结果 | 实际上游调用及范围 |
| --- | --- |
| `LeanGeometry.undoUnitHorizontalTranslation` | `Int.pred_succ` 对每个整数 `a` 给出 `a.succ.pred = a`，应用于有序对第一分量。[Mathlib](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Data/Int/Init.lean#L43) · [调用](../LeanGeometry/Smoke.lean) |
| `LeanGeometry.dist_le_two_mul_of_mem_closedBall` | 任意伪度量空间内，`dist_triangle_right x y c` 给到中心的两段距离之和。`Metric.mem_closedBall` 按 `dist point center ≤ r` 展开，允许任意实半径。`add_le_add` 用加法在预序上的双侧单调性相加两个不等式，`two_mul` 在非结合半环上给 `2 * r = r + r`，这里二者都取实数。[度量与闭球](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/MetricSpace/Pseudo/Defs.lean#L217) · [调用](../LeanGeometry/ClosedBall.lean) |

## 浸入、曲率与测度的约定

- **诱导度量与平均曲率。** 对浸入 `f`，经典计算在源上取拉回度量 `gₓ(u,v) = h_{f x}(dfₓ u, dfₓ v)`。TauCeti 的候选构造允许源和靶各自给定度量及靶联络，其 `immersionMeanCurvatureVector_eq_sum` 用源的正交规范基对法向第二基本形式求迹再除以源维数，零维取零。使用在经典黎曼浸入上时还须选相应的靶 Levi-Civita 联络。OpenGA 的 `OpenGA.Surface.inducedMetric_inner` 是一处可供比较的拉回公式。[TauCeti 定义与声明](https://github.com/TauCetiProject/TauCeti/blob/f84473ed07d942eadb7c03b49f24256837200ab6/TauCeti/Geometry/Manifold/Riemannian/Immersion/MeanCurvature.lean#L319-L342) · [OpenGA 源码](https://github.com/CloK-Lab/OpenGA/blob/91145620382c5e7d138ebaa77f921b316161b95d/OpenGALib/Riemannian/Surface/InducedMetric.lean)
- **smooth MCF 的速度。** GMT-stack 用迹向量；对半径 `R` 的 `m` 维球面和外单位法向 `ν`，标量 `H=m/R`，法向速度为 `−Hν`。和平均向量比较时，先对齐法向投影、第二基本形式符号与诱导度量，正维下再乘 `m`。此处是定义核对，尚无跨库相等定理。[GMT-stack 光滑流](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/content/gmt-foundations/mean-curvature-flow.tex#L3-L28)
- **欧氏距离和面积。** `EuclideanSpace ℝ (Fin n)` 使用 ℓ²，普通 `Fin n → ℝ` 的乘积实例使用 sup 范数。换载体时须核对用于直径与 Jacobian 的距离。对正整数 `m`，Mathlib `MeasureTheory.Measure.hausdorffMeasure` 的覆盖代价为 `diam^m`；GMT-stack 按 Simon 第 1 章 §2 采用 `ωₘ(diam/2)^m`，其中 `ωₘ` 是欧氏单位球体积。欧氏距离相同时后者多一个 `ωₘ/2^m` 因子；零维在文献中单列为计数。尚未在 Lean 中证明测度转换。[Mathlib 欧氏模型](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/InnerProductSpace/PiL2.lean#L102-L115) · [Mathlib 测度](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Measure/Hausdorff.lean#L535-L551) · [GMT-stack 测度](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/content/gmt-foundations/measures.tex#L52-L64)
- **重数与第一变分。** GMT-stack 的可整流 varifold 权重为 `θ ℋᵐ↾M`，文献取 `1 ≤ m < n` 和欧氏开集 `U`；`M ⊂ U` 为 ℋᵐ 可测、可数 m-可整流，且 ℋᵐ↾M 在 U 局部有限，`θ>0` 可测且对该测度局部可积。integral varifold 另要求 `θ` 几乎处处取整数。OpenGA 的二维参数面积积分按参数重数计数，识别像集测度需要面积公式。TauCeti 的 `Euclidean.firstVariation_apply` 对紧集上有限的测度和紧支撑 C¹ 测试场给出 `δV(X)=∫tr(P∘DX)dV`；没有给任意 `V` 附上整流性或整数重数。在无奇异边界项且存在广义曲率的文献情形，`δV(X)=−∫H·X d‖V‖`。[GMT-stack 第一变分，Simon 第 8 章](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/content/gmt-foundations/varifolds.tex#L5-L33) · [TauCeti 端点](https://github.com/TauCetiProject/TauCeti/blob/f84473ed07d942eadb7c03b49f24256837200ab6/TauCeti/Geometry/MeasureTheory/Varifold/FirstVariation/Basic.lean#L292-L306)

## 按后续问题选源

下面列的是尚未通过公共入口验证的具体目标。已采用同一个库的其他端点见上表。

| 目标 | 下一处可查的固定源码 | 验证状态 |
| --- | --- | --- |
| 特征类 | TauCeti `firstChernClass_trivial` 给平凡复丛的第一陈类为零。[声明](https://github.com/TauCetiProject/TauCeti/blob/f84473ed07d942eadb7c03b49f24256837200ab6/TauCeti/Topology/VectorBundle/Orientation/Complex/FirstChernClass.lean#L237-L242) | 匹配基线 tag 缺目标路径。 |
| 抛物短时存在性 | ShortTime `ShortTime.exists_solution` 处理其明确张量方程及抛物性假设。TauCeti 的 Hölder 端点是全欧氏空间的线性初值同构。应用到 MCF 还需具体几何方程及抛物性归约。[ShortTime 声明](https://github.com/micah541/parabolic-short-time-lean/blob/7b15b01b2d957ffa977396b3d555ad37b27cb515/ShortTime/MainTheorems.lean) · [TauCeti 声明](https://github.com/TauCetiProject/TauCeti/blob/f84473ed07d942eadb7c03b49f24256837200ab6/TauCeti/Analysis/PDE/Parabolic/Holder/Solvability.lean#L127-L139) | 这两个 PDE 端点仅作源码定位。 |
| 椭圆估计与流的质量 | Scott 的 `PDE.almgren_monotonicity` 采用显式欧氏球，`AFree.absolutelyContinuous_of_isAKMass` 的目标是顶维 metric current 的质量对体积绝对连续。[调和函数频率](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/Ch2Statements/AlmgrenMonotonicity.lean) · [质量测度](https://github.com/scottnarmstrong/A-free-measures/blob/353dcb64de5c35eee96d73c6d752e0e1b34cfaa5/AFreeStatements/MetricCurrentAC.lean) | 两个目标仅作源码定位。EllipticRegularityLean 已复用上表的 Brunn–Minkowski 端点；A-free-measures 尚未接入。 |
| 曲率、测地线、比较定理 | 先按所选文献的曲率符号、测地线参数和全局假设检索已锁定 Mathlib，再检索 Qin 对应 revision。 | 待选具体定理。 |
