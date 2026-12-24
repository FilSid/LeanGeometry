# 按数学目标查找声明

本页精选仅凭声明名称难以找到的数学联系和调用方法。普通引理可直接检索 Lean 源码。

下表的“已调用”指测试从 `import LeanGeometry` 应用该声明并通过公理检查。已接入的 Mathlib 和 TauCeti 声明链接指向[根锁](../lake-manifest.json)固定的 4.36.0 源码。候选声明保留当时查阅的版本。完整 Lean 参数、许可证和验证记录见 [upstreams.json](upstreams.json)，从 4.35.0 升级的细节见[迁移记录](toolchain-migration-v4.36.0.md)。

## Topic and source index

Each row pairs a public import with its existing Lean declaration. Follow
the source link for assumptions, corrections or outstanding work. Several
topics and references may point to the same declaration. Import the listed
modules directly for local GMT, Brakke flow and upstream comparisons.
After building the library, run
[`lake env python3 scripts/check_knowledge_map.py`](../scripts/check_knowledge_map.py)
from the repository root to check visibility through each listed import in
isolation. The source comparisons and client tests cover the intended types.

| Public import below `LeanGeometry` | Declaration below `LeanGeometry` | Source and scope |
| --- | --- | --- |
| [GMT.QValued.Dirichlet](../LeanGeometry/GMT/QValued/Dirichlet.lean) | `QValued.dls_theorem_0_8` | [De Lellis–Spadaro](../papers/DeLellisSpadaro-QValuedFunctionsRevisited/README.md), Theorem 0.8 on bounded Lipschitz domains |
| [Geometry.Submanifold.CurvatureEstimate](../LeanGeometry/Geometry/Submanifold/CurvatureEstimate.lean) | `Ilmanen1995.correctedLocalCurvatureEstimate_of_smoothImmersion` | [Ilmanen (1995)](../papers/Ilmanen1995/README.md), Theorem 3 with the correction `0 < ε ≤ 1` |
| [GMT.Rectifiable.Density](../LeanGeometry/GMT/Rectifiable/Density.lean) | `GMT.HasUnitTangentAt.hasDensityAt` | [Unit blow-up](../papers/GMT-stack/README.md#local-gmt) gives density one |
| [GMT.Rectifiable.TangentTransfer](../LeanGeometry/GMT/Rectifiable/TangentTransfer.lean) | `GMT.HasUnitTangentAt.of_subset_of_tendsto_sdiff` | Enlarge a Borel piece by negligible area at one point. [Chart estimate and crossing lines](../test/LeanGeometryTests/TangentTransfer.lean) |
| [Compat.Rectifiable.Cone](../LeanGeometry/Compat/Rectifiable/Cone.lean) | `Compat.approximateTangentPlaneAt_of_unit` | [PaperLib cone criterion](../test/LeanGeometryTests/TangentConeCompat.lean) in positive dimension, with a counterexample to the converse |
| [GMT.Varifold.Basic](../LeanGeometry/GMT/Varifold/Basic.lean) | `GMT.Varifold.weight_apply` | [Values on measurable sets](../test/LeanGeometryTests/VarifoldVariation.lean#L14-L20) determine the spatial weight uniquely. The projection forgets the plane component. [Restriction via Mathlib](#varifold-restriction) |
| [GMT.Varifold.Integral](../LeanGeometry/GMT/Varifold/Integral.lean) | `GMT.Varifold.RepresentsOn.weight_eq` | [Weight of a rectifiable varifold](../papers/GMT-stack/README.md#local-gmt) including multiplicity |
| [GMT.Varifold.FirstVariation](../LeanGeometry/GMT/Varifold/FirstVariation.lean) | `GMT.Varifold.HasFirstVariationDecompositionOn.locallyBounded` | [First variation](../papers/GMT-stack/README.md#local-gmt) given the decomposition |
| [MeanCurvatureFlow.Brakke](../LeanGeometry/MeanCurvatureFlow/Brakke.lean) | `MeanCurvatureFlow.Brakke.IsIntegralBrakkeFlowOn.drop` | [Local Brakke flows](../papers/GMT-stack/README.md#local-brakke-flow) permit an abrupt loss of mass |
| [Compat.Brakke.PaperLib](../LeanGeometry/Compat/Brakke/PaperLib.lean) | `Compat.toPaperLib_brakke` | [Whole-space comparison](../papers/GMT-stack/README.md#local-brakke-flow) from LeanGeometry to PaperLib |
| [GMT.Varifold.Surface](../LeanGeometry/GMT/Varifold/Surface.lean) | `Ilmanen1995.surfaceVarifoldMass_materialSurfaceVarifold` | [Surface varifolds](../LeanGeometry/Ilmanen1995/SurfaceVarifold.lean), spatial mass with multiplicity |
| [MeanCurvatureFlow.Monotonicity](../LeanGeometry/MeanCurvatureFlow/Monotonicity.lean) | `Huisken1990.SmoothHypersurfaceFlow.gaussianArea_derivative_centered` | [Huisken (1990)](../papers/Huisken1990/README.md), signed smooth hypersurface flows |
| [MeanCurvatureFlow.Density](../LeanGeometry/MeanCurvatureFlow/Density.lean) | `GMT.MeanCurvatureFlow.GeneralInitialFlow.exists_gaussianDensity` | [GMT-stack](../papers/GMT-stack/README.md), Corollary 14.4.4 with the documented initial regularity |
| [MeanCurvatureFlow.Brakke.Examples.Plane](../LeanGeometry/MeanCurvatureFlow/Brakke/Examples/Plane.lean) | `MeanCurvatureFlow.Brakke.disappearing_plane` | [At the last endpoint](../test/LeanGeometryTests/BrakkePlane.lean#L13-L23) a multiplicity-one positive-dimensional linear hyperplane may disappear. The reverse jump is excluded on the same slab. This direction needs no dimension hypotheses at the call site. The flow predicate itself requires positive dimension and codimension one. |
| [MeanCurvatureFlow.Brakke.Shrinker](../LeanGeometry/MeanCurvatureFlow/Brakke/Shrinker.lean) | `Ilmanen1995.HasRectifiableShrinkerEvolution.brakke_equality` | [Shrinker case](../LeanGeometry/Ilmanen1995/ShrinkerBrakkeEquality.lean) for negative times. The [general program](../roadmap/README.md) remains open. |
| [MeanCurvatureFlow.TangentFlow.UnitComponents](../LeanGeometry/MeanCurvatureFlow/TangentFlow/UnitComponents.lean) | `Ilmanen1995.HasIntegralGaussianBlowup.unit_component_limits` | [Ilmanen progress](research-progress.md), an intermediate result toward Theorem 1 |

## Mathlib 几何端点

| 数学目标 | 固定来源与上游声明 | 条件、调用与状态 |
| --- | --- | --- |
| 把环境空间的范数上界转到切空间 | Mathlib `norm_tangentSpace_vectorSpace`。[声明与度量构造](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Riemannian/Basic.lean#L96-L131) | 实赋范加法交换群 `F` 带实内积，以自身为流形模型。任意点 `x` 和切向量 `v`，纤维以原内积度量，故切范数等于经 `NormedSpace.fromTangentSpace x` 送回 `F` 的范数。无需有限维或完备性。测试用等式传递任意实上界。上游复用，已调用。 |
| 求 Levi-Civita 联络在两个切向量上的挠率 | Mathlib `CovariantDerivative.torsion_leviCivitaConnection_eq_zero`。[构造及定理](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/LeviCivita.lean#L355-L405) | 有限维实赋范模型空间 `E`、拓扑图模型 `H` 和带角模型 `I`；`M` 为带相应图册的拓扑空间且是 C² 流形，切丛带与拓扑相容的 RiemannianBundle 度量，其对底点的依赖为 C¹。定理给整个挠率张量场等于零；在可微场上的符号为 ∇ₓY − ∇ᵧX − [X,Y]。测试重写张量后在任意点及任意两向量处取值。上游复用，已调用。 |

两个 Mathlib 用例均为匿名 `example`。[应用和断言](../test/LeanGeometryTests.lean)

### Varifold restriction

按位置将 Varifold 限制到可测集 `U`，再取权测度，等于把权测度限制到 `U`。
将 [Mathlib 的 `Measure.restrict_map`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Restrict.lean#L329-L334)
用于第一投影，反向使用等式即可。

```lean
import LeanGeometry.GMT.Varifold.Basic

open MeasureTheory LeanGeometry.GMT.Varifold

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] {m : ℕ} (V : Measure (E × OpenGA.Grassmannian E m))
    {U : Set E} (hU : MeasurableSet U) :
    weight (V.restrict (Prod.fst ⁻¹' U)) = (weight V).restrict U :=
  (Measure.restrict_map (μ := V) measurable_fst hU).symm
```

这里无需 `IsOpen U` 或 `OpensMeasurableSpace E`。若目标是
[`IsOn U`](../LeanGeometry/GMT/Varifold/Basic.lean#L25-L29)，还需核对开性、补集零质量和紧子集上的有限性。

## 移动子空间的正交投影

研究无向 Gauss 映射、切平面、法投影或最小二乘残差的连续性时，先看子空间能否写成一族连续线性算子的像。

- 从固定的有限维赋范空间映到内积空间时，若算子族 `A` 在 `x` 处依算子范数连续，且 `A x` 单射，用
  [`hA.starProjection_range hi`](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/InnerProductSpace/RangeProjection.lean#L260-L265)
  得到像空间正交投影在该点连续。
- 定义域随点变化时，参见[切丛上的调用实例](../roadmap/research-planning.md#fixed-time-slice)。
  若紧材料流形在该时刻的位置映射单射，可用 [`MeasurableEmbedding.exists_measurable_extend` 的测试](../test/LeanGeometryTests/SliceRectifiability.lean#L215-L245) 将平面场延拓到环境空间。延拓在像上连续，尚未验证它是单位吹起平面。
  调用该定理时，检查有限秩向量丛上的映射在全空间连续且逐纤维单射。证明切平面连续后，像集的重数仍需单独判断。

以最小二乘为例，最小残差范数就是数据到像空间的距离。将距离改写成正交投影误差即可。

```lean
import TauCeti.Analysis.InnerProductSpace.RangeProjection

example {X E V : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A : X → E →L[ℝ] V} {b : X → V} {x : X}
    (hA : ContinuousAt A x) (hi : Function.Injective (A x)) (hb : ContinuousAt b x) :
    ContinuousAt (fun y ↦ Metric.infDist (b y) ((A y).range : Set V)) x := by
  simp_rw [← Submodule.dist_starProjection_eq_infDist]
  exact hb.dist ((hA.starProjection_range hi).clm_apply hb)
```

秩下降时须重新检查。取实数上的 `A(t)v = tv` 和 `b(t) = 1`，最小距离在零点为 1，在其他点为 0。
这里的单射假设只是充分条件，恒零算子族也有连续的像空间投影。

**参数有冗余时，先比较像空间。** 若 `S : W →L[ℝ] E` 满射，则对 `T : E →L[ℝ] V` 有
`(T.comp S).range = T.range`。给定 `hs : Function.Surjective S`，可直接调用
[Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/Submodule/Range.lean#L425-L427)
的 `LinearMap.range_comp_of_range_eq_top T.toLinearMap (LinearMap.range_eq_top.mpr hs)`。
例如 `S(u,v) = u` 时，第二个参数不影响最小残差。将每个 `((A y).comp S).range`
改写为 `(A y).range`，就能沿用上例对 `A` 和 `b` 的假设，无需复合映射单射。
[材料坐标实验](../roadmap/research-planning.md#fixed-time-slice)在链式法则两侧分别消去满射的坐标微分和切空间同构，得到同一个切平面。

## Qin 度量与 TauCeti 平凡丛联络

`QinCompat` 继续从固定的 Qin 源码生成度量模块。旧版的 `QinCompat.Geometry.Connection.Trivial` 与 TauCeti 声明了同名联络。为与 PaperLib 联合导入，现由 [`LeanGeometry.Imports.Bundles`](../LeanGeometry/Imports/Bundles.lean) 公开 TauCeti 的联络和求值公式，显式调用从 `CovariantDerivative.trivial I M F` 改为 `CovariantDerivative.trivial (I := I) (M := M) F`。[兼容模块与历史实验](qin-integration.md) · [下游测试](../test/LeanGeometryTests.lean)

| 数学目标与上游声明 | 完整数学前提与约定 | 公共入口中的实际使用 |
| --- | --- | --- |
| 由纤维二次型计算切向量长度的平方。`DifferentialGeometry.metric_inner_self_nonneg`。[Qin 度量及声明](https://github.com/qinz1yang/differential-geometry/blob/13c41a632efb8fbf93101c8a20f2a9214ab33240/DifferentialGeometry/Geometry/Metric/Basic.lean#L9-L41) | 实赋范模型 `E`、拓扑图模型 `H`、带角模型 `I`、带相应图册的 C∞ 流形 `M`。`SmoothRiemannianMetric I M` 即 Mathlib 的显式光滑纤维度量。其连续对称双线性形式在非零向量上正定，单位次水平集 von Neumann 有界，随底点光滑。对所有 `x`、`v`（含零），`g.inner x v v ≥ 0`。允许无限维。[度量结构](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/Riemannian.lean#L245-L252) | `Imports.Riemannian` 公开 `QinCompat.Geometry.Metric.Basic`。测试把该定理的非负结论传给 Mathlib 的 `Real.sq_sqrt`，得到 `(Real.sqrt (g.inner x v v)) ^ 2 = g.inner x v v`。[平方根引理](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Real/Sqrt.lean#L176-L177) |
| 将平凡丛联络作用于给定方向。`CovariantDerivative.trivial_apply`。[TauCeti 的构造与求值公式](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Geometry/Manifold/VectorBundle/CovariantDerivative/Trivial.lean#L32-L57) | 非平凡赋范域 `𝕜`、其上的赋范模型 `E` 与纤维 `F`，带角模型 `I`，底空间 `M` 具相应图册。对任意截面 `σ : M → F` 和点 `x`，`∇σ(x)` 与 `mvfderiv I σ x` 是同一个 `TangentSpace I x →L[𝕜] F`。使用 Mathlib 的[全域导数](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/MFDeriv/NormedSpace.lean#L583-L594)，求值公式无需额外正则性。 | 测试以 `trivial_apply` 重写联络，再在任意 `v : TangentSpace I x` 上求值。 |
| 取得同一联络的任意阶光滑性。`CovariantDerivative.trivial_contMDiff`。[Qin 原证明](https://github.com/qinz1yang/differential-geometry/blob/13c41a632efb8fbf93101c8a20f2a9214ab33240/DifferentialGeometry/Geometry/Connection/Trivial.lean#L35-L56) | 在上行条件下增加 `IsManifold I 1 M`，阶数为任意 `n : ℕ∞ω`。[TauCeti 自带的实例](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Geometry/Manifold/VectorBundle/CovariantDerivative/Trivial.lean#L63-L75) 适用于实域、C² 流形。 | 本库在 `Imports.Bundles` 改编 Qin 的证明，提供较低优先级的实例。测试在一般域、C¹ 流形上用 `inferInstance` 取得结论。 |

Qin 的度量作为显式参数，Mathlib 的 Levi-Civita 构造从切丛度量实例取值。跨库调用时应指定同一纤维内积并核对其所需的底点正则性。

## 曲线能量、参数面积与分析端点

下列各项均直接使用上游数学声明。根模块公开导出相应的主题入口。每项声明的完整 Lean 类型、实际环境、构建与公理检查可按声明名检索。[Riemannian 入口](../LeanGeometry/Imports/Riemannian.lean) · [GMT 入口](../LeanGeometry/Imports/GMT.lean) · [PDE 入口](../LeanGeometry/Imports/PDE.lean) · [测试](../test/LeanGeometryTests.lean) · [验证索引](upstreams.json)

| 入口与目标 | 数学前提及归一化 | 上游端点与实际调用 |
| --- | --- | --- |
| Riemannian · TauCeti，浸入诱导度量。Lee，*Introduction to Riemannian Manifolds*，第 2 章。 | 有限维实赋范模型上的带角 C¹ 流形，目标为实内积空间。对任意正则阶 `n : WithTop ℕ∞`，映射 `f` 为 C^(n+1)，且每点的 `mvfderiv I f x` 单射。对源切向量 `v,w`，诱导内积等于目标内积 ⟨df(v),df(w)⟩。 | `TauCeti.inducedRiemannianMetric_inner`。测试取 `w=v`，用 `real_inner_self_eq_norm_sq` 得到目标速度的范数平方。[官方 tag 的声明与构造](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Geometry/Manifold/Riemannian/Induced.lean#L48-L95) |
| Riemannian · TauCeti，曲线能量第一变分。do Carmo，*Riemannian Geometry*，第 9 章 §2 命题 2.4。 | 有限维实模型上的 C² 流形，切丛带 C¹ 黎曼度量。4.36.0 中 Mathlib 从 `IsManifold I 2 M` 推出[切丛的 C¹ 结构](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/Tangent.lean#L340-L344)，TauCeti 的[定理参数](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Geometry/Manifold/Riemannian/FirstVariation/Basic.lean#L105-L106)省去了单独的 `ContMDiffVectorBundle` 实例。对任意实数 `a,b`，[固定端点的变分](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Geometry/Manifold/MFDeriv/Variation.lean#L63-L73)要求二参数族在每个 `(0,t)`、`t ∈ uIcc a b` 处为 C²，两个端点在变分参数 0 附近各自固定。[能量](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Geometry/Manifold/Riemannian/Energy.lean#L63-L68)为有向积分 ½∫ₐᵇ‖γ′‖²。 | `TauCeti.Manifold.IsFixedEndpointVariation.hasDerivAt_energy`。以 `.deriv` 得到中心曲线能量导数等于 −∫ₐᵇ⟨V,Dₜγ′⟩，其中 V 是变分场，协变加速度取该度量的 Levi-Civita 联络。[官方 tag 的第一变分](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Geometry/Manifold/Riemannian/FirstVariation/Basic.lean#L289-L300) |
| GMT · OpenGA，参数曲面的面积与 varifold 质量。Simon，*Introduction to Geometric Measure Theory*，第 2、8 章。 | 对 C¹ 映射 `f : EuclideanSpace ℝ (Fin 2) → E`，其中 E 是实内积空间，紧致参数域 K 上的面积有限。构造 varifold 还取有限维 Borel 环境 E、可测切平面提升 P，要求 P 在面积 Jacobian 非零处等于微分的像。其质量是参数域上对 `(fderiv ℝ f x).toLinearMap.normDet` 的非负积分，参数重数保留。 | `OpenGA.Varifold.finite_area_of_isCompact hf hK` 提供构造所需的有限面积。测试再以 `OpenGA.Varifold.mass_ofParametrization` 重写质量并应用同一有限性定理。在一般像集上改写为 Hausdorff 测度积分还需面积公式。[上游构造与两个声明](https://github.com/CloK-Lab/OpenGA/blob/91145620382c5e7d138ebaa77f921b316161b95d/OpenGALib/GeometricMeasureTheory/Varifold/Parametrization.lean#L33-L106) |
| GMT · EllipticRegularityLean，Minkowski 和的体积。Armstrong、Kuusi、Loher，*Elliptic Regularity*，手稿第 7 页定理 1.3 式 (1.5)。 | 正整数 d，`A,B ⊂ PDE.Vec d` 均非空紧致。坐标为 `Fin d → ℝ`，取乘积 Lebesgue 测度，量值在 ℝ≥0∞，幂指数是实数 1/d。凸性和正体积均非前提。 | `PDE.brunn_minkowski` 给出 vol(A)^(1/d) + vol(B)^(1/d) ≤ vol(A+B)^(1/d)。测试令 B=A，得到 vol(A+A)^(1/d) ≥ 2·vol(A)^(1/d)。这里 A+A 是逐点 Minkowski 和。[声明](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/Ch1Statements/BrunnMinkowski.lean#L12-L16) · [手稿](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/manuscript/ellipticregularity.pdf) |
| PDE · EllipticRegularityLean，高斯 Poincaré 不等式。Armstrong、Kuusi、Loher，*Elliptic Regularity* 第 22 页命题 1.21。 | 正整数 d，t>0，实值紧支光滑函数 u 定义在 `PDE.Vec d` 上。以乘积 Lebesgue 测度和热核 Φₜ(x)=(4πt)^(−d/2)exp(−Σxᵢ²/(4t)) 积分，梯度取经典坐标梯度的欧氏范数。完整上游结论为 ∫u²Φₜ−(∫uΦₜ)² ≤ 2t∫‖∇u‖²Φₜ。 | `PDE.GaussianPoincare.gaussian_poincare_full`。测试调用完整方差估计，再用附加的零高斯均值条件消去均值平方，得到 u 的加权 L² 能量上界。用于 Huisken 移动面积测度还需单独建立几何估计。[实际使用的声明](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/PDEFoundation/Analysis/Inequalities/GaussianPoincare/Final.lean#L80-L92) · [手稿](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/manuscript/ellipticregularity.pdf) |

## PaperLib 联合导入

使用 [`FormalPapers` 固定版本的 PaperLib](https://github.com/google-deepmind/formal-papers/tree/91adefe6461210c45db016e24d90cbff62062886/PaperLib) 时，需在 `import LeanGeometry` 之外显式导入所用模块。[联合测试](../test/LeanGeometryTests/PaperLibSmoke.lean) 导入七个模块，调用十条声明，涵盖投影 Grassmannian、varifold 权重与单调性、平面高斯面积、Brakke 流、缩球解、无权体积第一变分和第二基本形式的对称性。

测试对这十条声明及上述三条联络声明逐项检查传递公理，只允许 `propext`、`Classical.choice`、`Quot.sound`。其中 Brakke 密度比的极限引理以单调性为前提。各声明的适用条件、来源及与本库接口的差异见[接入与审计记录](paperlib-integration.md)。

## Q 值函数

导入 [`LeanGeometry.GMT.QValued`](../LeanGeometry/GMT/QValued.lean)，在 `LeanGeometry.QValued` 中查找下列声明。源空间为 ℝᵐ，目标构型为 ℝⁿ 中计重的 Q 个点，距离取所有配对中最小的 ℓ² 代价。[同一极小元上的综合用例](../test/LeanGeometryTests/QValuedIntegration.lean) · [论文索引](../papers/DeLellisSpadaro-QValuedFunctionsRevisited/README.md)

| 数学目标 | 公开声明 | 条件与结论 |
| --- | --- | --- |
| 1.7 · Lipschitz 延拓 | [`dls_theorem_1_7`](../LeanGeometry/GMT/QValued/DLSWhitneyExtension.lean#L88) | Q > 0 时，任意子集上的 K-Lipschitz 映射可延拓到 ℝᵐ，常数至多 C(m,Q)K，与 n 无关。数据集非空时，同一延拓还保留所有以 Q 重单点构型为中心的闭球界。 |
| 0.8 · 给定迹的极小元 | [`dls_theorem_0_8`](../LeanGeometry/GMT/QValued/DLSTheorem08.lean#L88)、[`dls_dirichlet_of_trace`](../LeanGeometry/GMT/QValued/DLSTheorem08.lean#L102) | 在有界的 [Lipschitz 开集](../LeanGeometry/GMT/QValued/DLSTraceChartGeometry.lean#L31)上给定 W¹,² 数据，或给定有 W¹,² 延拓的边界迹。比较所有同迹竞争者的能量，迹相等指对边界上的余维一 Hausdorff 测度几乎处处相等。 |
| 0.9、3.9 · 内部 Hölder 正则性 | [`dls_theorem_0_9`](../LeanGeometry/GMT/QValued/DLSUniformComparison.lean#L124)、[`dls_theorem_3_9`](../LeanGeometry/GMT/QValued/DLSUniformComparison.lean#L108) | 指数 α(m,Q) 在目标维数 n 之前选定。极小元有[连续代表](../LeanGeometry/GMT/QValued/DLSEnergyDecayInterior.lean#L65)，每个内部紧集上满足 Hölder 估计。m = 2 时 α = 1/Q，包括 Q = 1 的 Lipschitz 情形。 |
| 0.11、0.12 · 奇异集 | [`dls_theorem_0_11_all`](../LeanGeometry/GMT/QValued/DLSSingularAll.lean#L17)、[`dls_theorem_0_12`](../LeanGeometry/GMT/QValued/DLSIsolatedCentered.lean#L86) | [正则点](../LeanGeometry/GMT/QValued/DLSRegularity.lean#L26-L35)附近可用解析分支几乎处处重构映射，任意两支恒同或处处相异。奇异集相对闭，m ≥ 3 时 Hausdorff 维数至多 m−2，平面上可数且局部有限。 |
| 5.1 · 平面齐次分类 | [`dls_proposition_5_1`](../LeanGeometry/GMT/QValued/DLSPairConformal.lean#L107)、[几乎处处版本](../LeanGeometry/GMT/QValued/DLSBranchRepresentative.lean#L56) | 单位圆盘上非平凡、重心为零、齐次次数为正的极小元具有[有理次数的单项式分解](../LeanGeometry/GMT/QValued/DLSBranchClassification.lean#L47-L62)。非零分支的实线性系数均为单射。 |
| 5.2 · 平面收敛速率 | [`dls_proposition_5_2_corrected`](../LeanGeometry/GMT/QValued/DLSRateZero.lean#L172)、[平移恒等映射反例](../LeanGeometry/GMT/QValued/DLSRateCounterexample.lean#L64) | 对圆盘内连续、总能量为正的极小元，外圆取迹代表。[频率、归一化高度和能量](../LeanGeometry/GMT/QValued/DLSRateAsymptotics.lean#L39-L42)都有幂次误差界。按项目订正，归一化能量的极限 D₀ > 0 当且仅当中心值为 Q 重零点。 |
| 5.3 · 平面切映射唯一性 | [`dls_theorem_5_3_of_energy`](../LeanGeometry/GMT/QValued/DLSRateTangent.lean#L103) | 连续极小元在圆盘上有正能量，且中心值为 Q 重零点。当半径从正侧趋于零时，归一化放大在每个紧集上一致收敛到唯一的齐次切映射。 |

[47 项清单](../papers/DeLellisSpadaro-QValuedFunctionsRevisited/Checklist.md)列出[原文](https://arxiv.org/abs/0803.0060v4)、[作者勘误](https://www.math.ias.edu/delellis/sites/math.ias.edu.delellis/files/Errata_memo3.pdf)及项目自行订正的适用范围。例如，命题 2.10 中固定 W¹,² 迹类的弱闭性已证于 [p ≥ 2](../LeanGeometry/GMT/QValued/DLSWeakTraceExponent.lean#L53)，[p = 4/3 时有反例](../LeanGeometry/GMT/QValued/DLSMixedTrace.lean#L288)。球面和立方体边界使用指定的角向参数化，流形估计使用局部标架，与独立图册定义的等价性尚未核验。文献对应关系仍待人工复核和作者确认。

## Huisken 1990 已冻结的本地结果

Huisken，JDG 31 (1990)，原文第 288–289 页。The project maintainer Hong-Rui (formerly Huang) confirmed the scope of three declarations in `LeanGeometry.Huisken1990.SmoothHypersurfaceFlow`. 普通速度为 −Hν 的流使用 `gaussianArea_derivative`（定理 3.1）；方程 (4) 的重标度流使用 `rescaledArea_derivative`（推论 3.2）；对普通流按式 (3) 重标度后可应用 `rescaledArea_derivative_of_ordinary`。三者是既有本地证明。曲率标量 H 按迹取值，面积取材料浸入的诱导测度，自交处按材料重数累计。TauCeti 的曲线能量、OpenGA 的二维参数面积和 Scott 的体积不等式各用自己的载体；本轮没有新增它们到 Huisken 接口的等价证明。[冻结声明及量词](../LeanGeometry/Huisken1990/NativeMonotonicity.lean#L87-L156) · [陈述与公理审阅记录](research-progress.md#huisken-单调公式-31-和-32-已冻结) · [合入记录](https://github.com/FilSid/LeanGeometry/pull/3)

## 建库样例依赖

| 本地结果 | 实际上游调用及范围 |
| --- | --- |
| `LeanGeometry.undoUnitHorizontalTranslation` | `Int.pred_succ` 对每个整数 `a` 给出 `a.succ.pred = a`，应用于有序对第一分量。[Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Int/Init.lean#L43) · [调用](../LeanGeometry/Smoke.lean) |
| `LeanGeometry.dist_le_two_mul_of_mem_closedBall` | 任意伪度量空间内，`dist_triangle_right x y c` 给到中心的两段距离之和。`Metric.mem_closedBall` 按 `dist point center ≤ r` 展开，允许任意实半径。`add_le_add` 用加法在预序上的双侧单调性相加两个不等式，`two_mul` 在非结合半环上给 `2 * r = r + r`，这里二者都取实数。[三角不等式](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Pseudo/Defs.lean#L218-L219) · [闭球](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Pseudo/Defs.lean#L419-L423) · [调用](../LeanGeometry/ClosedBall.lean) |

## 浸入、曲率与测度的约定

- **诱导度量与平均曲率。** 对浸入 `f`，经典计算在源上取拉回度量 `gₓ(u,v) = h_{f x}(dfₓ u, dfₓ v)`。TauCeti 的候选构造允许源和靶各自给定度量及靶联络，其 `immersionMeanCurvatureVector_eq_sum` 用源的正交规范基对法向第二基本形式求迹再除以源维数，零维取零。使用在经典黎曼浸入上时还须选相应的靶 Levi-Civita 联络。OpenGA 的 `OpenGA.Surface.inducedMetric_inner` 是一处可供比较的拉回公式。[TauCeti 定义与声明](https://github.com/TauCetiProject/TauCeti/blob/f84473ed07d942eadb7c03b49f24256837200ab6/TauCeti/Geometry/Manifold/Riemannian/Immersion/MeanCurvature.lean#L319-L342) · [OpenGA 源码](https://github.com/CloK-Lab/OpenGA/blob/91145620382c5e7d138ebaa77f921b316161b95d/OpenGALib/Riemannian/Surface/InducedMetric.lean)
- **smooth MCF 的速度。** GMT-stack 用迹向量；对半径 `R` 的 `m` 维球面和外单位法向 `ν`，标量 `H=m/R`，法向速度为 `−Hν`。和平均向量比较时，先对齐法向投影、第二基本形式符号与诱导度量，正维下再乘 `m`。此处是定义核对，尚无跨库相等定理。[GMT-stack 光滑流](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/content/gmt-foundations/mean-curvature-flow.tex#L3-L28)
- **欧氏距离和面积。** `EuclideanSpace ℝ (Fin n)` 使用 ℓ²，普通 `Fin n → ℝ` 的乘积实例使用 sup 范数。换载体时须核对用于直径与 Jacobian 的距离。对正整数 `m`，Mathlib `MeasureTheory.Measure.hausdorffMeasure` 的覆盖代价为 `diam^m`；GMT-stack 按 Simon 第 1 章 §2 采用 `ωₘ(diam/2)^m`，其中 `ωₘ` 是欧氏单位球体积。欧氏距离相同时后者多一个 `ωₘ/2^m` 因子；零维在文献中单列为计数。尚未在 Lean 中证明测度转换。[Mathlib 欧氏模型](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/PiL2.lean#L107-L114) · [Mathlib 测度](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Hausdorff.lean#L535-L551) · [GMT-stack 测度](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/content/gmt-foundations/measures.tex#L52-L64)
- **重数与第一变分。** GMT-stack 的可整流 varifold 权重为 `θ ℋᵐ↾M`，文献取 `1 ≤ m < n` 和欧氏开集 `U`；`M ⊂ U` 为 ℋᵐ 可测、可数 m-可整流，且 ℋᵐ↾M 在 U 局部有限，`θ>0` 可测且对该测度局部可积。integral varifold 另要求 `θ` 几乎处处取整数。OpenGA 的二维参数面积积分按参数重数计数，识别像集测度需要面积公式。TauCeti 的 `Euclidean.firstVariation_apply` 对紧集上有限的测度和紧支撑 C¹ 测试场给出 `δV(X)=∫tr(P∘DX)dV`；没有给任意 `V` 附上整流性或整数重数。在无奇异边界项且存在广义曲率的文献情形，`δV(X)=−∫H·X d‖V‖`。[GMT-stack 第一变分，Simon 第 8 章](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/content/gmt-foundations/varifolds.tex#L5-L33) · [TauCeti 端点](https://github.com/TauCetiProject/TauCeti/blob/f84473ed07d942eadb7c03b49f24256837200ab6/TauCeti/Geometry/MeasureTheory/Varifold/FirstVariation/Basic.lean#L292-L306)

## 按后续问题选源

下面列的是尚未通过公共入口验证的具体目标。已采用同一个库的其他端点见上表。

| 目标 | 下一处可查的固定源码 | 验证状态 |
| --- | --- | --- |
| 特征类 | TauCeti `firstChernClass_trivial` 给平凡复丛的第一陈类为零。[声明](https://github.com/TauCetiProject/TauCeti/blob/f84473ed07d942eadb7c03b49f24256837200ab6/TauCeti/Topology/VectorBundle/Orientation/Complex/FirstChernClass.lean#L237-L242) | 当时使用的 TauCeti 标签 `v4.35.0+patch1` 缺少目标路径。 |
| 椭圆估计与流的质量 | Scott 的 `PDE.almgren_monotonicity` 采用显式欧氏球，`AFree.absolutelyContinuous_of_isAKMass` 的目标是顶维 metric current 的质量对体积绝对连续。[调和函数频率](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/1e29da02bcc6e3c2359a5b8e0559e76d02ec4002/Ch2Statements/AlmgrenMonotonicity.lean) · [质量测度](https://github.com/scottnarmstrong/A-free-measures/blob/353dcb64de5c35eee96d73c6d752e0e1b34cfaa5/AFreeStatements/MetricCurrentAC.lean) | Almgren 的导入链在 4.35.0 基线编译失败。A-free-measures 仅作源码定位。EllipticRegularityLean 已复用上表的体积和高斯能量估计。 |
| 曲率、测地线、比较定理 | 先按所选文献的曲率符号、测地线参数和全局假设检索已锁定 Mathlib，再检索 Qin 对应 revision。 | 待选具体定理。 |
