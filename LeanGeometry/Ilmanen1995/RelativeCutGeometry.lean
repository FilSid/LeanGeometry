module

public import LeanGeometry.Ilmanen1995.RelativeImmersedSurfaceSlice
public import LeanGeometry.Ilmanen1995.MaterialSliceCurvature
import LeanGeometry.Ilmanen1995.IsometricChartCurvature
import LeanGeometry.Ilmanen1995.RelativeCutAreaTransport

/-! # Identity of the original geometry on the localized material cut -/

namespace LeanGeometry.Ilmanen1995.RelativeImmersedSurfaceSlice

open Filter Function MeasureTheory Set Topology
open scoped ContDiff

local notation "Plane" => ℝ × ℝ
local notation "std" => Module.Basis.finTwoProd ℝ

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {y : E} {R : ℝ} (S : RelativeImmersedSurfaceSlice M E y R)

/-- The original Euclidean mean curvature of the relatively proper immersion. -/
@[expose] public noncomputable def meanCurvature : M → E :=
  materialMeanCurvature S.charts S.inverse S.cover S.position

/-- The original squared second fundamental form in material coordinates. -/
@[expose] public noncomputable def secondFundamentalSq (x : M) : ℝ :=
  chartSecondFundamentalSq (S.position ∘ S.inverse (S.cover x).choose) std
    (S.charts (S.cover x).choose x)

variable {a : ℝ} (T : ProperImmersedSurfaceSlice M (WithLp 2 (E × ℝ)))
  (hT : T.position = relativeCutGraph y a R ∘ S.position)
  (hCharts : T.charts = S.charts) (hInverse : T.inverse = S.inverse)

omit [FiniteDimensional ℝ E] in
include hT hInverse in
/-- In the common chart, the proof graph is isometrically the original
chart throughout a neighborhood of any point over the inner band. -/
public theorem cutGraph_chart_eventuallyEq {i : ℕ} {x : M} (hx : x ∈ (S.charts i).source)
    (hxa : S.position x ∈ Metric.ball y a) :
    T.position ∘ T.inverse i =ᶠ[𝓝 (S.charts i x)] orthogonalInclusion ∘ (S.position ∘ S.inverse i) := by
  have hz := (S.charts i).map_source hx
  have hP := ((S.smooth i).contDiffAt ((S.charts i).open_target.mem_nhds hz)).continuousAt
  have hxi : S.inverse i (S.charts i x) = x :=
    (S.inverse_eq i hz).trans ((S.charts i).left_inv hx)
  rw [hT,hInverse,comp_assoc]
  exact relativeCutGraph_eventuallyEq_comp hP (by simpa only [comp_apply,hxi] using hxa)

omit [FiniteDimensional ℝ E] in
include hT in
/-- Original and graph distances cut out literally the same material open
ball, closed ball, and sphere at any radius in the zero-height band. -/
public theorem cutGraph_preimages_eq (ha : 0 ≤ a) {r : ℝ} (hra : r ≤ a) :
    T.position ⁻¹' Metric.ball (orthogonalInclusion y) r = S.position ⁻¹' Metric.ball y r ∧
    T.position ⁻¹' Metric.closedBall (orthogonalInclusion y) r = S.position ⁻¹' Metric.closedBall y r ∧
    T.position ⁻¹' Metric.sphere (orthogonalInclusion y) r = S.position ⁻¹' Metric.sphere y r := by
  rw [hT]
  exact ⟨congrArg (fun U ↦ S.position ⁻¹' U) (relativeCutGraph_preimage_ball y ha hra),
    congrArg (fun U ↦ S.position ⁻¹' U) (relativeCutGraph_preimage_closedBall y ha hra),
    congrArg (fun U ↦ S.position ⁻¹' U) (relativeCutGraph_preimage_sphere y ha hra)⟩

omit [FiniteDimensional ℝ E] in
include hT hCharts hInverse in
/-- The squared-distance regularity hypothesis is inherited by the proof
graph because the whole original radial germ is unchanged. -/
public theorem cutGraph_regular {r : ℝ} (hr : 0 < r) (hra : r < a)
    (hReg : ∀ i x, x ∈ (S.charts i).source → ‖S.position x-y‖ ^ 2 = r ^ 2 →
      fderiv ℝ (fun z ↦ ‖S.position (S.inverse i z)-y‖ ^ 2) (S.charts i x) ≠ 0) :
    ∀ i x, x ∈ (T.charts i).source → ‖T.position x-orthogonalInclusion y‖ ^ 2 = r ^ 2 →
      fderiv ℝ (fun z ↦ ‖T.position (T.inverse i z)-orthogonalInclusion y‖ ^ 2) (T.charts i x) ≠ 0 := by
  intro i x hx hlevel
  rw [hCharts] at hx ⊢
  have ha : 0 ≤ a := hr.le.trans hra.le
  have hnorm : ‖T.position x-orthogonalInclusion y‖ = r :=
    (sq_eq_sq₀ (norm_nonneg _) hr.le).mp hlevel
  have hs : x ∈ T.position ⁻¹' Metric.sphere (orthogonalInclusion y) r := by
    change dist (T.position x) (orthogonalInclusion y) = r
    simpa only [dist_eq_norm] using hnorm
  have hSphere := (S.cutGraph_preimages_eq T hT ha hra.le).2.2 ▸ hs
  have hD : dist (S.position x) y = r := hSphere
  have hxa : S.position x ∈ Metric.ball y a := hD.trans_lt hra
  have hn : ‖S.position x-y‖ = r := by simpa only [dist_eq_norm] using hD
  have hz := (S.charts i).map_source hx
  have hF := ((S.smooth i).contDiffAt ((S.charts i).open_target.mem_nhds hz)).continuousAt
  have hxi : S.inverse i (S.charts i x) = x :=
    (S.inverse_eq i hz).trans ((S.charts i).left_inv hx)
  rw [hT,hInverse]
  have hE := relativeCutGraph_sqRadius_eventuallyEq (R := R) hF
    (show (S.position ∘ S.inverse i) (S.charts i x) ∈ Metric.ball y a from by
      simpa only [comp_apply,hxi] using hxa)
  intro hZero
  exact hReg i x hx (congrArg (· ^ 2) hn) ((hE.fderiv_eq (𝕜 := ℝ)).symm.trans hZero)

omit [FiniteDimensional ℝ E] in
include hT hCharts hInverse in
/-- The original Gram measure is exactly the proof chart's measure on
the open zero-height band. This equality retains material multiplicities. -/
public theorem cutGraph_area_restrict [T2Space M] [BorelSpace M] :
    S.area.restrict (S.position ⁻¹' Metric.ball y a) =
      T.area.restrict (S.position ⁻¹' Metric.ball y a) := by
  have hEq : EqOn T.position (orthogonalInclusion ∘ S.position) (S.position ⁻¹' Metric.ball y a) := by
    intro x hx
    have ha : 0 ≤ a := dist_nonneg.trans (Metric.mem_ball.mp hx).le
    rw [hT]
    exact relativeCutGraph_eq_orthogonalInclusion ha (Metric.ball_subset_closedBall hx)
  apply restrict_materialGramArea_eq_of_isometric_on S.charts S.inverse S.inverseMeasurable
    S.inverse_eq S.cover orthogonalInclusion (Metric.isOpen_ball.preimage S.continuous_position)
    hEq (fun i ↦ (S.smooth i).differentiableOn (by decide)) S.area_chart
  intro i
  simpa only [hCharts,hInverse] using T.area_chart i

include hT hCharts hInverse in
/-- The actual mean curvature and squared second fundamental form keep
their original values on the cut neighborhood. -/
public theorem cutGraph_curvatures_eqOn :
    EqOn T.meanCurvature (orthogonalInclusion ∘ S.meanCurvature)
      (S.position ⁻¹' Metric.ball y a) ∧
    EqOn T.secondFundamentalSq S.secondFundamentalSq (S.position ⁻¹' Metric.ball y a) := by
  constructor
  · intro x hx
    let i := (S.cover x).choose
    have hix : x ∈ (S.charts i).source := (S.cover x).choose_spec
    have htix : x ∈ (T.charts i).source := hCharts.symm ▸ hix
    have hz := (S.charts i).map_source hix
    have hDiff := ((S.smooth i).of_le (by decide : (2 : ℕ∞ω) ≤ 3)).contDiffAt
      ((S.charts i).open_target.mem_nhds hz)
    have hMatch := S.cutGraph_chart_eventuallyEq T hT hInverse hix hx
    have hTran := chartMeanCurvatureVector_linearIsometry_of_eventuallyEq orthogonalInclusion hDiff
      hMatch (show Fin 2 → Plane from (![ (1, 0), (0, 1)]))
    change materialMeanCurvature T.charts T.inverse T.cover T.position x = _
    rw [materialMeanCurvature_eq_chart _ _ _ _ T.inverse_eq T.transitions T.smooth T.frameIndependent htix,
      hCharts]
    exact hTran
  · intro x hx
    let i := (S.cover x).choose
    have hix : x ∈ (S.charts i).source := (S.cover x).choose_spec
    have htix : x ∈ (T.charts i).source := hCharts.symm ▸ hix
    have hz := (S.charts i).map_source hix
    have hDiff := ((S.smooth i).of_le (by decide : (2 : ℕ∞ω) ≤ 3)).contDiffAt
      ((S.charts i).open_target.mem_nhds hz)
    have hMatch := S.cutGraph_chart_eventuallyEq T hT hInverse hix hx
    rw [T.secondFundamentalSq_eq_chart htix,hCharts]
    exact chartSecondFundamentalSq_linearIsometry_of_eventuallyEq orthogonalInclusion hDiff hMatch std

end LeanGeometry.Ilmanen1995.RelativeImmersedSurfaceSlice
