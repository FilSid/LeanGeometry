module

public import LeanGeometry.Ilmanen1995.MaterialPartBound
public import LeanGeometry.Ilmanen1995.NormalVariationChart
public import LeanGeometry.Ilmanen1995.LabeledMaterialCuts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! # The weighted normal variation on a selected material piece

The marked test survives immersed overlaps. Its error is controlled by
the curvature energy of the full approximant on the same closed ball.
-/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace Manifold
local notation "P" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, P)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → P)
variable {M E : Type*} [TopologicalSpace M] [ChartedSpace P M] [MeasurableSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private noncomputable def normalWeight (p : E) (q : SurfaceVarifoldPoint E) : ℝ :=
  ‖q.1 - p - q.2.val (q.1 - p)‖ ^ 2

private theorem continuous_normalWeight (p : E) :
    Continuous (normalWeight p) := by
  have ha : Continuous (fun q : SurfaceVarifoldPoint E ↦ q.1 - p) :=
    continuous_fst.sub continuous_const
  exact (ha.sub ((continuous_subtype_val.comp continuous_snd).clm_apply ha)).norm.pow 2

omit [FiniteDimensional ℝ E] in
private theorem deriv_injective (S : ProperImmersedSurfaceSlice M E) (i : ℕ)
    (z : P) (hz : z ∈ (S.charts i).target) :
    Injective (fderiv ℝ (S.position ∘ S.inverse i) z) := by
  have hb : frame = ⇑(Module.Basis.finTwoProd ℝ) := by funext j; fin_cases j <;> simp
  exact LinearMap.injective_of_linearIndependent
    (f := (fderiv ℝ (S.position ∘ S.inverse i) z).toLinearMap)
    (by rw [hb, (Module.Basis.finTwoProd ℝ).span_eq]) (S.frameIndependent i z hz)

private theorem chart_weight (S : ProperImmersedSurfaceSlice M E) (p : E) (i : ℕ)
    (z : P) (hz : z ∈ (S.charts i).target) :
    normalWeight p (S.position (S.inverse i z), S.tangentPlane (S.inverse i z)) =
      chartNormalWeight (S.position ∘ S.inverse i) p z := by
  have hx : S.inverse i z ∈ (S.charts i).source := by
    rw [S.inverse_eq i hz]
    exact (S.charts i).map_target hz
  have he : S.charts i (S.inverse i z) = z := by
    rw [S.inverse_eq i hz, (S.charts i).right_inv hz]
  simp only [normalWeight, S.tangentPlane_val_eq_chart_range_starProjection hx, he,
    chartNormalWeight, chartRangeProjection, comp_apply]

private theorem chart_plane (S : ProperImmersedSurfaceSlice M E) (i : ℕ)
    (z : P) (hz : z ∈ (S.charts i).target) :
    S.tangentPlane (S.inverse i z) =
      chartSurfacePlane (S.position ∘ S.inverse i) z (S.frameIndependent i z hz) := by
  have hx : S.inverse i z ∈ (S.charts i).source := by
    rw [S.inverse_eq i hz]
    exact (S.charts i).map_target hz
  have he : S.charts i (S.inverse i z) = z := by
    rw [S.inverse_eq i hz, (S.charts i).right_inv hz]
  unfold tangentPlane
  rw [materialSurfacePlane_eq_chart _ _ _ _ _ S.inverse_eq
    (fun j k ↦ (S.transitions j k).of_le (by norm_num)) S.smooth hx]
  apply Subtype.ext
  simp only [chartSurfacePlane, SurfacePlane.ofSubmodule, he]

variable [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [BorelSpace M]
    [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 900000 in
/-- The normal-displacement squared is an admissible material weight on
each piece. Relative openness rules out internal boundary terms. -/
public theorem weighted_normal_variation_le (S : ProperImmersedSurfaceSlice M E)
    (hC : ∀ i, ContDiffOn ℝ 3 (S.position ∘ S.inverse i) (S.charts i).target)
    {p₀ p : E} {s R : ℝ} {A : Set M} (ha : IsClosed A)
    (ho : IsOpen (A ∩ S.position ⁻¹' ball p₀ s)) (_hR : 0 < R) (hsub : ball p R ⊆ ball p₀ s)
    (Y : E → E) (w : E → ℝ) (hY : ContDiff ℝ 1 Y) (hw : Continuous w)
    (hkY : HasCompactSupport Y) (hkw : HasCompactSupport w)
    (hsY : tsupport Y ⊆ ball p R) (hsw : tsupport w ⊆ ball p R)
    (hw₀ : ∀ x, 0 ≤ w x) (hYw : ∀ x, ‖Y x‖ ≤ w x * ‖x-p‖)
    (hwR : ∀ x, w x * ‖x-p‖^4 ≤ R) :
    (∫ q, ‖(q.1-p)-q.2.val (q.1-p)‖^2 * (surfaceVarifoldDivergence Y q - w q.1 / 4)
      ∂(S.partVarifold A)) ≤ 1156 * R * S.curvatureEnergyMeasure.real (closedBall p R) := by
  let : IsFiniteMeasureOnCompacts S.area := S.area_compact_finite
  let Q (x : M) := (S.position x, S.tangentPlane x)
  let L (q : SurfaceVarifoldPoint E) :=
    normalWeight p q * (surfaceVarifoldDivergence Y q - w q.1 / 4)
  let Z (x : M) := normalWeight p (Q x) • Y (S.position x)
  let G (x : M) := 1156 * (w (S.position x) * ‖S.position x - p‖^4) * S.secondFundamentalSq x
  let K := S.position ⁻¹' (tsupport Y ∪ tsupport w)
  have hK : IsCompact K := S.proper.isCompact_preimage (hkY.union hkw)
  have hks : K ⊆ S.position ⁻¹' ball p₀ s := preimage_mono ((union_subset hsY hsw).trans hsub)
  have hcQ : Continuous Q := S.proper.continuous.prodMk S.continuous_tangentPlane
  have hcL : Continuous L := (continuous_normalWeight p).mul
    ((continuous_surfaceVarifoldDivergence hY).sub ((hw.comp continuous_fst).div_const _))
  have hcZ : Continuous Z := ((continuous_normalWeight p).comp hcQ).smul
    (hY.continuous.comp S.proper.continuous)
  have hcG : Continuous G := (continuous_const.mul ((hw.comp S.proper.continuous).mul
    ((S.proper.continuous.sub continuous_const).norm.pow 4))).mul S.continuous_secondFundamentalSq
  have hzL (x) (hx : x ∉ K) : L (Q x) = 0 := by
    have hy : S.position x ∉ tsupport Y := fun hh ↦ hx (.inl hh)
    have hv : S.position x ∉ tsupport w := fun hh ↦ hx (.inr hh)
    have hd : surfaceVarifoldDivergence Y (Q x) = 0 :=
      surfaceVarifoldDivergence_eq_zero_of_notMem_tsupport hy
    simp only [L, hd, Q, image_eq_zero_of_notMem_tsupport hv, zero_div, sub_zero, mul_zero]
  have hzZ (x) (hx : x ∉ K) : Z x = 0 := by
    have hy : S.position x ∉ tsupport Y := fun hh ↦ hx (.inl hh)
    unfold Z
    rw [image_eq_zero_of_notMem_tsupport hy, smul_zero]
  have hzG (x) (hx : x ∉ K) : G x = 0 := by
    have hv : S.position x ∉ tsupport w := fun hh ↦ hx (.inr hh)
    simp only [G, image_eq_zero_of_notMem_tsupport hv, mul_zero, zero_mul]
  have heZ (i : ℕ) : EqOn (Z ∘ S.inverse i)
      (fun z ↦ chartNormalWeight (S.position ∘ S.inverse i) p z • Y (S.position (S.inverse i z)))
      (S.charts i).target := fun z hz ↦ congrArg (· • Y (S.position (S.inverse i z)))
        (chart_weight S p i z hz)
  have hdZ (i : ℕ) : ContDiffOn ℝ 1 (Z ∘ S.inverse i) (S.charts i).target :=
    ((contDiffOn_chartNormalWeight p (S.charts i).open_target (hC i) (deriv_injective S i)).smul
      (hY.comp_contDiffOn ((hC i).of_le (by norm_num)))).congr (heZ i)
  have hI : (∫ x in A, L (Q x) - G x ∂S.area) ≤ 0 := by
    apply S.setIntegral_le_zero_of_material_variation (w := fun x ↦ L (Q x) - G x) ha ho hK hks hcZ hzZ
      ((hcL.comp hcQ).sub hcG) (fun x hx ↦ by rw [hzL x hx, hzG x hx, sub_zero]) hdZ
    intro i z hz
    have hx : S.inverse i z ∈ (S.charts i).source := by
      rw [S.inverse_eq i hz]
      exact (S.charts i).map_target hz
    have he : S.charts i (S.inverse i z) = z := by
      rw [S.inverse_eq i hz, (S.charts i).right_inv hz]
    have hEq := (heZ i).eventuallyEq_of_mem ((S.charts i).open_target.mem_nhds hz)
    simp only [L, G, Q, Z, chart_weight S p i z hz,
      S.secondFundamentalSq_eq_chart hx, he]
    rw [chart_plane S i z hz]
    unfold chartTangentDivergence
    rw [hEq.fderiv_eq (𝕜 := ℝ)]
    exact chart_normal_variation_le (S.charts i).open_target (hC i) (deriv_injective S i)
      hz (S.frameIndependent i z hz) (hY.differentiable (by norm_num) _) (hw₀ _) (hYw _)
  have hiL := (hcL.comp hcQ).integrable_of_hasCompactSupport (μ := S.area)
    (HasCompactSupport.of_support_subset_isCompact hK (fun x hx ↦ by_contra fun hh ↦ hx (hzL x hh)))
  have hiG := hcG.integrable_of_hasCompactSupport (μ := S.area)
    (HasCompactSupport.of_support_subset_isCompact hK (fun x hx ↦ by_contra fun hh ↦ hx (hzG x hh)))
  erw [integral_sub hiL.integrableOn hiG.integrableOn] at hI
  change (∫ q, L q ∂(S.area.restrict A).map Q) ≤ _
  rw [integral_map hcQ.measurable.aemeasurable hcL.aestronglyMeasurable]
  refine (sub_nonpos.mp hI).trans ?_
  have hball := isCompact_closedBall p R
  rw [S.curvatureEnergyMeasure_real_apply_of_subset_isCompact measurableSet_closedBall
      Subset.rfl hball, ← integral_const_mul]
  have hg (x : M) : 0 ≤ G x := by
    have := hw₀ (S.position x)
    have := S.secondFundamentalSq_nonneg x
    unfold G
    positivity
  refine (setIntegral_le_integral hiG (ae_of_all _ hg)).trans ?_
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := S.position ⁻¹' closedBall p R) (f := G) (fun x hx ↦ hzG x
      (fun h ↦ hx (ball_subset_closedBall ((union_subset hsY hsw) h))))]
  exact integral_mono hiG.integrableOn
    ((S.integrableOn_secondFundamentalSq_of_subset_isCompact Subset.rfl hball).const_mul _)
    (fun x ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hwR _) (by norm_num))
      (S.secondFundamentalSq_nonneg x))

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
