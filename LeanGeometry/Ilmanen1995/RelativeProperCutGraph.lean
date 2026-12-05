module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-! # Proper extensions of a relatively proper map near a compact cut -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The linear isometric inclusion of the original Euclidean space into
its orthogonal extension by one dimension. -/
@[expose] public noncomputable def orthogonalInclusion : E →ₗᵢ[ℝ] WithLp 2 (E × ℝ) where
  toLinearMap := (WithLp.linearEquiv 2 ℝ (E × ℝ)).symm.toLinearMap.comp (LinearMap.inl ℝ E ℝ)
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg x)).mp
    change ‖WithLp.toLp 2 (x, (0 : ℝ))‖ ^ 2 = ‖x‖ ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp

/-- The transverse height used to prove properness beyond the cut. -/
@[expose] public noncomputable def cutExtensionHeight (a R s : ℝ) : ℝ :=
  expNegInvGlue (s - a ^ 2) / (R ^ 2 - s)

/-- The auxiliary graph agrees with the isometric inclusion in a full
neighborhood of the inner cut. Its height makes the graph proper at the
outer radius. The original immersion remains the base projection. -/
@[expose] public noncomputable def relativeCutGraph (y : E) (a R : ℝ) (x : E) :
    WithLp 2 (E × ℝ) :=
  WithLp.toLp 2 (x, cutExtensionHeight a R (‖x - y‖ ^ 2))

public theorem relativeCutGraph_eq_orthogonalInclusion {y x : E} {a R : ℝ}
    (ha : 0 ≤ a) (hx : x ∈ Metric.closedBall y a) :
    relativeCutGraph y a R x = orthogonalInclusion x := by
  have hn : ‖x - y‖ ≤ a := by rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hx
  have hs : ‖x - y‖ ^ 2 ≤ a ^ 2 := (sq_le_sq₀ (norm_nonneg _) ha).2 hn
  simp only [relativeCutGraph, cutExtensionHeight, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hs), zero_div]
  rfl

public theorem contDiffOn_relativeCutGraph (y : E) (a R : ℝ) (hR : 0 < R) {n : ℕ∞} :
    ContDiffOn ℝ n (relativeCutGraph y a R) (Metric.ball y R) := by
  have hs : ContDiff ℝ n (fun x : E ↦ ‖x - y‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hne : ∀ x ∈ Metric.ball y R, R ^ 2 - ‖x - y‖ ^ 2 ≠ 0 := by
    intro x hx
    have hn : ‖x - y‖ < R := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hx
    exact sub_ne_zero.mpr ((sq_lt_sq₀ (norm_nonneg _) hR.le).2 hn).ne'
  have h₁ : ContDiffOn ℝ n (fun x : E ↦ cutExtensionHeight a R (‖x - y‖ ^ 2)) (Metric.ball y R) := by
    unfold cutExtensionHeight
    exact (expNegInvGlue.contDiff.comp (hs.sub contDiff_const)).contDiffOn.div
      (contDiff_const.sub hs).contDiffOn hne
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.comp_contDiffOn
    (contDiffOn_id.prodMk h₁)

public theorem norm_sub_relativeCutGraph_sq (y x : E) (a R : ℝ) :
    ‖relativeCutGraph y a R x - orthogonalInclusion y‖ ^ 2 =
      ‖x - y‖ ^ 2 + cutExtensionHeight a R (‖x - y‖ ^ 2) ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖x - y‖ ^ 2 + ‖cutExtensionHeight a R (‖x - y‖ ^ 2) - 0‖ ^ 2 = _
  rw [sub_zero, Real.norm_eq_abs, sq_abs]

public theorem dist_le_relativeCutGraph_dist (y x : E) (a R : ℝ) :
    dist x y ≤ dist (relativeCutGraph y a R x) (orthogonalInclusion y) := by
  rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sub_relativeCutGraph_sq]
  linarith [sq_nonneg (cutExtensionHeight a R (‖x - y‖ ^ 2))]

public theorem relativeCutGraph_preimage_closedBall (y : E) {r a R : ℝ} (ha : 0 ≤ a) (hra : r ≤ a) :
    (relativeCutGraph y a R) ⁻¹' Metric.closedBall (orthogonalInclusion y) r =
      Metric.closedBall y r := by
  ext x
  constructor
  · intro hx
    exact (dist_le_relativeCutGraph_dist y x a R).trans hx
  · intro hx
    change dist (relativeCutGraph y a R x) (orthogonalInclusion y) ≤ r
    rw [relativeCutGraph_eq_orthogonalInclusion ha (Metric.closedBall_subset_closedBall hra hx),
      orthogonalInclusion.isometry.dist_eq]
    exact hx

public theorem relativeCutGraph_preimage_ball (y : E) {r a R : ℝ} (ha : 0 ≤ a) (hra : r ≤ a) :
    (relativeCutGraph y a R) ⁻¹' Metric.ball (orthogonalInclusion y) r = Metric.ball y r := by
  ext x
  constructor
  · intro hx
    exact (dist_le_relativeCutGraph_dist y x a R).trans_lt hx
  · intro hx
    change dist (relativeCutGraph y a R x) (orthogonalInclusion y) < r
    rw [relativeCutGraph_eq_orthogonalInclusion ha
      ((Metric.ball_subset_ball hra).trans Metric.ball_subset_closedBall hx),
      orthogonalInclusion.isometry.dist_eq]
    exact hx

/-- The graph has the same germ as the original map followed by the
linear isometric inclusion at points strictly inside its zero-height band. -/
public theorem relativeCutGraph_eventuallyEq_comp
    {Z : Type*} [TopologicalSpace Z] {F : Z → E} {z : Z} {y : E} {a R : ℝ}
    (hF : ContinuousAt F z) (hz : F z ∈ Metric.ball y a) :
    relativeCutGraph y a R ∘ F =ᶠ[𝓝 z] orthogonalInclusion ∘ F := by
  have ha : 0 ≤ a := dist_nonneg.trans (Metric.mem_ball.mp hz).le
  filter_upwards [hF.eventually_mem (Metric.isOpen_ball.mem_nhds hz)] with w hw
  exact relativeCutGraph_eq_orthogonalInclusion ha (Metric.ball_subset_closedBall hw)

/-- Inside the band all radial germs, in particular the regularity tests
using squared distance, coincide with those of the original immersion. -/
public theorem relativeCutGraph_sqRadius_eventuallyEq
    {Z : Type*} [TopologicalSpace Z] {F : Z → E} {z : Z} {y : E} {a R : ℝ}
    (hF : ContinuousAt F z) (hz : F z ∈ Metric.ball y a) :
    (fun w ↦ ‖relativeCutGraph y a R (F w) - orthogonalInclusion y‖ ^ 2) =ᶠ[𝓝 z]
      (fun w ↦ ‖F w - y‖ ^ 2) := by
  filter_upwards [relativeCutGraph_eventuallyEq_comp (R := R) hF hz] with w hw
  change relativeCutGraph y a R (F w) = orthogonalInclusion (F w) at hw
  rw [hw, ← orthogonalInclusion.map_sub, orthogonalInclusion.norm_map]

public theorem relativeCutGraph_preimage_sphere (y : E) {r a R : ℝ} (ha : 0 ≤ a) (hra : r ≤ a) :
    (relativeCutGraph y a R) ⁻¹' Metric.sphere (orthogonalInclusion y) r = Metric.sphere y r := by
  ext x
  constructor
  · intro hx
    have hB : x ∈ Metric.closedBall y r :=
      (relativeCutGraph_preimage_closedBall (R := R) y ha hra).subset (Metric.sphere_subset_closedBall hx)
    change dist (relativeCutGraph y a R x) (orthogonalInclusion y) = r at hx
    rw [relativeCutGraph_eq_orthogonalInclusion ha (Metric.closedBall_subset_closedBall hra hB),
      orthogonalInclusion.isometry.dist_eq] at hx
    exact hx
  · intro hx
    change dist (relativeCutGraph y a R x) (orthogonalInclusion y) = r
    rw [relativeCutGraph_eq_orthogonalInclusion ha
      (Metric.closedBall_subset_closedBall hra (Metric.sphere_subset_closedBall hx)),
      orthogonalInclusion.isometry.dist_eq]
    exact hx

private theorem isCompact_preimage_graph_closedBall {M : Type*} [TopologicalSpace M]
    [T2Space M] [FiniteDimensional ℝ E] {y : E} {a R : ℝ} (ha : 0 ≤ a) (haR : a < R)
    {F : M → Metric.ball y R} (hF : IsProperMap F) (B : ℝ) :
    IsCompact ((fun x ↦ relativeCutGraph y a R (F x : E)) ⁻¹' Metric.closedBall
      (orthogonalInclusion y) B) := by
  let b := (a + R) / 2
  have hb : a < b := by dsimp [b]; linarith
  have hbR : b < R := by dsimp [b]; linarith
  have hb₀ : 0 ≤ b := ha.trans hb.le
  have hR : 0 < R := ha.trans_lt haR
  let c := expNegInvGlue (b ^ 2 - a ^ 2)
  have hc : 0 < c := expNegInvGlue.pos_of_pos
    (sub_pos.mpr ((sq_lt_sq₀ ha hb₀).2 hb))
  let m := max B 0 + 1
  have hm : 0 < m := by dsimp [m]; have := le_max_right B (0 : ℝ); linarith
  let u := max (b ^ 2) (R ^ 2 - c / m)
  have hu₀ : 0 ≤ u := (sq_nonneg b).trans (le_max_left _ _)
  have huR : u < R ^ 2 :=
    max_lt ((sq_lt_sq₀ hb₀ hR.le).2 hbR) (sub_lt_self _ (div_pos hc hm))
  have hsR : Real.sqrt u < R := by
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) hR.le).1
    rwa [Real.sq_sqrt hu₀]
  have hlarge : IsCompact (F ⁻¹' (((↑) : Metric.ball y R → E) ⁻¹' Metric.closedBall y (Real.sqrt u))) :=
    hF.isCompact_preimage (IsInducing.subtypeVal.isCompact_preimage'
      (isCompact_closedBall _ _) ((Metric.closedBall_subset_ball hsR).trans_eq Subtype.range_coe.symm))
  have hcont : Continuous (fun x ↦ relativeCutGraph y a R (F x : E)) :=
    (contDiffOn_relativeCutGraph (n := 0) y a R hR).continuousOn.comp_continuous
      (continuous_subtype_val.comp hF.continuous) (fun x ↦ (F x).property)
  refine hlarge.of_isClosed_subset (Metric.isClosed_closedBall.preimage hcont) ?_
  intro x hx
  let s := ‖(F x : E) - y‖ ^ 2
  have hs : s < R ^ 2 := by
    apply (sq_lt_sq₀ (norm_nonneg _) hR.le).2
    rw [← dist_eq_norm]
    exact Metric.mem_ball.mp (F x).property
  have hden : 0 < R ^ 2 - s := sub_pos.mpr hs
  have hsU : s ≤ u := by
    by_contra! huo
    have hbs : b ^ 2 ≤ s := (le_max_left _ _).trans huo.le
    have hcs : c ≤ expNegInvGlue (s - a ^ 2) :=
      expNegInvGlue.monotone (sub_le_sub_right hbs _)
    have hbnd : R ^ 2 - s < c / m := by
      have h := (le_max_right (b ^ 2) (R ^ 2 - c / m)).trans_lt huo
      linarith
    have hmD : m * (R ^ 2 - s) < c := by
      have h := (lt_div_iff₀ hm).1 hbnd
      simpa only [mul_comm] using h
    have hmh : m < cutExtensionHeight a R s :=
      (lt_div_iff₀ hden).2 (hmD.trans_le hcs)
    have hB : B < m := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    have hxB : dist (relativeCutGraph y a R (F x : E)) (orthogonalInclusion y) ≤ B := hx
    have hpos : 0 ≤ B := dist_nonneg.trans hxB
    have ht := (sq_le_sq₀ dist_nonneg hpos).2 hxB
    rw [dist_eq_norm, norm_sub_relativeCutGraph_sq] at ht
    have hsq := (sq_lt_sq₀ hpos (hm.trans hmh).le).2 (hB.trans hmh)
    have hn := sq_nonneg ‖(F x : E) - y‖
    change s + cutExtensionHeight a R s ^ 2 ≤ B ^ 2 at ht
    change 0 ≤ s at hn
    linarith
  change dist (F x : E) y ≤ Real.sqrt u
  rw [dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
  rwa [Real.sq_sqrt hu₀]

/-- A map proper into an open ball gives a genuinely proper auxiliary
graph into a Hilbert product. Every inner cut is recovered unchanged
by the isometric inclusion on the zero-height band. -/
public theorem isProperMap_relativeCutGraph {M : Type*} [TopologicalSpace M] [T2Space M]
    [FiniteDimensional ℝ E] {y : E} {a R : ℝ} (ha : 0 ≤ a) (haR : a < R)
    {F : M → Metric.ball y R} (hF : IsProperMap F) :
    IsProperMap (fun x ↦ relativeCutGraph y a R (F x : E)) := by
  have hcont : Continuous (fun x ↦ relativeCutGraph y a R (F x : E)) :=
    (contDiffOn_relativeCutGraph (n := 0) y a R (ha.trans_lt haR)).continuousOn.comp_continuous
      (continuous_subtype_val.comp hF.continuous) (fun x ↦ (F x).property)
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hcont, ?_⟩
  intro K hK
  obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall (orthogonalInclusion y)
  exact (isCompact_preimage_graph_closedBall ha haR hF B).of_isClosed_subset
    (hK.isClosed.preimage hcont) (preimage_mono hB)

end LeanGeometry.Ilmanen1995
