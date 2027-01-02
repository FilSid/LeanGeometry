module

public import LeanGeometry.Ilmanen1995.SharpCriticalDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Passing from the regularized first variation to sharp density on a clopen part -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M] [IsManifold IP ∞ M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (S : ProperImmersedSurfaceSlice M E)

omit [T2Space M] [SecondCountableTopology M] [BorelSpace M] [IsManifold IP ∞ M]
    [MeasurableSpace E] [BorelSpace E] in
private theorem small_pairing (y : E) {η : ℝ} (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ z, ‖S.position z - y‖^2 < d →
      -η ≤ ⟪S.meanCurvature z, S.position z - y⟫_ℝ := by
  let D := {z | ⟪S.meanCurvature z, S.position z - y⟫_ℝ ≤ -η}
  have hc : IsClosed D := isClosed_le
    (S.continuous_meanCurvature.inner (S.proper.continuous.sub continuous_const)) continuous_const
  have h : y ∈ (S.position '' D)ᶜ := by
    rintro ⟨z, hz, he⟩
    change ⟪S.meanCurvature z, S.position z - y⟫_ℝ ≤ -η at hz
    rw [he, sub_self, inner_zero_right] at hz
    linarith
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp
    ((S.proper.isClosedMap _ hc).isOpen_compl.mem_nhds h)
  refine ⟨δ^2, by positivity, fun z hz ↦ le_of_not_gt fun hp ↦ ?_⟩
  have hdist : S.position z ∈ Metric.ball y δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    nlinarith [norm_nonneg (S.position z - y)]
  exact hsub hdist ⟨z, hp.le, rfl⟩

private theorem clopen_bound (A : Set M) (hA : IsClopen A) (y : E)
    {r η : ℝ} (hr : 0 < r) (hη : 0 < η) (hη' : η < 1) :
    (Nat.card ↥(A ∩ S.position ⁻¹' {y}) : ℝ) * (Real.pi * (2-η) / (1+η)) ≤
    S.area.real (A ∩ S.position ⁻¹' Metric.ball y r) * (2/(r^2*(1-η))) +
    (∫ z in A ∩ S.position ⁻¹' Metric.ball y r, ‖S.meanCurvature z‖^2 ∂S.area) / 8 := by
  have hK : IsCompact (A ∩ S.position ⁻¹' Metric.closedBall y r) :=
    (S.proper.isCompact_preimage (isCompact_closedBall y r)).inter_left hA.isClosed
  have hlim := S.tendsto_normalized_mass_on_open y hA.isOpen hr hK
  apply le_of_tendsto (hlim.mul_const (Real.pi * (2-η) / (1+η)))
  obtain ⟨d,hd,hpair⟩ := S.small_pairing y hη
  have hc : 0 < r^2*(1-η) := mul_pos (by positivity) (by linarith)
  have hsmall : ∀ᶠ s : ℝ in 𝓝[>] 0, s^2*(1+η) < min d (r^2*(1-η)) := by
    have h : Continuous (fun s : ℝ ↦ s^2*(1+η)) := by fun_prop
    exact (h.continuousWithinAt (x := 0)) (Iio_mem_nhds (by simpa using lt_min hd hc))
  filter_upwards [self_mem_nhdsWithin, hsmall] with s hs hsc
  change 0 < s at hs
  obtain ⟨hsd,hsb⟩ := lt_min_iff.mp hsc
  have h := S.mass_le_clopen_of_small_pairing A hA y hs hr (by nlinarith [mul_pos (sq_pos_of_pos hs) hη]) hsb.le
    (by nlinarith [mul_pos (sq_pos_of_pos hr) hη]) hη hη'
    (fun z hz ↦ hpair z (hz.trans hsd))
  refine le_trans (le_of_eq ?_) h
  field_simp [Real.pi_ne_zero]

set_option maxHeartbeats 600000 in
/-- Every occupied clopen material part costs one sheet, even when other
material components pass through the center. -/
public theorem sharp_density_le_clopen (A : Set M) (hA : IsClopen A)
    {x : M} (hx : x ∈ A) {r : ℝ} (hr : 0 < r) :
    Real.pi ≤ S.area.real (A ∩ S.position ⁻¹' Metric.ball (S.position x) r) / r^2 +
      (∫ z in A ∩ S.position ⁻¹' Metric.ball (S.position x) r, ‖S.meanCurvature z‖^2 ∂S.area) / 8 := by
  let y := S.position x
  let k := (Nat.card ↥(A ∩ S.position ⁻¹' {y}) : ℝ)
  let m := S.area.real (A ∩ S.position ⁻¹' Metric.ball y r)
  let e := ∫ z in A ∩ S.position ⁻¹' Metric.ball y r, ‖S.meanCurvature z‖^2 ∂S.area
  have hk : 1 ≤ k := by
    have : Finite ↥(A ∩ S.position ⁻¹' {y}) :=
      ((S.finite_position_fiber y).subset inter_subset_right).to_subtype
    have : Nonempty ↥(A ∩ S.position ⁻¹' {y}) := ⟨⟨x,hx,rfl⟩⟩
    dsimp [k]
    exact_mod_cast Nat.card_pos (α := ↥(A ∩ S.position ⁻¹' {y}))
  have he : 0 ≤ e := integral_nonneg fun _ ↦ sq_nonneg _
  have hl : ContinuousAt (fun η : ℝ ↦ k * (Real.pi * (2-η) / (1+η))) 0 := by
    fun_prop (disch := norm_num)
  have hu : ContinuousAt (fun η : ℝ ↦ m * (2/(r^2*(1-η))) + e / 8) 0 := by
    fun_prop (disch := simp [hr.ne'])
  have h := le_of_tendsto_of_tendsto
    (hl.continuousWithinAt (s := Ioi 0)).tendsto
    (hu.continuousWithinAt (s := Ioi 0)).tendsto
    (by
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with η hη
      exact S.clopen_bound A hA y hr hη.1 hη.2)
  change Real.pi ≤ m / r^2 + e / 8
  simp only [sub_zero, add_zero, mul_one, div_one] at h
  rw [show m * (2/r^2) = 2*(m/r^2) by ring] at h
  linarith [mul_le_mul_of_nonneg_right hk Real.pi_pos.le]

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
