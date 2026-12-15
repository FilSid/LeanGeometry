module

public import LeanGeometry.Ilmanen1995.MaterialComponents
public import LeanGeometry.Ilmanen1995.LocalMultiplicityCriterion
import all LeanGeometry.Ilmanen1995.MaterialComponents
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Local lower area for a component meeting a smaller concentric ball -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology
open scoped ContDiff InnerProductSpace Manifold ENNReal

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

namespace ProperImmersedSurfaceSlice

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [BorelSpace M] [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {S : ProperImmersedSurfaceSlice M E}

variable {p z : E} {r R a s δ b : ℝ} {m : ℕ}
local notation "B" => fun y t ↦ position S ⁻¹' Metric.ball y t
local notation "C" => fun y t ↦ position S ⁻¹' Metric.closedBall y t
local notation "Comp" => ConnectedComponents ((C) p r)
local notation "energy" => (∫ x in (B) p R, ‖S.meanCurvature x‖^2 ∂S.area)

omit [SecondCountableTopology M] [IsManifold IP ∞ M] [BorelSpace M] [MeasurableSpace E]
    [BorelSpace E] [T2Space M] in
private theorem component_compact (c : Comp) :
    IsCompact (materialComponent c) := by
  have h := S.proper.isCompact_preimage (isCompact_closedBall p r)
  apply h.of_isClosed_subset (component_closed
    (Metric.isClosed_closedBall.preimage S.proper.continuous) c)
  rintro _ ⟨z,_,rfl⟩
  exact z.property

omit [SecondCountableTopology M] [IsManifold IP ∞ M] [BorelSpace M] [MeasurableSpace E]
    [BorelSpace E] [T2Space M] in
private theorem component_compact_inside {t : ℝ} (c : Comp)
    (h : Metric.closedBall z t ⊆ Metric.ball p r) :
    IsCompact ((materialComponent c ∩ (B) p r) ∩ (C) z t) := by
  dsimp only
  rw [inter_assoc,inter_eq_self_of_subset_right (preimage_mono h)]
  exact (component_compact c).inter_right
    (Metric.isClosed_closedBall.preimage S.proper.continuous)

omit [SecondCountableTopology M] [IsManifold IP ∞ M] [BorelSpace M] [MeasurableSpace E]
    [BorelSpace E] [T2Space M] [FiniteDimensional ℝ E] in
private theorem component_open [Finite (Comp)] (c : Comp) :
    IsOpen (materialComponent c ∩ (B) p r) :=
  open_component_part (Metric.isOpen_ball.preimage S.proper.continuous)
    (preimage_mono Metric.ball_subset_closedBall) c

omit [SecondCountableTopology M] [IsManifold IP ∞ M] [MeasurableSpace E]
    [BorelSpace E] [T2Space M] in
private theorem mean_bound_inside {D : Set M} (hD : D ⊆ (B) p R) :
    (∫ x in D, ‖S.meanCurvature x‖^2 ∂S.area) ≤ energy := by
  let := S.area_compact_finite
  have hc := S.proper.isCompact_preimage (isCompact_closedBall p R)
  have hi : IntegrableOn (fun x ↦ ‖S.meanCurvature x‖^2) ((B) p R) S.area :=
    ((S.continuous_meanCurvature.norm.pow 2).continuousOn.integrableOn_compact'
      hc (Metric.isClosed_closedBall.preimage S.proper.continuous).measurableSet).mono_set
      (preimage_mono Metric.ball_subset_closedBall)
  exact setIntegral_mono_set hi (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hD)

omit [SecondCountableTopology M] [IsManifold IP ∞ M] [MeasurableSpace E]
    [BorelSpace E] [T2Space M] [BorelSpace M] in
private theorem material_mass_ne_top (z : E) (t : ℝ) : S.area ((B) z t) ≠ ⊤ := by
  let := S.area_compact_finite
  exact ne_top_of_le_ne_top (S.proper.isCompact_preimage
    (isCompact_closedBall z t)).measure_lt_top.ne (measure_mono (preimage_mono Metric.ball_subset_closedBall))

private theorem component_lower_of_hit [Finite (Comp)]
    (hR : 0 < R) (hr : Metric.ball z R ⊆ Metric.ball p r) (hd : 0 < δ) (hd' : δ < 1)
    (he : (∫ x in (B) z R, ‖S.meanCurvature x‖^2 ∂S.area) ≤ δ^2)
    (c : Comp) (h : (materialComponent c ∩ (B) z (R*δ)).Nonempty) :
    ((1-δ)*Real.pi - δ/16) * (1-δ)^2 * R^2 ≤
      S.area.real (materialComponent c ∩ (B) z R) := by
  let U := materialComponent c ∩ (B) p r
  obtain ⟨x,hx,hx'⟩ := h
  have hx₀ := Metric.mem_ball.mp hx'
  have hxo : x ∈ U := ⟨hx,hr (Metric.mem_ball.mpr (hx₀.trans
    (mul_lt_of_lt_one_right hR hd')))⟩
  let t := R*(1-δ)
  have ht := mul_pos hR (sub_pos.mpr hd')
  have hsub : Metric.closedBall (S.position x) t ⊆ Metric.ball z R := by
    intro w hz
    have hh := (dist_triangle w (S.position x) z).trans_lt
      (add_lt_add_of_le_of_lt (Metric.mem_closedBall.mp hz) hx₀)
    exact Metric.mem_ball.mpr (by unfold t at hh; linarith only [hh])
  have hc := component_compact_inside c (hsub.trans hr)
  have hn : Nonempty ↥(U ∩ S.position ⁻¹' {S.position x}) := ⟨⟨x,hxo,rfl⟩⟩
  let := ((S.finite_position_fiber (S.position x)).subset (show U ∩ S.position ⁻¹' {S.position x} ⊆ _
    from inter_subset_right)).to_subtype
  have hcard : (1:ℝ) ≤ (Nat.card ↥(U ∩ S.position ⁻¹' {S.position x}) : ℝ) := by
    exact_mod_cast Nat.card_pos (α := ↥(U ∩ S.position ⁻¹' {S.position x}))
  have hm := local_multiplicity_bound (component_open c) hc ht hd hd'.le
  have hdc := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcard Real.pi_nonneg)
    (sub_nonneg.mpr hd'.le)).trans hm
  have hi : U ∩ (B) (S.position x) t ⊆ materialComponent c ∩ (B) z R :=
    inter_subset_inter inter_subset_left (preimage_mono (Metric.ball_subset_closedBall.trans hsub))
  have hE := (mean_bound_inside (hi.trans inter_subset_right)).trans he
  have hE' := div_le_div_of_nonneg_right hE (show 0 ≤ 16*δ by positivity)
  rw [show δ^2/(16*δ) = δ/16 by field_simp] at hE'
  have hh : (1-δ)*Real.pi - δ/16 ≤ S.area.real (U ∩ (B) (S.position x) t) / t^2 := by
    linarith only [hdc,hE']
  have hmass := measureReal_mono hi (ne_top_of_le_ne_top (material_mass_ne_top (S := S) z R)
    (measure_mono inter_subset_right))
  refine le_trans ?_ (((le_div_iff₀ (sq_pos_of_pos ht)).mp hh).trans hmass)
  rw [mul_pow,mul_comm (R^2),mul_assoc]

private theorem component_lower_at_center [Finite (Comp)]
    (hR : 0 < R) (hr : R < r) (hd : 0 < δ) (hd' : δ < 1)
    (he : energy ≤ δ^2)
    (h : CoversMaterialComponents ((B) p (R*δ)) ((C) p r))
    (c : Comp) :
    ((1-δ)*Real.pi - δ/16) * (1-δ)^2 * R^2 ≤
      S.area.real (materialComponent c ∩ (B) p R) :=
  component_lower_of_hit hR (Metric.ball_subset_ball hr.le) hd hd' he c
    (component_meets_of_coverage h c)

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
