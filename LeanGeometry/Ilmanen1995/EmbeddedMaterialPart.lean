module

public import LeanGeometry.Ilmanen1995.CenterComponentDensity
import all LeanGeometry.Ilmanen1995.ComponentAreaLower
import all LeanGeometry.Ilmanen1995.MaterialComponents
import all LeanGeometry.Ilmanen1995.ApproximationInteriorMass
import all LeanGeometry.Ilmanen1995.LocalMultiplicityCriterion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Embedded inner portions and upper mass estimates at every center -/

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

/-- Within a fixed closed observation ball, this material portion
embeds and has a near-unit upper bound on every indicated ball.
The estimate uses its actual area before spatial overlap. -/
@[expose] public def IsEmbeddedMaterialPart (S : ProperImmersedSurfaceSlice M E)
    (D : Set M) (p : E) (R b : ℝ) : Prop :=
  IsClosedEmbedding ((D ∩ S.position ⁻¹' Metric.closedBall p R).domRestrict S.position) ∧
  ∀ z ∈ Metric.closedBall p R, ∀ s ∈ Ioc (0:ℝ) R,
    S.area.real (D ∩ S.position ⁻¹' Metric.ball z s) < b*s^2

private theorem interior_part [Finite (Comp)] (c : Comp)
    (hR : 0 < R) (hr : R < r)
    (hd : 0 < δ) (hd' : δ < 1/2)
    {v : ℝ} (hb : v / (1-δ)^2 + δ/16 < (1-δ)*b) (hb' : b ≤ 2*Real.pi)
    (hu : S.area.real (materialComponent c ∩ (B) p R) ≤ v*R^2)
    (he : energy ≤ δ^2) :
    IsEmbeddedMaterialPart S (materialComponent c) p (R*δ) b := by
  let U := materialComponent c ∩ (B) p r
  have hU : IsOpen U := component_open c
  have hc := component_compact_inside c (Metric.closedBall_subset_ball (x := p) hr)
  have heq : U ∩ (B) p R = materialComponent c ∩ (B) p R := by
    dsimp only [U]
    rw [inter_assoc,inter_eq_self_of_subset_right (preimage_mono (Metric.ball_subset_ball hr.le))]
  have hx (z : E) (hz : z ∈ Metric.closedBall p (R*δ)) :=
    interior_criterion hU hc hR hd hd' hb ((congrArg S.area.real heq).trans_le hu)
      ((mean_bound_inside inter_subset_right).trans he) hz
  have hl : R*δ+R*δ < R := by nlinarith only [hR,hd']
  have h₀ : R*δ < r := (mul_lt_of_lt_one_right hR (by linarith)).trans hr
  have hi : materialComponent c ∩ (C) p (R*δ) ⊆ U :=
    inter_subset_inter_right _ (preimage_mono (Metric.closedBall_subset_ball h₀))
  have hinj : InjOn S.position (materialComponent c ∩ (C) p (R*δ)) := by
    intro x h v hv he'
    by_contra hne
    have h₂ := card_ge_two_of_collision (hi h) (hi hv) hne he'.symm
    have h₃ := ((hx _ h.2).1).trans_le hb'
    linarith only [h₃,mul_le_mul_of_nonneg_left h₂ Real.pi_nonneg]
  let := isCompact_iff_compactSpace.mp ((component_compact c).inter_right
    (Metric.isClosed_closedBall.preimage S.proper.continuous) (t := (C) p (R*δ)))
  refine ⟨(S.proper.continuous.comp continuous_subtype_val).isClosedEmbedding hinj.injective,?_⟩
  intro z hz s hs
  have hsub : Metric.ball z s ⊆ Metric.ball p r := by
    intro w hw
    have h₁ := (dist_triangle w z p).trans_lt
      (add_lt_add_of_lt_of_le (Metric.mem_ball.mp hw) (Metric.mem_closedBall.mp hz))
    exact Metric.mem_ball.mpr (by linarith only [h₁,hl,hr,hs.2])
  have h := (hx _ hz).2 s hs
  change S.area.real (U ∩ S.position ⁻¹' Metric.ball z s) < _ at h
  unfold U at h
  rwa [inter_assoc,inter_eq_self_of_subset_right (preimage_mono hsub)] at h

omit [SecondCountableTopology M] [IsManifold IP ∞ M] [MeasurableSpace E] [BorelSpace E]
    [BorelSpace M] in
private theorem restrict_embedded_part {D G : Set M} (hD : IsCompact D)
    (h : IsEmbeddedMaterialPart S G p R b) (hi : D ⊆ G) (hs : D ⊆ (C) p R) :
    IsClosedEmbedding (D.domRestrict S.position) ∧
    ∀ z ∈ Metric.closedBall p R, ∀ s ∈ Ioc (0:ℝ) R,
      S.area.real (D ∩ S.position ⁻¹' Metric.ball z s) < b*s^2 := by
  let := isCompact_iff_compactSpace.mp hD
  have k := subset_inter hi hs
  refine ⟨h.1.comp ((continuous_inclusion k).isClosedEmbedding (inclusion_injective k)),?_⟩
  intro z hz s hs'
  have hf := ne_top_of_le_ne_top (material_mass_ne_top (S := S) z s)
    (measure_mono (show G ∩ (B) z s ⊆ (B) z s from inter_subset_right))
  exact (measureReal_mono (inter_subset_inter_left _ hi) hf).trans_lt (h.2 _ hz _ hs')

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
