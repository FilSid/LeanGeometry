module

import LeanGeometry.Ilmanen1995.TangentGraphOpNorm
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenTangentGraphOpNorm

open LeanGeometry.Ilmanen1995

open Filter Set
open scoped ContDiff InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A U : Set E} {x : E} {L : Submodule ℝ E} {H : L → E}

-- Check the whole interface with the usual norm notation. Supply the standard
-- operator norm explicitly for the nested map on a submodule.
example (hH : HasTangentGraphBounds A U x L H) {η : ℝ} (hη : 0 < η) :
    letI : Norm (L →L[ℝ] L →L[ℝ] E) :=
      ContinuousLinearMap.hasOpNorm (E := L) (F := L →L[ℝ] E) (σ₁₂ := RingHom.id ℝ)
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ t ∈ Icc (s / 4) (s / 2),
      ∃ Ω : Set L, IsOpen Ω ∧ Metric.ball (0 : L) (t / 2) ⊆ Ω ∧ Ω ⊆ Metric.ball 0 t ∧
        (fun a : L ↦ x + (a : E) + H a) '' Ω = A ∩ Metric.ball x t ∧
        A ∩ Metric.ball x t ⊆ U ∧ ContDiffOn ℝ ∞ H Ω ∧ (∀ a ∈ Ω, H a ∈ Lᗮ) ∧
        (∀ a ∈ Ω, ∀ b ∈ Ω, ∀ c ∈ Ω,
          ‖H a‖ / s + ‖fderiv ℝ H b‖ + s * ‖fderiv ℝ H c‖ ^ 2 ≤ η ∧
          ∀ v w : L, s * ‖fderiv ℝ (fderiv ℝ H) c v w‖ ≤ η * ‖v‖ * ‖w‖) ∧
        (∀ d ∈ Ω, s * ‖fderiv ℝ (fderiv ℝ H) d‖ ≤ η) ∧
        ∀ a ∈ Ω, ∀ b ∈ Ω, ∀ c ∈ Ω, ∀ d ∈ Ω,
          ‖H a‖ / s + ‖fderiv ℝ H b‖ + s * ‖fderiv ℝ H c‖ ^ 2 +
            s * ‖fderiv ℝ (fderiv ℝ H) d‖ ≤ η :=
  hH.eventually_combined_opNorm hη

local notation "Plane" => ℝ × ℝ

-- Application: on the actual tangent of a smooth projected chart, use the
-- guaranteed inner ball instead of selecting points from an unknown domain.
private theorem projectedChart_innerBall_opNorm [FiniteDimensional ℝ E]
    {p : E →L[ℝ] Plane} {V : Set Plane} {G : Plane → E}
    (hg : IsProjectedSurfaceChart A U p V G) (hc : ContDiffOn ℝ ∞ G V)
    (hx : x ∈ A ∩ U) (hL : L = LinearMap.range (fderiv ℝ G (p x)).toLinearMap) :
    ∃ H : L → E, HasTangentGraphBounds A U x L H ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ t ∈ Icc (s / 4) (s / 2),
        let D := Metric.ball (0 : L) (t / 2)
        (∀ a ∈ D, x + (a : E) + H a ∈ A ∩ U) ∧
        (∀ d ∈ D, s * ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ H) d) ≤ η) ∧
        ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∀ d ∈ D,
          ‖H a‖ / s + ‖fderiv ℝ H b‖ + s * ‖fderiv ℝ H c‖ ^ 2 +
            s * ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ H) d) ≤ η := by
  have h : ∃ H, HasTangentGraphBounds A U x L H := by
    rw [hL]
    exact hg.tangent_graph hc hx
  obtain ⟨H, hH⟩ := h
  refine ⟨H, hH, ?_⟩
  intro η hη
  filter_upwards [hH.eventually_combined_opNorm hη] with s hs
  intro t ht
  obtain ⟨Ω, _, hi, _, he, hu, _, _, _, hop, hsum⟩ := hs t ht
  refine ⟨?_, fun d hd ↦ hop d (hi hd), fun a ha b hb c hc' d hd ↦
    hsum a (hi ha) b (hi hb) c (hi hc') d (hi hd)⟩
  intro a ha
  have hmem : x + (a : E) + H a ∈ A ∩ Metric.ball x t := by
    rw [← he]
    exact ⟨a, hi ha, rfl⟩
  exact ⟨hmem.1, hu hmem⟩

assert_no_sorry HasTangentGraphBounds.eventually_combined_opNorm
assert_no_sorry projectedChart_innerBall_opNorm

end LeanGeometryTests.IlmanenTangentGraphOpNorm
