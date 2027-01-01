module

public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Order
import TauCeti.Analysis.Complex.RemovableSingularity

/-! # Cauchy's formula across the zeros of an analytic function -/

namespace LeanGeometry

open Filter Metric Set Topology

/-- Cauchy's formula at the origin for a bounded analytic function off the zeros of
`h`. The values at the zeros are arbitrary, provided `h` is nonzero at the origin
and on the circle. -/
public theorem circleIntegral_inv_smul_eq_of_analyticAt_off_zeros
    {h f : ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hh : AnalyticOnNhd ℂ h (closedBall (0 : ℂ) r)) (h0 : h 0 ≠ 0)
    (hb : ∀ t ∈ sphere (0 : ℂ) r, h t ≠ 0)
    (hf : ∀ t ∈ closedBall (0 : ℂ) r, h t ≠ 0 → AnalyticAt ℂ f t ∧ ‖f t‖ ≤ M) :
    (∮ t in C(0, r), t⁻¹ • f t) = (2 * Real.pi * Complex.I) • f 0 := by
  let Ω := closedBall (0 : ℂ) r
  let E := {t | h t = 0}
  have hΩ : (0 : ℂ) ∈ Ω := mem_closedBall_self hr.le
  have hE : Eᶜ ∈ codiscreteWithin Ω :=
    hh.preimage_zero_mem_codiscreteWithin h0 hΩ
      ⟨⟨0, hΩ⟩, (convex_closedBall (0 : ℂ) r).isPreconnected⟩
  have hd : DifferentiableOn ℂ f (Ω \ E) :=
    fun t ht ↦ (hf t ht.1 ht.2).1.differentiableAt.differentiableWithinAt
  have hrem : ∀ a ∈ Ω ∩ E, ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ f =ᶠ[𝓝[≠] a] g := by
    intro a ha
    have hai : a ∈ ball (0 : ℂ) r :=
      mem_ball.mpr ((mem_closedBall.mp ha.1).lt_of_ne fun he ↦ hb a (mem_sphere.mpr he) ha.2)
    have hne : ∀ᶠ t in 𝓝[Ω \ {a}] a, t ∉ E :=
      mem_codiscreteWithin_iff_forall_mem_nhdsWithin.mp hE a ha.1
    let s := {t | t ∈ Ω ∧ (t ≠ a → t ∉ E)}
    have hs : s ∈ 𝓝 a := by
      filter_upwards [closedBall_mem_nhds_of_mem hai, eventually_nhdsWithin_iff.mp hne]
        with t ht hte
      exact ⟨ht, fun hta ↦ hte ⟨ht, hta⟩⟩
    have hsub : s \ {a} ⊆ Ω \ E := fun _ ht ↦ ⟨ht.1.1, ht.1.2 ht.2⟩
    have hbd : BddAbove ((norm ∘ f) '' (s \ {a})) := by
      refine ⟨M, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      exact (hf t (hsub ht).1 (hsub ht).2).2
    have hlim := Complex.differentiableOn_update_limUnder_of_bddAbove hs (hd.mono hsub) hbd
    refine ⟨_, hlim.analyticAt hs, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Function.update_of_ne (show t ≠ a from ht)]
  obtain ⟨g, hg, he⟩ := TauCeti.exists_differentiableOn_eqOn_of_analyticAt_nhdsNE hE hd hrem
  calc
    _ = ∮ t in C(0, r), (t - 0)⁻¹ • g t := by
      refine circleIntegral.integral_congr hr.le fun t ht ↦ ?_
      rw [sub_zero, he (show t ∈ Ω \ E from ⟨sphere_subset_closedBall ht, hb t ht⟩)]
    _ = _ := by
      rw [hg.circleIntegral_sub_inv_smul (mem_ball_self hr), he (show 0 ∈ Ω \ E from ⟨hΩ, h0⟩)]

end LeanGeometry
