module

public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Constructions
import Mathlib.RepresentationTheory.Stabilizer
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Fintype.BigOperators

/-! # Averaging analytic extensions over a point stabilizer -/

public section
namespace LeanGeometry

open Filter Topology

/-- If the exceptional function and the prescribed values are invariant as
germs, averaging an analytic extension over the stabilizer preserves its
values off the exceptional zero set. -/
theorem exists_analyticAt_invariant_of_eventually_eq_off_zero
    {H E : Type*} [Group H] [Fintype H] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ρ : ContRepresentation ℂ H E) {c : E} {h f F : E → ℂ}
    (hh : ∀ g : H, ρ g c = c → ∀ᶠ y in 𝓝 c, h (ρ g y) = h y)
    (hf : ∀ g : H, ρ g c = c → ∀ᶠ y in 𝓝 c, f (ρ g y) = f y)
    (hF : AnalyticAt ℂ F c) (he : ∀ᶠ y in 𝓝 c, h y ≠ 0 → F y = f y) :
    ∃ G : E → ℂ, AnalyticAt ℂ G c ∧ (∀ᶠ y in 𝓝 c, h y ≠ 0 → G y = f y) ∧
      ∀ g : H, ρ g c = c → ∀ᶠ y in 𝓝 c, G (ρ g y) = G y := by
  let K := (ContRepresentation.toRepresentation ℂ H E ρ).stabilizer c
  let := Fintype.ofFinite K
  have hfix (g : K) : ρ g.val c = c := g.property
  let A := fun y : E ↦ ∑ g : K, F (ρ g.val y)
  have ha : AnalyticAt ℂ A c := by
    refine Finset.analyticAt_fun_sum _ fun g _ ↦ ?_
    exact hF.comp_of_eq ((ρ g.val).analyticAt c) (hfix g)
  refine ⟨fun y ↦ (Fintype.card K : ℂ)⁻¹ * A y, analyticAt_const.mul ha, ?_, ?_⟩
  · have hu : ∀ᶠ y in 𝓝 c, ∀ g : K, h y ≠ 0 → F (ρ g.val y) = f y := by
      refine eventually_all.mpr fun g ↦ ?_
      have ht : Tendsto (ρ g.val) (𝓝 c) (𝓝 c) := by
        simpa only [hfix g] using (ρ g.val).continuous.tendsto c
      filter_upwards [ht.eventually he, hh _ (hfix g), hf _ (hfix g)] with y hy hh' hf'
      exact fun hn ↦ (hy (hh'.trans_ne hn)).trans hf'
    filter_upwards [hu] with y hy
    intro hn
    have heq : A y = (Fintype.card K : ℂ) * f y := by
      unfold A
      simp only [fun g ↦ hy g hn, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [heq, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  · intro g hg
    refine Eventually.of_forall fun y ↦ congrArg ((Fintype.card K : ℂ)⁻¹ * ·) ?_
    refine Fintype.sum_equiv (Equiv.mulRight (⟨g, hg⟩ : K)) _ _ fun k ↦ ?_
    change F (ρ k.val (ρ g y)) = F (ρ (k.val * g) y)
    rw [map_mul]
    rfl

end LeanGeometry
