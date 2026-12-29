module

public import LeanGeometry.Geometry.Kahler.RicciShrinker
public import LeanGeometry.Geometry.Kahler.ShrinkerDrift
import LeanGeometry.Geometry.Kahler.DriftBochnerBarrierPower
import LeanGeometry.Geometry.Kahler.GradientComposition
import LeanGeometry.Bridges.Kahler.DriftComparisonBarrierChain
import Mathlib.Tactic.Linarith

/-! # Exterior barriers for the weighted Bochner estimate

A single shift of the shrinker potential supplies both the affine drift
and the gradient bound needed for the sharp power barrier. The original
potential remains the weight of the drift Laplacian.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- A positive smooth barrier with growth controlled by the potential.
The differential inequality is needed only outside a fixed sublevel set. -/
theorem IsPositiveForm.exists_driftBochnerBarrier (hw : IsPositiveForm w)
    (f F : FunR) {a rate κ : ℝ} (ha : 0 < a) (hrate : a < rate) (hF : ∀ x, 1 ≤ F x)
    (hgrad : ∀ x, hw.gradientSq F x ≤ 2 * a * F x)
    (hL : ∀ x, hw.driftLaplacian f F x = κ - 2 * a * F x) :
    ∃ (P : FunR) (R B : ℝ), 0 ≤ B ∧ (∀ x, 0 < P x) ∧
      (∀ x, R < F x → hw.driftLaplacian f P x ≤ (a - rate) * P x) ∧
      (∀ x, P x ^ 2 ≤ B * F x ^ (rate / a - 1)) := by
  obtain ⟨g, R, hg, hpos, hpow, hd⟩ := exists_smooth_power_barrier ha hrate κ
  let P : FunR := ⟨g ∘ F, hg.comp_contMDiff F.contMDiff⟩
  refine ⟨P, R, 1, zero_le_one, fun x ↦ hpos (F x), ?_, ?_⟩
  · intro x hx
    rw [hw.driftLaplacian_comp f F P hg rfl, hL]
    exact (hd (F x) (hw.gradientSq F x) hx (hw.gradientSq_nonneg F x) (hgrad x)).le
  intro x
  rw [one_mul]
  exact hpow _ (hF x)

/-- Shift the potential once so that it is at least one, the squared
gradient grows at most linearly, and the drift remains affine. -/
theorem IsKahlerRicciShrinker.exists_drift_potential [T3Space X] [PreconnectedSpace X]
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ} (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ x, 0 ≤ hs.positive.scalar x) :
    ∃ (F : FunR) (b κ : ℝ), (∀ x, F x = f x + b) ∧ (∀ x, 1 ≤ F x) ∧
      (∀ x, hs.positive.gradientSq F x ≤ 2 * a * F x) ∧
      (∀ x, hs.positive.driftLaplacian f F x = κ - 2 * a * F x) := by
  obtain ⟨C, hC⟩ := hs.positive.exists_hamilton_drift hs.equation hs.holomorphic
  have ha := hs.scale_pos
  let b := C / (2 * a) + 1
  let g := fun t : ℝ ↦ t + b
  have hg : ContDiff ℝ ∞ g := contDiff_id.add contDiff_const
  let F : FunR := ⟨g ∘ f, hg.comp_contMDiff f.contMDiff⟩
  have he (x : X) : 2 * a * F x = 2 * a * f x + C + 2 * a := by
    change 2 * a * (f x + (C / (2 * a) + 1)) = _
    rw [← add_assoc, mul_add, mul_add, mul_div_cancel₀ _ (by positivity), mul_one]
  have hd (t : ℝ) : HasDerivAt g 1 t := (hasDerivAt_id' t).add_const b
  have hpair (r : FunR) (x : X) : hs.positive.gradientPair F r x =
      hs.positive.gradientPair f r x := by
    rw [hs.positive.gradientPair_comp_left f r F (EventuallyEq.refl _ _) (hd (f x)), one_mul]
  refine ⟨F, b, 2 * a * (n + 1), fun _ ↦ rfl, ?_, ?_, ?_⟩
  · intro x
    apply le_of_mul_le_mul_left _ (show 0 < 2 * a by positivity)
    rw [he]
    linarith only [(hC x).1, hR x, hs.positive.gradientSq_nonneg f x]
  · intro x
    rw [← hs.positive.gradientPair_self, hpair, hs.positive.gradientPair_comm f,
      hpair, hs.positive.gradientPair_self, he]
    linarith only [(hC x).1, hR x, ha]
  intro x
  have hd' : deriv g = fun _ ↦ 1 := funext fun t ↦ (hd t).deriv
  rw [hs.positive.driftLaplacian_comp f f F hg rfl, hd', deriv_const, (hC x).2, he]
  ring

end LeanGeometry.Kahler
