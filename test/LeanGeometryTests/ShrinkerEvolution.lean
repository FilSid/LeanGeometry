module

import LeanGeometry.Geometry.Kahler.ShrinkerEvolution
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Real
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
  {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯} {c : ℝ}

-- Definition 2.1 uses scale one. The additive normalization is arbitrary.
example (hw : IsPositiveForm w) (heq : hw.ricci + ddC n X f = w)
    (Φ : Flow ℝ X) (hd : ∀ x t, HasDerivAt (fun s ↦ f (Φ s x)) (2 * f (Φ t x) - c) t)
    (b : ℝ → ↥(closedForms n X)) (h₀ : b 0 = w) (hb : ∀ t, IsPositiveForm (b t))
    (hevol : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : Fin n → ℂ, ∀ t,
      HasDerivAt (fun s ↦ (b s).val e z ![v, Complex.I • v])
        (2 * localDDC (f ∘ Φ t ∘ e.val.symm) z ![v, Complex.I • v]) t)
    (e : Chart n X) {z : Fin n → ℂ} (hz : z ∈ e.val.target) (v : Fin n → ℂ) :
    (∀ t, (b t).val e z ![v, Complex.I • v] = hw.ricci.val e z ![v, Complex.I • v] +
      exp (2 * t) * (ddC n X f).val e z ![v, Complex.I • v]) ∧
      0 ≤ hw.ricci.val e z ![v, Complex.I • v] := by
  simpa only [mul_one, one_mul] using
    hw.ricci_nonneg_of_flow (f := f) (c := c) (a := 1) one_pos
      (by rwa [one_smul]) Φ (by simpa only [mul_one] using hd) b h₀ hb hevol e hz v

assert_no_sorry LeanGeometry.Kahler.localDDC_flow_eq_smul
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.ricci_nonneg_of_pairing
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.ricci_nonneg_of_flow
