module

import LeanGeometry.Geometry.Kahler.HorizontalLeafHomothety
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix Real Set
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (b : ↥(closedForms n X))
    {F : X → X} (hF : Continuous F) {d : ℕ} {L : (Fin d → ℂ) → X} (hc : Continuous L)
    {r : ℝ} (heq : ∀ y, F (L y) = L (r • y))
    (e q : Chart n X) {z : Fin d → ℂ} (hz : L z ∈ e.val.source)
    (hq : L (r • z) ∈ q.val.source)
    (heL : DifferentiableAt ℂ (e.val ∘ L) z)
    (hqL : DifferentiableAt ℂ (q.val ∘ L) (r • z))
    (hd : DifferentiableAt ℂ (q.val ∘ F ∘ e.val.symm) (e.val (L z)))
    (u v : Fin d → ℂ) :
    pullbackPairing b F e (e.val (L z)) (fderiv ℂ (e.val ∘ L) z u) (fderiv ℂ (e.val ∘ L) z v) =
      r ^ 2 * b.val q (q.val (L (r • z)))
        ![fderiv ℂ (q.val ∘ L) (r • z) u, fderiv ℂ (q.val ∘ L) (r • z) v] :=
  pullbackPairing_eq_sq_mul_of_equivariant b hF hc heq e q hz hq heL hqL hd u v

example (hw : IsPositiveForm w)
    (p : FunR) (Ψ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn p (fun t ↦ Ψ t x) univ)
    (hscl : ∀ t x, p (Ψ t x) = exp (2 * t) * p x)
    (hd : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Ψ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Ψ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    {d : ℕ} (L : (Fin d → ℂ) → X) (hc : Continuous L)
    (hL : ∀ (e : Chart n X) z, L z ∈ e.val.source → ContDiffAt ℂ ω (e.val ∘ L) z)
    (heq : ∀ t z, Ψ t (L z) = L (exp t • z))
    (e q : Chart n X) (z : Fin d → ℂ)
    (hz : L z ∈ e.val.source) (hq : L 0 ∈ q.val.source)
    (u v : Fin d → ℂ) :
    w.val e (e.val (L z)) ![fderiv ℂ (e.val ∘ L) z u, fderiv ℂ (e.val ∘ L) z v] =
      w.val q (q.val (L 0)) ![fderiv ℂ (q.val ∘ L) 0 u, fderiv ℂ (q.val ∘ L) 0 v] :=
  hw.horizontal_pairing_eq_at_zero p Ψ hγ hscl hd L hc hL heq e q z hz hq u v

assert_no_sorry LeanGeometry.Kahler.pullbackPairing_eq_sq_mul_of_equivariant
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.horizontal_pairing_eq_at_zero
