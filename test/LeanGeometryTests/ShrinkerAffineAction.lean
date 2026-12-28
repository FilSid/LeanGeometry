module

import LeanGeometry.Geometry.Kahler.AffineAction
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Set Topology Filter
open scoped ContDiff

variable {R G : Type*} [CommRing R] [Algebra ℂ R] [CommGroup G]
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {d n : ℕ} [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)

example {j : X → Y} (hj : IsEmbedding j)
    (χ : Y → R →ₐ[ℂ] ℂ) (hsurj : Function.Surjective χ)
    (hsmooth : range j = {y |
      (⟨RingHom.ker (χ y).toRingHom, RingHom.ker_isPrime _⟩ : PrimeSpectrum R) ∈
        Algebra.smoothLocus ℂ R})
    (p₀ : Fin d → R) (hgen : Algebra.adjoin ℂ (range p₀) = ⊤)
    {p : Y → Fin d → ℂ} (hcoord : ∀ y k, p y k = χ y (p₀ k))
    (hp : IsEmbedding p)
    (hchart : ∀ (e : Chart n X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((p ∘ j) ∘ e.val.symm) z)
    (hlift : ∀ (e : Chart n X) x, x ∈ e.val.source →
      ∃ l : (Fin d → ℂ) → V, ContDiffAt ℂ ω l (p (j x)) ∧ (l ∘ p ∘ j) =ᶠ[𝓝 x] e.val)
    (A : G →* (R →ₐ[ℂ] R)) (δ : ℂ → G) (hzero : δ 0 = 1)
    (hadd : ∀ t s, δ (t+s) = δ t * δ s)
    (ho : ∀ a : R, ∃ (S : Finset (G →* ℂ)) (u : (G →* ℂ) → R),
      (∀ g, A g a = ∑ ξ ∈ S, ξ g • u ξ) ∧
      ∀ ξ ∈ S, ∃ r : ℝ, ∀ t, ξ (δ t) = Complex.exp (r * t)) :
    ∃ (P : Flow ℂ Y) (Q : Flow ℂ X),
      (∀ y t a, χ (P t y) a = χ y (A (δ t) a)) ∧
      (∀ t x, j (Q t x) = P t (j x)) ∧
      ∀ (t : ℂ) (e g : Chart n X) z, z ∈ e.val.target →
        Q t (e.val.symm z) ∈ g.val.source →
        ContDiffAt ℂ ω (fun u : ℂ × V ↦ g.val (Q u.1 (e.val.symm u.2))) (t,z) := by
  exact exists_affine_action hj χ hsurj hsmooth p₀ hgen hcoord hp hchart hlift A δ hzero hadd ho

assert_no_sorry LeanGeometry.Kahler.exists_affine_action
