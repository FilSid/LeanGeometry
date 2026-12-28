module

import LeanGeometry.Bridges.Kahler.AffineClosed
import Mathlib.Util.AssertNoSorry

/-! # Compactly supported scalar tests on the full affine variety -/

open LeanGeometry.Kahler Set Topology

variable {Y : Type*} [TopologicalSpace Y] {R : Type*} [CommRing R] [Algebra ℂ R]
    {d : ℕ}

example (p₀ : Fin d → R) (hgen : Algebra.adjoin ℂ (range p₀) = ⊤)
    (χ : Y → R →ₐ[ℂ] ℂ) (hsurj : Function.Surjective χ)
    {p : Y → Fin d → ℂ} (hcoord : ∀ y k, p y k = χ y (p₀ k)) (hp : IsEmbedding p)
    {η : (Fin d → ℂ) → ℝ} (hη : HasCompactSupport η) :
    IsClosedEmbedding p ∧ HasCompactSupport (η ∘ p) :=
  ⟨isClosedEmbedding_of_affine p₀ hgen χ hsurj hcoord hp,
    isCompact_tsupport_comp_affine p₀ hgen χ hsurj hcoord hp hη⟩

assert_no_sorry LeanGeometry.Kahler.isClosedEmbedding_of_affine
assert_no_sorry LeanGeometry.Kahler.isCompact_tsupport_comp_affine
