module

import LeanGeometry.Bridges.Kahler.AffineProjectionShell
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Set Topology
open scoped ContDiff

variable {X Y R : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CommRing R] [Algebra ℂ R] {j : X → Y} {d n : ℕ} {p : Y → Fin d → ℂ}

example (hj : IsEmbedding j) (χ : Y → R →ₐ[ℂ] ℂ)
    (hsmooth : range j = {y | (⟨RingHom.ker (χ y).toRingHom, RingHom.ker_isPrime _⟩ :
      PrimeSpectrum R) ∈ Algebra.smoothLocus ℂ R})
    (p₀ : Fin d → R) (hgen : Algebra.adjoin ℂ (range p₀) = ⊤)
    (hcoord : ∀ y i, p y i = χ y (p₀ i)) (hp : Continuous p) :
    IsOpenEmbedding j :=
  isOpenEmbedding_of_smoothLocus hj χ hsmooth p₀ hgen hcoord hp

variable [IsDomain R] [IsIntegrallyClosed R] [Algebra.FiniteType ℂ R]

example [T2Space Y] [ChartedSpace (Fin (n + 1) → ℂ) X]
    (hj : IsEmbedding j) {F : Y → ℝ} (hF : IsProperMap F)
    (hdim : ringKrullDim R = ↑(n + 1 : ℕ)) (χ : Y → R →ₐ[ℂ] ℂ)
    (hsmooth : range j = {y | (⟨RingHom.ker (χ y).toRingHom, RingHom.ker_isPrime _⟩ :
      PrimeSpectrum R) ∈ Algebra.smoothLocus ℂ R})
    (p₀ : Fin d → R) (hgen : Algebra.adjoin ℂ (range p₀) = ⊤)
    (hcoord : ∀ y i, p y i = χ y (p₀ i)) (hp : IsEmbedding p)
    (hchart : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((p ∘ j) ∘ e.val.symm) z)
    (u : Fin n → R) (y : Y) :
    ∃ (v : Y → Fin n → ℂ) (t : ℝ), 0 < t ∧ ∀ r : Fin n → Fin 3,
      HasProjectionShell p j y
        (fun z i ↦ v z i + ((t : ℂ) * ![1,-1,0] (r i)) * χ z (u i)) :=
  exists_affine_projection_shells hj hF hdim χ hsmooth p₀ hgen hcoord hp hchart u y

assert_no_sorry LeanGeometry.Kahler.isOpenEmbedding_of_smoothLocus
assert_no_sorry LeanGeometry.Kahler.exists_affine_projection_shells
