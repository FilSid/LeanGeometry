module

import LeanGeometry.Geometry.Kahler.SmoothAction
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open Set Topology

variable {R G : Type*} [CommRing R] [Algebra ℂ R] [Group G]

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

example (P : Flow ℂ Y) {j : X → Y} (hj : IsEmbedding j)
    (χ : Y → R →ₐ[ℂ] ℂ) (hsmooth : range j = {y |
      (⟨RingHom.ker (χ y).toRingHom, RingHom.ker_isPrime _⟩ : PrimeSpectrum R) ∈
        Algebra.smoothLocus ℂ R})
    {A : G →* (R →ₐ[ℂ] R)} {δ : ℂ → G} (hact : ∀ y t a, χ (P t y) a = χ y (A (δ t) a)) :
    ∃! Q : Flow ℂ X, ∀ t x, j (Q t x) = P t (j x) := by
  exact existsUnique_smooth_action P hj χ hsmooth hact

assert_no_sorry LeanGeometry.Kahler.existsUnique_smooth_action
