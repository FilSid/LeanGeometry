module

import LeanGeometry.Geometry.Kahler.ProjectionShell
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler Filter Set Topology Metric
open scoped ContDiff

variable {X Y σ : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Finite σ]
    {j : X → Y} {y : Y} {d n : ℕ}

example (hj : IsOpenEmbedding j) {K : Set Y}
    (hK : IsCompact K) (u : σ → ℝ → Y → Fin n → ℂ)
    (hu : ∀ i, Continuous (Function.uncurry (u i)))
    (hsep : ∀ i, ∀ z ∈ K, z ∉ range j → u i 0 z ≠ u i 0 y) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i,
      let C := K ∩ u i t ⁻¹' closedBall (u i t y) r
      C ⊆ range j ∧ IsCompact (j ⁻¹' C) :=
  exists_regular_projection_radius hj hK u hu hsep

variable [T2Space Y] [LocallyCompactSpace Y] {p : Y → Fin d → ℂ}

example (hp : IsEmbedding p) (hj : IsOpenEmbedding j)
    {v : Y → Fin n → ℂ} (hfin : {z | z ∉ range j ∧ v z = v y}.Finite)
    (u : σ → ℝ → Y → Fin n → ℂ) (hu : ∀ i, Continuous (Function.uncurry (u i)))
    (h0 : ∀ i, u i 0 = v) :
    ∃ ζ : (Fin d → ℂ) → ℝ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧
      IsCompact (tsupport (ζ ∘ p)) ∧ (∀ z, ζ z ∈ Icc (0 : ℝ) 1) ∧
      (∀ᶠ z in 𝓝 y, ζ (p z) = 1) ∧ ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i,
        ∃ (ρ : (Fin n → ℂ) → ℝ) (C : Set X),
          ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ (∀ z, ρ z ∈ Icc (0 : ℝ) 1) ∧
          (∀ᶠ z in 𝓝 y, ρ (u i t z) = 1) ∧ IsCompact C ∧
          ∀ x, x ∉ C → ρ (u i t (j x)) ≠ 0 →
            (∀ᶠ z in 𝓝 (j x), ζ (p z) = 1) ∨ (∀ᶠ z in 𝓝 (j x), ζ (p z) = 0) :=
  exists_projection_cutoffs hp hj hfin u hu h0

assert_no_sorry LeanGeometry.Kahler.exists_regular_projection_radius
assert_no_sorry LeanGeometry.Kahler.exists_projection_cutoffs
