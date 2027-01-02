module

import LeanGeometry.Ilmanen1995.AtlasLongSlice
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenAtlasLongSlice

open LeanGeometry.Ilmanen1995 LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas
open Function Set
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "basis" => Module.Basis.finTwoProd ℝ

assert_no_sorry exists_arc_turns
assert_no_sorry sphericalArc_turns_of_length
assert_no_sorry EmbeddedShrinkerChartAtlas.exists_long_arc_turns
assert_no_sorry exists_many_ray_hits_of_long_slice

example
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : EmbeddedShrinkerChartAtlas E) {γ : ℝ → A.manifold} {C s a u v K : ℝ} {q : E}
    {U : Set A.manifold} (hγ : ContMDiff IR IP ∞ γ)
    (huv : u ≤ v) (hi : BijOn γ (Ioc u v) U)
    (hv : ∀ t ∈ Ioc u v, deriv (A.immersion ∘ γ) t ≠ 0)
    (hs : 0 < s) (hr : ∀ t, ‖A.immersion (γ t) - q‖ = s)
    (hn : ∀ y ∈ U, A.annularNormalHeight q y ≤ a * s)
    (hC : 0 ≤ C)
    (hcurv : ∀ y ∈ U, let i := A.chosenIdx y
      Real.sqrt (chartSecondFundamentalSq (A.G i) basis (A.sheetChart i y)) ≤ C)
    (hK : 0 ≤ K)
    (hl : K * s < ∫ t in u..v, ‖deriv (A.immersion ∘ γ) t‖)
    (hsmall : let b := 8 * C * (K * s)
      ((a + b)^2 + b^2) * (2 * Real.pi + 1) ≤ 1) :
    ∃ (y₀ : A.manifold) (P : Submodule ℝ E) (e : P ≃ₗᵢ[ℝ] ℂ) (α : ℝ),
      y₀ ∈ U ∧ Pᗮ = TauCeti.normalSubspace IP A.immersion y₀ ∧
      let z := fun y ↦ sliceProjection e (A.immersion y - q)
      ∀ n : ℕ, (n : ℝ) ≤ K / (2 * Real.pi + 1) →
        ↑(n + 1) ≤ {y ∈ U | z y ≠ 0 ∧
          (‖z y‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) = z y}.encard :=
  A.exists_many_ray_hits_of_long_slice hγ huv hi hv hs hr hn hC hcurv hK hl hsmall

end LeanGeometryTests.IlmanenAtlasLongSlice
