module

import LeanGeometry.Analysis.PDE.HolderTrace
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.holderGraph
open Filter Matrix
open scoped Topology ENNReal

variable {P Q X : Type*} {a b : Q → P} {d : Q → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} [TopologicalSpace ι] {π : P → X}
local notation "G" => (holderGraph a b d)
local notation "H" => (holderGraph (π ∘ a) (π ∘ b) d)

assert_no_sorry LeanGeometry.holderGraph.exists_continuous_descent
assert_no_sorry LeanGeometry.holderGraph.exists_continuous_trace

example (hπ : Function.Surjective π)
    (D : ι → E →L[ℝ] ↥G) (hd : Continuous D)
    (hc : ∀ i u p q, π p = π q → (D i u).val.1 p = (D i u).val.1 q) :
    ∃ L : ι → E →L[ℝ] ↥H, Continuous L ∧
      ∀ i u p, (L i u).val.1 (π p) = (D i u).val.1 p :=
  exists_continuous_descent hπ D hd hc

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ

example (A : ι → P → M) (B : E → P → M)
    (hr : ∀ i j, ∃ R : ι → ↥G, Continuous R ∧
      ∀ t p, (R t).val.1 p = (A t p i j).re)
    (hi : ∀ i j, ∃ I : ι → ↥G, Continuous I ∧
      ∀ t p, (I t).val.1 p = (A t p i j).im)
    (hb : ∀ i j, ∃ L R : E →L[ℝ] ↥G, ∀ u p,
      (L u).val.1 p = (B u p i j).re ∧ (R u).val.1 p = (B u p i j).im) :
    ∃ T : ι → E →L[ℝ] ↥G, Continuous T ∧
      ∀ t u p, (T t u).val.1 p = (A t p * B u p).trace.re :=
  exists_continuous_trace A B hr hi hb

-- The coefficients do not have to agree on overlaps.
example (hπ : Function.Surjective π) (A : ι → P → M) (B : E → P → M)
    (hr : ∀ i j, ∃ R : ι → ↥G, Continuous R ∧
      ∀ t p, (R t).val.1 p = (A t p i j).re)
    (hi : ∀ i j, ∃ I : ι → ↥G, Continuous I ∧
      ∀ t p, (I t).val.1 p = (A t p i j).im)
    (hb : ∀ i j, ∃ L R : E →L[ℝ] ↥G, ∀ u p,
      (L u).val.1 p = (B u p i j).re ∧ (R u).val.1 p = (B u p i j).im)
    (he : ∀ t u p q, π p = π q → (A t p * B u p).trace.re = (A t q * B u q).trace.re) :
    ∃ T : ι → E →L[ℝ] ↥H, Continuous T ∧
      ∀ t u p, (T t u).val.1 (π p) = (A t p * B u p).trace.re := by
  obtain ⟨D,hd,hD⟩ := exists_continuous_trace A B hr hi hb
  obtain ⟨T,ht,hT⟩ := exists_continuous_descent hπ D hd
    (fun i u p q h ↦ by rw [hD,hD,he i u p q h])
  exact ⟨T,ht,fun i u p ↦ (hT i u p).trans (hD i u p)⟩

end LeanGeometry.holderGraph
