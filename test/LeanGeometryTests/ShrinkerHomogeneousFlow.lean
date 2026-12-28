module

import LeanGeometry.Geometry.Kahler.HomogeneousFlow
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open Topology Function
open scoped ContDiff

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

example (Φ : Flow ℝ X) {h : X → ℂ} {c : ℂ}
    (hd : ∀ x, HasDerivAt (fun t ↦ h (Φ t x)) (c * h x) 0) (x : X) (t : ℝ) :
    h (Φ t x) = Complex.exp (c * t) * h x := by
  exact eq_cexp_mul_of_hasDerivAt Φ hd x t

assert_no_sorry LeanGeometry.Kahler.eq_cexp_mul_of_hasDerivAt

example {d : ℕ} {π : X → Y}
    (Φ : Flow ℝ X) (hπ : IsQuotientMap π) (p : Y → Fin d → ℂ)
    (hp : Injective p) (c : Fin d → ℂ)
    (hd : ∀ x i, HasDerivAt (fun t ↦ p (π (Φ t x)) i) (c i * p (π x) i) 0) :
    ∃! Ψ : Flow ℝ Y, (∀ t x, π (Φ t x) = Ψ t (π x)) ∧
      (∀ t y i, p (Ψ t y) i = Complex.exp (c i * t) * p y i) ∧
      ∀ t y, HasHolomorphicGerm p (Ψ t) y := by
  exact existsUnique_descended_flow_of_homogeneous Φ hπ p hp c hd

assert_no_sorry LeanGeometry.Kahler.existsUnique_descended_flow_of_homogeneous
