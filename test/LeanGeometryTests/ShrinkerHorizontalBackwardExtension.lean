module

import LeanGeometry.Geometry.Kahler.HorizontalBackwardExtension
import Mathlib.Util.AssertNoSorry

/-! Local parallel extensions on a simply connected base give global ones. -/

open LeanGeometry.Kahler
open KAWA Filter Set Matrix
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

example [SimplyConnectedSpace X]
    (hw : IsPositiveForm w) (P : X → M) {d : ℕ}
    (hi : ∀ x, P x ^ 2 = P x) (ht : ∀ x, (P x).trace = (d : ℂ))
    (hl : ∀ x, ∃ U : Set X, IsOpen U ∧ IsPreconnected U ∧ x ∈ U ∧
      ∀ v : E, P x *ᵥ S v = S v → ∃ W : X → E, W x = v ∧
        ∀ y ∈ U, P y *ᵥ S (W y) = S (W y) ∧ IsParallelAt w W y)
    (x₀ : X) (v₀ : E) (hv : P x₀ *ᵥ S v₀ = S v₀) :
    ∃ W : X → E, W x₀ = v₀ ∧
      ∀ y, P y *ᵥ S (W y) = S (W y) ∧ IsParallelAt w W y :=
  hw.exists_global_parallel_of_local P hi ht hl x₀ v₀ hv

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_global_parallel_of_local
