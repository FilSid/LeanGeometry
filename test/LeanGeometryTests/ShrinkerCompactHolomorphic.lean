module

import LeanGeometry.Geometry.Kahler.CompactHolomorphic
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler

variable {n m d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "W" => (Fin d → ℂ)

example {f : X → W}
    (hf : ∀ (e : Chart n X) z, z ∈ e.val.target → DifferentiableAt ℂ (f ∘ e.val.symm) z)
    {u : (Fin m → ℂ) → X} {a : Fin m → ℂ} (hc : ContinuousAt u a)
    (hu : ∀ e : Chart n X, u a ∈ e.val.source → DifferentiableAt ℂ (e.val ∘ u) a) :
    DifferentiableAt ℂ (f ∘ u) a :=
  differentiableAt_comp_chart hf hc hu

example [CompactSpace X] [PreconnectedSpace X] {f : X → W}
    (hf : ∀ (e : Chart n X) z, z ∈ e.val.target → DifferentiableAt ℂ (f ∘ e.val.symm) z)
    (x y : X) : f x = f y :=
  eq_of_compact_holomorphic hf x y

assert_no_sorry LeanGeometry.Kahler.differentiableAt_comp_chart
assert_no_sorry LeanGeometry.Kahler.eq_of_compact_holomorphic
