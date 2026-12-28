module

import LeanGeometry.Geometry.Kahler.PrimitiveCover
import Mathlib.Util.AssertNoSorry

/-! # Patching almost everywhere estimates on open inverse images -/

open LeanGeometry.Kahler
open KAWA MeasureTheory Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)

example (U : Opens X) {P : X → Prop}
    (h : ∀ x : U, ∀ᵐ y ∂volume.restrict (potentialDomain (achart V x) ⊤),
      P ((euclideanChart (achart V x)).symm y).val)
    (e : Chart n X) :
    ∀ᵐ y ∂volume.restrict (potentialDomain e U), P ((euclideanChart e).symm y) :=
  ae_potentialDomain_of_open U h e

assert_no_sorry LeanGeometry.Kahler.ae_potentialDomain_of_open

example {ι : Type*} (U : ι → Opens X) {P : X → Prop}
    (hcover : ∀ e : Chart n X, ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
      ∃ i, (euclideanChart e).symm y ∈ U i)
    (h : ∀ i (x : U i), ∀ᵐ y ∂volume.restrict (potentialDomain (achart V x) ⊤),
      P ((euclideanChart (achart V x)).symm y).val)
    (e : Chart n X) :
    ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤), P ((euclideanChart e).symm y) :=
  ae_potentialDomain_of_open_cover U hcover h e

assert_no_sorry LeanGeometry.Kahler.ae_potentialDomain_of_open_cover
