module

import LeanGeometry.Geometry.Kahler.PrimitiveChartTransfer
import Mathlib.Util.AssertNoSorry

/-! # Transport of chartwise almost everywhere assertions -/

open LeanGeometry.Kahler
open KAWA MeasureTheory Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X]
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)

example [MeasurableSpace X] [BorelSpace X]
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Zero Y]
    (a : OpenPartialHomeomorph X Y) (ν : Measure Y)
    (ht : ∀ᵐ z ∂ν, z ∈ a.target) (ha : AEMeasurable a.symm ν) (P : X → Prop) :
    (∀ᵐ x ∂ν.map a.symm, P x) ↔ ∀ᵐ z ∂ν, P (a.symm z) :=
  ae_map_symm_iff_of_mem_target a ν ht ha P

assert_no_sorry LeanGeometry.Kahler.ae_map_symm_iff_of_mem_target

example [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {ι : Type*} [Countable ι]
    (U : Opens X) (a : ι → Chart n X)
    (hcover : (U : Set X) ⊆ ⋃ i, (a i).val.source)
    {P : X → Prop}
    (h : ∀ i, ∀ᵐ z ∂volume.restrict (potentialDomain (a i) U),
      P ((euclideanChart (a i)).symm z))
    (e : Chart n X) :
    ∀ᵐ z ∂volume.restrict (potentialDomain e U), P ((euclideanChart e).symm z) :=
  ae_potentialDomain_of_cover U a hcover h e

assert_no_sorry LeanGeometry.Kahler.ae_potentialDomain_of_cover
