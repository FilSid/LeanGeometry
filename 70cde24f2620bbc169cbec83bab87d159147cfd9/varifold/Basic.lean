module
import LeanGeometry.Compat.Varifold.Basic
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Compat LeanGeometry.GMT.Varifold MeasureTheory Set
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {m : ℕ} {U : Set E} {V : Measure (E × OpenGA.Grassmannian E m)}

-- Arbitrary ambient measurable sets and unchanged rank, position and projection.
example : Measurable fun p : E × OpenGA.Grassmannian E m ↦
    (p.1, p.2.plane.starProjection) :=
  measurable_position_projection

example (S : Set (E × (E →L[ℝ] E))) (hS : MeasurableSet S) :
    toPaperLib V S = V {p | (p.1, p.2.plane.starProjection) ∈ S} :=
  Measure.map_apply measurable_position_projection hS

example {A : Set E} (hA : MeasurableSet A) :
    toPaperLib V (A ×ˢ projectionGrassmannian E m) = V (Prod.fst ⁻¹' A) :=
  (toPaperLib_apply V hA).trans (weight_apply V hA)

example : ((toPaperLib V).restrict (univ ×ˢ projectionGrassmannian E m)).map Prod.fst =
    V.map Prod.fst := toPaperLib_weight V

example [OpensMeasurableSpace E] (hV : IsOn U V) :
    IsOpen U ∧ toPaperLib V (U ×ˢ projectionGrassmannian E m)ᶜ = 0 ∧
    ∀ K : Set E, IsCompact K → K ⊆ U →
      toPaperLib V (K ×ˢ projectionGrassmannian E m) < ⊤ :=
  toPaperLib_varifold hV

-- The transport on atoms must retain both pieces of data, even before IsOn.
example (x : E) (P : OpenGA.Grassmannian E m) :
    toPaperLib (Measure.dirac (x, P)) = Measure.dirac (x, P.plane.starProjection) ∧
    varifoldWeight m (toPaperLib (Measure.dirac (x, P))) = Measure.dirac x := by
  refine ⟨Measure.map_dirac' measurable_position_projection _, ?_⟩
  rw [toPaperLib_weight, weight, Measure.map_dirac' measurable_fst]

-- An operator of another trace cannot contribute any mass to the target weight.
example (k : ℕ) (hk : k ≠ m) : varifoldWeight k (toPaperLib V) = 0 := by
  ext A hA
  rw [varifoldWeight_apply _ hA, toPaperLib, Measure.map_apply measurable_position_projection
    (hA.prod measurableSet_projectionGrassmannian)]
  have hnone : (fun p : E × OpenGA.Grassmannian E m ↦ (p.1, p.2.projection)) ⁻¹'
      (A ×ˢ projectionGrassmannian E k) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    exact hk (Nat.cast_injective (R := ℝ)
      ((trace_of_mem_projectionGrassmannian hp.2).symm.trans p.2.trace_projection))
  simp [hnone]

assert_no_sorry LeanGeometry.Compat.toPaperLib
assert_no_sorry LeanGeometry.Compat.measurable_position_projection
assert_no_sorry LeanGeometry.Compat.toPaperLib_apply
assert_no_sorry LeanGeometry.Compat.toPaperLib_weight
assert_no_sorry LeanGeometry.Compat.toPaperLib_varifold
#print axioms LeanGeometry.Compat.toPaperLib
#print axioms LeanGeometry.Compat.measurable_position_projection
#print axioms LeanGeometry.Compat.toPaperLib_apply
#print axioms LeanGeometry.Compat.toPaperLib_weight
#print axioms LeanGeometry.Compat.toPaperLib_varifold
