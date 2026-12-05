module

public import LeanGeometry.Ilmanen1995.CompactSurfaceGenus

/-! # Euler and component counts of an empty material surface -/

namespace LeanGeometry.Ilmanen1995

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Set
open scoped ContDiff

universe u

/-- The empty material carrier has vanishing singular Euler characteristic. -/
public theorem materialEulerCharacteristic_of_isEmpty (X : Type u)
    [TopologicalSpace X] [IsEmpty X] : materialEulerCharacteristic X = 0 := by
  let k := ULift.{u} (ZMod 2)
  let R := ModuleCat.of k k
  let Z := TopCat.of X
  let : IsEmpty Z := inferInstanceAs (IsEmpty X)
  let : TotallyDisconnectedSpace Z :=
    ⟨fun _ _ _ x ↦ isEmptyElim x⟩
  let G (i : ℕ) := ((singularHomologyFunctor (ModuleCat.{u} k) i).obj R).obj Z
  have hG (i : ℕ) : IsZero (G i) := by
    by_cases hi : i = 0
    · subst i
      have hInitial : IsInitial (∐ fun _ : Z ↦ R) :=
        IsInitial.ofUniqueHom (fun _ ↦ 0) fun _ _ ↦
          Sigma.hom_ext _ _ fun z ↦ isEmptyElim z
      exact hInitial.isZero.of_iso
        (singularHomologyFunctorZeroOfTotallyDisconnectedSpace (ModuleCat.{u} k) R Z)
    · exact isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{u} k) i R Z hi
  change GradedObject.eulerChar (ComplexShape.down ℕ) G = 0
  unfold GradedObject.eulerChar
  apply finsum_eq_zero_of_forall_eq_zero
  intro i
  let : Subsingleton (G i) := ModuleCat.subsingleton_of_isZero (hG i)
  rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

/-- No connected component of an empty carrier can meet a given subset. -/
public theorem componentImage_ncard_of_isEmpty {X : Type*} [TopologicalSpace X] [IsEmpty X]
    (U : Set X) : (ConnectedComponents.mk '' U).ncard = 0 := by
  have hU : U = ∅ := eq_empty_iff_forall_notMem.mpr fun x ↦ isEmptyElim x
  simp [hU]

/-- Every compact subsurface of an empty carrier has zero capped Euler defect. -/
public theorem materialTwiceCappedGenus_of_isEmpty {M : Type u} [TopologicalSpace M]
    [ChartedSpace (ℝ × ℝ) M] [IsEmpty M] (n : ℕ∞ω) (U : Set M) :
    materialTwiceCappedGenus n U = 0 := by
  apply le_antisymm ?_ zero_le
  unfold materialTwiceCappedGenus
  apply iSup_le
  intro P
  let : IsEmpty P.val.carrier := ⟨fun p ↦ isEmptyElim p.val⟩
  let : IsEmpty P.val.boundary := ⟨fun p ↦ isEmptyElim p.val⟩
  let : IsEmpty (ConnectedComponents P.val.carrier) := Quotient.instIsEmpty
  let : IsEmpty (ConnectedComponents P.val.boundary) := Quotient.instIsEmpty
  simp [CompactSmoothSubsurface.twiceEulerDefect, materialEulerCharacteristic_of_isEmpty]

end LeanGeometry.Ilmanen1995
