module
import LeanGeometry

/-! Run unchanged with the two historical locks. In both environments,
the operations in the migration ledger reduce to the formulas below. -/

open scoped ENNReal NNReal

variable {α : Type*} (A B : Set α)

example : A ∩ B = {x | x ∈ A ∧ x ∈ B} := rfl
example : A ∪ B = {x | x ∈ A ∨ x ∈ B} := rfl
example : symmDiff A B = {x | (x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A)} := rfl
example : (inferInstance : Max (Set α)) =
    @SemilatticeSup.toMax _ (@Lattice.toSemilatticeSup _
      (@ConditionallyCompleteLattice.toLattice _
        (@CompleteLattice.toConditionallyCompleteLattice _
          (@CompleteBooleanAlgebra.toCompleteLattice _
            (@CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra _
              (Set.instCompleteAtomicBooleanAlgebra (α := α))))))) := rfl

example {E : Type*} [NormedAddCommGroup E] (x : E) :
    ‖x‖ₑ = (‖x‖₊ : ℝ≥0∞) := rfl
