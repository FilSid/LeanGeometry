module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-! # Even and odd arrays with a weighted cyclic action -/

public section
namespace LeanGeometry.CyclicClifford

/-- The even-cardinality subsets indexing the even exterior degrees. -/
abbrev EvenMask (k : ℕ) := {s : Finset (Fin k) // Even s.card}

/-- The odd-cardinality subsets indexing the odd exterior degrees. -/
abbrev OddMask (k : ℕ) := {s : Finset (Fin k) // Odd s.card}

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Apply the same continuous linear map to every coordinate. -/
def arrayMap (T : E →L[ℂ] F) (ι : Type*) : (ι → E) →L[ℂ] (ι → F) :=
  ContinuousLinearMap.piMap fun _ : ι ↦ T

@[simp] theorem arrayMap_apply (T : E →L[ℂ] F) (ι : Type*) (u : ι → E) (s : ι) :
    arrayMap T ι u s = T (u s) := by rfl

/-- Act by `U` on each coordinate, with the inverse character to the power of its degree. -/
noncomputable def weightedAction (χ : ℂˣ) (U : E →L[ℂ] E) (ι : Type*) (card : ι → ℕ) :
    (ι → E) →L[ℂ] (ι → E) :=
  ContinuousLinearMap.piMap fun s ↦ ((↑(χ⁻¹) : ℂ) ^ card s) • U

@[simp] theorem weightedAction_apply (χ : ℂˣ) (U : E →L[ℂ] E) (ι : Type*)
    (card : ι → ℕ) (u : ι → E) (s : ι) :
    weightedAction χ U ι card u s = ((↑(χ⁻¹) : ℂ) ^ card s) • U (u s) := by rfl

end LeanGeometry.CyclicClifford
