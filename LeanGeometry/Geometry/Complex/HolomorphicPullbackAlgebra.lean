module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Pullbacks of entire holomorphic functions -/

public section
namespace LeanGeometry

open scoped ContDiff

variable {X Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- The subalgebra of scalar functions on `X` obtained by pulling back
holomorphic functions defined on all of `Y`. -/
@[expose] noncomputable def holomorphicPullbackAlgebra (Φ : X → Y) : Subalgebra ℂ (X → ℂ) where
  carrier := {f | ∃ F : Y → ℂ, ContDiff ℂ ω F ∧ ∀ z, F (Φ z) = f z}
  algebraMap_mem' c := ⟨fun _ ↦ c, contDiff_const, fun _ ↦ rfl⟩
  add_mem' := by
    rintro f g ⟨F, hF, hf⟩ ⟨G, hG, hg⟩
    exact ⟨fun y ↦ F y + G y, hF.add hG, fun z ↦ congrArg₂ (· + ·) (hf z) (hg z)⟩
  mul_mem' := by
    rintro f g ⟨F, hF, hf⟩ ⟨G, hG, hg⟩
    exact ⟨fun y ↦ F y * G y, hF.mul hG, fun z ↦ congrArg₂ (· * ·) (hf z) (hg z)⟩

theorem mem_holomorphicPullbackAlgebra_iff (Φ : X → Y) (f : X → ℂ) :
    f ∈ holomorphicPullbackAlgebra Φ ↔
      ∃ F : Y → ℂ, ContDiff ℂ ω F ∧ ∀ z, F (Φ z) = f z :=
  Iff.rfl

end LeanGeometry
