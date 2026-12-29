module

public import LeanGeometry.Geometry.Kahler.ChernCurvature
import Mathlib.Tactic.Abel

/-!
# Holomorphic covariant derivative of Chern curvature components

The output and the first input are the row and column of an endomorphism.
The second input k contributes the sum, while the barred index l contributes
no connection term in a holomorphic direction.
-/

public section
namespace KAWA
open Matrix Complex
open scoped Matrix.Norms.Elementwise

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- Differentiate a curvature field R with a possibly different connection Γ. -/
@[expose] noncomputable def chernCovDerivative (Γ : Fin n → Mat)
    (R : V → Fin n → Fin n → Mat) (z : V) (a k l : Fin n) : Mat :=
  wirtinger (fun y ↦ R y k l) z (Pi.single a 1) + Γ a * R z k l -
    R z k l * Γ a - ∑ i, Γ a i k • R z i l

/-- The three correction terms on changing the connection. -/
theorem chernCovDerivative_change (Γ B : Fin n → Mat)
    (R : V → Fin n → Fin n → Mat) (z : V) (a k l : Fin n) :
    let D := fun j ↦ Γ j - B j
    chernCovDerivative Γ R z a k l = chernCovDerivative B R z a k l +
      D a * R z k l - R z k l * D a - ∑ i, D a i k • R z i l := by
  intro D
  simp only [D, chernCovDerivative, Matrix.sub_apply, Matrix.sub_mul,
    Matrix.mul_sub, sub_smul, Finset.sum_sub_distrib]
  abel

end KAWA
