module

public import LeanGeometry.Bridges.Kahler.ComplexFrame
public import LeanGeometry.Bridges.Kahler.FiniteLinearIntegral
import LeanGeometry.Bridges.Kahler.ComplexTopForm

/-! # Jacobian of a tangential test under the induced linear action -/

public section
namespace LeanGeometry.Kahler

variable {m : ℕ} {H : Type*} [Group H]

local notation "E" => (Fin (m + 1) → ℂ)
local notation "V" => (Fin m → ℂ)

variable (ρ : ContRepresentation ℂ H (Fin (m + 1) → ℂ)) (τ : ContRepresentation ℂ H (Fin m → ℂ))
    {D : Submodule ℂ (Fin (m + 1) → ℂ)} (B : D ≃L[ℂ] (Fin m → ℂ))
    (T : (Fin (m + 1) → ℂ) → (Fin (m + 1) → ℂ) [⋀^Fin (m + m)]→L[ℝ] ℂ)

/-- In equivariant coordinates on the hyperplane, the restriction of an invariant
form of top tangential degree transforms by the absolute real Jacobian. -/
theorem tangentForm_eq_abs_det_smul
    (he : ∀ g z, (B.symm (τ g z) : E) = ρ g (B.symm z : E))
    (hT : ∀ g z, T z = (T (ρ g z)).compContinuousLinearMap ((ρ g).restrictScalars ℝ))
    (g : H) (p : V) :
    T (B.symm p : E) (fun i ↦ (B.symm (complexFrame m i) : E)) =
      |((τ g).restrictScalars ℝ).det| •
        T (B.symm (τ g p) : E) (fun i ↦ (B.symm (complexFrame m i) : E)) := by
  let L : V ≃L[ℂ] V := ContinuousLinearEquiv.equivOfInverse (τ g) (τ g⁻¹)
    (fun z ↦ by simpa only [inv_inv] using ContRepresentation.apply_inv_apply ℂ V τ g⁻¹ z)
    (ContRepresentation.apply_inv_apply ℂ V τ g)
  let I : V →L[ℝ] E := (D.subtypeL.comp B.symm.toContinuousLinearMap).restrictScalars ℝ
  have hf : ((ρ g).restrictScalars ℝ) ∘ (fun i ↦ (B.symm (complexFrame m i) : E)) =
      I ∘ (L ∘ complexFrame m) := funext fun i ↦ (he g (complexFrame m i)).symm
  rw [hT g (B.symm p : E), ← he g p, ContinuousAlternatingMap.compContinuousLinearMap_apply, hf]
  exact topForm_comp_complexLinearEquiv rfl
    ((T (B.symm (τ g p) : E)).compContinuousLinearMap I) L (complexFrame m)

end LeanGeometry.Kahler
