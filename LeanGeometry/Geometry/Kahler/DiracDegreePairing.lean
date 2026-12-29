module

public import LeanGeometry.Geometry.Kahler.DiracPairing

/-! # Exterior degree and its Hermitian pairing

A multiplier depending only on exterior degree commutes with the entire
exterior representation. In particular the number operator is intrinsic
and defines the degree term in the weighted Bochner formula.
-/

public section
namespace LeanGeometry
open KAWA Matrix Exterior
open scoped ContDiff Manifold

variable {n : ℕ}

/-- The exterior action preserves every homogeneous degree. -/
theorem Exterior.diagonal_card_mul_lift (g : ℕ → ℂ) (A : M n) :
    diagonal (fun I : Finset (Fin n) ↦ g I.card) * lift A =
      lift A * diagonal (fun I : Finset (Fin n) ↦ g I.card) := by
  refine Matrix.ext fun I J ↦ ?_
  rw [diagonal_mul, mul_diagonal]
  by_cases h : I.card = J.card
  · rw [h, mul_comm]
  · rw [lift_apply_of_card_ne A h, mul_zero, zero_mul]

namespace Kahler.PolySection
noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)} {hw : IsPositiveForm w} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}

local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯

/-- The operator multiplying the degree k component by g k. -/
@[expose] def degreeMultiplier (hw : IsPositiveForm w) (f : FunR) (g : ℕ → ℂ) :
    PolySection hw f →ₗ[ℂ] PolySection hw f where
  toFun u := ofCoeff hw f
    (fun e z ↦ diagonal (fun I : Finset (Fin n) ↦ g I.card) *ᵥ u.coeff e z) (by
      refine ⟨fun e z hz ↦ ?_, fun e z hz ↦ ?_, fun e q z hz hx ↦ ?_⟩
      · simp only [u.coeff_mem.1 e z hz, mulVec_zero]
      · let D := diagonal (fun I : Finset (Fin n) ↦ g I.card)
        exact (D.mulVecLin.toContinuousLinearMap.restrictScalars ℝ).contDiff.contDiffAt.comp z
          (u.smooth e hz)
      · simp only [u.change e q hz hx, mulVec_mulVec, diagonal_card_mul_lift])
  map_add' u v := by
    refine ext fun e z _ ↦ ?_
    simp only [coeff_ofCoeff, coeff_add, Pi.add_apply, mulVec_add]
  map_smul' c u := by
    refine ext fun e z _ ↦ ?_
    simp only [RingHom.id_apply, coeff_ofCoeff, coeff_smul, Pi.smul_apply, mulVec_smul]

theorem degreeMultiplier_coeff (g : ℕ → ℂ) (u : PolySection hw f) (e : Chart n X) (z : V) :
    (degreeMultiplier hw f g u).coeff e z =
      diagonal (fun I : Finset (Fin n) ↦ g I.card) *ᵥ u.coeff e z := rfl

/-- The pointwise Hermitian pairing with the exterior number operator. -/
@[expose] def degreePair (u v : PolySection hw f) : X → ℂ :=
  u.pair (degreeMultiplier hw f (fun k ↦ (k : ℂ)) v)

theorem degreePair_chart (u v : PolySection hw f) (e : Chart n X) {z : V}
    (hz : z ∈ e.val.target) :
    u.degreePair v (e.val.symm z) =
      star (u.coeff e z) ⬝ᵥ lift (metricMatrix w e z) *ᵥ
        (diagonal (fun I : Finset (Fin n) ↦ (I.card : ℂ)) *ᵥ v.coeff e z) :=
  u.pair_chart _ e hz

theorem degreePair_continuous (u v : PolySection hw f) : Continuous (u.degreePair v) :=
  u.pair_continuous _

theorem degreePair_add_left (u v t : PolySection hw f) (x : X) :
    (u + v).degreePair t x = u.degreePair t x + v.degreePair t x :=
  pair_add_left u v _ x

end
end Kahler.PolySection
end LeanGeometry
