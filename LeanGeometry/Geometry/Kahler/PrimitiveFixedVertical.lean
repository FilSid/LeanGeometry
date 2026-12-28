module

public import LeanGeometry.Geometry.Kahler.PrimitiveVertical

/-! # Constancy under a horizontal variation

When all horizontal slots are occupied by the flat base form, a
horizontal change in any of the remaining slots has zero derivative.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix
open scoped ComplexOrder

variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "M(" k ")" => Matrix (Fin k) (Fin k) ℂ

/-- The vertical coefficient is stationary in every horizontal direction. -/
theorem deriv_vertical_eq_zero (hw : IsPositiveForm w)
    (σ : Fin n ≃ Fin d ⊕ Fin r)
    (T : Finset (Fin n)) (hT : T.card = d)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (J : M(n)) (hJ : Function.Injective J.mulVec)
    (Q A R : ↥(closedForms n X)) (hA : IsPositiveForm A) {Z : M(d)}
    (hQ : (Jᴴ * metricMatrix Q e z * J).submatrix σ.symm σ.symm = fromBlocks 1 0 0 0)
    (hR : (Jᴴ * metricMatrix R e z * J).submatrix σ.symm σ.symm = fromBlocks Z 0 0 0) :
    let F := fun i ↦ if i ∈ T then Q else A
    let L := fun i ↦ if i ∈ T then 0 else R
    deriv (fun t : ℝ ↦ mixedDensity w (F + t • L) (e.val.symm z)) 0 = 0 := by
  intro F L
  let P := (Jᴴ * metricMatrix A e z * J).submatrix σ.symm σ.symm
  have hp : P.PosDef := ((hA.posDef e hz).conjTranspose_mul_mul_same hJ).submatrix σ.symm.injective
  have hD : P.toBlocks₂₂.PosDef := hp.submatrix Sum.inr_injective
  have hB : P.toBlocks₁₂ᴴ = P.toBlocks₂₁ :=
    Matrix.ext fun i j ↦ hp.isHermitian.apply (.inr i) (.inl j)
  have he : P = fromBlocks P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₁₂ᴴ P.toBlocks₂₂ := by
    rw [hB,P.fromBlocks_toBlocks]
  have hw' := (hw.posDef e hz).conjTranspose_mul_mul_same hJ
  have hcard : T.card ≤ n := by simpa only [Fintype.card_fin] using T.card_le_univ
  have hc : (n.choose T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hcard).ne'
  have hcst (t : ℝ) : mixedDensity w (F + t • L) (e.val.symm z) =
      mixedDensity w F (e.val.symm z) := by
    have ha : (Jᴴ * metricMatrix (A + t • R) e z * J).submatrix σ.symm σ.symm =
        fromBlocks (P.toBlocks₁₁ + t • Z) P.toBlocks₁₂ P.toBlocks₁₂ᴴ P.toBlocks₂₂ := by
      rw [metricMatrix_add,metricMatrix_smul,Matrix.mul_add,Matrix.add_mul,
        Matrix.mul_smul,Matrix.smul_mul]
      change P + t • (Jᴴ * metricMatrix R e z * J).submatrix σ.symm σ.symm = _
      conv_lhs => lhs; rw [he]
      rw [hR,fromBlocks_smul,fromBlocks_add,smul_zero,smul_zero,smul_zero,add_zero,
        add_zero,add_zero]
    have ht : F + t • L = fun i ↦ if i ∈ T then Q else A + t • R := by
      funext i
      by_cases hi : i ∈ T <;> simp [F,L,hi]
    rw [ht]
    apply mul_left_cancel₀ hc
    apply mul_right_cancel₀ (Complex.pos_iff.mp hw'.det_pos).1.ne'
    exact (hw.horizontalMixedDensity_vertical σ T hT e hz J Q _ hQ ha hD).trans
      (hw.horizontalMixedDensity_vertical σ T hT e hz J Q A hQ he hD).symm
  simp_rw [hcst]
  exact deriv_const _ _

end LeanGeometry.Kahler.IsPositiveForm
