module

public import LeanGeometry.Geometry.Kahler.PrimitiveTrace

/-! # Global mixed densities for the base and vertical factors

Using the same closed horizontal form in every chart makes the vertical
weight a continuous global function. No measurable choice of local
frames enters its definition. The derivative of the first trace test
in a horizontal direction is this weight times the flat trace.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix
open scoped ComplexOrder

variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "M(" k ")" => Matrix (Fin k) (Fin k) ℂ

/-- The coefficient of the horizontal form Q in the expansion of the
volume of A plus a scalar multiple of Q, relative to w. -/
@[expose] noncomputable def horizontalMixedDensity (w Q A : ↥(closedForms n X))
    (S : Finset (Fin n)) (x : X) : ℝ :=
  (n.choose S.card : ℝ) * mixedDensity w (fun i ↦ if i ∈ S then Q else A) x

/-- Only the slots outside S change when scaling the background form. -/
theorem horizontalMixedDensity_smul (w Q A : ↥(closedForms n X))
    (S : Finset (Fin n)) (c : ℝ) (x : X) :
    horizontalMixedDensity w Q (c • A) S x =
      c ^ (n - S.card) * horizontalMixedDensity w Q A S x := by
  let F := fun i ↦ if i ∈ S then Q else A
  have he : (fun i ↦ if i ∈ S then Q else c • A) =
      Sᶜ.piecewise (fun i ↦ c • F i) F := by
    funext i
    by_cases hi : i ∈ S <;> simp [hi,F,Finset.piecewise]
  rw [horizontalMixedDensity,horizontalMixedDensity,he,
    (mixedDensity w).map_piecewise_smul (fun _ ↦ c) F Sᶜ]
  simp only [RingHom.id_apply,Finset.prod_const,Finset.card_compl,Fintype.card_fin,
    Pi.smul_apply,smul_eq_mul]
  exact mul_left_comm _ _ _

namespace IsPositiveForm

/-- The horizontal coefficients are continuous and nonnegative for
semidefinite slots. -/
theorem horizontalMixedDensity_nonneg (hw : IsPositiveForm w) (Q A : ↥(closedForms n X))
    (hQ : ∀ (e : Chart n X) z, z ∈ e.val.target → (metricMatrix Q e z).PosSemidef)
    (hA : IsPositiveForm A) (S : Finset (Fin n)) :
    Continuous (horizontalMixedDensity w Q A S) ∧ ∀ x, 0 ≤ horizontalMixedDensity w Q A S x := by
  refine ⟨continuous_const.mul (hw.mixedDensity_continuous _),fun x ↦
    mul_nonneg (Nat.cast_nonneg _) (hw.mixedDensity_nonneg _ ?_ x)⟩
  intro i e z hz
  split
  · exact hQ e z hz
  exact (hA.posDef e hz).posSemidef

/-- The coefficient of full horizontal degree is the determinant of
the vertical block relative to the background volume. -/
theorem horizontalMixedDensity_vertical (hw : IsPositiveForm w)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (T : Finset (Fin n)) (hT : T.card = d)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (J : M(n))
    (Q A : ↥(closedForms n X)) {H : M(d)} {B : Matrix (Fin d) (Fin r) ℂ} {D : M(r)}
    (hQ : (Jᴴ * metricMatrix Q e z * J).submatrix σ.symm σ.symm = fromBlocks 1 0 0 0)
    (hA : (Jᴴ * metricMatrix A e z * J).submatrix σ.symm σ.symm = fromBlocks H B Bᴴ D)
    (hD : D.PosDef) :
    horizontalMixedDensity w Q A T (e.val.symm z) * (Jᴴ * metricMatrix w e z * J).det.re =
      D.det.re := by
  rw [horizontalMixedDensity,mul_assoc,hw.mixedDensity_frame _ e hz J]
  refine Eq.trans ?_ (mixedDet_eq_vertical_det σ hQ hA hD T hT)
  congr 3
  funext i
  split <;> rfl

/-- The trace test has derivative equal to the vertical weight times the
flat base trace. Only the changing slot and Q need be horizontal. -/
theorem deriv_eq_horizontalMixedDensity (hw : IsPositiveForm w)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (hd : 0 < d)
    (S T : Finset (Fin n)) (hS : S.card = d - 1) (hT : T.card = d)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (J : M(n)) (hJ : Function.Injective J.mulVec)
    (Q A R : ↥(closedForms n X)) (hA : IsPositiveForm A) {Z : M(d)}
    (hQ : (Jᴴ * metricMatrix Q e z * J).submatrix σ.symm σ.symm = fromBlocks 1 0 0 0)
    (hR : (Jᴴ * metricMatrix R e z * J).submatrix σ.symm σ.symm = fromBlocks Z 0 0 0) :
    let F := fun i ↦ if i ∈ S then Q else A
    let L := fun i ↦ if i ∈ S then 0 else R
    (n.choose S.card : ℝ) * deriv (fun t : ℝ ↦ mixedDensity w (F + t • L) (e.val.symm z)) 0 =
      horizontalMixedDensity w Q A T (e.val.symm z) * Z.trace.re := by
  intro F L
  let P := (Jᴴ * metricMatrix A e z * J).submatrix σ.symm σ.symm
  have hp : P.PosDef := ((hA.posDef e hz).conjTranspose_mul_mul_same hJ).submatrix σ.symm.injective
  have hD : P.toBlocks₂₂.PosDef := hp.submatrix Sum.inr_injective
  have hB : P.toBlocks₁₂ᴴ = P.toBlocks₂₁ :=
    Matrix.ext fun i j ↦ hp.isHermitian.apply (.inr i) (.inl j)
  have he : P = fromBlocks P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₁₂ᴴ P.toBlocks₂₂ := by
    rw [hB,P.fromBlocks_toBlocks]
  have hw' := (hw.posDef e hz).conjTranspose_mul_mul_same hJ
  apply mul_right_cancel₀ (Complex.pos_iff.mp hw'.det_pos).1.ne'
  unfold F L
  rw [hw.deriv_mixedDensity_schur σ hd S hS e hz J Q A R hQ he hR hD,
    mul_right_comm,hw.horizontalMixedDensity_vertical σ T hT e hz J Q A hQ he hD]

end IsPositiveForm
end LeanGeometry.Kahler
