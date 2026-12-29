module

public import LeanGeometry.Geometry.Kahler.DiracDegreePairing
public import LeanGeometry.Geometry.Kahler.DiracScalar
public import LeanGeometry.Geometry.Kahler.DiracBarPairing
public import LeanGeometry.Geometry.Kahler.FiberVarianceEnergy
import LeanGeometry.LinearAlgebra.DiracExteriorPosDef
import LeanGeometry.Analysis.Matrix.CompactHermitianBounds
import Mathlib.Analysis.Matrix.Order

/-! # Comparison with the scalar summand of the exterior metric

The exterior metric commutes with every function of degree. Projecting out
scalars decreases its quadratic form, and counting degree bounds the full
form from below after removal of the scalar contribution.
-/

public section
namespace LeanGeometry
open KAWA Matrix Exterior
open scoped ContDiff Manifold ComplexOrder MatrixOrder Kronecker Topology

variable {n : ℕ}
local notation "W" => (Finset (Fin n) → ℂ)

namespace Exterior

private noncomputable def scalarProj (n : ℕ) : Spin n :=
  diagonal (fun I : Finset (Fin n) ↦ if I.card = 0 then (1 : ℂ) else 0)

private theorem scalarProj_mulVec (v : W) : scalarProj n *ᵥ v = Pi.single ∅ (v ∅) := by
  funext I
  simp only [scalarProj, mulVec_diagonal, Finset.card_eq_zero, Pi.single_apply]
  split
  · subst I
    rw [one_mul]
  · rw [zero_mul]

private theorem lift_mul_scalarProj (A : M n) : lift A * scalarProj n = scalarProj n := by
  refine Matrix.ext fun I J ↦ ?_
  simp only [scalarProj, Matrix.mul_diagonal, diagonal_apply, Finset.card_eq_zero]
  by_cases hJ : J = ∅
  · by_cases hI : I = ∅ <;> simp [hJ, lift_apply_empty, hI]
  · rw [ite_eq_right hJ, mul_zero]
    split
    · next h => rw [h, ite_eq_right hJ]
    · rfl

private theorem lift_mul_degree_posSemidef {G : M n} (hG : G.PosDef)
    (g : ℕ → ℂ) (hg : ∀ k, 0 ≤ g k) :
    (lift G * diagonal (fun I : Finset (Fin n) ↦ g I.card)).PosSemidef := by
  have hd : (diagonal (fun I : Finset (Fin n) ↦ g I.card)).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun _ ↦ hg _
  exact (Commute.mul_nonneg (lift_posDef hG).posSemidef.nonneg hd.nonneg
    (diagonal_card_mul_lift g G).symm).posSemidef

private theorem lift_sub_scalarProj_posSemidef {G : M n} (hG : G.PosDef) :
    (lift G - scalarProj n).PosSemidef := by
  have h : (lift G * (1 - scalarProj n)).PosSemidef := by
    rw [scalarProj, ← Matrix.diagonal_one, Matrix.diagonal_sub]
    refine lift_mul_degree_posSemidef hG (fun k ↦ 1 - if k = 0 then 1 else 0) fun k ↦ ?_
    split <;> simp
  rwa [Matrix.mul_sub, Matrix.mul_one, lift_mul_scalarProj] at h

/-- The squared norm on all degrees is at most the scalar contribution
plus the pairing with the number operator. -/
theorem norm_sq_le_scalar_add_degree {G : M n} (hG : G.PosDef) (v : W) :
    (star v ⬝ᵥ lift G *ᵥ v).re ≤ ‖v ∅‖ ^ 2 +
      (star v ⬝ᵥ lift G *ᵥ (diagonal (fun I : Finset (Fin n) ↦ (I.card : ℂ)) *ᵥ v)).re := by
  let D := diagonal (fun I : Finset (Fin n) ↦ (I.card : ℂ))
  have h : (lift G * (scalarProj n + D - 1)).PosSemidef := by
    unfold D
    rw [scalarProj, ← Matrix.diagonal_one, Matrix.diagonal_add,
      Matrix.diagonal_sub]
    refine lift_mul_degree_posSemidef hG
      (fun k ↦ (if k = 0 then 1 else 0) + (k : ℂ) - 1) fun k ↦ ?_
    cases k with
    | zero => simp
    | succ j => simp [Nat.cast_nonneg]
  rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, lift_mul_scalarProj] at h
  have hp := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg v)).1
  rw [sub_mulVec, add_mulVec, scalarProj_mulVec, dotProduct_sub, dotProduct_add,
    dotProduct_single, Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.sub_re, Complex.add_re, Complex.ofReal_re, sub_nonneg, ← mulVec_mulVec] at hp
  exact hp

private theorem sum_hermitian_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (u : ι → κ → ℂ) :
    0 ≤ (∑ i, star (u i) ⬝ᵥ (B *ᵥ (∑ j, A i j • u j))).re := by
  let v : ι × κ → ℂ := fun p ↦ u p.1 p.2
  have h := (Complex.nonneg_iff.mp ((hA.kronecker hB).dotProduct_mulVec_nonneg v)).1
  simpa only [v, star_dotProduct_kronecker_mulVec, mulVec_sum, mulVec_smul, dotProduct_sum,
    dotProduct_smul, smul_eq_mul] using h

/-- The tensor product of a positive semidefinite form and the exterior
metric dominates the contribution of the scalar block alone. -/
theorem scalar_block_le {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ} {G : M n}
    (hA : A.PosSemidef) (hG : G.PosDef) (u : ι → W) :
    (star (fun i ↦ u i ∅) ⬝ᵥ (A *ᵥ fun i ↦ u i ∅)).re ≤
      (∑ i, star (u i) ⬝ᵥ (lift G *ᵥ (∑ j, A i j • u j))).re := by
  have hp := sum_hermitian_nonneg hA (lift_sub_scalarProj_posSemidef hG) u
  simp only [sub_mulVec, dotProduct_sub, scalarProj_mulVec, dotProduct_single, Pi.star_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, Complex.sub_re,
    sub_nonneg] at hp
  exact hp

end Exterior

namespace Kahler.PolySection

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)} {hw : IsPositiveForm w} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}

local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯

theorem degreeMultiplier_vacuum (hw : IsPositiveForm w) (f : FunR) (g : ℕ → ℂ) :
    degreeMultiplier hw f g (vacuum hw f) = g 0 • vacuum hw f := by
  refine ext fun e z hz ↦ ?_
  rw [degreeMultiplier_coeff, coeff_smul, Pi.smul_apply, Pi.smul_apply, vacuum_coeff hw f e hz]
  funext I
  rw [mulVec_diagonal, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split
  · subst I
    rw [Finset.card_empty]
  · rw [mul_zero, mul_zero]

theorem degreePair_nonneg (u : PolySection hw f) (x : X) : 0 ≤ (u.degreePair u x).re := by
  let e : Chart n X := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have h := u.degreePair_chart u e (e.val.map_source hx)
  rw [e.val.left_inv hx, mulVec_mulVec] at h
  rw [h]
  exact (Complex.nonneg_iff.mp
    ((lift_mul_degree_posSemidef (hw.posDef e (e.val.map_source hx))
      (fun k ↦ (k : ℂ)) Nat.cast_nonneg).dotProduct_mulVec_nonneg _)).1

theorem barPair_nonneg (u : PolySection hw f) (x : X) : 0 ≤ (u.barPair u x).re := by
  let e : Chart n X := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hG := hw.posDef e (e.val.map_source hx)
  exact sum_hermitian_nonneg hG.inv.posSemidef (lift_posDef hG).posSemidef
    (fun i ↦ wirtingerBar (u.coeff e) (e.val x) (Pi.single i 1))

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

/-- Taking the scalar component decreases the antiholomorphic energy density. -/
theorem barEnergy_scalar_le_barPair (u : PolySection hw f) (x : X) :
    hw.barEnergy u.scalar x ≤ (u.barPair u x).re := by
  let e : Chart n X := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  let Y := fun i ↦ wirtingerBar (u.coeff e) (e.val x) (Pi.single i 1)
  have he : u.scalar ∘ e.val.symm =ᶠ[𝓝 (e.val x)] fun y ↦ u.coeff e y ∅ :=
    (e.val.open_target.eventually_mem hz).mono fun y hy ↦ u.scalar_apply e hy
  have hY : barCoeffs (u.scalar ∘ e.val.symm) (e.val x) = fun i ↦ Y i ∅ := by
    funext i
    rw [barCoeffs, wirtingerBar, he.fderiv_eq]
    exact wirtingerBar_comp_clm (ContinuousLinearMap.proj ∅ : W →L[ℂ] ℂ)
      ((u.smooth e hz).differentiableAt (by simp)) _
  have h := hw.barEnergy_apply u.scalar e hz
  rw [e.val.left_inv hx, IsPositiveForm.chartBarGradient, hY] at h
  rw [h]
  exact scalar_block_le (hw.posDef e hz).inv.posSemidef (hw.posDef e hz) Y

theorem scalar_degreeMultiplier (g : ℕ → ℂ) (u : PolySection hw f) (x : X) :
    (degreeMultiplier hw f g u).scalar x = g 0 * u.scalar x := by
  let e : Chart n X := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have h := (degreeMultiplier hw f g u).scalar_apply e hz
  rw [degreeMultiplier_coeff, mulVec_diagonal, Finset.card_empty, ← u.scalar_apply e hz,
    e.val.left_inv hx] at h
  exact h

theorem degreePair_sub_vacuum (u : PolySection hw f) (c : ℂ) (x : X) :
    (u - c • vacuum hw f).degreePair (u - c • vacuum hw f) x = u.degreePair u x := by
  rw [degreePair, degreePair, map_sub, map_smul, degreeMultiplier_vacuum, Nat.cast_zero,
    zero_smul, smul_zero, sub_zero, sub_eq_add_neg, pair_add_left, ← neg_one_smul ℂ (c • _),
    pair_smul_left, pair_smul_left, pair_vacuum_left, scalar_degreeMultiplier, Nat.cast_zero,
    zero_mul, mul_zero, mul_zero, add_zero]

/-- The number operator controls all positive degrees. -/
theorem pair_le_scalar_add_degreePair (u : PolySection hw f) (x : X) :
    (u.pair u x).re ≤ ‖u.scalar x‖ ^ 2 + (u.degreePair u x).re := by
  let e : Chart n X := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have he := norm_sq_le_scalar_add_degree (hw.posDef e hz) (u.coeff e (e.val x))
  rwa [← u.pair_chart u e hz, ← u.degreePair_chart u e hz, ← u.scalar_apply e hz,
    e.val.left_inv hx] at he

/-- Subtracting a constant section changes only the scalar term in the bound. -/
theorem pair_sub_vacuum_le (u : PolySection hw f) (c : ℂ) (x : X) :
    ((u - c • vacuum hw f).pair (u - c • vacuum hw f) x).re ≤
      ‖u.scalar x - c‖ ^ 2 + (u.degreePair u x).re := by
  have h0 : (u - c • vacuum hw f).scalar x = u.scalar x - c := by
    let e : Chart n X := achart V x
    have hx : x ∈ e.val.source := mem_chart_source _ _
    have hz := e.val.map_source hx
    have h := (u - c • vacuum hw f).scalar_apply e hz
    rw [coeff_sub, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, coeff_smul, Pi.smul_apply,
      Pi.smul_apply, Pi.smul_apply, vacuum_coeff hw f e hz, Pi.single_eq_same,
      smul_eq_mul, mul_one, ← u.scalar_apply e hz, e.val.left_inv hx] at h
    exact h
  have h := (u - c • vacuum hw f).pair_le_scalar_add_degreePair x
  rwa [h0, u.degreePair_sub_vacuum] at h

end Kahler.PolySection
end LeanGeometry
