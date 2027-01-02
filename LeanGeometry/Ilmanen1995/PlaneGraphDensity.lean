module

public import LeanGeometry.Ilmanen1995.PlaneGraphHessian
public import LeanGeometry.Ilmanen1995.QuantitativeComponentGraphs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Metric bounds for a shrinker graph of arbitrary codimension

The coordinate frame is horizontal and orthonormal. The vertical Gram
matrix is positive semidefinite, so adding it to the identity cannot
decrease the two-dimensional area factor.
-/

namespace LeanGeometry.Ilmanen1995.IsPlaneShrinkerGraphOn
open LeanGeometry.Huisken1990 Set
open scoped InnerProductSpace Matrix

local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ
local notation "a₁" => ((1,0) : P)
local notation "a₂" => ((0,1) : P)
local notation "frame" => (![a₁, a₂] : Fin 2 → P)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {e : Fin 2 → E} {F : P → E} {Ω : Set P} {x : P}

private theorem vertical_coord (h : IsPlaneShrinkerGraphOn e F Ω)
    (ho : IsOpen Ω) (hx : x ∈ Ω) (v : P) :
    planeCoords e ((D F x - planeLift e) v) = 0 := by
  rw [sub_apply, map_sub, h.planeCoords_fderiv ho hx, planeCoords_planeLift h.1, sub_self]

/-- The product max norm on the coordinate plane costs a factor `√2`.
A slope at most one half still gives Lipschitz constant `3/2`. -/
public theorem differential_le (h : IsPlaneShrinkerGraphOn e F Ω)
    (ho : IsOpen Ω) (hx : x ∈ Ω) (hs : ‖D F x - planeLift e‖ ≤ quantitativeCGrad) :
    ‖D F x‖ ≤ 3/2 := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num)
  intro v hv
  let a := (D F x - planeLift e) v
  have ha : ‖a‖ ≤ 1/2 := ((D F x - planeLift e).le_opNorm v).trans (by rwa [hv, mul_one])
  have hl : ‖planeLift e v‖ ^ 2 = ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 := by
    rw [planeLift_apply, norm_add_sq_real]
    simp [norm_smul, h.1.norm_eq_one, real_inner_smul_left, real_inner_smul_right,
      orthonormal_iff_ite.mp h.1]
  have hsplit : D F x v = planeLift e v + a := (add_sub_cancel _ _).symm
  apply le_of_sq_le_sq _ (by norm_num)
  rw [hsplit, norm_add_sq_real, inner_planeLift_eq_zero (h.vertical_coord ho hx v), hl]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) ha 2,
    pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le v).trans_eq hv) 2,
    pow_le_pow_left₀ (norm_nonneg _) ((norm_snd_le v).trans_eq hv) 2]

/-- Every orthogonal graph has at least the area of its projection. -/
public theorem one_le_surfaceDensity (h : IsPlaneShrinkerGraphOn e F Ω)
    (ho : IsOpen Ω) (hx : x ∈ Ω) :
    1 ≤ surfaceDensity F frame x := by
  let A := D F x - planeLift e
  let G := Matrix.gram ℝ (fun i ↦ D F x (frame i))
  have hc₀ (v) : ⟪e 0, A v⟫_ℝ = 0 := congrArg Prod.fst (h.vertical_coord ho hx v)
  have hc₁ (v) : ⟪e 1, A v⟫_ℝ = 0 := congrArg Prod.snd (h.vertical_coord ho hx v)
  have he (i : Fin 2) : D F x (frame i) = A (frame i) + e i := by
    simp [A, planeLift_frame]
  have g₀ : G 0 0 = 1 + ‖A a₁‖^2 := by
    simp [G, Matrix.gram_apply, he, norm_add_sq_real, real_inner_comm (e 0), hc₀, h.1.norm_eq_one]
    ring
  have g₁ : G 1 1 = 1 + ‖A a₂‖^2 := by
    simp [G, Matrix.gram_apply, he, norm_add_sq_real, real_inner_comm (e 1), hc₁, h.1.norm_eq_one]
    ring
  have g₂ : G 0 1 = ⟪A a₁, A a₂⟫_ℝ := by
    simp [G, Matrix.gram_apply, he, inner_add_left, inner_add_right, hc₀, hc₁,
      real_inner_comm (e 1) (A a₁), orthonormal_iff_ite.mp h.1]
  have g₃ : G 1 0 = ⟪A a₁, A a₂⟫_ℝ := (real_inner_comm _ _).trans g₂
  have hcs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (A a₁) (A a₂)) 2
  rw [sq_abs, mul_pow] at hcs
  change 1 ≤ Real.sqrt G.det
  apply Real.one_le_sqrt.mpr
  rw [Matrix.det_fin_two, g₀, g₁, g₂, g₃]
  linarith only [hcs, sq_nonneg ‖A a₁‖, sq_nonneg ‖A a₂‖]

end LeanGeometry.Ilmanen1995.IsPlaneShrinkerGraphOn
