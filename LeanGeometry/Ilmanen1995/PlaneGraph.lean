module

public import LeanGeometry.Ilmanen1995.ChartShrinker
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Two-dimensional graphs of arbitrary codimension

The chart itself takes ambient values. Its two planar coordinates are
specified by an orthonormal pair, with no choice of normal frame.
-/

namespace LeanGeometry.Ilmanen1995
open Filter Function Set Topology
open scoped InnerProductSpace Matrix
noncomputable section
local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → P)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Horizontal projection in the coordinates of the chosen pair. -/
@[expose] public def planeCoords (e : Fin 2 → E) : E →L[ℝ] P :=
  (innerSL ℝ (e 0)).prod (innerSL ℝ (e 1))

/-- Inclusion of the parameter plane. The parameter norm is the maximum norm. -/
@[expose] public def planeLift (e : Fin 2 → E) : P →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (e 0) +
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (e 1)

public theorem planeCoords_apply (e : Fin 2 → E) (x : E) :
    planeCoords e x = (⟪e 0, x⟫_ℝ, ⟪e 1, x⟫_ℝ) := rfl

public theorem planeLift_apply (e : Fin 2 → E) (x : P) :
    planeLift e x = x.1 • e 0 + x.2 • e 1 := rfl

public theorem planeLift_frame (e : Fin 2 → E) (i : Fin 2) :
    planeLift e (frame i) = e i := by
  fin_cases i <;> simp [planeLift_apply]

public theorem planeCoords_planeLift {e : Fin 2 → E} (he : Orthonormal ℝ e) (x : P) :
    planeCoords e (planeLift e x) = x := by
  simp [planeCoords_apply, planeLift_apply, inner_add_right, real_inner_smul_right,
    orthonormal_iff_ite.mp he, he.norm_eq_one]

public theorem norm_planeCoords_le {e : Fin 2 → E} (he : Orthonormal ℝ e) (x : E) :
    ‖planeCoords e x‖ ≤ ‖x‖ := by
  rw [planeCoords_apply, Prod.norm_def]
  apply max_le
  · simpa only [Real.norm_eq_abs, he.norm_eq_one _, one_mul] using
      abs_real_inner_le_norm (e 0) x
  · simpa only [Real.norm_eq_abs, he.norm_eq_one _, one_mul] using
      abs_real_inner_le_norm (e 1) x

public theorem norm_planeLift_le {e : Fin 2 → E} (he : Orthonormal ℝ e) (x : P) :
    ‖planeLift e x‖ ≤ 2 * ‖x‖ := by
  rw [planeLift_apply, two_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, he.norm_eq_one, he.norm_eq_one, mul_one, mul_one]
  exact add_le_add (norm_fst_le x) (norm_snd_le x)

public theorem norm_planeLift_le_three_halves {e : Fin 2 → E} (he : Orthonormal ℝ e) (x : P) :
    ‖planeLift e x‖ ≤ 3 / 2 * ‖x‖ := by
  have hh : ‖planeLift e x‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
    rw [planeLift_apply, norm_add_sq_real]
    simp [norm_smul, he.norm_eq_one, real_inner_smul_left, real_inner_smul_right,
      orthonormal_iff_ite.mp he]
  nlinarith only [hh, pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le x) 2,
    pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le x) 2, norm_nonneg (planeLift e x), norm_nonneg x]

variable [FiniteDimensional ℝ E]

/-- Equation (5) in an orthogonal graph over a two-plane. -/
@[expose] public def IsPlaneShrinkerGraphOn (e : Fin 2 → E) (F : P → E) (Ω : Set P) : Prop :=
  Orthonormal ℝ e ∧ ContDiffOn ℝ 2 F Ω ∧
    (∀ x ∈ Ω, planeCoords e (F x) = x) ∧
    (∀ x ∈ Ω, chartShrinkerResidual 1 F frame 0 x = 0)

namespace IsPlaneShrinkerGraphOn
variable {e : Fin 2 → E} {F : P → E} {Ω V : Set P} {x : P}

public theorem mono (h : IsPlaneShrinkerGraphOn e F Ω) (hs : V ⊆ Ω) :
    IsPlaneShrinkerGraphOn e F V :=
  ⟨h.1, h.2.1.mono hs, fun _ hy ↦ h.2.2.1 _ (hs hy), fun _ hy ↦ h.2.2.2 _ (hs hy)⟩

public theorem planeCoords_fderiv (h : IsPlaneShrinkerGraphOn e F Ω)
    (ho : IsOpen Ω) (hx : x ∈ Ω) (v : P) :
    planeCoords e (D F x v) = v := by
  have hd := ((h.2.1.contDiffAt (ho.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
  have he : planeCoords e ∘ F =ᶠ[𝓝 x] id := (ho.eventually_mem hx).mono (h.2.2.1 ·)
  exact DFunLike.congr_fun
    ((((planeCoords e).hasFDerivAt.comp x hd).congr_of_eventuallyEq he.symm).unique
      (hasFDerivAt_id x)) v

public theorem injective_fderiv (h : IsPlaneShrinkerGraphOn e F Ω)
    (ho : IsOpen Ω) (hx : x ∈ Ω) : Injective (D F x) :=
  LeftInverse.injective (h.planeCoords_fderiv ho hx)

public theorem planeCoords_hessian (h : IsPlaneShrinkerGraphOn e F Ω)
    (ho : IsOpen Ω) (hx : x ∈ Ω) (u v : P) :
    planeCoords e (D (D F) x u v) = 0 := by
  have hd := (((h.2.1.contDiffAt (ho.mem_nhds hx)).fderiv_right
    (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have he : (fun y ↦ planeCoords e (D F y v)) =ᶠ[𝓝 x] (fun _ ↦ v) :=
    (ho.eventually_mem hx).mono (fun _ hy ↦ h.planeCoords_fderiv ho hy v)
  have hder := (planeCoords e).hasFDerivAt.comp x (hd.clm_apply (hasFDerivAt_const v x))
  have hEq := ((hder.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_const v x))
  simpa using DFunLike.congr_fun hEq u

end IsPlaneShrinkerGraphOn
end
end LeanGeometry.Ilmanen1995
