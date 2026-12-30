module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleTransitionLevel
public import LeanGeometry.Geometry.Kahler.VolumeRicci
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # Local metric and multipliers of the orbit line in the regular reduction

Use the diagonal equivalence of a level point and a fiber component,
`(p, ξ) ∼ (g • p, g ξ)`. In the unit trivialization given by the real
section, the holomorphic frame has coefficient `exp (-y)`. Its squared
norm is `exp (-2y)`. The component in the second chart is obtained by
multiplying the first by `g exp (-i B)` if the second time is `q + B`
after rotation by `g`. These are local formulas, with no choice of a
global system of lifts of the overlaps.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA Filter Complex
open scoped ContDiff Topology Manifold

/-- Multiplier of fiber components from the first chart to the second,
for an ambient rotation and a complex translation of the flow coordinate. -/
@[expose] noncomputable def orbitLineMultiplier (g : Circle) (b : ℂ) : ℂ :=
  (g : ℂ) * exp (-I * b)

theorem orbitLineMultiplier_ne_zero (g : Circle) (b : ℂ) :
    orbitLineMultiplier g b ≠ 0 := mul_ne_zero g.coe_ne_zero (exp_ne_zero _)

/-- The lift of a stabilizer action has zero time shift and acts by the
standard character on components. -/
@[simp] theorem orbitLineMultiplier_zero (g : Circle) :
    orbitLineMultiplier g 0 = g := by simp [orbitLineMultiplier]

theorem contDiffAt_orbitLineMultiplier {m : ℕ} (g : Circle)
    {B : (Fin m → ℂ) → ℂ} {z : Fin m → ℂ} (hB : ContDiffAt ℂ ω B z) :
    ContDiffAt ℂ ω (fun a ↦ orbitLineMultiplier g (B a)) z :=
  contDiffAt_const.mul (contDiffAt_const.mul hB).cexp

/-- Compatibility with both real phases in the unit trivializations.
The equality holds for every fiber component. -/
theorem orbitLineMultiplier_unit (g : Circle) (b : ℂ) (y y' : ℝ)
    (h : y' = y + b.im) (ξ : ℂ) :
    (g : ℂ) * ((Real.exp (-y) : ℂ) * ξ) =
      (Circle.exp b.re : ℂ) * ((Real.exp (-y') : ℂ) * (orbitLineMultiplier g b * ξ)) := by
  have hd : (b.re : ℂ) * I + ((-y' : ℝ) : ℂ) + -I * b = ((-y : ℝ) : ℂ) := by
    rw [h, ofReal_neg, ofReal_neg, ofReal_add]
    apply Complex.ext <;> simp
  rw [Circle.coe_exp, ofReal_exp, ofReal_exp, orbitLineMultiplier, ← hd,
    exp_add, exp_add]
  ring

theorem norm_orbitLineMultiplier (g : Circle) (b : ℂ) :
    ‖orbitLineMultiplier g b‖ = Real.exp b.im := by
  simp [orbitLineMultiplier, Complex.norm_exp]

/-- The imaginary part of a holomorphic translation makes no contribution
to the change of curvature. -/
theorem localDDC_im_eq_zero {m : ℕ} {B : (Fin m → ℂ) → ℂ} {z : Fin m → ℂ}
    (hB : ContDiffAt ℂ 2 B z) :
    localDDC (fun a ↦ (B a).im) z = 0 := by
  have h : ContDiffAt ℂ 2 (fun a ↦ -I * B a) z := contDiffAt_const.mul hB
  simpa using extDeriv_dC_re_zero h

private theorem localDDC_pullback_add_im {m : ℕ} {Y Y' : (Fin m → ℂ) → ℝ}
    {A : (Fin m → ℂ) → (Fin m → ℂ)} {B : (Fin m → ℂ) → ℂ} {z : Fin m → ℂ}
    (hA : ContDiffAt ℂ 2 A z) (hB : ContDiffAt ℂ 2 B z)
    (hY : ContDiffAt ℝ 2 Y z) (hY' : ContDiffAt ℝ 2 Y' (A z))
    (he : ∀ᶠ a in 𝓝 z, Y' (A a) = Y a + (B a).im) :
    (localDDC Y' (A z)).compContinuousLinearMap (fderiv ℝ A z) = localDDC Y z := by
  have h : localDDC (Y' ∘ A) z = localDDC Y z := by
    have he' : Y' ∘ A =ᶠ[𝓝 z] Y + fun a ↦ (B a).im := he
    have hi : ContDiffAt ℝ 2 (fun a ↦ (B a).im) z :=
      imCLM.contDiff.contDiffAt.comp z (hB.restrict_scalars ℝ)
    rw [localDDC_congr he']
    trans localDDC Y z + localDDC (fun a ↦ (B a).im) z
    · exact extDeriv_dC_add hY hi
    rw [localDDC_im_eq_zero hB, add_zero]
  rw [← h, (hA.differentiableAt two_ne_zero).fderiv_restrictScalars ℝ]
  apply ContinuousAlternatingMap.ext
  intro p
  have hp : p = ![p 0, p 1] := by funext i; fin_cases i <;> rfl
  rw [hp]
  refine Eq.trans ?_ (extDeriv_dC_comp_complex hY' hA (p 0) (p 1)).symm
  apply congrArg (localDDC Y' (A z))
  funext i
  fin_cases i <;> rfl

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (n - 1) → ℂ)

/-- Squared norm of the local holomorphic frame of the orbit line. -/
@[expose] noncomputable def orbitLineMetric (z : E) : ℝ := Real.exp (-2 * C.y (t, z))

theorem orbitLineMetric_pos (z : E) : 0 < C.orbitLineMetric z := Real.exp_pos _

private theorem height_contDiffAt {z : E} (hz : z ∈ C.U) :
    ContDiffAt ℝ ∞ (fun a ↦ C.y (t, a)) z :=
  (C.smooth_height z hz).comp z (contDiffAt_const.prodMk contDiffAt_id)

theorem orbitLineMetric_contDiffAt {z : E} (hz : z ∈ C.U) :
    ContDiffAt ℝ ∞ C.orbitLineMetric z :=
  (contDiffAt_const.mul (C.height_contDiffAt hz)).exp

/-- The real Chern form convention is minus `i∂∂̄` of the log squared norm. -/
@[expose] noncomputable def orbitLineCurvature (z : E) : E [⋀^Fin 2]→L[ℝ] ℝ :=
  -localDDC (Real.log ∘ C.orbitLineMetric) z

theorem orbitLineCurvature_eq (z : E) :
    C.orbitLineCurvature z = (2 : ℝ) • localDDC (fun a ↦ C.y (t, a)) z := by
  have h : Real.log ∘ C.orbitLineMetric = (-2 : ℝ) • (fun a : E ↦ C.y (t, a)) :=
    funext fun _ ↦ Real.log_exp _
  rw [orbitLineCurvature, h, localDDC, extDeriv_dC_smul, neg_smul, neg_neg]

variable (D : hw.CircleQuotientChart u hgen t x')

/-- The squared norms transform by the squared modulus of the component
multiplier. -/
theorem orbitLineMetric_transition (g : Circle) (b : ℂ) {z v : E}
    (h : D.y (t, v) = C.y (t, z) + b.im) :
    C.orbitLineMetric z = ‖orbitLineMultiplier g b‖ ^ 2 * D.orbitLineMetric v := by
  rw [orbitLineMetric, orbitLineMetric, h, norm_orbitLineMultiplier, sq, ← Real.exp_add,
    ← Real.exp_add]
  congr 1
  ring

/-- The local real curvature forms match under any holomorphic transition
satisfying the height law. -/
theorem orbitLineCurvature_transition {z : E} {A : E → E} {B : E → ℂ}
    (hz : z ∈ C.U) (hv : A z ∈ D.U) (hA : ContDiffAt ℂ 2 A z) (hB : ContDiffAt ℂ 2 B z)
    (he : ∀ᶠ a in 𝓝 z, D.y (t, A a) = C.y (t, a) + (B a).im) :
    C.orbitLineCurvature z =
      (D.orbitLineCurvature (A z)).compContinuousLinearMap (fderiv ℝ A z) := by
  rw [orbitLineCurvature_eq, orbitLineCurvature_eq]
  have h := localDDC_pullback_add_im hA hB ((C.height_contDiffAt hz).of_le (by simp))
    ((D.height_contDiffAt hv).of_le (by simp)) he
  exact congrArg (fun p ↦ (2 : ℝ) • p) h.symm

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
