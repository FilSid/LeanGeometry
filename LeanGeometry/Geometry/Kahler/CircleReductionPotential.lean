module

public import LeanGeometry.Geometry.Kahler.VolumeRicci
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Local potential of a Kähler circle reduction

In the flow coordinates of Sun–Zhang §3 the circle translates the
real part of the first coordinate. For a real section of the form
`(i y(z), z)`, the correction `b y` cancels the vertical derivative
of the ambient potential before taking the exterior derivative.
Here `dC` includes the factor `1 / 2` in the convention for (3.9).
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Filter
open scoped ContDiff Topology

variable {m : ℕ}
local notation "V" => (Fin m → ℂ)
local notation "W" => (Fin (m + 1) → ℂ)
local notation "η" => (Pi.single 0 1 : W)

/-- A real section with zero circle angle and imaginary height `y`. -/
@[expose] noncomputable def circleReductionSection (y : V → ℝ) (z : V) : W :=
  Fin.cons (I * (y z : ℂ)) z

@[simp] theorem circleReductionSection_zero (y : V → ℝ) (z : V) :
    circleReductionSection y z 0 = I * (y z : ℂ) := by
  rw [circleReductionSection, Fin.cons_zero]

@[simp] theorem circleReductionSection_succ (y : V → ℝ) (z : V) (i : Fin m) :
    circleReductionSection y z i.succ = z i := by
  rw [circleReductionSection, Fin.cons_succ]

private noncomputable def transverse : V →L[ℂ] W :=
  ContinuousLinearMap.finCons (M := fun _ : Fin (m + 1) ↦ ℂ) 0 (ContinuousLinearMap.id ℂ V)

private theorem section_eq (y : V → ℝ) :
    circleReductionSection y = fun z ↦ y z • (I • η) + transverse z := by
  funext z i
  change circleReductionSection y z i = (y z • (I • η) + (Fin.cons (0 : ℂ) z : W)) i
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · simp only [circleReductionSection_zero, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
      smul_eq_mul, mul_one, real_smul, Fin.cons_zero, add_zero, mul_comm]
  · simp only [circleReductionSection_succ, Pi.add_apply, Pi.smul_apply,
      Pi.single_eq_of_ne (Fin.succ_ne_zero k), smul_zero, Fin.cons_succ, zero_add]

variable {y : (Fin m → ℂ) → ℝ} {z : Fin m → ℂ} {F : (Fin (m + 1) → ℂ) → ℝ}

/-- The section has the same real differentiability as its height. -/
theorem contDiffAt_circleReductionSection {r : ℕ∞ω} (hy : ContDiffAt ℝ r y z) :
    ContDiffAt ℝ r (circleReductionSection y) z := by
  rw [section_eq]
  exact (hy.smul (contDiffAt_const (c := I • η))).add
    (transverse.restrictScalars ℝ).contDiff.contDiffAt

/-- The real differential has transverse component `v` and vertical
component `i dy(v)`. -/
theorem fderiv_circleReductionSection (hy : DifferentiableAt ℝ y z) (v : V) :
    fderiv ℝ (circleReductionSection y) z v =
      fderiv ℝ y z v • (I • η) + (Fin.cons (0 : ℂ) v : W) := by
  rw [section_eq]
  exact DFunLike.congr_fun ((hy.hasFDerivAt.smul_const (I • η)).add
    (transverse.restrictScalars ℝ).hasFDerivAt).fderiv v

/-- The transverse coordinates of the section differential are unchanged. -/
theorem fderiv_circleReductionSection_succ (hy : DifferentiableAt ℝ y z) (v : V) (i : Fin m) :
    fderiv ℝ (circleReductionSection y) z v i.succ = v i := by
  simp only [fderiv_circleReductionSection hy, Pi.add_apply, Pi.smul_apply,
    Pi.single_eq_of_ne (Fin.succ_ne_zero i), smul_zero, Fin.cons_succ, zero_add]

private theorem dC_circleReductionSection (b : ℝ) (hy : DifferentiableAt ℝ y z)
    (hF : DifferentiableAt ℝ F (circleReductionSection y z))
    (hη : fderiv ℝ F (circleReductionSection y z) η = 0)
    (hI : fderiv ℝ F (circleReductionSection y z) (I • η) = -b) :
    dC (Fin m) (fderiv ℝ (F ∘ circleReductionSection y + b • y) z) =
      (dC (Fin (m + 1)) (fderiv ℝ F (circleReductionSection y z))).compContinuousLinearMap
        (fderiv ℝ (circleReductionSection y) z) := by
  have hs : DifferentiableAt ℝ (circleReductionSection y) z := by
    rw [section_eq]
    exact (hy.smul (differentiableAt_const (I • η))).add
      (transverse.restrictScalars ℝ).differentiableAt
  ext v
  rw [fderiv_add (hF.comp z hs) (hy.const_smul b), fderiv_comp z hF hs, fderiv_const_smul_field]
  change (-1 / 2 : ℝ) * (fderiv ℝ F (circleReductionSection y z)
      (fderiv ℝ (circleReductionSection y) z (I • v 0)) + b * fderiv ℝ y z (I • v 0)) =
    (-1 / 2 : ℝ) * fderiv ℝ F (circleReductionSection y z)
      (I • fderiv ℝ (circleReductionSection y) z (v 0))
  have ht : (Fin.cons (0 : ℂ) (I • v 0) : W) = I • (Fin.cons (0 : ℂ) (v 0) : W) :=
    map_smul transverse I (v 0)
  rw [fderiv_circleReductionSection hy, fderiv_circleReductionSection hy, ht, smul_add,
    smul_comm I (fderiv ℝ y z (v 0)), smul_smul, I_mul_I, neg_one_smul, map_add, map_add,
    map_smul _ (fderiv ℝ y z (I • v 0)), map_smul _ (fderiv ℝ y z (v 0)),
    map_neg, hη, hI, smul_eq_mul, smul_eq_mul]
  ring

/-- On a fixed level, the ambient potential pulls back with the correction
`b • y` when its vertical derivatives are `0` and `-b` along the section.
In the normalized soliton application `b = 2 * a * s` at level `s`.
The section need only be real `C²`. -/
theorem localDDC_circleReductionSection (b : ℝ) (hy : ContDiffAt ℝ 2 y z)
    (hF : ContDiffAt ℝ 2 F (circleReductionSection y z))
    (hd : ∀ᶠ x in 𝓝 z, fderiv ℝ F (circleReductionSection y x) η = 0 ∧
      fderiv ℝ F (circleReductionSection y x) (I • η) = -b) :
    localDDC (F ∘ circleReductionSection y + b • y) z =
      (localDDC F (circleReductionSection y z)).compContinuousLinearMap
        (fderiv ℝ (circleReductionSection y) z) := by
  have hs := contDiffAt_circleReductionSection hy
  let α := fun w ↦ dC (Fin (m + 1)) (fderiv ℝ F w)
  have hα : DifferentiableAt ℝ α (circleReductionSection y z) :=
    (dC (Fin (m + 1))).differentiableAt.comp _
      (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have he : (fun x ↦ dC (Fin m) (fderiv ℝ (F ∘ circleReductionSection y + b • y) x)) =ᶠ[𝓝 z]
      fun x ↦ (α (circleReductionSection y x)).compContinuousLinearMap
        (fderiv ℝ (circleReductionSection y) x) := by
    filter_upwards [hy.eventually (by simp), hs.continuousAt.eventually
      (hF.eventually (by simp)), hd] with x hx hFx hx'
    exact dC_circleReductionSection b (hx.differentiableAt two_ne_zero)
      (hFx.differentiableAt two_ne_zero) hx'.1 hx'.2
  exact he.extDeriv_eq.trans (extDeriv_pullback hα hs (by simp))

/-- Evaluation of the reduced two-form on a pair of real tangent vectors. -/
theorem localDDC_circleReductionSection_apply (b : ℝ) (hy : ContDiffAt ℝ 2 y z)
    (hF : ContDiffAt ℝ 2 F (circleReductionSection y z))
    (hd : ∀ᶠ x in 𝓝 z, fderiv ℝ F (circleReductionSection y x) η = 0 ∧
      fderiv ℝ F (circleReductionSection y x) (I • η) = -b) (u v : V) :
    localDDC (F ∘ circleReductionSection y + b • y) z ![u, v] =
      localDDC F (circleReductionSection y z)
        ![fderiv ℝ (circleReductionSection y) z u, fderiv ℝ (circleReductionSection y) z v] := by
  rw [localDDC_circleReductionSection b hy hF hd]
  have he : fderiv ℝ (circleReductionSection y) z ∘ ![u, v] =
      ![fderiv ℝ (circleReductionSection y) z u, fderiv ℝ (circleReductionSection y) z v] := by
    funext i
    fin_cases i <;> rfl
  exact congrArg (localDDC F (circleReductionSection y z)) he

end LeanGeometry.Kahler
