module

import LeanGeometry.Geometry.Kahler.LogVolumeOrbit
import Mathlib.Util.AssertNoSorry

/-! Exact types and the second derivative sign for Xu–Zhang Lemma 3.3. -/

open LeanGeometry.Kahler KAWA Filter Set
open scoped Topology ContDiff

local notation "V(" m ")" => (Fin m → ℂ)
variable {d k : ℕ}

example (c : Fin d → ℂ) (t : ℝ) (y : V(d)) :
    (fderiv ℂ (diagonalFlow c t) y).toLinearMap.det =
      Complex.exp ((∑ j, c j) * t) :=
  det_fderiv_diagonalFlow c t y

example (c : Fin d → ℂ) (t : ℝ) (y : V(d)) :
    Complex.normSq (fderiv ℂ (diagonalFlow c t) y).toLinearMap.det =
      Real.exp (2 * (∑ j, (c j).re) * t) :=
  normSq_det_fderiv_diagonalFlow c t y

example {L : V(d) → ℝ} {F : V(k) → V(d)} {u : V(k)} {h : ℝ → ℝ} {s b c : ℝ}
    (hL : ContDiffAt ℝ 2 L (F 0)) (hF : ContDiffAt ℂ 2 F 0)
    (hr : ∀ᶠ r : ℝ in 𝓝 0, h (s + r) = L (F (r • u)) - b * r + c)
    (hi : ∀ᶠ r : ℝ in 𝓝 0, L (F (r • (Complex.I • u))) = L (F 0)) :
    let W := fderiv ℂ F 0 u
    DifferentiableAt ℝ h s ∧
      HasDerivAt (deriv h) (2 * localDDC L (F 0) ![W, Complex.I • W]) s :=
  hasDerivAt_deriv_comp_of_imaginary_invariant hL hF hr hi

variable {m : V(d) → ℝ} {a : Fin d → ℝ}
    (hm : ContDiff ℝ 2 m) (hp : ∀ y, 0 < m y)
    (hi : ∀ t y, m (diagonalFlow (fun j ↦ Complex.I * (a j : ℂ)) t y) = m y)
    (hcurv : ∀ z v, 0 ≤ -localDDC (Real.log ∘ m) z ![v, Complex.I • v])

example (m : V(d) → ℝ) (a : Fin d → ℝ) (α b : ℝ) (y : V(d)) (s : ℝ) :
    let Ψ := diagonalFlow (fun j ↦ (a j : ℂ))
    logDiagonalFlowDensity m a α b y s =
      Real.log (Real.exp (-α * s) *
        (Complex.normSq (fderiv ℂ (Ψ s) y).toLinearMap.det * m (Ψ s y)) / b) :=
  rfl

include hp in
example (a : Fin d → ℝ) (α : ℝ) {b : ℝ} (hb : 0 < b) (y : V(d)) :
    logDiagonalFlowDensity m a α b y = fun s ↦
      Real.log (m (diagonalFlow (fun j ↦ (a j : ℂ)) s y)) +
        (2 * (∑ j, a j) - α) * s + -Real.log b :=
  logDiagonalFlowDensity_eq hp a α hb y

include hm hp hi

example (y : V(d)) (b c s : ℝ) :
    let Ψ := diagonalFlow (fun j ↦ (a j : ℂ))
    let h := fun t ↦ Real.log (m (Ψ t y)) + b * t + c
    let W := fun j ↦ (a j : ℂ) * Ψ s y j
    DifferentiableAt ℝ h s ∧ HasDerivAt (deriv h)
      (-2 * (-localDDC (Real.log ∘ m) (Ψ s y) ![W, Complex.I • W])) s :=
  hasDerivAt_deriv_log_diagonalFlow hm hp hi y b c s

example (α : ℝ) {b : ℝ} (hb : 0 < b) (y : V(d)) (s : ℝ) :
    let Ψ := diagonalFlow (fun j ↦ (a j : ℂ))
    let W := fun j ↦ (a j : ℂ) * Ψ s y j
    HasDerivAt (deriv (logDiagonalFlowDensity m a α b y))
      (-2 * (-localDDC (Real.log ∘ m) (Ψ s y) ![W, Complex.I • W])) s :=
  hasDerivAt_deriv_logDiagonalFlowDensity hm hp hi α hb y s

include hcurv

example (y : V(d)) (b c : ℝ) {D : Set ℝ} (hD : Convex ℝ D) :
    ConcaveOn ℝ D (fun t ↦
      Real.log (m (diagonalFlow (fun j ↦ (a j : ℂ)) t y)) + b * t + c) :=
  concaveOn_log_diagonalFlow hm hp hi hcurv y b c hD

example (y : V(d)) (b c : ℝ) :
    let h := fun t ↦ Real.log (m (diagonalFlow (fun j ↦ (a j : ℂ)) t y)) + b * t + c
    (∃ l, ∀ n : ℕ, l ≤ h n) → MonotoneOn h (Ici 0) ∧ ∀ t ≥ 0, 0 ≤ deriv h t :=
  monotoneOn_log_diagonalFlow hm hp hi hcurv y b c

example (α : ℝ) {b : ℝ} (hb : 0 < b) (y : V(d)) :
    let h := logDiagonalFlowDensity m a α b y
    ConcaveOn ℝ (Ici 0) h ∧ ((∃ l, ∀ t ≥ 0, l ≤ h t) →
      MonotoneOn h (Ici 0) ∧ ∀ t ≥ 0, 0 ≤ deriv h t) :=
  concaveOn_logDiagonalFlowDensity hm hp hi hcurv α hb y

example (α : ℝ) {b : ℝ} (hb : 0 < b) (y : V(d)) (s : ℝ) :
    deriv (deriv (logDiagonalFlowDensity m a α b y)) s ≤ 0 := by
  rw [(hasDerivAt_deriv_logDiagonalFlowDensity hm hp hi α hb y s).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (hcurv _ _)

assert_no_sorry LeanGeometry.Kahler.det_fderiv_diagonalFlow
assert_no_sorry LeanGeometry.Kahler.normSq_det_fderiv_diagonalFlow
assert_no_sorry LeanGeometry.Kahler.hasDerivAt_deriv_comp_of_imaginary_invariant
assert_no_sorry LeanGeometry.Kahler.hasDerivAt_deriv_log_diagonalFlow
assert_no_sorry LeanGeometry.Kahler.concaveOn_log_diagonalFlow
assert_no_sorry LeanGeometry.Kahler.monotoneOn_log_diagonalFlow
assert_no_sorry LeanGeometry.Kahler.logDiagonalFlowDensity
assert_no_sorry LeanGeometry.Kahler.logDiagonalFlowDensity_eq
assert_no_sorry LeanGeometry.Kahler.hasDerivAt_deriv_logDiagonalFlowDensity
assert_no_sorry LeanGeometry.Kahler.concaveOn_logDiagonalFlowDensity
