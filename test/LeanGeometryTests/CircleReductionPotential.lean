module

import LeanGeometry.Geometry.Kahler.CircleReductionPotential
import LeanGeometry.Geometry.Kahler.ChartSolitonPotential
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Complex Filter
open scoped ContDiff Manifold Topology

variable {m : ℕ} {y : (Fin m → ℂ) → ℝ} {z : Fin m → ℂ} {F : (Fin (m + 1) → ℂ) → ℝ}
local notation "V" => (Fin m → ℂ)
local notation "W" => (Fin (m + 1) → ℂ)
local notation "η" => (Pi.single 0 1 : W)

noncomputable example : V → W := circleReductionSection y

example : circleReductionSection y z 0 = I * (y z : ℂ) := circleReductionSection_zero y z

example (i : Fin m) : circleReductionSection y z i.succ = z i :=
  circleReductionSection_succ y z i

example {r : ℕ∞ω} (hy : ContDiffAt ℝ r y z) : ContDiffAt ℝ r (circleReductionSection y) z :=
  contDiffAt_circleReductionSection hy

example (hy : DifferentiableAt ℝ y z) (v : V) :
    fderiv ℝ (circleReductionSection y) z v =
      fderiv ℝ y z v • (I • η) + (Fin.cons (0 : ℂ) v : W) :=
  fderiv_circleReductionSection hy v

example (hy : DifferentiableAt ℝ y z) : ∀ (v : V) (i : Fin m),
    fderiv ℝ (circleReductionSection y) z v i.succ = v i :=
  fderiv_circleReductionSection_succ hy

example (b : ℝ) (hy : ContDiffAt ℝ 2 y z) (hF : ContDiffAt ℝ 2 F (circleReductionSection y z))
    (hd : ∀ᶠ x in 𝓝 z, fderiv ℝ F (circleReductionSection y x) η = 0 ∧
      fderiv ℝ F (circleReductionSection y x) (I • η) = -b) :
    localDDC (F ∘ circleReductionSection y + b • y) z =
      (localDDC F (circleReductionSection y z)).compContinuousLinearMap
        (fderiv ℝ (circleReductionSection y) z) :=
  localDDC_circleReductionSection b hy hF hd

example (a s : ℝ) (hy : ContDiffAt ℝ 2 y z) (hF : ContDiffAt ℝ 2 F (circleReductionSection y z))
    (hd : ∀ᶠ x in 𝓝 z, fderiv ℝ F (circleReductionSection y x) η = 0 ∧
      fderiv ℝ F (circleReductionSection y x) (I • η) = -(2 * a * s)) (u v : V) :
    localDDC (F ∘ circleReductionSection y + (2 * a * s) • y) z ![u, v] =
      localDDC F (circleReductionSection y z)
        ![fderiv ℝ (circleReductionSection y) z u, fderiv ℝ (circleReductionSection y) z v] :=
  localDDC_circleReductionSection_apply (2 * a * s) hy hF hd u v

-- For the unit-scale soliton equation use the actual chart log-density potential.
example {X : Type*} [TopologicalSpace X] [ChartedSpace W X] [IsManifold 𝓘(ℂ, W) ω X]
    {w : ↥(closedForms (m + 1) X)} (hw : IsPositiveForm w)
    {f : C^∞⟮𝓘(ℝ, W), X; ℝ⟯} (hs : hw.ricci + ddC (m + 1) X f = w)
    (e : Chart (m + 1) X) (s : ℝ) (hy : ContDiffAt ℝ 2 y z)
    (hz : circleReductionSection y z ∈ e.val.target) :
    let P := fun v ↦ f (e.val.symm v) - Real.log (metricMatrix w e v).det.re
    (∀ᶠ x in 𝓝 z, fderiv ℝ P (circleReductionSection y x) η = 0 ∧
      fderiv ℝ P (circleReductionSection y x) (I • η) = -(2 * s)) →
    localDDC (P ∘ circleReductionSection y + (2 * s) • y) z =
      (w.val e (circleReductionSection y z)).compContinuousLinearMap
        (fderiv ℝ (circleReductionSection y) z) := by
  intro P hd
  obtain ⟨hP, hp⟩ := hw.chart_soliton_potential hs e
  have h : ContDiffAt ℝ 2 P (circleReductionSection y z) :=
    ((hP _ hz).contDiffAt (e.val.open_target.mem_nhds hz)).of_le (by simp)
  rw [localDDC_circleReductionSection (2 * s) hy h hd, hp _ hz]

assert_no_sorry LeanGeometry.Kahler.circleReductionSection
assert_no_sorry LeanGeometry.Kahler.circleReductionSection_zero
assert_no_sorry LeanGeometry.Kahler.circleReductionSection_succ
assert_no_sorry LeanGeometry.Kahler.contDiffAt_circleReductionSection
assert_no_sorry LeanGeometry.Kahler.fderiv_circleReductionSection
assert_no_sorry LeanGeometry.Kahler.fderiv_circleReductionSection_succ
assert_no_sorry LeanGeometry.Kahler.localDDC_circleReductionSection
assert_no_sorry LeanGeometry.Kahler.localDDC_circleReductionSection_apply
