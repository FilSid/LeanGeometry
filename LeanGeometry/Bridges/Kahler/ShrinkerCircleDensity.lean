module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleFlowCoordinates
public import LeanGeometry.Bridges.Kahler.ShrinkerLevelReductionMetric
public import LeanGeometry.Bridges.Kahler.ShrinkerPullbackReductionPotential
import LeanGeometry.Geometry.Kahler.DriftBochnerGradient
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Volume density on a regular circle quotient chart

The pullback is taken along the actual level section. The determinant
splits off the orbit length squared divided by two, with the factor two
coming from the Hermitian coefficient convention in KAWA. The resulting
logarithmic identity is Sun–Zhang (3.8) on the uniformizing chart.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA Complex Filter Matrix
open scoped Manifold ContDiff Topology ComplexOrder

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 1) → ℂ) ω X] {w : ↥(closedForms (m + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)
local notation "V" => (Fin m → ℂ)
local notation "W" => (Fin (m + 1) → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, W), X; ℝ⟯
local notation "σ₀" => circleReductionSection (fun b : V ↦ C.y (t,b))

/-- The Hermitian coefficient matrix on the uniformizing chart. -/
@[expose] noncomputable def reducedMatrix (z : V) : Matrix (Fin m) (Fin m) ℂ :=
  circleReductionMatrix (holomorphicPullbackMatrix w C.q C.coordMap (σ₀ z))

variable {z : Fin m → ℂ}

/-- Positivity, the form on the real level section and the exact volume factor
hold throughout the chart, including points with nontrivial stabilizer. -/
theorem reducedMatrix_spec (hz : z ∈ C.U) :
    let p := σ₀ z
    let A := holomorphicPullbackMatrix w C.q C.coordMap p
    let D := fderiv ℝ σ₀ z
    let Ω := (w.val C.q (C.coordMap p)).compContinuousLinearMap (fderiv ℝ C.coordMap p)
    (C.reducedMatrix z).PosDef ∧
    (∀ v r, Ω ![D v,D r] = 2 * (star v ⬝ᵥ (C.reducedMatrix z *ᵥ r)).im) ∧
    0 < hw.gradientSq u (C.σ z).val ∧
    A.det.re = hw.gradientSq u (C.σ z).val / 2 * (C.reducedMatrix z).det.re := by
  have hp := C.section_mem_source hz
  have hlevel : ∀ᶠ v in 𝓝 z, C.coordMap (σ₀ v) ∈ C.q.val.target ∧
      u (C.q.val.symm (C.coordMap (σ₀ v))) = t := by
    filter_upwards [C.isOpen_U.eventually_mem hz] with v hv
    exact ⟨C.coordMap_mem_target (C.section_mem_source hv), C.level_coordMap_section hv⟩
  obtain ⟨hS, he, _, hq, _, hd⟩ := hw.circleReductionSection_metric u C.q C.coordMap
    ((C.sectionHeight_smooth hz).of_le (by simp))
    ((C.coordMap_holomorphic hp).differentiableAt (by simp))
    (C.isInvertible_fderiv_coordMap hp) (C.fderiv_coordMap_single hp) hlevel
  rw [C.symm_coordMap_section hz] at hq hd
  exact ⟨hS, he, hq, hd⟩

theorem contDiffAt_section_comp (f : FunR) (hz : z ∈ C.U) :
    ContDiffAt ℝ ∞ (fun b ↦ f (C.σ b).val) z := by
  have hp := C.section_mem_source hz
  have h := (smooth_in_chart f C.q (C.coordMap_mem_target hp)).comp (σ₀ z)
    (((C.coordMap_holomorphic hp).of_le (m := ∞) (by simp)).restrict_scalars ℝ)
  apply (h.comp z (contDiffAt_circleReductionSection (C.sectionHeight_smooth hz))).congr_of_eventuallyEq
  filter_upwards [C.isOpen_U.eventually_mem hz] with b hb
  simp only [Function.comp_apply, C.symm_coordMap_section hb]

/-- The correction to the reduced Ricci form in Sun–Zhang (3.4). -/
@[expose] noncomputable def ricciCorrection (f : FunR) (z : V) : ℝ :=
  Real.log (hw.gradientSq u (C.σ z).val) - f (C.σ z).val

theorem contDiffAt_ricciCorrection (f : FunR) (hz : z ∈ C.U) :
    ContDiffAt ℝ ∞ (C.ricciCorrection f) z :=
  ((C.contDiffAt_section_comp ⟨hw.gradientSq u, hw.gradientSq_contMDiff u⟩ hz).log
    (C.reducedMatrix_spec hz).2.2.1.ne').sub (C.contDiffAt_section_comp f hz)

/-- Logarithmic volume identity at the level representative. -/
theorem log_det_reducedMatrix (f : FunR) (hz : z ∈ C.U) :
    Real.log (C.reducedMatrix z).det.re = Real.log 2 - C.ricciCorrection f z -
      pullbackReductionPotential w f C.q C.coordMap (σ₀ z) := by
  have hp := C.section_mem_source hz
  obtain ⟨hS, -, hq, hd⟩ := C.reducedMatrix_spec hz
  have hs : 0 < (C.reducedMatrix z).det.re := (Complex.pos_iff.mp hS.det_pos).1
  rw [hw.pullbackReductionPotential_apply f C.q C.coordMap (C.coordMap_mem_target hp)
    (C.isInvertible_fderiv_coordMap hp), hd, C.symm_coordMap_section hz, ricciCorrection,
    Real.log_mul (div_pos hq zero_lt_two).ne' hs.ne', Real.log_div hq.ne' two_ne_zero]
  ring

theorem contDiffAt_log_det_reducedMatrix (hz : z ∈ C.U) :
    ContDiffAt ℝ ∞ (fun v ↦ Real.log (C.reducedMatrix v).det.re) z := by
  let f : FunR := 0
  have hp := C.section_mem_source hz
  have hP := hw.pullbackReductionPotential_smooth f C.q C.coordMap (C.coordMap_mem_target hp)
    (C.coordMap_holomorphic hp) (C.isInvertible_fderiv_coordMap hp)
  apply ((contDiffAt_const.sub (C.contDiffAt_ricciCorrection f hz)).sub
    (hP.comp z (contDiffAt_circleReductionSection (C.sectionHeight_smooth hz)))).congr_of_eventuallyEq
  exact (C.isOpen_U.eventually_mem hz).mono fun v hv ↦ C.log_det_reducedMatrix f hv

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
