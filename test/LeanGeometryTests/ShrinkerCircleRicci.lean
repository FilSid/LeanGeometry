module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleRicci
import LeanGeometry.Bridges.Kahler.ShrinkerCircleQuotientChart
import LeanGeometry.Bridges.Kahler.ShrinkerSolitonCircle
import Mathlib.Util.AssertNoSorry

/-! The volume and Ricci identities at regular levels of a shrinker. -/

open LeanGeometry.Kahler KAWA Filter Set Matrix
open scoped Manifold ContDiff Topology ComplexOrder

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 1) → ℂ) ω X] {w : ↥(closedForms (m + 1) X)}
local notation "V" => (Fin m → ℂ)
local notation "W" => (Fin (m + 1) → ℂ)
local notation "M" => 𝓘(ℂ, W)
local notation "FunR" => C^∞⟮𝓘(ℝ, W), X; ℝ⟯

section Chart

variable [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "σ₀" => circleReductionSection (fun b : V ↦ C.y (t,b))

example (z : V) : C.reducedMatrix z =
    circleReductionMatrix (holomorphicPullbackMatrix w C.q C.coordMap (σ₀ z)) := rfl

example {z : V} (hz : z ∈ C.U) :
    (C.reducedMatrix z).PosDef ∧ 0 < hw.gradientSq u (C.σ z).val ∧
    (holomorphicPullbackMatrix w C.q C.coordMap (σ₀ z)).det.re =
      hw.gradientSq u (C.σ z).val / 2 * (C.reducedMatrix z).det.re :=
  ⟨(C.reducedMatrix_spec hz).1, (C.reducedMatrix_spec hz).2.2⟩

example {z : V} (hz : z ∈ C.U) (v r : V) :
    C.reducedForm t z ![v,r] = 2 * (star v ⬝ᵥ (C.reducedMatrix z *ᵥ r)).im :=
  C.reducedForm_apply hz v r

example {z : V} (hz : z ∈ C.U) (f : FunR) :
    ContDiffAt ℝ ∞ (fun b ↦ f (C.σ b).val) z ∧
    ContDiffAt ℝ ∞ (C.ricciCorrection f) z ∧
    ContDiffAt ℝ ∞ (fun b ↦ Real.log (C.reducedMatrix b).det.re) z :=
  ⟨C.contDiffAt_section_comp f hz, C.contDiffAt_ricciCorrection f hz,
    C.contDiffAt_log_det_reducedMatrix hz⟩

example {z : V} (hz : z ∈ C.U) (f : FunR) :
    Real.log (C.reducedMatrix z).det.re =
      Real.log 2 - (Real.log (hw.gradientSq u (C.σ z).val) - f (C.σ z).val) -
        pullbackReductionPotential w f C.q C.coordMap (σ₀ z) :=
  C.log_det_reducedMatrix f hz

example [T3Space X] {f : FunR} {a : ℝ} (hs : IsKahlerRicciShrinker w f a)
    (hhol : ∀ g : Circle, ContMDiff M M ω (fun b : X ↦ g • b))
    (hf : ∀ (g : Circle) (b : X), f (g • b) = f b)
    (hm : ∀ b, hw.momentOperator f a u b = 0) {z : V} (hz : z ∈ C.U) :
    localDDC (circleReductionPotential a (pullbackReductionPotential w f C.q C.coordMap)
      C.y t) z = a • C.reducedForm t z ∧
    -localDDC (fun b ↦ Real.log (C.reducedMatrix b).det.re) z =
      a • C.reducedForm t z - (a * t) • ((2 : ℝ) • localDDC (fun b : V ↦ C.y (t,b)) z) +
        localDDC (C.ricciCorrection f) z :=
  ⟨C.localDDC_circleReductionPotential hs hhol hf hm hz, C.reducedRicci_eq_height hs hhol hf hm hz⟩

end Chart

-- Choose the circle from the shrinker and recover both coefficients of (3.4).
example [T3Space X] [ConnectedSpace X] [NoncompactSpace X]
    {f : FunR} (hs : IsKahlerRicciShrinker w f 1) :
    ∃ (_ : MulAction Circle X) (_ : ContinuousSMul Circle X) (u : FunR)
        (hgen : ∀ (b : X) (q : Chart (m + 1) X), b ∈ q.val.source →
          HasDerivAt (fun s ↦ q.val (Circle.exp s • b))
            (Complex.I • hs.positive.chartGradient u q (q.val b)) 0),
      FaithfulSMul Circle X ∧ ∃ δ > 0, ∀ t ∈ Ioo 0 δ, t ∈ range u ∧
        ∀ x : hs.positive.circleLevel u hgen t, ∃ C : hs.positive.CircleQuotientChart u hgen t x,
          ∀ᶠ z in 𝓝 (0 : V), z ∈ C.U ∧
            HasDerivAt (fun r ↦ C.reducedForm r z)
              ((2 : ℝ) • localDDC (fun b : V ↦ C.y (t,b)) z) t ∧
            C.reducedRicci z = C.reducedForm t z - t • deriv (fun r ↦ C.reducedForm r z) t +
              localDDC (C.ricciCorrection f) z := by
  obtain ⟨act, hc, u, hgen, heff, hhol, hf, _, hm, _, _, _, _, hr, δ, hδ, hreg⟩ :=
    hs.exists_regular_hamiltonian_circle
  refine ⟨act, hc, u, hgen, heff, δ, hδ, fun t ht ↦ ⟨hr t ht.1, fun x ↦ ?_⟩⟩
  obtain ⟨C⟩ := hs.positive.nonempty_circleQuotientChart u hgen hhol t (hreg t ht).1 x
  refine ⟨C, ?_⟩
  simpa only [one_smul, one_mul] using C.eventually_reducedRicci_eq hs hhol hf hm

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.reducedMatrix
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.reducedMatrix_spec
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.contDiffAt_section_comp
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.ricciCorrection
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.contDiffAt_ricciCorrection
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.log_det_reducedMatrix
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.contDiffAt_log_det_reducedMatrix
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.reducedForm_apply
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.reducedRicci
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.localDDC_circleReductionPotential
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.reducedRicci_eq_height
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.eventually_reducedRicci_eq
