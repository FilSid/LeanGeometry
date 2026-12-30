module

import LeanGeometry.Bridges.Kahler.ShrinkerReductionDensity
import LeanGeometry.Bridges.Kahler.ShrinkerSolitonCircle
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Complex Matrix Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (w : ↥(closedForms n X)) (f : FunR) (e : Chart n X) (z : V) :
    reductionPotential w f e z = f (e.val.symm z) - Real.log (metricMatrix w e z).det.re :=
  rfl

example (hw : IsPositiveForm w) (f : FunR)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    ContDiffAt ℝ ∞ (reductionPotential w f e) z :=
  hw.reductionPotential_smooth f e hz

example [T3Space X]
    (hs : IsKahlerRicciShrinker w f a)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    localDDC (reductionPotential w f e) z = a • w.val e z :=
  hs.localDDC_reductionPotential e hz

example (hw : IsPositiveForm w) (f u : FunR)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hη : DifferentiableAt ℂ (I • hw.chartGradient u e) z)
    (hi : fderiv ℝ (f ∘ e.val.symm) z (I • hw.chartGradient u e z) = 0)
    (hm : hw.momentOperator f a u (e.val.symm z) = 0) :
    let η := I • hw.chartGradient u e
    let D := LinearMap.toMatrix' (fderiv ℂ η z).toLinearMap
    fderiv ℝ (reductionPotential w f e) z (η z) = 2 * D.trace.re ∧
    fderiv ℝ (reductionPotential w f e) z (I • η z) =
      2 * (I • D).trace.re - 2 * a * u (e.val.symm z) :=
  hw.fderiv_reductionPotential f u e hz hη hi hm

example [MulAction Circle X] [ContinuousSMul Circle X]
    (hw : IsPositiveForm w) (f u : FunR)
    (hhol : ∀ g : Circle, ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, V) ω (fun x : X ↦ g • x))
    (hf : ∀ (g : Circle) (x : X), f (g • x) = f x)
    (hgen : ∀ (x : X) (q : Chart n X), x ∈ q.val.source →
      HasDerivAt (fun t ↦ q.val (Circle.exp t • x)) (I • hw.chartGradient u q (q.val x)) 0)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hm : hw.momentOperator f a u (e.val.symm z) = 0) :
    let η := I • hw.chartGradient u e
    let D := LinearMap.toMatrix' (fderiv ℂ η z).toLinearMap
    ContDiffAt ℂ ω η z ∧
    fderiv ℝ (reductionPotential w f e) z (η z) = 2 * D.trace.re ∧
    fderiv ℝ (reductionPotential w f e) z (I • η z) =
      2 * (I • D).trace.re - 2 * a * u (e.val.symm z) :=
  hw.fderiv_reductionPotential_circle f u hhol hf hgen e hz hm

-- If an original chart already straightens the field, the Jacobian terms vanish.
example (hw : IsPositiveForm w) (f u : FunR) (e : Chart n X) {z η : V} (hz : z ∈ e.val.target)
    (hη : ∀ᶠ y in 𝓝 z, I • hw.chartGradient u e y = η)
    (hi : fderiv ℝ (f ∘ e.val.symm) z η = 0)
    (hm : hw.momentOperator f a u (e.val.symm z) = 0) :
    fderiv ℝ (reductionPotential w f e) z η = 0 ∧
    fderiv ℝ (reductionPotential w f e) z (I • η) = -2 * a * u (e.val.symm z) := by
  have he : I • hw.chartGradient u e =ᶠ[𝓝 z] fun _ ↦ η := hη
  have hd := (differentiableAt_const (𝕜 := ℂ) η).congr_of_eventuallyEq he
  have h := hw.fderiv_reductionPotential f u e hz hd (hη.self_of_nhds.symm ▸ hi) hm
  dsimp only at h
  rw [he.fderiv_eq] at h
  simpa [hη.self_of_nhds] using h

-- One effective action supplied by the soliton gives the stated formulas
-- simultaneously in every chart on the original manifold.
example [T3Space X] [ConnectedSpace X] [NoncompactSpace X]
    (hs : IsKahlerRicciShrinker w f a) :
    ∃ (_ : MulAction Circle X) (_ : ContinuousSMul Circle X) (u : FunR),
      FaithfulSMul Circle X ∧
      (∀ (x : X) (q : Chart n X), x ∈ q.val.source →
        HasDerivAt (fun t ↦ q.val (Circle.exp t • x))
          (I • hs.positive.chartGradient u q (q.val x)) 0) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target →
        let F := reductionPotential w f e
        let η := I • hs.positive.chartGradient u e
        let D := LinearMap.toMatrix' (fderiv ℂ η z).toLinearMap
        ContDiffAt ℝ ∞ F z ∧ localDDC F z = a • w.val e z ∧
        ContDiffAt ℂ ω η z ∧ fderiv ℝ F z (η z) = 2 * D.trace.re ∧
        fderiv ℝ F z (I • η z) = 2 * (I • D).trace.re - 2 * a * u (e.val.symm z) := by
  obtain ⟨act, hc, u, hgen, heff, hhol, hf, -, hm, -⟩ := hs.exists_regular_hamiltonian_circle
  exact ⟨act, hc, u, heff, hgen, fun e z hz ↦ ⟨hs.positive.reductionPotential_smooth f e hz,
    hs.localDDC_reductionPotential e hz,
    hs.positive.fderiv_reductionPotential_circle f u hhol hf hgen e hz (hm _)⟩⟩

assert_no_sorry LeanGeometry.Kahler.reductionPotential
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.reductionPotential_smooth
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.localDDC_reductionPotential
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.fderiv_reductionPotential
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.fderiv_reductionPotential_circle
