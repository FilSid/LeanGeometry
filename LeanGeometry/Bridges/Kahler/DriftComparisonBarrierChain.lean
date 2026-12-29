module

public import LeanGeometry.Geometry.Kahler.ConeDrift
import LeanGeometry.Geometry.Kahler.GradientDivergence
import LeanGeometry.Geometry.Kahler.GradientComposition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Ring

/-! # The scalar chain rule for the weighted Kähler Laplacian -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Filter Matrix Complex
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private theorem chartGradient_comp (hw : IsPositiveForm w) (p r : FunR) {g : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hr : ⇑r = g ∘ p) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    hw.chartGradient r e z = deriv g (p (e.val.symm z)) • hw.chartGradient p e z := by
  have hDeriv := (hg (p (e.val.symm z))).hasDerivAt.comp_hasFDerivAt z
    ((smooth_in_chart p e hz).differentiableAt (by simp)).hasFDerivAt
  have hdc : (globalDC n X r).val e z =
      deriv g (p (e.val.symm z)) • (globalDC n X p).val e z := by
    apply ContinuousAlternatingMap.ext
    intro a
    simp only [ContinuousAlternatingMap.smul_apply, globalDC_apply _ e hz, hr, Function.comp_assoc]
    rw [hDeriv.fderiv, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  unfold chartGradient
  rw [hdc, map_smul, smul_comm (2 : ℝ)]

/-- The drift Laplacian of a smooth scalar composition. -/
theorem driftLaplacian_comp (hw : IsPositiveForm w) (f p r : FunR) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hr : ⇑r = g ∘ p) (x : X) :
    hw.driftLaplacian f r x = deriv g (p x) * hw.driftLaplacian f p x +
      deriv (deriv g) (p x) * hw.gradientSq p x := by
  let e := achart V x
  let z := e.val x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz : z ∈ e.val.target := e.val.map_source hx
  have hg' : ContDiff ℝ ∞ (deriv g) := contDiff_infty_iff_deriv.mp hg |>.2
  have hd := hg.differentiable (by simp)
  let t : FunR := ⟨deriv g ∘ p, hg'.comp_contMDiff p.contMDiff⟩
  have he : (fun y ↦ (1 : FunR) (e.val.symm y) • hw.chartGradient r e y) =ᶠ[𝓝 z]
      fun y ↦ t (e.val.symm y) • hw.chartGradient p e y := by
    filter_upwards [e.val.open_target.eventually_mem hz] with y hy
    change (1 : ℝ) • hw.chartGradient r e y = deriv g (p (e.val.symm y)) • hw.chartGradient p e y
    rw [one_smul, hw.chartGradient_comp p r hd hr e hy]
  have h1 : hw.gradientPair 1 r (e.val.symm z) = 0 := by
    rw [hw.gradientPair_apply 1 r e hz,
      show (1 : FunR) ∘ e.val.symm = Function.const V (1 : ℝ) from rfl, fderiv_const]
    rfl
  have htrace := hw.scaledGradient_divergence 1 r e hz
  dsimp only at htrace
  have hez := he.self_of_nhds
  dsimp only at hez
  rw [he.fderiv_eq, hez, h1, show (1 : FunR) (e.val.symm z) = (1 : ℝ) from rfl,
    one_mul, add_zero] at htrace
  have hscaled := hw.scaledGradient_divergence t p e hz
  dsimp only at hscaled
  rw [hscaled, e.val.left_inv hx] at htrace
  have hLap (q : FunR) := hw.driftLaplacian_apply f q e hz
  rw [e.val.left_inv hx] at hLap
  rw [hLap r, hLap p, ← htrace, hw.gradientPair_comm f r,
    hw.gradientPair_comp_left p f r hr.eventuallyEq (hd (p x)).hasDerivAt,
    hw.gradientPair_comp_left p p t (EventuallyEq.refl _ _)
      ((hg'.differentiable (by simp)) (p x)).hasDerivAt, hw.gradientPair_self,
    hw.gradientPair_comm p f]
  change deriv g (p x) * _ + _ - _ = _
  ring

end LeanGeometry.Kahler.IsPositiveForm
