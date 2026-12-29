module

public import LeanGeometry.Geometry.Kahler.RotatedGradientTrajectory
public import LeanGeometry.Geometry.Kahler.FlowPairing
public import LeanGeometry.Geometry.Complex.RealModel
import LeanGeometry.Bridges.Kahler.CompleteGradientFlow
import LeanGeometry.Geometry.Kahler.FlowVariation
import LeanGeometry.Geometry.Kahler.GradientCartan
import LeanGeometry.Geometry.Kahler.RescaledPotential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Preservation of the Kähler form by the Hamiltonian flow

The first variational equation differentiates the pulled-back form
along the rotated gradient. Cartan's identity cancels the derivative.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Set Filter Complex IsManifold
open scoped Manifold ContDiff Topology

local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))
variable {n m : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace V(n) X] [ChartedSpace V(m) Y] [IsManifold I(n) ω X] [IsManifold I(m) ω Y]

/-- A holomorphic map is analytic in any two charts valid at the source
and image points. -/
theorem contDiffAt_comp_charts {P : X → Y} (hP : ContMDiff I(n) I(m) ω P)
    (e : Chart n X) (q : Chart m Y) {z : V(n)} (hz : z ∈ e.val.target)
    (hq : P (e.val.symm z) ∈ q.val.source) :
    ContDiffAt ℂ ω (q.val ∘ P ∘ e.val.symm) z :=
  contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_of_mem_maximalAtlas (subset_maximalAtlas q.property) hq).comp z
      ((hP _).comp z (contMDiffAt_symm_of_mem_maximalAtlas (subset_maximalAtlas e.property) hz)))

section Pairing

local notation "J" => realEuclideanModel n
variable {w : ↥(closedForms n X)} (hw : IsPositiveForm w)
    (f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯) (Φ : Flow ℝ X)
    (hγ : ∀ x, hw.IsRotatedGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hsm : ContMDiff (𝓘(ℝ).prod (realEuclideanModel n)) (realEuclideanModel n) ∞
      (Function.uncurry Φ))
    (hh : ∀ t, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (Φ t))

include hγ hsm hh

/-- The pulled-back Kähler form has zero derivative along a holomorphic
flow of the rotated gradient. -/
theorem IsPositiveForm.hasDerivAt_pullbackPairing_of_rotated_gradient_flow
    (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target) (u v : V(n)) (t : ℝ) :
    HasDerivAt (fun s ↦ pullbackPairing w (Φ s) e z u v) 0 t := by
  let q := achart V(n) (Φ t (e.val.symm z))
  have hq : Φ t (e.val.symm z) ∈ q.val.source := mem_chart_source V(n) _
  let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
  let G := I • hw.chartGradient f q
  have hx : F t z ∈ q.val.target := q.val.map_source hq
  have hv (y : V(n)) (hy : Φ t (e.val.symm y) ∈ q.val.source) :
      HasDerivAt (fun s ↦ F s y) (G (F t y)) t :=
    (hγ _ t trivial).2 q hy
  have hc (s : ℝ) : Continuous (Φ s) := Φ.continuous_toFun s
  have hvel : ∀ᶠ y in 𝓝 z, HasDerivAt (fun s ↦ F s y) (G (F t y)) t :=
    (((hc t).continuousAt.comp (e.val.continuousAt_symm hz)).eventually
      (q.val.open_source.eventually_mem hq)).mono fun y hy ↦ hv y hy
  have hG : DifferentiableAt ℝ G (F t z) :=
    ((hw.chartGradient_smooth f q hx).differentiableAt (by simp)).const_smul I
  have hd := hasDerivAt_flow_fderiv F G ((contDiffAt_flow_in_charts hsm e q z t hz hq).of_le (by simp))
    hG hvel
  have hω := ((w.property.2.1 q _ hx).1.differentiableAt (by simp)).hasFDerivAt
  have h := hasDerivAt_two_form (hω.comp_hasDerivAt t (hv z hq)) (hd u) (hd v)
  simp only [Function.comp_apply] at h
  rw [← hw.rotated_gradient_cartan f q hx (fderiv ℝ (F t) z u) (fderiv ℝ (F t) z v)] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [(hγ _ t trivial).1.eventually (q.val.open_source.eventually_mem hq)]
    with s hs
  have hD : DifferentiableAt ℂ (F s) z :=
    (contDiffAt_comp_charts (hh s) e q hz hs).differentiableAt (by simp)
  rw [pullbackPairing_apply w (hc s) e q hz hs hD, hD.fderiv_restrictScalars ℝ]
  rfl

/-- A holomorphic rotated-gradient flow preserves the Kähler form. -/
theorem IsPositiveForm.pullbackPairing_eq_of_rotated_gradient_flow
    (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target) (u v : V(n)) (t : ℝ) :
    pullbackPairing w (Φ t) e z u v = w.val e z ![u,v] := by
  have h := fun s ↦ hw.hasDerivAt_pullbackPairing_of_rotated_gradient_flow f Φ hγ hsm hh
    e hz u v s
  exact (is_const_of_deriv_eq_zero (fun s ↦ (h s).differentiableAt) (fun s ↦ (h s).deriv) t 0).trans
    (pullbackPairing_zero w Φ e hz u v)

end Pairing
end LeanGeometry.Kahler
