module

public import LeanGeometry.Geometry.Kahler.GradientVariation
public import LeanGeometry.Geometry.Kahler.GradientTrajectory
public import Mathlib.Dynamics.Flow
import LeanGeometry.Geometry.Kahler.FlowVariation

/-! # Variation of the actual pullback under a holomorphic gradient flow

Pull back on two vectors in a fixed source chart and allow the target
chart to change with time. In each local expression the varying tangent
vectors are the spatial differential of the time map.
-/

public section
namespace LeanGeometry.Kahler
open KAWA Filter Set
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

omit [IsManifold 𝓘(ℂ, V) ω X] in
/-- Pairing of a pulled back form in a given source chart. -/
@[expose] noncomputable def pullbackPairing (b : ↥(closedForms n X)) (P : X → X)
    (e : Chart n X) (z u v : V) : ℝ :=
  let q := achart V (P (e.val.symm z))
  let F := q.val ∘ P ∘ e.val.symm
  b.val q (F z) ![fderiv ℂ F z u, fderiv ℂ F z v]

/-- Compute the pairing in any target chart around the image. -/
theorem pullbackPairing_apply (b : ↥(closedForms n X)) {P : X → X} (hc : Continuous P)
    (e q : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hq : P (e.val.symm z) ∈ q.val.source) (hd : DifferentiableAt ℂ (q.val ∘ P ∘ e.val.symm) z)
    (u v : V) :
    let F := q.val ∘ P ∘ e.val.symm
    pullbackPairing b P e z u v = b.val q (F z) ![fderiv ℂ F z u, fderiv ℂ F z v] := by
  intro F
  let a := achart V (P (e.val.symm z))
  have ha : P (e.val.symm z) ∈ a.val.source := mem_chart_source _ _
  have hq' : F z ∈ q.val.target := q.val.map_source hq
  have hqa : q.val.symm (F z) ∈ a.val.source := by
    rwa [show q.val.symm (F z) = _ from q.val.left_inv hq]
  have he : a.val ∘ P ∘ e.val.symm =ᶠ[𝓝 z] (a.val ∘ q.val.symm) ∘ F := by
    filter_upwards [(hc.continuousAt.comp (e.val.continuousAt_symm hz)).eventually
      (q.val.open_source.eventually_mem hq)] with y hy
    simp only [F,Function.comp_apply,q.val.left_inv (show P (e.val.symm y) ∈ q.val.source from hy)]
  have hder := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp z ((chart_change_contDiffAt q a hq' hqa).differentiableAt (by simp)) hd] at hder
  rw [b.property.2.2 q a _ hq' hqa, show q.val.symm (F z) = _ from q.val.left_inv hq]
  change b.val a _ ![fderiv ℂ (a.val ∘ P ∘ e.val.symm) z u,
    fderiv ℂ (a.val ∘ P ∘ e.val.symm) z v] = _
  rw [hder]
  rfl

/-- Differentiation in time commutes with the change of target chart.
The derivative is twice the pullback of the complex Hessian. -/
theorem IsPositiveForm.hasDerivAt_pullbackPairing (hw : IsPositiveForm w) (f : FunR)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (u v : V) (t : ℝ) :
    HasDerivAt (fun s ↦ pullbackPairing w (Φ s) e z u v)
      (2 * pullbackPairing (ddC n X f) (Φ t) e z u v) t := by
  let q := achart V (Φ t (e.val.symm z))
  have hq : Φ t (e.val.symm z) ∈ q.val.source := mem_chart_source _ _
  let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
  let G := hw.chartGradient f q
  have hv (s : ℝ) (y : V) (hy : Φ s (e.val.symm y) ∈ q.val.source) :
      HasDerivAt (fun r ↦ F r y) (G (F s y)) s :=
    (hγ _ _ trivial).2 q hy
  have hc (s : ℝ) : Continuous (Φ s) := Φ.continuous continuous_const continuous_id
  have hvel : ∀ᶠ y in 𝓝 z, HasDerivAt (fun s ↦ F s y) (G (F t y)) t :=
    (((hc t).continuousAt.comp (e.val.continuousAt_symm hz)).eventually
      (q.val.open_source.eventually_mem hq)).mono fun y hy ↦ hv t y hy
  have ht : F t z ∈ q.val.target := q.val.map_source hq
  have hd := hasDerivAt_flow_fderiv F G (hreg t e q z hz hq).2
    ((hw.chartGradient_smooth f q ht).differentiableAt (by simp)) hvel
  have h := hw.hasDerivAt_pairing f q (fun s ↦ F s z)
    (fun s ↦ fderiv ℝ (F s) z u) (fun s ↦ fderiv ℝ (F s) z v) ht (hv t z hq) (hd u) (hd v)
  have he (b : ↥(closedForms n X)) (s : ℝ) (hs : Φ s (e.val.symm z) ∈ q.val.source) :
      pullbackPairing b (Φ s) e z u v =
        b.val q (F s z) ![fderiv ℝ (F s) z u, fderiv ℝ (F s) z v] := by
    have hD : DifferentiableAt ℂ (F s) z := (hreg s e q z hz hs).1.differentiableAt two_ne_zero
    rw [pullbackPairing_apply b (hc s) e q hz hs hD, hD.fderiv_restrictScalars ℝ]
    rfl
  rw [he _ t hq]
  apply h.congr_of_eventuallyEq
  exact ((hγ _ t trivial).1.eventually (q.val.open_source.eventually_mem hq)).mono (he w)

end LeanGeometry.Kahler
