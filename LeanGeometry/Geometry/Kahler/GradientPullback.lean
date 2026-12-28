module

public import LeanGeometry.Geometry.Kahler.ShrinkerEvolution
public import LeanGeometry.Geometry.Kahler.ConePositivity
import LeanGeometry.Geometry.Kahler.FlowVariation
import LeanGeometry.Geometry.Kahler.GradientVariation
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# Ricci nonnegativity from the Hamilton identity and the gradient flow

Evaluate the actual metric on transported tangent vectors in a target
chart chosen separately at each time. The chart change law makes this
a single nonnegative scalar function, even for orbits crossing many
charts. The first variation and Cartan formulas supply its derivative.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
  {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a c : ℝ}
local notation "V" => (Fin n → ℂ)

private noncomputable def linePairing (w : ↥(closedForms n X)) (Φ : Flow ℝ X)
    (e : Chart n X) (z v : V) (t : ℝ) : ℝ :=
  let g := achart V (Φ t (e.val.symm z))
  let F := g.val ∘ Φ t ∘ e.val.symm
  w.val g (F z) ![fderiv ℂ F z v, fderiv ℂ F z (Complex.I • v)]

private theorem pairing_eq (w : ↥(closedForms n X)) (Φ : Flow ℝ X) (e g : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (v : V) (t : ℝ) (hg : Φ t (e.val.symm z) ∈ g.val.source)
    (hF : ContDiffAt ℂ 2 (g.val ∘ Φ t ∘ e.val.symm) z) :
    let F := g.val ∘ Φ t ∘ e.val.symm
    linePairing w Φ e z v t = w.val g (F z) ![fderiv ℂ F z v, fderiv ℂ F z (Complex.I • v)] := by
  intro F
  let x := Φ t (e.val.symm z)
  let q := achart V x
  have hq : x ∈ q.val.source := mem_chart_source _ _
  have hgz : g.val.symm (F z) = x := g.val.left_inv hg
  have hx : g.val.symm (F z) ∈ q.val.source := hgz.symm ▸ hq
  have ht : F z ∈ g.val.target := g.val.map_source hg
  have hc : ContinuousAt (Φ t ∘ e.val.symm) z :=
    (Φ.continuous continuous_const continuous_id).continuousAt.comp (e.val.continuousAt_symm hz)
  have he : q.val ∘ Φ t ∘ e.val.symm =ᶠ[𝓝 z] (q.val ∘ g.val.symm) ∘ F := by
    filter_upwards [hc.eventually (g.val.open_source.eventually_mem hg)] with y hy
    exact congrArg q.val (g.val.left_inv hy).symm
  have hd := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp z ((chart_change_contDiffAt g q ht hx).differentiableAt (by simp))
    (hF.differentiableAt two_ne_zero)] at hd
  change w.val q (q.val x) ![fderiv ℂ (q.val ∘ Φ t ∘ e.val.symm) z v,
    fderiv ℂ (q.val ∘ Φ t ∘ e.val.symm) z (Complex.I • v)] = _
  rw [w.property.2.2 g q (F z) ht hx, hgz, hd]
  rfl

private theorem pairing_zero (w : ↥(closedForms n X)) (Φ : Flow ℝ X) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (v : V) :
    linePairing w Φ e z v 0 = w.val e z ![v,Complex.I • v] := by
  have he : Φ 0 (e.val.symm z) ∈ e.val.source := by
    rw [Φ.map_zero_apply]
    exact e.val.map_target hz
  have hF : e.val ∘ Φ 0 ∘ e.val.symm =ᶠ[𝓝 z] id := by
    filter_upwards [e.val.open_target.eventually_mem hz] with y hy
    simp only [Function.comp_apply, Φ.map_zero_apply, e.val.right_inv hy, id_eq]
  have hd : ContDiffAt ℂ 2 (e.val ∘ Φ 0 ∘ e.val.symm) z :=
    contDiffAt_id.congr_of_eventuallyEq hF
  rw [pairing_eq w Φ e e hz v 0 he hd, hF.fderiv_eq (𝕜 := ℂ), hF.eq_of_nhds, fderiv_id]
  rfl

/-- A smooth holomorphic gradient flow satisfying the affine Hamilton
identity forces nonnegative Ricci curvature. No family of metrics or
time derivative of a metric is assumed. -/
theorem IsPositiveForm.ricci_nonneg_of_gradient_flow (hw : IsPositiveForm w)
    (ha : 0 < a) (heq : hw.ricci + ddC n X f = a • w)
    (hid : ∀ x, hw.gradientSq f x = 2 * a * f x - c)
    (Φ : Flow ℝ X)
    (hflow : ∀ x t (g : Chart n X), Φ t x ∈ g.val.source →
      HasDerivAt (fun s ↦ g.val (Φ s x)) (hw.chartGradient f g (g.val (Φ t x))) t)
    (hreg : ∀ (t : ℝ) (e g : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ g.val.source →
      let F := fun s ↦ g.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (v : V) :
    0 ≤ hw.ricci.val e z ![v,Complex.I • v] := by
  have hd := hw.hasDerivAt_gradient_flow Φ hflow f (fun x ↦ 2 * a * f x - c) (by
    intro g y hy
    rw [← hid, hw.gradientSq_apply f g hy, hw.chartGradient_pairing f g hy])
  refine (hw.ricci_nonneg_of_pairing ha heq Φ hd e hz v
    (linePairing w Φ e z v) (pairing_zero w Φ e hz v) ?_ ?_).2
  · intro t
    let g := achart V (Φ t (e.val.symm z))
    have hg : Φ t (e.val.symm z) ∈ g.val.source := mem_chart_source _ _
    rw [pairing_eq w Φ e g hz v t hg (hreg t e g z hz hg).1, map_smul]
    let u := fderiv ℂ (g.val ∘ Φ t ∘ e.val.symm) z v
    by_cases hu : u = 0
    · exact (w.val g _).map_coord_zero (0 : Fin 2) hu |>.ge
    exact (hw g _ (g.val.map_source hg) u hu).le
  intro t
  let g := achart V (Φ t (e.val.symm z))
  have hg : Φ t (e.val.symm z) ∈ g.val.source := mem_chart_source _ _
  let F := fun s ↦ g.val ∘ Φ s ∘ e.val.symm
  let γ := fun s ↦ F s z
  let U := fun (u : V) (s : ℝ) ↦ fderiv ℝ (F s) z u
  have ht : γ t ∈ g.val.target := g.val.map_source hg
  have hc : ContinuousAt (Φ t ∘ e.val.symm) z :=
    (Φ.continuous continuous_const continuous_id).continuousAt.comp (e.val.continuousAt_symm hz)
  have hn : ∀ᶠ y in 𝓝 z, Φ t (e.val.symm y) ∈ g.val.source :=
    hc.eventually (g.val.open_source.eventually_mem hg)
  obtain ⟨hFt,hFt'⟩ := hreg t e g z hz hg
  have hU := hasDerivAt_flow_fderiv F (hw.chartGradient f g) hFt'
    ((hw.chartGradient_smooth f g ht).differentiableAt (by simp))
    (hn.mono fun y hy ↦ hflow _ _ g hy)
  have hvar := hw.hasDerivAt_pairing f g γ (U v) (U (Complex.I • v)) ht
    (hflow _ _ g hg) (hU v) (hU (Complex.I • v))
  have he : f ∘ Φ t ∘ e.val.symm =ᶠ[𝓝 z] (f ∘ g.val.symm) ∘ F t := by
    filter_upwards [hn] with y hy
    exact congrArg f (g.val.left_inv hy).symm
  have hp : localDDC (f ∘ Φ t ∘ e.val.symm) z ![v, Complex.I • v] =
      (ddC n X f).val g (γ t) ![U v t, U (Complex.I • v) t] := by
    have hft : DifferentiableAt ℂ (F t) z := hFt.differentiableAt two_ne_zero
    rw [localDDC_congr he, ddC_apply f g ht]
    unfold U localDDC
    rw [hft.fderiv_restrictScalars ℝ]
    exact extDeriv_dC_comp_complex ((smooth_in_chart f g ht).of_le (by simp)) hFt _ _
  rw [hp]
  apply hvar.congr_of_eventuallyEq
  have hs : Continuous (fun s ↦ Φ s (e.val.symm z)) := Φ.continuous continuous_id continuous_const
  filter_upwards [hs.continuousAt.eventually (g.val.open_source.eventually_mem hg)] with s hs'
  have hFs : ContDiffAt ℂ 2 (F s) z := (hreg s e g z hz hs').1
  rw [pairing_eq w Φ e g hz v s hs' hFs]
  unfold U
  rw [(hFs.differentiableAt two_ne_zero).fderiv_restrictScalars ℝ]
  rfl

end LeanGeometry.Kahler
