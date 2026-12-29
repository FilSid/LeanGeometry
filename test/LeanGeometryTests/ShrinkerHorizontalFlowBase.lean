module

import LeanGeometry.Geometry.Kahler.HorizontalFlowBase
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix Filter Set
open scoped ContDiff Manifold Topology
open Real (exp)

local notation "V(" j ")" => (Fin j → ℂ)
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold 𝓘(ℂ, V(n)) ω X] {w : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

example (hw : IsPositiveForm w)
    (f G p : FunR) {a : ℝ} (ha : a ≠ 0) (hp : ∀ x, p x = G x / a)
    (Ψ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn p (fun t ↦ Ψ t x) univ)
    {Z : X → V(d)} (hh : ContMDiff 𝓘(ℂ, V(n)) 𝓘(ℂ, V(d)) ω Z)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ i,
      fderiv ℂ (Z ∘ e.val.symm) z (hw.chartGradient f e z) i = (a : ℂ) * Z (e.val.symm z) i)
    (hproj : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℂ (Z ∘ e.val.symm) z (hw.chartGradient G e z) =
      fderiv ℂ (Z ∘ e.val.symm) z (hw.chartGradient f e z)) :
    ∀ t x, Z (Ψ t x) = exp t • Z x :=
  hw.dilation_of_projected_gradient f G p ha hp Ψ hγ hh hRate hproj

example {Y E : Type*} [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (Ψ : Flow ℝ Y)
    {Z : Y → E} (hc : Continuous Z) (hk : IsCompact (Z ⁻¹' {0}))
    (hZ : ∀ t x, Z (Ψ t x) = exp t • Z x) {p : Y → ℝ} (hp : Continuous p)
    {b : ℝ} (hb : 0 < b) (hscale : ∀ t x, p (Ψ t x) = exp (b * t) * p x)
    {R : Y → Y} (ht : ∀ x, Tendsto (fun t ↦ Ψ t x) atBot (𝓝 (R x)))
    (hfix : ∀ x, p x = 0 → R x = x) :
    (∀ x, Z (R x) = 0) ∧ (∀ x, Z x = 0 → p x = 0 ∧ R x = x) :=
  retraction_of_dilations Ψ hc hk hZ hp hb hscale ht hfix

assert_no_sorry IsPositiveForm.dilation_of_projected_gradient
assert_no_sorry retraction_of_dilations
