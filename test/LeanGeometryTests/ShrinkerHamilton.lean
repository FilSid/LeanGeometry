module

import LeanGeometry.Geometry.Kahler.GradientPullback
import LeanGeometry.Geometry.Kahler.Hamilton
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler
open scoped Manifold ContDiff

-- Apply to one complete shrinking metric and its own gradient flow.
-- The Hamilton identity allows any additive choice for the potential.
example {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X] {w : ↥(closedForms n X)}
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a c : ℝ}
    (hs : IsKahlerRicciShrinker w f a)
    (hc : ∀ x, hs.positive.scalar x = c)
    (Φ : Flow ℝ X)
    (hflow : ∀ x t (g : Chart n X), Φ t x ∈ g.val.source →
      HasDerivAt (fun s ↦ g.val (Φ s x)) (hs.positive.chartGradient f g (g.val (Φ t x))) t)
    (hreg : ∀ (t : ℝ) (e g : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ g.val.source →
      let F := fun s ↦ g.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (e : Chart n X) {z : Fin n → ℂ} (hz : z ∈ e.val.target) (v : Fin n → ℂ) :
    0 ≤ hs.positive.ricci.val e z ![v,Complex.I • v] := by
  obtain ⟨d,hd⟩ := hs.affine_gradientSq hc
  exact hs.positive.ricci_nonneg_of_gradient_flow hs.scale_pos hs.equation
    hd Φ hflow hreg e hz v

-- The unnormalized Hamilton identity also holds without completeness,
-- scalar constancy or any sign on the scale.
example {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
    (hw : IsPositiveForm w) (he : hw.ricci + ddC n X f = a • w)
    (hA : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z) :
    ∃ C : ℝ, ∀ x, hw.gradientSq f x + 2 * hw.scalar x - 2 * a * f x = C :=
  hw.hamilton_identity he hA

-- No compactness, completeness or soliton data enter the volume calculation.
example {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)
    (e : Chart n X) {z : Fin n → ℂ} (hz : z ∈ e.val.target)
    (ha : DifferentiableAt ℂ (hw.chartGradient f e) z) :
    let A := hw.chartGradient f e
    fderiv ℝ (fun y ↦ Real.log (metricMatrix w e y).det.re) z (Complex.I • A z) =
      2 * (LinearMap.toMatrix' (fderiv ℂ A z).toLinearMap).trace.im :=
  hw.rotated_divergence f e hz ha

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.rotated_divergence
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.scalar_apply
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.hamilton_identity
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.affine_gradientSq
