module

import LeanGeometry.Geometry.Kahler.HorizontalTranslationTransport
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Filter Set
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w)
    (s : FunR) (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn s (fun t ↦ Φ t x) univ)
    (s' : FunR) {c : ℝ} (hs' : ∀ x, hw.gradientPair s' s x = c) (t : ℝ) (x : X) :
    s' (Φ t x) = s' x + t * c :=
  hw.translate_eq_of_gradientPair s Φ hγ s' hs' t x

example (hw : IsPositiveForm w)
    (Φ : Flow ℝ X)
    (hd : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun a ↦ q.val ∘ Φ a ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (hiso : ∀ t (e : Chart n X) z, z ∈ e.val.target → ∀ u v,
      pullbackPairing w (Φ t) e z u v = w.val e z ![u,v])
    (s' : FunR) {c : ℝ} (hs' : ∀ t x, s' (Φ t x) = s' x + t * c)
    (t : ℝ) (e q : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hq : Φ t (e.val.symm z) ∈ q.val.source) :
    let F := q.val ∘ Φ t ∘ e.val.symm
    fderiv ℂ F z (hw.chartGradient s' e z) = hw.chartGradient s' q (F z) :=
  hw.chartGradient_flow_of_translate Φ hd hiso s' hs' t e q hz hq

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.translate_eq_of_gradientPair
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartGradient_flow_of_translate
