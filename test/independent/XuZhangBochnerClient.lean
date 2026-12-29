import LeanGeometry.Geometry.Kahler.HarmonicBochner
import LeanGeometry.Geometry.Kahler.SubmersionGradientFrame
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Filter
open scoped Manifold ContDiff RealInnerProductSpace Topology
local notation "V(" k ")" => (Fin k → ℂ)
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold 𝓘(ℂ, V(n)) ω X] {w : ↥(closedForms n X)}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "R" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

example (hw : IsPositiveForm w) (u v : R) (h : ∀ x, v x = hw.gradientSq u x)
    (e : Chart n X) (y : E) (hy : S y ∈ e.val.target) :
    let H := chartRealCovDeriv w e (hw.chartRealGradient u e)
    let W := hw.chartRealGradient u e y
    LinearMap.trace ℝ E (chartRealCovDeriv w e (hw.chartRealGradient v e) y).toLinearMap =
      2 * (LinearMap.trace ℝ E ((H y).toLinearMap * (H y).toLinearMap) +
           chartRealMetric hw.ricci e y W W +
           fderiv ℝ (fun z ↦ LinearMap.trace ℝ E (H z).toLinearMap) y W) :=
  hw.chartRealCovDeriv_trace_gradientSq u v h e hy

example (hw : IsPositiveForm w) (u : R) (e : Chart n X) (y : E) (hy : S y ∈ e.val.target)
    (h : V(n) → ℂ) (hh : ContDiffAt ℂ 2 h (S y))
    (hu : u ∘ e.val.symm =ᶠ[𝓝 (S y)] fun z ↦ (h z).re)
    (hm : IsLocalMax (hw.gradientSq u ∘ e.val.symm) (S y))
    (hr : ∀ v, 0 ≤ chartRealMetric hw.ricci e y v v) :
    LinearMap.trace ℝ E (chartRealCovDeriv w e (hw.chartRealGradient u e) y).toLinearMap = 0 ∧
      ∀ p : E, chartRealCovDeriv w e (hw.chartRealGradient u e) y p = 0 := by
  refine ⟨hw.chartRealCovDeriv_gradient_trace_eq_zero_of_re u e hy hh hu, fun p ↦ ?_⟩
  rw [hw.chartRealCovDeriv_gradient_eq_zero_of_re_holomorphicAt u e hy hh hu hm (hr _)]
  rfl

example (hw : IsPositiveForm w) (Z : X → V(d))
    (hhol : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hsub : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let D := fderiv ℂ (Z ∘ e.val.symm) z
      ∃ H : Set V(n), (∀ u v, v ∈ H → realMetricPairing (w.val e z) (T u) (T v) =
        ⟪euclideanModelEquiv d (D u), euclideanModelEquiv d (D v)⟫) ∧
        Set.BijOn D H Set.univ) :
    ∃ s r : Fin d → R,
      (∀ i x, s i x = (Z x i).re ∧ r i x = (Z x i).im) ∧
      (∀ i x, hw.gradientSq (s i) x = 1 ∧ hw.gradientSq (r i) x = 1) ∧
      (∀ i j x, hw.gradientPair (s i) (r j) x = 0) ∧
      ∀ i (e : Chart n X) z, z ∈ e.val.target →
        let D := fderiv ℂ (Z ∘ e.val.symm) z
        D (hw.chartGradient (s i) e z) = Pi.single i 1 ∧
        D (hw.chartGradient (r i) e z) = Complex.I • Pi.single i 1 := by
  obtain ⟨s, r, hz, hJ, hs, hr, hsr, hD⟩ :=
    hw.exists_gradient_frame_of_holomorphic_submersion Z hhol (fun e z h ↦ by
      obtain ⟨H,hH,hb⟩ := hsub e z h
      exact ⟨H,hH,hb.surjOn⟩)
  refine ⟨s, r, fun i x ↦ ?_, fun i x ↦ ?_, hsr, fun i e z h ↦ ?_⟩
  · rw [hz x i]
    simp
  · rw [← hw.gradientPair_self, ← hw.gradientPair_self, hs, hr, ite_eq_left rfl]
    exact ⟨rfl,rfl⟩
  · dsimp only
    rw [hJ i e z h, map_smul, hD i e z h]
    exact ⟨rfl,rfl⟩

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealCovDeriv_trace_gradientSq
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealCovDeriv_gradient_eq_zero_of_harmonic
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealCovDeriv_gradient_trace_eq_zero_of_re
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealCovDeriv_gradient_eq_zero_of_re_holomorphicAt
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealCovDeriv_gradient_eq_zero_of_re_holomorphic
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_gradient_frame_of_holomorphic_submersion
#print axioms LeanGeometry.Kahler.IsPositiveForm.chartRealCovDeriv_trace_gradientSq
#print axioms LeanGeometry.Kahler.IsPositiveForm.chartRealCovDeriv_gradient_eq_zero_of_harmonic
#print axioms LeanGeometry.Kahler.IsPositiveForm.chartRealCovDeriv_gradient_trace_eq_zero_of_re
#print axioms LeanGeometry.Kahler.IsPositiveForm.chartRealCovDeriv_gradient_eq_zero_of_re_holomorphicAt
#print axioms LeanGeometry.Kahler.IsPositiveForm.chartRealCovDeriv_gradient_eq_zero_of_re_holomorphic
#print axioms LeanGeometry.Kahler.IsPositiveForm.exists_gradient_frame_of_holomorphic_submersion
