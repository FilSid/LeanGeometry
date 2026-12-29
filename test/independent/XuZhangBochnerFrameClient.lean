import LeanGeometry.Geometry.Kahler.SubmersionBochner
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

example (hw : IsPositiveForm w)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v, 0 ≤ hw.ricci.val e z ![v, Complex.I • v])
    (Z : X → V(d))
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
      (∀ i (e : Chart n X) z, z ∈ e.val.target →
        let D := fderiv ℂ (Z ∘ e.val.symm) z
        D (hw.chartGradient (s i) e z) = Pi.single i 1 ∧
        D (hw.chartGradient (r i) e z) = Complex.I • Pi.single i 1) ∧
      ∀ i (e : Chart n X) y, S y ∈ e.val.target →
        let Hs := chartRealCovDeriv w e (hw.chartRealGradient (s i) e) y
        let Hr := chartRealCovDeriv w e (hw.chartRealGradient (r i) e) y
        LinearMap.trace ℝ E Hs.toLinearMap = 0 ∧ LinearMap.trace ℝ E Hr.toLinearMap = 0 ∧
        ∀ v, Hs v = 0 ∧ Hr v = 0 := by
  obtain ⟨s, r, hz, hJ, ds, dr, hs, hr, hsr, hD⟩ :=
    hw.exists_parallel_frame_of_holomorphic_submersion hR Z hhol (fun e z h ↦ by
      obtain ⟨H,hH,hb⟩ := hsub e z h
      exact ⟨H,hH,hb.surjOn⟩)
  refine ⟨s, r, fun i x ↦ ?_, fun i x ↦ ?_, hsr, fun i e z h ↦ ?_, fun i e y hy ↦ ?_⟩
  · rw [hz x i]
    simp
  · rw [← hw.gradientPair_self, ← hw.gradientPair_self, hs, hr, ite_eq_left rfl]
    exact ⟨rfl,rfl⟩
  · dsimp only
    rw [hJ i e z h, map_smul, hD i e z h]
    exact ⟨rfl,rfl⟩
  · have ps : chartRealCovDeriv w e (hw.chartRealGradient (s i) e) y = 0 :=
      ContinuousLinearMap.ext (ds i e y hy)
    have pr : chartRealCovDeriv w e (hw.chartRealGradient (r i) e) y = 0 :=
      ContinuousLinearMap.ext (dr i e y hy)
    dsimp only
    rw [ps, pr]
    simp

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_parallel_frame_of_holomorphic_submersion
#print axioms LeanGeometry.Kahler.IsPositiveForm.exists_parallel_frame_of_holomorphic_submersion
