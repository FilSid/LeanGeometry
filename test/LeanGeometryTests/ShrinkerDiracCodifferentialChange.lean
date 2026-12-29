module

import LeanGeometry.Geometry.Kahler.DiracCodifferentialChange
import LeanGeometry.Geometry.Kahler.DiracLogChange
import Mathlib.Util.AssertNoSorry

open KAWA Matrix LeanGeometry.Kahler LeanGeometry.Exterior
open scoped ContDiff Manifold Matrix.Norms.Elementwise Topology

variable {n : ℕ}

example (B : Fin n → M n) (hB : ∀ i j k, B i k j = B j k i) :
    ∑ i, annihilate i * infinitesimal (B i) = ∑ i, (B i).trace • annihilate i :=
  sum_annihilate_mul_infinitesimal B hB

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {A : E → M n} {x : E}
    (hA : DifferentiableAt ℂ A x) (hi : IsUnit (A x)) (v : E) :
    wirtinger (fun y ↦ (Real.log (Complex.normSq (A y).det) : ℂ)) x v =
      ((A x)⁻¹ * fderiv ℂ A x v).trace :=
  wirtinger_log_normSq_det hA hi v

variable {H : (Fin n → ℂ) → Fin n → ℂ} {z : Fin n → ℂ} {L R : (Fin n → ℂ) → ℝ}
local notation "J" => (fun y ↦ LinearMap.toMatrix' (ContinuousLinearMap.toLinearMap (fderiv ℂ H y)))

example {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] {u : (Fin n → ℂ) → F}
    (hu : DifferentiableAt ℝ u (H z)) (hR : DifferentiableAt ℝ R (H z))
    (hH : DifferentiableAt ℂ H z) (i : Fin n) :
    weightedPartial (R ∘ H) i (u ∘ H) z =
      ∑ k, J z k i • weightedPartial R k u (H z) :=
  weightedPartial_comp hu hR hH i

variable {u v : (Fin n → ℂ) → Finset (Fin n) → ℂ}

example (hH : ContDiffAt ℂ 2 H z) (hJ : IsUnit (J z))
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v (H z))
    (hvu : ∀ᶠ y in 𝓝 z, v (H y) = lift (J y) *ᵥ u y)
    (hR : DifferentiableAt ℝ R (H z))
    (hL : ∀ᶠ y in 𝓝 z, L y = R (H y) + Real.log (Complex.normSq (J y).det)) :
    polyCodifferential R v (H z) = lift (J z) *ᵥ polyCodifferential L u z :=
  polyCodifferential_change hH hJ hu hv hvu hR hL

example {G K : (Fin n → ℂ) → M n} (hH : ContDiffAt ℂ 2 H z) (hJ : IsUnit (J z))
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v (H z))
    (hvu : ∀ᶠ y in 𝓝 z, v (H y) = lift (J y) *ᵥ u y)
    (hG : G z = (J z)ᴴ * K (H z) * J z) (hR : DifferentiableAt ℝ R (H z))
    (hL : ∀ᶠ y in 𝓝 z, L y = R (H y) + Real.log (Complex.normSq (J y).det)) :
    polyDirac K R v (H z) = lift (J z) *ᵥ polyDirac G L u z :=
  polyDirac_change hH hJ hu hv hvu hG hR hL

-- The chart formula supplies precisely the local metric and density transformation laws.
example {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)} (hw : IsPositiveForm w)
    (f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯) (e q : Chart n X)
    (hz : z ∈ e.val.target) (hq : e.val.symm z ∈ q.val.source) :
    let T := q.val ∘ e.val.symm
    let A := fun y ↦ LinearMap.toMatrix' (fderiv ℂ T y).toLinearMap
    DifferentiableAt ℝ u z → DifferentiableAt ℝ v (T z) →
    (∀ᶠ y in 𝓝 z, v (T y) = lift (A y) *ᵥ u y) →
    polyDirac (metricMatrix w q) (chartLogWeight w f q) v (T z) =
      lift (A z) *ᵥ polyDirac (metricMatrix w e) (chartLogWeight w f e) u z := by
  intro T A hu hv hvu
  obtain ⟨hT, hi, hG, hL⟩ := hw.chartLogWeight_change f e q hz hq
  have hR := (hw.chartLogWeight_smooth f q (q.val.map_source hq)).differentiableAt (by simp)
  exact polyDirac_change (hT.of_le (by simp)) hi hu hv hvu hG hR hL

assert_no_sorry sum_annihilate_mul_infinitesimal
assert_no_sorry wirtinger_log_normSq_det
assert_no_sorry weightedPartial_comp
assert_no_sorry polyCodifferential_change
assert_no_sorry polyDirac_change
