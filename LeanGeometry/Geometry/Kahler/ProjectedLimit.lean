module

public import LeanGeometry.Geometry.Kahler.ProjectionGradient
public import LeanGeometry.Geometry.Kahler.SmoothProjection
import Mathlib.Topology.Instances.Matrix

/-! # Gradient length from the weak limit on a shrinker

The normalized limiting primitive has a classical complex Hessian.
Almost everywhere identification of its matrix suffices to determine
the differential of the limiting potential at every point.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix MeasureTheory
open scoped Manifold ContDiff ComplexOrder Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "q" => euclideanModelEquiv n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- A projection identity almost everywhere together with the orbit and
gradient formulas for the limiting tensor gives the projection, its
trace and the squared gradient length everywhere. -/
theorem IsPositiveForm.gradientSq_of_ae_projection (hw : IsPositiveForm w)
    (f G p : FunR) (e : Chart n X) {a : ℝ} {d : ℕ} (L : V → M)
    (ha : ∀ᵐ y ∂MeasureTheory.volume.restrict (potentialDomain e ⊤),
      let z := (euclideanModelEquiv n).symm y
      let P := (metricMatrix w e z)⁻¹ * L z
      L z = metricMatrix (ddC n X p) e z ∧ P ^ 2 = P ∧ P.trace = (d : ℂ))
    (hg : ∀ z ∈ e.val.target,
      let Q := hw.chartGradient f e z
      fderiv ℝ (G ∘ e.val.symm) z Q = 2 * a * G (e.val.symm z) ∧
      ∀ v, fderiv ℝ (G ∘ e.val.symm) z v = 2 * (star Q ⬝ᵥ (L z *ᵥ v)).re) :
    ∀ z ∈ e.val.target,
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      P ^ 2 = P ∧ P.trace = (d : ℂ) ∧
      hw.chartGradient G e z = P *ᵥ hw.chartGradient f e z ∧
      hw.gradientSq G (e.val.symm z) = 2 * a * G (e.val.symm z) := by
  let D := potentialDomain e ⊤
  let Q := hw.chartGradient f e
  let B := metricMatrix (ddC n X p) e
  have hp := hw.projection_of_ae p e (d := d) (by
    filter_upwards [ha] with y hy
    dsimp only at hy ⊢
    rw [← hy.1]
    exact hy.2)
  intro z hz
  obtain ⟨h₁,h₂⟩ := hp z hz
  refine ⟨h₁,h₂,hw.chartGradient_of_projection f G e hz
    (metricMatrix_isHermitian _ e hz) h₁ (fun v ↦ ?_) (hg z hz).1⟩
  let F (t : V) := fderiv ℝ (G ∘ e.val.symm) t v
  let H (t : V) := 2 * (star (Q t) ⬝ᵥ (B t *ᵥ v)).re
  have he : F ∘ (euclideanModelEquiv n).symm =ᵐ[MeasureTheory.volume.restrict D]
      H ∘ (euclideanModelEquiv n).symm := by
    filter_upwards [ha,ae_restrict_mem D.isOpen.measurableSet] with y hy hyD
    let t := (euclideanModelEquiv n).symm y
    exact ((hg t hyD.1).2 v).trans (congrArg (fun A : M ↦ 2 * (star (Q t) ⬝ᵥ (A *ᵥ v)).re) hy.1)
  have hF : ContinuousOn F e.val.target := fun t ht ↦
    (((smooth_in_chart G e ht).continuousAt_fderiv (by simp)).clm_apply
      continuousAt_const).continuousWithinAt
  have hH : ContinuousOn H e.val.target := by
    have h : Continuous (fun s : V × M ↦ 2 * (star s.1 ⬝ᵥ (s.2 *ᵥ v)).re) :=
      continuous_const.mul (Complex.continuous_re.comp
        (continuous_fst.star.dotProduct (continuous_snd.matrix_mulVec continuous_const)))
    exact fun t ht ↦ (h.continuousAt.comp
      (((hw.chartGradient_smooth f e ht).continuousAt).prodMk_nhds
        (metricMatrix_smooth (ddC n X p) e ht).continuousAt)).continuousWithinAt
  have hm : Set.MapsTo (euclideanModelEquiv n).symm D e.val.target := fun _ hy ↦ hy.1
  have hz' : q z ∈ D :=
    ⟨show (euclideanModelEquiv n).symm (q z) ∈ e.val.target by
      rwa [ContinuousLinearEquiv.symm_apply_apply],trivial⟩
  have h := Measure.eqOn_open_of_ae_eq he D.isOpen
    (hF.comp (euclideanModelEquiv n).symm.continuous.continuousOn hm)
    (hH.comp (euclideanModelEquiv n).symm.continuous.continuousOn hm) hz'
  simpa only [Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply] using h

end LeanGeometry.Kahler
