module

public import LeanGeometry.Geometry.Kahler.InverseMetric
public import LeanGeometry.Geometry.Kahler.MetricTrace
import Mathlib.Topology.Instances.Matrix

/-! # Extension of the projection identity

For a smooth potential an almost everywhere projection of prescribed
rank in each Euclidean chart gives an everywhere projection of the
same rank, also across the exceptional fibers of the projection.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix MeasureTheory Filter
open scoped Manifold ContDiff Topology ComplexOrder Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "q" => euclideanModelEquiv n

/-- The normalized complex Hessian of a smooth potential is a projection
of constant trace if these identities hold almost everywhere. -/
theorem IsPositiveForm.projection_of_ae (hw : IsPositiveForm w)
    (g : C^∞⟮𝓘(ℝ, V), X; ℝ⟯) (e : Chart n X) {d : ℕ}
    (ha : ∀ᵐ y ∂MeasureTheory.volume.restrict (potentialDomain e ⊤),
      let z := (euclideanModelEquiv n).symm y
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X g) e z
      P ^ 2 = P ∧ P.trace = (d : ℂ)) :
    ∀ z ∈ e.val.target, let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X g) e z
      P ^ 2 = P ∧ P.trace = (d : ℂ) := by
  let D := potentialDomain e ⊤
  let P (y : E) := let z := (euclideanModelEquiv n).symm y
    (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X g) e z
  have hc : ContinuousOn P D := by
    intro y hy
    let z := (euclideanModelEquiv n).symm y
    have hz : z ∈ e.val.target := hy.1
    have hi : ContinuousAt Ring.inverse (metricMatrix w e z).det := by
      simp only [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (hw.posDef e hz).det_pos.ne'
    have hA := (continuousAt_matrix_inv _ hi).comp (metricMatrix_smooth w e hz).continuousAt
    have hB := (metricMatrix_smooth (ddC n X g) e hz).continuousAt
    exact ((hA.mul hB).comp (euclideanModelEquiv n).symm.continuousAt).continuousWithinAt
  have ht : Continuous (fun m : M ↦ m.trace) := continuous_id.matrix_trace
  have hsq : (fun y ↦ P y ^ 2) =ᵐ[MeasureTheory.volume.restrict D] P := ha.mono fun _ h ↦ h.1
  have htr : (fun y ↦ (P y).trace) =ᵐ[MeasureTheory.volume.restrict D] fun _ ↦ (d : ℂ) := ha.mono fun _ h ↦ h.2
  intro z hz
  have hmem : q z ∈ D :=
    ⟨show (euclideanModelEquiv n).symm (q z) ∈ e.val.target by rwa [ContinuousLinearEquiv.symm_apply_apply], trivial⟩
  have h₁ := Measure.eqOn_open_of_ae_eq hsq D.isOpen (hc.pow 2) hc hmem
  have h₂ := Measure.eqOn_open_of_ae_eq htr D.isOpen
    (ht.comp_continuousOn hc) continuousOn_const hmem
  simpa only [P,ContinuousLinearEquiv.symm_apply_apply] using And.intro h₁ h₂

end LeanGeometry.Kahler
