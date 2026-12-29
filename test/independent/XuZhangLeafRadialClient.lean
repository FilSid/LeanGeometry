import LeanGeometry.Geometry.Kahler.HorizontalRadial

open KAWA LeanGeometry.Kahler Matrix Filter
open scoped Topology Manifold ContDiff RealInnerProductSpace

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}

local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "T" => euclideanModelEquiv d

example (hw : IsPositiveForm w) (Z : X → Fin d → ℂ)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (p : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯) (hp : ∀ x, 2 * p x = ∑ i, ‖Z x i‖ ^ 2)
    (e : Chart n X) (y : E) (hy : S y ∈ e.val.target)
    (U V : E → E) (hu : DifferentiableAt ℝ U y) (hv : DifferentiableAt ℝ V y) :
    let P := fun x : E ↦ (metricMatrix w e (S x))⁻¹ * metricMatrix (ddC n X p) e (S x)
    let F := T ∘ (Z ∘ e.val.symm) ∘ S
    P y ^ 2 = P y →
    (∀ᶠ x in 𝓝 y, P x *ᵥ S (U x) = S (U x)) →
    (∀ᶠ x in 𝓝 y, P x *ᵥ S (V x) = S (V x)) →
    (∀ u v, chartRealMetric (ddC n X p) e y u v = ⟪fderiv ℝ F y u, fderiv ℝ F y v⟫) ∧
    S (VectorField.lieBracket ℝ U V y) ∈ Set.range (P y).mulVec ∧
    S (chartRealCovDeriv w e V y (U y)) ∈ Set.range (P y).mulVec := by
  intro P F hid hU hV
  obtain ⟨hL,hD⟩ := hw.horizontal_of_half_sum_norm_sq Z hh p hp e hy hu hv hU hV hid
  exact ⟨chartRealMetric_ddC_half_sum_norm_sq Z hh p hp e hy, ⟨_, hL⟩, ⟨_, hD⟩⟩

#print axioms LeanGeometry.Kahler.chartRealMetric_ddC_half_sum_norm_sq
#print axioms LeanGeometry.Kahler.IsPositiveForm.horizontal_of_half_sum_norm_sq
