module

import LeanGeometry.Geometry.Kahler.HorizontalLeviPullback
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Complex Filter Matrix Set
open scoped Topology Manifold ContDiff

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V(" k ")" => (Fin k → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

example (p : FunR) (e : Chart n X) {A : V(n) → V(d)} {H : V(d) → ℝ}
    {z : V(n)} (hz : z ∈ e.val.target)
    (hA : ContDiffAt ℂ 2 A z) (hH : ContDiffAt ℝ 2 H (A z))
    (hp : p ∘ e.val.symm =ᶠ[𝓝 z] H ∘ A) (u v : V(n)) :
    (ddC n X p).val e z ![u, v] = localDDC H (A z) ![fderiv ℂ A z u, fderiv ℂ A z v] :=
  ddC_apply_of_eventuallyEq_comp p e hz hA hH hp u v

example (p : FunR) (e : Chart n X) {A : V(n) → V(d)} {H : V(d) → ℝ}
    {y : E} (hy : S y ∈ e.val.target)
    (hA : ContDiffAt ℂ 2 A (S y)) (hH : ContDiffAt ℝ 2 H (A (S y)))
    (hp : p ∘ e.val.symm =ᶠ[𝓝 (S y)] H ∘ A) (u v : E) :
    let F := A ∘ S
    chartRealMetric (ddC n X p) e y u v =
      localDDC H (A (S y)) ![fderiv ℝ F y u, I • fderiv ℝ F y v] :=
  chartRealMetric_ddC_of_eventuallyEq_comp p e hy hA hH hp u v

example (p : FunR) (e : Chart n X) {A : V(n) → V(d)} {H : V(d) → ℝ}
    (hw : IsPositiveForm w) {z : V(n)} (hz : z ∈ e.val.target)
    (hA : ContDiffAt ℂ 2 A z) (hH : ContDiffAt ℝ 2 H (A z))
    (hp : p ∘ e.val.symm =ᶠ[𝓝 z] H ∘ A)
    (hpos : ∀ v, localDDC H (A z) ![v, I • v] = 0 → v = 0) :
    let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
    let D := fderiv ℂ A z
    (∀ u, P *ᵥ u = 0 ↔ D u = 0) ∧
    (∀ u, (∀ v, (ddC n X p).val e z ![u, v] = 0) ↔ D u = 0) ∧
    (∀ u v, P *ᵥ u = u → w.val e z ![u, I • v] = localDDC H (A z) ![D u, I • D v]) :=
  hw.horizontal_isometry_of_local_levi_pullback p e hz hA hH hp hpos

-- Positive Levi form at a single base point. Test the geometric formulation
-- using the image of the projection in place of its fixed space.
example (p : FunR) (e : Chart n X) {A : V(n) → V(d)} {H : V(d) → ℝ}
    (hw : IsPositiveForm w) {z : V(n)} (hz : z ∈ e.val.target)
    (hA : ContDiffAt ℂ 2 A z) (hH : ContDiffAt ℝ 2 H (A z))
    (hp : p ∘ e.val.symm =ᶠ[𝓝 z] H ∘ A)
    (hpos : ∀ v, v ≠ 0 → 0 < localDDC H (A z) ![v, I • v]) :
    let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
    let D := fderiv ℂ A z
    P ^ 2 = P → ∀ u ∈ range P.mulVec, ∀ v,
      localDDC H (A z) ![D u, I • D v] = w.val e z ![u, I • v] := by
  intro P D hP
  obtain ⟨-, -, hi⟩ := hw.horizontal_isometry_of_local_levi_pullback p e hz hA hH hp
    (fun v hv ↦ Classical.byContradiction fun hn ↦ (hpos v hn).ne' hv)
  rintro _ ⟨u, rfl⟩ v
  exact (hi _ v (by rw [mulVec_mulVec, ← sq, hP])).symm

example (p : FunR) (e : Chart n X) {A : V(n) → V(d)} {H : V(d) → ℝ}
    (hw : IsPositiveForm w) {y : E} (hy : S y ∈ e.val.target)
    (hA : ContDiffAt ℂ 2 A (S y)) (hH : ContDiffAt ℝ 3 H (A (S y)))
    (hp : p ∘ e.val.symm =ᶠ[𝓝 (S y)] H ∘ A)
    (hpos : ∀ v, localDDC H (A (S y)) ![v, I • v] = 0 → v = 0)
    {U W : E → E} (hu : DifferentiableAt ℝ U y) (hv : DifferentiableAt ℝ W y)
    (hU : ∀ᶠ x in 𝓝 y, ((metricMatrix w e (S x))⁻¹ * metricMatrix (ddC n X p) e (S x)) *ᵥ
      S (U x) = S (U x))
    (hV : ∀ᶠ x in 𝓝 y, ((metricMatrix w e (S x))⁻¹ * metricMatrix (ddC n X p) e (S x)) *ᵥ
      S (W x) = S (W x)) :
    let P := (metricMatrix w e (S y))⁻¹ * metricMatrix (ddC n X p) e (S y)
    let L := fderiv ℝ W y (U y) - fderiv ℝ U y (W y)
    let D := chartRealCovDeriv w e W y (U y)
    P ^ 2 = P → P *ᵥ S L = S L ∧ P *ᵥ S D = S D :=
  hw.horizontal_of_local_levi_pullback p e hy hA hH hp hpos hu hv hU hV

example (Z : X → V(d))
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (p : FunR) (H : V(d) → ℝ) (hH : ContDiff ℝ ∞ H) (hp : ∀ x, p x = H (Z x))
    (e : Chart n X)
    {z : V(n)} (hz : z ∈ e.val.target) (u v : V(n)) :
    let D := fderiv ℂ (Z ∘ e.val.symm) z
    (ddC n X p).val e z ![u, v] = localDDC H (Z (e.val.symm z)) ![D u, D v] :=
  ddC_apply_of_comp_holomorphic Z hh p H hH hp e hz u v

example (Z : X → V(d))
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (p : FunR) (H : V(d) → ℝ) (hH : ContDiff ℝ ∞ H) (hp : ∀ x, p x = H (Z x))
    (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (u v : E) :
    let F := (Z ∘ e.val.symm) ∘ S
    chartRealMetric (ddC n X p) e y u v =
      localDDC H (F y) ![fderiv ℝ F y u, I • fderiv ℝ F y v] :=
  chartRealMetric_ddC_of_comp_holomorphic Z hh p H hH hp e hy u v

example (Z : X → V(d))
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (p : FunR) (H : V(d) → ℝ) (hH : ContDiff ℝ ∞ H) (hp : ∀ x, p x = H (Z x))
    (e : Chart n X)
    (hw : IsPositiveForm w) (hpos : ∀ q v, localDDC H q ![v, I • v] = 0 → v = 0)
    {y : E} (hy : S y ∈ e.val.target)
    {U W : E → E} (hu : DifferentiableAt ℝ U y) (hv : DifferentiableAt ℝ W y)
    (hU : ∀ᶠ x in 𝓝 y, ((metricMatrix w e (S x))⁻¹ * metricMatrix (ddC n X p) e (S x)) *ᵥ
      S (U x) = S (U x))
    (hV : ∀ᶠ x in 𝓝 y, ((metricMatrix w e (S x))⁻¹ * metricMatrix (ddC n X p) e (S x)) *ᵥ
      S (W x) = S (W x)) :
    let P := (metricMatrix w e (S y))⁻¹ * metricMatrix (ddC n X p) e (S y)
    let L := fderiv ℝ W y (U y) - fderiv ℝ U y (W y)
    let D := chartRealCovDeriv w e W y (U y)
    P ^ 2 = P → P *ᵥ S L = S L ∧ P *ᵥ S D = S D :=
  hw.horizontal_of_levi_pullback Z hh p H hH hp hpos e hy hu hv hU hV

assert_no_sorry ddC_apply_of_eventuallyEq_comp
assert_no_sorry ddC_apply_of_comp_holomorphic
assert_no_sorry chartRealMetric_ddC_of_eventuallyEq_comp
assert_no_sorry chartRealMetric_ddC_of_comp_holomorphic
assert_no_sorry IsPositiveForm.horizontal_isometry_of_local_levi_pullback
assert_no_sorry IsPositiveForm.horizontal_of_local_levi_pullback
assert_no_sorry IsPositiveForm.horizontal_of_levi_pullback
