module

public import LeanGeometry.Geometry.Kahler.HorizontalLeviPullback
public import LeanGeometry.Geometry.Kahler.HermitianFlatCoordinates
public import LeanGeometry.Geometry.Kahler.ConeGradient

/-! # Euclidean coordinates transferred from a horizontal leaf

The base form is the Levi form of the descended potential. An entire
horizontal section with constant induced metric identifies this form at
every point with the metric at the center of the leaf. One complex
linear change of coordinates works on the whole base. The energy
identity then recovers the normalized potential in these coordinates.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex
open scoped ContDiff Manifold RealInnerProductSpace

local notation "V(" j ")" => (Fin j → ℂ)
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold 𝓘(ℂ, V(n)) ω X] {w : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯
local notation "T" => euclideanModelEquiv n
local notation "B" => euclideanModelEquiv d

/-- On horizontal first arguments the ambient pairing agrees with
the pairing from the base. No positivity on the base is needed. -/
theorem IsPositiveForm.pairing_eq_levi_of_horizontal (hw : IsPositiveForm w)
    (Z : X → V(d))
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (p : FunR) (H : V(d) → ℝ) (hH : ContDiff ℝ ∞ H) (hp : ∀ x, p x = H (Z x))
    (e : Chart n X) {z} (hz : z ∈ e.val.target) (u v : V(n))
    (hu : ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z) *ᵥ u = u) :
    let D := fderiv ℂ (Z ∘ e.val.symm) z
    w.val e z ![u, I • v] = localDDC H (Z (e.val.symm z)) ![D u, I • D v] := by
  have hy : (T).symm (T z) ∈ e.val.target := by rwa [ContinuousLinearEquiv.symm_apply_apply]
  have h := hw.chartRealMetric_raised (ddC n X p) e hy (T u) (T v)
  simpa only [chartRealMetric, realMetricPairing_apply, ContinuousLinearEquiv.symm_apply_apply,
    hu, ddC_apply_of_comp_holomorphic Z hh p H hH hp e hz, map_smul] using h

/-- The induced constant metric of one global horizontal leaf gives a
single holomorphic Euclidean coordinate system for the base metric. -/
theorem IsPositiveForm.exists_flat_coordinates_of_horizontal_section (hw : IsPositiveForm w)
    (Z : X → V(d))
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (p : FunR) (H : V(d) → ℝ) (hH : ContDiff ℝ ∞ H) (hp : ∀ x, p x = H (Z x))
    (L : V(d) → X) (hL : ∀ z, Z (L z) = z)
    (ht : ∀ (e : Chart n X) t, L t ∈ e.val.source →
      let z := e.val (L t)
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      let D := fderiv ℂ (Z ∘ e.val.symm) z
      let J := fderiv ℂ (e.val ∘ L) t
      (∀ v, D (J v) = v) ∧ (∀ v, P *ᵥ J v = J v) ∧
      ∀ q : Chart n X, L 0 ∈ q.val.source → ∀ u v,
        w.val e z ![J u, J v] =
          w.val q (q.val (L 0)) ![fderiv ℂ (q.val ∘ L) 0 u, fderiv ℂ (q.val ∘ L) 0 v]) :
    ∃ A : V(d) ≃L[ℂ] V(d),
      (∀ z u v, localDDC H z ![u, I • v] = ⟪B (A u), B (A v)⟫) ∧
      ∀ z u, localDDC H z ![u, I • u] = ∑ i, ‖A u i‖ ^ 2 := by
  let q := achart V(n) (L 0)
  have hq : L 0 ∈ q.val.source := mem_chart_source _ _
  let J₀ := fderiv ℂ (q.val ∘ L) 0
  have hj : Function.Injective J₀ :=
    (show Function.LeftInverse (fderiv ℂ (Z ∘ q.val.symm) (q.val (L 0))) J₀ from
      (ht q 0 hq).1).injective
  obtain ⟨A, hA, hnorm⟩ := hw.exists_euclidean_coordinates q (q.val.map_source hq) J₀ hj
  have hb (t u v : V(d)) :
      localDDC H t ![u, I • v] = w.val q (q.val (L 0)) ![J₀ u, I • J₀ v] := by
    let e := achart V(n) (L t)
    have he : L t ∈ e.val.source := mem_chart_source _ _
    obtain ⟨hd, hhoriz, heq⟩ := ht e t he
    let J := fderiv ℂ (e.val ∘ L) t
    have h := hw.pairing_eq_levi_of_horizontal Z hh p H hH hp e (e.val.map_source he)
      (J u) (J v) (hhoriz u)
    dsimp only at h
    rw [e.val.left_inv he, hL, hd u, hd v] at h
    rw [← h, ← map_smul, ← map_smul]
    exact heq q hq u (I • v)
  exact ⟨A, fun t u v ↦ (hb t u v).trans (hA u v), fun t u ↦ (hb t u u).trans (hnorm u)⟩

/-- Recover the quadratic potential from the horizontal Euler vector,
the energy identity and the squared norm in the base coordinates. -/
theorem IsPositiveForm.two_mul_eq_norm_sq_of_horizontal_gradient (hw : IsPositiveForm w)
    (Z : X → V(d))
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (p : FunR) (H : V(d) → ℝ) (hH : ContDiff ℝ ∞ H) (hp : ∀ x, p x = H (Z x))
    (hsq : ∀ x, hw.gradientSq p x = 2 * p x)
    (hg : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let Q := hw.chartGradient p e z
      ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z) *ᵥ Q = Q ∧
      fderiv ℂ (Z ∘ e.val.symm) z Q = Z (e.val.symm z))
    (A : V(d) → V(d)) (hA : ∀ z u, localDDC H z ![u, I • u] = ∑ i, ‖A u i‖ ^ 2)
    (x : X) : 2 * p x = ∑ i, ‖A (Z x) i‖ ^ 2 := by
  let e := achart V(n) x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  obtain ⟨hP, hd⟩ := hg e _ hz
  have h := hw.pairing_eq_levi_of_horizontal Z hh p H hH hp e hz
    (hw.chartGradient p e (e.val x)) (hw.chartGradient p e (e.val x)) hP
  dsimp only at h
  rwa [← hw.gradientSq_apply p e hz, hd, hA, hsq, e.val.left_inv hx] at h

end LeanGeometry.Kahler
