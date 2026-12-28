module

public import LeanGeometry.Bridges.Kahler.PrimitiveVolumeWeight
public import LeanGeometry.Geometry.Kahler.PrimitiveOpenForm

/-! # Restriction of a transported density to any open inverse image

Use the ambient Jacobian at the initial point. The time map may send
the entire open set outside itself.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter MeasureTheory TopologicalSpace
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
local notation "μ(" Z "," a "," h ")" =>
  riemannianVolumeMeasure (I := realEuclideanModel n) (M := Z) (realMetricOfPositive a h)

/-- A normalized determinant ratio on the ambient manifold is the
Radon–Nikodym density of the normalized evolved volume on every
open set where the two forms are positive. -/
theorem IsPositiveForm.withDensity_restricted_primitive (hw : IsPositiveForm w)
    (Φ : Flow ℝ X) (a t : ℝ) (p : FunR)
    (hd : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ u v,
      Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z u v =
        Real.exp (-2 * a * t) * w.val e z ![u,v] + localDDC (p ∘ e.val.symm) z ![u,v])
    (U : Opens X) [hU : Nonempty U] [SigmaCompactSpace U]
    {c : ℝ} (hc : 0 ≤ c) {ρ : X → ℝ}
    (hr : ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ U →
      c * (rescaledMetricMatrix w Φ a e z t).det.re =
        ρ (e.val.symm z) * (metricMatrix w e z).det.re) :
    letI : MeasurableSpace U := borel U
    let W := restrictClosed w U
    let A := Real.exp (-2 * a * t) • W + ddC n U (primitiveOn U p)
    ∀ hA : IsPositiveForm A,
      μ(U,W,positive_restrictClosed hw U).withDensity (fun x ↦ ENNReal.ofReal (ρ x.val)) =
        ENNReal.ofReal c • μ(U,A,hA) := by
  intro W A hA
  let _ : MeasurableSpace U := borel U
  have hW : IsPositiveForm W := positive_restrictClosed hw U
  rw [← hW.withDensity_mixed_const hA hc]
  congr 1
  funext x
  let e := achart V x
  let f := achart V x.val
  let z := e.val x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz : z ∈ e.val.target := e.val.map_source hx
  have he : e.val = f.val.subtypeRestr hU := rfl
  have hf : z ∈ f.val.target := f.val.map_source (mem_chart_source _ _)
  have hfx : f.val.symm z = x.val := f.val.left_inv (mem_chart_source _ _)
  have ht := hr f z hf (by rw [hfx]; exact x.property)
  rw [hfx] at ht
  have hm : metricMatrix W e z = metricMatrix w f z := by
    unfold W metricMatrix
    rw [restrictClosed_chart w e f he hz]
  have hA' : metricMatrix A e z = rescaledMetricMatrix w Φ a f z t :=
    metricMatrix_restricted_primitive w Φ a t p hd U e f he hz
  rw [mixedDensity_apply,mixedDet_const]
  change ENNReal.ofReal (ρ x.val) = ENNReal.ofReal
    (c * ((metricMatrix A e z).det.re / (metricMatrix W e z).det.re))
  rw [hA',hm,← mul_div_assoc,ht,mul_div_cancel_right₀ _ (hw.det_pos f hf).ne']

end LeanGeometry.Kahler
