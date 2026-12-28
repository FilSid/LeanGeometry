module

public import LeanGeometry.Geometry.Kahler.ComponentPotential
public import LeanGeometry.Geometry.Kahler.PrimitiveOrder
public import LeanGeometry.Geometry.Kahler.VolumeRicci

/-! # Rescaled metrics on open inverse images

A time slice of the primitive restricts as an ordinary smooth scalar
function. Each rescaled metric on the open set is thus expressed
without requiring the flow to preserve that open set.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Filter TopologicalSpace
open scoped Manifold ContDiff ComplexOrder Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR(" Z ")" => C^∞⟮𝓘(ℝ, V), Z; ℝ⟯

/-- Restrict a smooth scalar primitive to an open submanifold. -/
@[expose] noncomputable def primitiveOn (U : Opens X) (p : FunR(X)) : FunR(U) :=
  ⟨_,p.contMDiff.comp contMDiff_subtype_val⟩

/-- Positivity is preserved by restriction. -/
theorem positive_restrictClosed (hw : IsPositiveForm w) (U : Opens X) [hU : Nonempty U] :
    IsPositiveForm (restrictClosed w U) := by
  intro e z hz v hv
  obtain ⟨x,he⟩ := Opens.chart_eq hU e.property
  let f := achart V x.val
  rw [restrictClosed_chart w e f he hz]
  rw [he] at hz
  exact hw f z (f.val.subtypeRestr_target_subset hU hz) v hv

/-- In any induced chart the restricted potential formula gives the
ambient rescaled matrix at the same coordinate point. -/
theorem metricMatrix_restricted_primitive [IsManifold 𝓘(ℂ, V) ω X]
    (w : ↥(closedForms n X)) (Φ : Flow ℝ X) (a t : ℝ) (p : FunR(X))
    (hd : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ u v,
      Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z u v =
        Real.exp (-2 * a * t) * w.val e z ![u,v] + localDDC (p ∘ e.val.symm) z ![u,v])
    (U : Opens X) [hU : Nonempty U] (e : Chart n U) (f : Chart n X)
    (hef : e.val = f.val.subtypeRestr hU) {z : V} (hz : z ∈ e.val.target) :
    metricMatrix (Real.exp (-2 * a * t) • restrictClosed w U + ddC n U (primitiveOn U p)) e z =
      rescaledMetricMatrix w Φ a f z t := by
  have hf : z ∈ f.val.target := by
    rw [hef] at hz
    exact f.val.subtypeRestr_target_subset hU hz
  have he : primitiveOn U p ∘ e.val.symm =ᶠ[𝓝 z] p ∘ f.val.symm := by
    filter_upwards [e.val.open_target.eventually_mem hz] with y hy
    change p (e.val.symm y).val = p (f.val.symm y)
    rw [hef] at hy ⊢
    exact congrArg p (f.val.subtypeRestr_symm_apply hU hy)
  have hdd : (ddC n U (primitiveOn U p)).val e z = localDDC (p ∘ f.val.symm) z :=
    (ddC_apply _ e hz).trans (localDDC_congr he)
  refine metricMatrix_eq_of_eval _ e fun u v ↦ ?_
  rw [← (rescaledMetricMatrix_eval w Φ a f z t).2,hd f z hf]
  change Real.exp (-2 * a * t) * (restrictClosed w U).val e z ![u,v] +
    (ddC n U (primitiveOn U p)).val e z ![u,v] = _
  rw [hdd,restrictClosed_chart w e f hef hz]

/-- Every finite-time form on the open set is positive, and for
nonnegative time it is dominated by the initial restricted metric. -/
theorem positive_restricted_primitive [IsManifold 𝓘(ℂ, V) ω X]
    (hw : IsPositiveForm w) (Φ : Flow ℝ X) (a t : ℝ) (p : FunR(X))
    (hΦ : ∀ (s : ℝ) (e q : Chart n X) z, z ∈ e.val.target → Φ s (e.val.symm z) ∈ q.val.source →
      DifferentiableAt ℂ (q.val ∘ Φ s ∘ e.val.symm) z)
    (hd : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ u v,
      Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z u v =
        Real.exp (-2 * a * t) * w.val e z ![u,v] + localDDC (p ∘ e.val.symm) z ![u,v])
    (hm : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V,
      Antitone (fun s ↦ Real.exp (-2 * a * s) * pullbackPairing w (Φ s) e z v (Complex.I • v)))
    (U : Opens X) [hU : Nonempty U] :
    let W := restrictClosed w U
    let A := Real.exp (-2 * a * t) • W + ddC n U (primitiveOn U p)
    IsPositiveForm A ∧ (0 ≤ t → ∀ (e : Chart n U) z, z ∈ e.val.target →
      (metricMatrix W e z - metricMatrix A e z).PosSemidef) := by
  intro W A
  have h (e : Chart n U) (z : V) (hz : z ∈ e.val.target) :
      (metricMatrix A e z).PosDef ∧ (0 ≤ t → (metricMatrix W e z - metricMatrix A e z).PosSemidef) := by
    obtain ⟨x,he⟩ := Opens.chart_eq hU e.property
    let f := achart V x.val
    have hf : z ∈ f.val.target := by
      rw [he] at hz
      exact f.val.subtypeRestr_target_subset hU hz
    have hW : metricMatrix W e z = metricMatrix w f z := by
      unfold W metricMatrix
      rw [restrictClosed_chart w e f he hz]
    unfold A W
    rw [metricMatrix_restricted_primitive w Φ a t p hd U e f he hz]
    change _ ∧ (0 ≤ t → (metricMatrix W e z - _).PosSemidef)
    rw [hW]
    exact ⟨hw.posDef_rescaledMetricMatrix Φ hΦ a f hf t,
      fun ht ↦ posSemidef_metricMatrix_sub_rescaled w Φ a f hf (hm f z hf) ht⟩
  exact ⟨fun e z hz ↦ (positive_iff_posDef (metricMatrix_isHermitian A e hz)
    (metricMatrix_eval A e hz)).mpr (h e z hz).1,fun ht e z hz ↦ (h e z hz).2 ht⟩

end LeanGeometry.Kahler
