module

public import LeanGeometry.Bridges.Kahler.DiracVolume
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
import LeanGeometry.Geometry.Kahler.DiracLogChange
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-! # Holomorphic isometries preserve the weighted volume

In each pair of charts the factor in the real change of variables is exactly
the exponential of the correction to the log weight. A countable subcover
gives equality of the Borel measures, including on noncompact manifolds.
-/

public section
namespace LeanGeometry.Kahler

open KAWA MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal

local notation "V(" n ")" => (Fin n → ℂ)

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {E : X ≃ₜ X}

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

omit [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [SigmaCompactSpace X] in
private theorem measurable_image_chart (e : Chart n X) {S : Set X} (hs : MeasurableSet S)
    (he : S ⊆ e.val.source) : MeasurableSet (e.val '' S) := by
  classical
  let g := e.val.target.piecewise e.val.symm (fun _ ↦ e.val.symm 0)
  have hg : Measurable g :=
    e.val.continuousOn_symm.measurable_piecewise continuousOn_const e.val.open_target.measurableSet
  have h : e.val '' S = e.val.target ∩ g ⁻¹' S := by
    rw [← inter_eq_self_of_subset_right he, e.val.image_source_inter_eq',
      inter_eq_self_of_subset_right he]
    ext y
    by_cases hy : y ∈ e.val.target <;> simp [g, hy]
  rw [h]
  exact e.val.open_target.measurableSet.inter (hg hs)

/-- Chart mass formula with one normalization for every Borel subset of every chart. -/
theorem IsPositiveForm.exists_weightedVolume_chart_mass (hw : IsPositiveForm w)
    (f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯) (μ : Measure V(n)) [μ.IsAddHaarMeasure] :
    letI : MeasurableSpace X := borel X
    ∃ c > (0 : ℝ), ∀ (e : Chart n X) {S : Set X}, MeasurableSet S → S ⊆ e.val.source →
      hw.weightedVolume f S =
        ∫⁻ z in e.val '' S, ENNReal.ofReal (c * Real.exp (chartLogWeight w f e z)) ∂μ := by
  obtain ⟨c, hc, hchart⟩ := hw.exists_weightedVolume_chart_model f μ
  refine ⟨c, hc, fun e S hs he ↦ ?_⟩
  let K := e.val '' S
  have hk := measurable_image_chart e hs he
  have ht : K ⊆ e.val.target := image_subset_iff.mpr fun _ hx ↦ e.val.map_source (he hx)
  have h := hchart e hk ht
  rw [e.val.injOn.preimage_image_inter he] at h
  have hsymm : AEMeasurable e.val.symm ((μ.restrict K).withDensity
      (fun z ↦ ENNReal.ofReal (c * Real.exp (chartLogWeight w f e z)))) :=
    ((e.val.continuousOn_symm.mono ht).aemeasurable hk).mono_ac
      (withDensity_absolutelyContinuous _ _)
  rw [← Measure.restrict_apply_univ S, h, Measure.map_apply_of_aemeasurable hsymm MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

private theorem chart_mass_image (hw : IsPositiveForm w) (hf : ∀ x, f (E x) = f x)
    (hi : ∀ (e q : Chart n X) z, z ∈ e.val.target → E (e.val.symm z) ∈ q.val.source →
      let H := q.val ∘ E ∘ e.val.symm
      ContDiffAt ℂ ω H z ∧ ∀ a b, w.val e z ![a, b] =
        w.val q (H z) ![fderiv ℂ H z a, fderiv ℂ H z b])
    (e q : Chart n X) {S : Set X} (hs : MeasurableSet S)
    (he : S ⊆ e.val.source) (hq : E '' S ⊆ q.val.source) :
    hw.weightedVolume f (E '' S) = hw.weightedVolume f S := by
  obtain ⟨c, -, hchart⟩ := hw.exists_weightedVolume_chart_mass f volume
  let H := q.val ∘ E ∘ e.val.symm
  let J := fun z ↦ LinearMap.toMatrix' (fderiv ℂ H z).toLinearMap
  have hmem (z) (hz : z ∈ e.val '' S) : z ∈ e.val.target ∧ E (e.val.symm z) ∈ q.val.source := by
    obtain ⟨x, hx, rfl⟩ := hz
    rw [e.val.left_inv (he hx)]
    exact ⟨e.val.map_source (he hx), hq (mem_image_of_mem E hx)⟩
  have hd (z) (hz : z ∈ e.val '' S) : DifferentiableAt ℂ H z :=
    (hi e q z (hmem z hz).1 (hmem z hz).2).1.differentiableAt (by simp)
  have hinj : InjOn H (e.val '' S) := by
    intro z hz t ht h
    exact e.val.symm.injOn (hmem z hz).1 (hmem t ht).1
      (E.injective (q.val.injOn (hmem z hz).2 (hmem t ht).2 h))
  have hset : q.val '' (E '' S) = H '' (e.val '' S) := by
    rw [image_image, image_image]
    exact image_congr fun x hx ↦ by simp only [H, Function.comp_apply, e.val.left_inv (he hx)]
  have hK := measurable_image_chart e hs he
  rw [hchart q (E.measurableEmbedding.measurableSet_image' hs) hq, hchart e hs he, hset,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hK
      (fun z hz ↦ ((hd z hz).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt) hinj]
  refine setLIntegral_congr_fun hK fun z hz ↦ ?_
  have hdet : (fderiv ℝ H z).det = Complex.normSq (J z).det := by
    rw [(hd z hz).fderiv_restrictScalars ℝ]
    change LinearMap.det ((fderiv ℂ H z).toLinearMap.restrictScalars ℝ) =
      Complex.normSq (LinearMap.toMatrix' (fderiv ℂ H z).toLinearMap).det
    rw [LinearMap.det_toMatrix', LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
  obtain ⟨ht, hx⟩ := hmem z hz
  obtain ⟨-, hJ, -, hL⟩ := hw.chartLogWeight_isometry (F := E) (f := f) (g := f) e q ht hx
    E.continuous.continuousAt hf (hi e q)
  have hp : 0 < Complex.normSq (J z).det :=
    Complex.normSq_pos.mpr ((Matrix.isUnit_iff_isUnit_det _).mp hJ).ne_zero
  have hl : chartLogWeight w f e z =
      chartLogWeight w f q (H z) + Real.log (Complex.normSq (J z).det) := hL.self_of_nhds
  rw [hdet, abs_of_pos hp, ← ENNReal.ofReal_mul hp.le, hl, Real.exp_add, Real.exp_log hp,
    mul_left_comm, mul_comm (Complex.normSq (J z).det)]

/-- Every potential-preserving holomorphic isometry preserves the weighted Borel measure. -/
theorem IsPositiveForm.measurePreserving_weightedVolume (hw : IsPositiveForm w)
    (hf : ∀ x, f (E x) = f x)
    (hi : ∀ (e q : Chart n X) z, z ∈ e.val.target → E (e.val.symm z) ∈ q.val.source →
      let H := q.val ∘ E ∘ e.val.symm
      ContDiffAt ℂ ω H z ∧ ∀ a b, w.val e z ![a, b] =
        w.val q (H z) ![fderiv ℂ H z a, fderiv ℂ H z b]) :
    letI : MeasurableSpace X := borel X
    MeasurePreserving E (hw.weightedVolume f) (hw.weightedVolume f) := by
  let e := fun x : X ↦ achart V(n) (E.symm x)
  let q := fun x : X ↦ achart V(n) x
  let U := fun x ↦ (E.symm ⁻¹' (e x).val.source) ∩ (q x).val.source
  have ho (x) : IsOpen (U x) :=
    ((e x).val.open_source.preimage E.symm.continuous).inter (q x).val.open_source
  have hc : univ ⊆ ⋃ x, U x := fun x _ ↦ mem_iUnion.mpr
    ⟨x, mem_chart_source _ _, mem_chart_source _ _⟩
  obtain ⟨s, hs, hcover⟩ := isLindelof_univ.elim_countable_subcover U ho hc
  refine ⟨E.measurable, Measure.ext_of_biUnion_eq_univ hs (univ_subset_iff.mp hcover) ?_⟩
  intro x _
  ext1 T hT
  rw [Measure.restrict_apply hT, Measure.restrict_apply hT,
    Measure.map_apply E.measurable (hT.inter (ho x).measurableSet)]
  let S := E ⁻¹' (T ∩ U x)
  have hS : MeasurableSet S := E.measurable (hT.inter (ho x).measurableSet)
  have he : S ⊆ (e x).val.source := by
    intro y hy
    have h : E.symm (E y) ∈ (e x).val.source := hy.2.1
    rwa [E.symm_apply_apply] at h
  have hE : E '' S = T ∩ U x := E.surjective.image_preimage _
  have hq : E '' S ⊆ (q x).val.source := by
    rw [hE]
    exact fun _ hy ↦ hy.2.2
  exact (chart_mass_image hw hf hi (e x) (q x) hS he hq).symm.trans (congrArg _ hE)

end LeanGeometry.Kahler
