module

public import LeanGeometry.GMT.QValued.DLSFlatManifold
import LeanGeometry.GMT.QValued.DLSApproxDiffLocal
import LeanGeometry.GMT.QValued.DLSIntrinsicMetricData
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! # Restriction to an open flat manifold in the coordinate frame -/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter TopologicalSpace TauCeti
open scoped ENNReal Manifold RealInnerProductSpace
attribute [local instance] dls_flat_continuous matchingMetric

variable {m n Q : ℕ} {V : Opens (Source m)} {p : ℝ≥0∞}
local notation "X" => Source m
local notation "μ" => volume.restrict (V : Set X)
local notation "ν" => riemannianVolume 𝓘(ℝ, X) V

/-- Lebesgue Lᵖ on an open set is the same as Riemannian Lᵖ on the
corresponding open manifold with the induced flat metric. -/
theorem dls_flat_memLp_iff (a : V) {Y : Type*} [NormedAddCommGroup Y]
    {u : X → Y} (hm : AEStronglyMeasurable u μ) :
    MemLp (u ∘ (Subtype.val : V → X)) p ν ↔ MemLp u p μ := by
  obtain ⟨c,hc,hc',he⟩ := dls_flat_volume volume a
  have hm' : AEStronglyMeasurable u ((ν).map Subtype.val) := by
    rw [he]
    exact hm.mono_ac Measure.smul_absolutelyContinuous
  rw [← memLp_map_measure_iff hm' measurable_subtype_coe.aemeasurable,he]
  refine ⟨fun h => ?_,fun h => h.smul_measure hc'⟩
  have hh := h.smul_measure (ENNReal.inv_ne_top.mpr hc)
  rwa [← mul_smul,ENNReal.inv_mul_cancel hc hc',one_smul] at hh

set_option maxHeartbeats 700000 in
/-- An intrinsic Euclidean Sobolev map belongs to the frame-based class
on the corresponding flat open manifold. No extension domain is required. -/
theorem MemMetricSobolev.flatManifold (a : V) {f : X → Sym (Source n) Q}
    (hf : MemMetricSobolev V p f) :
    MemDLSRiemannianSobolev (m := m) dlsFlatFrame univ p (f ∘ (Subtype.val : V → X)) := by
  let : MeasurableSpace (Sym (Source n) Q) := borel _
  let : BorelSpace (Sym (Source n) Q) := ⟨rfl⟩
  obtain ⟨hp,hm,b,hb⟩ := hf
  obtain ⟨c,hc,hc',he⟩ := dls_flat_volume volume a
  have hac : (ν).map Subtype.val ≪ μ := by
    rw [he]
    exact Measure.smul_absolutelyContinuous
  have hae {P : X → Prop} (h : ∀ᵐ x ∂μ, P x) : ∀ᵐ x : V ∂ν, P x :=
    ae_of_ae_map measurable_subtype_coe.aemeasurable (hac.ae_le h)
  choose g hg hd hle using fun (T : Sym (Source n) Q) (j : Fin m) => (hb.2 T).2 j
  let G (T : Sym (Source n) Q) (z : V) : X := WithLp.toLp 2 (fun j => g T j z)
  have hmem {u : X → ℝ} (h : MemLp u p μ) :
      MemLp (u ∘ (Subtype.val : V → X)) p ν :=
    (dls_flat_memLp_iff a h.aestronglyMeasurable).mpr h
  unfold MemDLSRiemannianSobolev DLSFrameGradients DLSFrameBound
  simp only [Measure.restrict_univ]
  refine ⟨hp,?_,G,fun T => ⟨hmem (hb.2 T).1,MemLp.of_eval_piLp (fun j => hmem (hg T j)),?_⟩,
    fun j z => b j z,fun j => ⟨hmem (hb.1 j).1,hae (hb.1 j).2,fun T => hae (hle T j)⟩⟩
  · exact (hm.mono_ac hac).comp_aemeasurable measurable_subtype_coe.aemeasurable
  intro x W ho _ _ hs j
  let e := chartAt X x
  have hsub : e '' W ⊆ (V : Set X) := by
    rintro _ ⟨z,_,rfl⟩
    exact z.property
  have hw := e.isOpen_image_of_subset_source ho (subset_closure.trans hs)
  have hv (y : X) (hy : y ∈ e '' W) : ((e.symm y : V) : X) = y := by
    obtain ⟨z,hz,rfl⟩ := hy
    rw [e.left_inv (hs (subset_closure hz))]
    rfl
  have hgrad : g T j =ᵐ[volume.restrict (e '' W)] dlsFramePartial dlsFlatFrame x (G T) j := by
    filter_upwards [ae_restrict_mem hw.measurableSet] with y hy
    rw [dlsFramePartial,dls_flat_chartVector,EuclideanSpace.inner_single_right]
    simpa only [G,one_mul,starRingEnd_apply,star_trivial,WithLp.ofLp_toLp] using
      (congrArg (g T j) (hv y hy)).symm
  refine ⟨((hg T j).mono_measure (Measure.restrict_mono_set volume hsub)).ae_eq hgrad,
    ((hd T j).mono hsub).congr_ae ?_ hgrad⟩
  filter_upwards [ae_restrict_mem hw.measurableSet] with y hy
  exact congrArg (fun z => matchingDist (f z) T) (hv y hy).symm

end LeanGeometry.QValued
