module

public import LeanGeometry.GMT.QValued.DLSVariationCompact
import LeanGeometry.GMT.QValued.DLSProbeGradient
import LeanGeometry.GMT.QValued.DLSProbeSobolev
import LeanGeometry.GMT.QValued.DLSJoin
import LeanGeometry.GMT.QValued.DLSScalarLocality
import TauCeti.Analysis.Sobolev.W1p.Extension

/-! # Pasting a fixed-trace competitor on an arbitrary open subdomain -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TauCeti TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

variable {U : Opens (Source m)}
local notation "μU" => volume.restrict (U : Set (Source m))

/-- Replace a map by a competitor on the smaller open set. -/
@[expose] def dlsPaste {α : Type*} (U : Opens (Source m)) (f g : Source m → α) :
    Source m → α := by
  classical
  exact (U : Set (Source m)).piecewise g f

theorem dlsPaste_of_mem {α : Type*} {x : Source m} (hx : x ∈ U) (f g : Source m → α) :
    dlsPaste U f g x = g x := by
  classical
  exact piecewise_eq_of_mem _ _ _ hx

theorem dlsPaste_of_notMem {α : Type*} {x : Source m} (hx : x ∉ U) (f g : Source m → α) :
    dlsPaste U f g x = f x := by
  classical
  exact piecewise_eq_of_notMem _ _ _ hx

private theorem paste_ae_in {P : Source m → Prop} (h : ∀ᵐ x ∂μU, P x) :
    ∀ᵐ x ∂μΩ, x ∈ U → P x :=
  ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).mp h)

/-- Zero extension of each probe difference gives an admissible global variation. -/
theorem SameSobolevTrace.paste (h : SameSobolevTrace U g f) (hU : U ≤ Ω) :
    SameSobolevTrace Ω (dlsPaste U f g) f := by
  intro T
  obtain ⟨w,hw⟩ := h T
  refine ⟨W1p0.extendByZeroL hU w,?_⟩
  rw [W1p0.valueL_apply,W1p0.value_extendByZeroL]
  apply (coeFn_extendByZeroLpₗᵢ ℝ U.isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hU) (W1p.value (w : W1p volume U 2))).trans
  rw [W1p0.valueL_apply] at hw
  filter_upwards [paste_ae_in (Ω := Ω) hw] with x hx
  by_cases h' : x ∈ U
  · rw [indicator_of_mem h',dlsPaste_of_mem h']
    exact hx h'
  · rw [indicator_of_notMem h',dlsPaste_of_notMem h',sub_self]


variable {b c : Fin m → Source m → ℝ}

/-- Sobolev membership across the interface follows from zero-trace
pasting. Locality of scalar weak derivatives then gives a piecewise bound,
including on a boundary of positive measure. -/
theorem IsSobolevBound.paste (hb : IsBounded (Ω : Set (Source m))) (hU : U ≤ Ω)
    (hf : IsSobolevBound Ω 2 f b) (hg : IsSobolevBound U 2 g c)
    (htr : SameSobolevTrace U g f) :
    IsSobolevBound Ω 2 (dlsPaste U f g) (fun j => dlsPaste U (b j) (c j)) := by
  classical
  have hs := SetLike.coe_subset_coe.mpr hU
  have hl := Measure.restrict_mono hs (le_refl (volume : Measure (Source m)))
  constructor
  · intro j
    constructor
    · exact MemLp.piecewise U.isOpen.measurableSet.nullMeasurableSet
        (by rw [Measure.restrict_restrict_of_subset hs]; exact (hg.1 j).1)
        ((hf.1 j).1.mono_measure Measure.restrict_le_self)
    · filter_upwards [(hf.1 j).2,paste_ae_in (Ω := Ω) (hg.1 j).2] with x hx hy
      by_cases h : x ∈ U
      · rw [dlsPaste_of_mem h]
        exact hy h
      · rw [dlsPaste_of_notMem h]
        exact hx
  intro T
  obtain ⟨w,hw⟩ := htr.paste hU T
  let wf := dlsProbeW1p (hf.memMetric (by norm_num)) T
  let W : W1p volume Ω 2 := w.val + wf
  let v x := matchingDist (dlsPaste U f g x) T
  have hv : (W1p.value W : Source m → ℝ) =ᵐ[μΩ] v := by
    rw [← W1p.valueL_apply,show W = w.val + wf from rfl,map_add]
    apply (Lp.coeFn_add _ _).trans
    filter_upwards [hw,dlsProbeW1p_value (hf.memMetric (by norm_num)) T] with x hx hy
    rw [Pi.add_apply,W1p.valueL_apply,← W1p0.valueL_apply]
    unfold wf
    rw [hx,hy,sub_add_cancel]
  have hv' : MemLp v 2 μΩ := (Lp.memLp _).ae_eq hv
  let G (j : Fin m) (x : Source m) := W1p.gradient W x j
  have hG (j) : MemLp (G j) 2 μΩ :=
    (Lp.memLp (W1p.gradient W)).continuousLinearMap_comp
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin m => ℝ) j)
  have hd (j) : IsWeakPartial Ω v (G j) j := dls_weakPartial_of_w1p W hv j
  choose F hF hdF hleF using (hf.2 T).2
  choose H hH hdH hleH using (hg.2 T).2
  refine ⟨hv',fun j => ⟨G j,hG j,hd j,?_⟩⟩
  have he := dls_partial_eq_on hb (by norm_num) hv' (hf.2 T).1 hG hF hd hdF j
  have he' := dls_partial_eq_on (Ω := U) (hb.subset hs) (by norm_num)
    (hv'.mono_measure hl) (hg.2 T).1 (fun i => (hG i).mono_measure hl) hH
    (fun i => (hd i).mono hs) hdH j
  filter_upwards [he,hleF j,paste_ae_in (Ω := Ω) he',paste_ae_in (Ω := Ω) (hleH j)]
    with x hx hy hx' hy'
  by_cases h : x ∈ U
  · rw [dlsPaste_of_mem h,hx' h (by unfold v; rw [dlsPaste_of_mem h])]
    exact hy' h
  · rw [dlsPaste_of_notMem h,hx (by unfold v; rw [dlsPaste_of_notMem h])]
    exact hy

end LeanGeometry.QValued
