module

public import LeanGeometry.GMT.QValued.DLSVariationGluing
import LeanGeometry.GMT.QValued.DLSJoin

/-! # Locality of Dirichlet minimization by pasting and energy cancellation -/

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

variable {b c : Fin m → Source m → ℝ} {p : ℝ≥0∞}

/-- Restriction preserves minimality of the directional bound. Use the
same countable dense family of probes before and after restriction. -/
theorem IsLeastSobolevBound.mono (h : IsLeastSobolevBound Ω p f b)
    (hb : IsBounded (Ω : Set (Source m))) (hp : 1 ≤ p) (hU : U ≤ Ω) :
    IsLeastSobolevBound U p f b := by
  let : ProperSpace (Sym (Source n) Q) := matching_properSpace
  let : Nonempty (Sym (Source n) Q) := ⟨f 0⟩
  let T := denseSeq (Sym (Source n) Q)
  have ht : DenseRange T := denseRange_denseSeq _
  have hf := h.1.memMetric hp
  have hs := SetLike.coe_subset_coe.mpr hU
  have hl := Measure.restrict_mono hs (le_refl (volume : Measure (Source m)))
  choose G hG hd _ using fun j k => (h.1.2 (T k)).2 j
  have h₁ := hf.isLeastSobolevBound_iSup Ω.isOpen hb ht
    (g := G) (fun j k => ⟨hG j k,hd j k⟩)
  have h₂ := (hf.mono hs).isLeastSobolevBound_iSup U.isOpen (hb.subset hs) ht
    (g := G) (fun j k => ⟨(hG j k).mono_measure hl,(hd j k).mono hs⟩)
  constructor
  · refine ⟨fun j => ⟨(h.1.1 j).1.mono_measure hl,ae_mono hl (h.1.1 j).2⟩,fun t =>
      ⟨(h.1.2 t).1.mono_measure hl, fun j => ?_⟩⟩
    obtain ⟨v,hv,hv',hdv⟩ := (h.1.2 t).2 j
    exact ⟨v,hv.mono_measure hl,hv'.mono hs,ae_mono hl hdv⟩
  intro c hc j
  filter_upwards [ae_mono hl (h.2 _ h₁.1 j),h₂.2 c hc j] with x hx hy using hx.trans hy

private theorem density_integrable (h : IsLeastSobolevBound Ω 2 f b) :
    IntegrableOn (fun x => ∑ j, (b j x) ^ 2) (Ω : Set (Source m)) volume :=
  integrable_finsetSum _ fun j _ => (h.1.1 j).1.integrable_sq

/-- At coincidence points the two least energy densities agree a.e. -/
theorem IsLeastSobolevBound.sq_sum_eq_on_eq (hb : IsBounded (Ω : Set (Source m)))
    (hf : IsLeastSobolevBound Ω 2 f b) (hg : IsLeastSobolevBound Ω 2 g c) :
    ∀ᵐ x ∂μΩ, f x = g x → (∑ j, (b j x)^2) = ∑ j, (c j x)^2 := by
  have h := ae_all_iff.mpr fun j => IsLeastSobolevBound.ae_eq_on_eq hb
    (hf.1.memMetric (by norm_num)) (hg.1.memMetric (by norm_num)) hf hg j
  filter_upwards [h] with x hx he
  exact Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) (hx j he)


/-- The energy of a fixed-trace replacement is exactly the energy of the
outer map minus the old interior energy plus the new interior energy. -/
theorem HasDirichletEnergy.paste {D d e : ℝ} (hf : HasDirichletEnergy Ω f D)
    (hb : IsBounded (Ω : Set (Source m))) (hU : U ≤ Ω) (hd : HasDirichletEnergy U f d)
    (hg : HasDirichletEnergy U g e) (ht : SameSobolevTrace U g f) :
    HasDirichletEnergy Ω (dlsPaste U f g) (D - d + e) := by
  have hs := SetLike.coe_subset_coe.mpr hU
  obtain ⟨hf,b,hb',rfl⟩ := hf
  obtain ⟨-,c,hc,rfl⟩ := hg
  have h := (IsSobolevBound.paste hb hU hb'.1 hc.1 ht).memMetric (by norm_num)
  obtain ⟨_,⟨-,w,hw,rfl⟩,-⟩ := h.existsUnique_dirichletEnergy Ω.isOpen hb
  refine ⟨h,w,hw,?_⟩
  have hd' : HasDirichletEnergy U f (∫ x in (U : Set (Source m)), ∑ j, (b j x)^2) :=
    ⟨hf.mono hs,b,hb'.mono hb (by norm_num) hU,rfl⟩
  have hin : (∫ x in (U : Set (Source m)), ∑ j, (w j x)^2) =
      ∫ x in (U : Set (Source m)), ∑ j, (c j x)^2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet,
      IsLeastSobolevBound.sq_sum_eq_on_eq (Ω := U) (hb.subset hs)
        (hw.mono hb (by norm_num) hU) hc] with x hx hh
    exact hh (dlsPaste_of_mem hx _ _)
  have hout : (∫ x in (Ω : Set (Source m)) \ U, ∑ j, (b j x)^2) =
      ∫ x in (Ω : Set (Source m)) \ U, ∑ j, (w j x)^2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (Ω.isOpen.measurableSet.diff U.isOpen.measurableSet),
      ae_restrict_of_ae_restrict_of_subset sdiff_subset
        (IsLeastSobolevBound.sq_sum_eq_on_eq hb hb' hw)] with x hx hh
    exact hh (dlsPaste_of_notMem hx.2 _ _).symm
  rw [hd.unique hd',← setIntegral_sdiff U.isOpen.measurableSet (density_integrable hb') hs,
    hout,setIntegral_sdiff U.isOpen.measurableSet (density_integrable hw) hs,hin,sub_add_cancel]

/-- A Dirichlet minimizer on a bounded open set minimizes on every open
subset. No regularity of either boundary or compact containment is needed. -/
theorem IsDirMinimizing.mono (hmin : IsDirMinimizing Ω f)
    (hb : IsBounded (Ω : Set (Source m))) (hU : U ≤ Ω) : IsDirMinimizing U f := by
  obtain ⟨D,hD,hbest⟩ := hmin
  have hs := SetLike.coe_subset_coe.mpr hU
  obtain ⟨d,hd,-⟩ := (hD.1.mono hs).existsUnique_dirichletEnergy U.isOpen (hb.subset hs)
  refine ⟨d,hd,fun g e hg ht => ?_⟩
  have h := hbest _ _ (hD.paste hb hU hd hg ht) (ht.paste hU)
  linarith

end LeanGeometry.QValued
