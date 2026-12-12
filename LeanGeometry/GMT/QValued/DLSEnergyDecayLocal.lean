module

public import LeanGeometry.GMT.QValued.DLSVariationLocal
import LeanGeometry.GMT.QValued.DLSProbeGradient
import LeanGeometry.GMT.QValued.DLSProbeSobolev
import LeanGeometry.GMT.QValued.DLSJoin
import LeanGeometry.GMT.QValued.DLSApproxDiffLocal
import LeanGeometry.GMT.QValued.DLSIntrinsicMetricData
import LeanGeometry.GMT.QValued.DLSFixedTraceClass
import LeanGeometry.GMT.QValued.WeakPartial

/-! # Bounded variations in an arbitrary open domain

Exhaustion by bounded open sets containing the variation proves the global
probe bound for the pasted map. Pasting back then gives minimality of that
bound even on an unbounded open domain.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TauCeti TopologicalSpace MeasureTheory Filter Metric Set Bornology
open scoped ENNReal
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω U : Opens (Source m)}
    {f g : Source m → Sym (Source n) Q} {b c : Fin m → Source m → ℝ}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))
local notation "μU" => volume.restrict (U : Set (Source m))

private theorem on_subdomain (hf : IsSobolevBound Ω 2 f b) (hu : U ≤ Ω)
    (he : f =ᵐ[μU] g) : IsSobolevBound U 2 g b := by
  have hs := SetLike.coe_subset_coe.mpr hu
  have hl := Measure.restrict_mono hs (le_refl (volume : Measure (Source m)))
  refine ⟨fun j => ⟨(hf.1 j).1.mono_measure hl,ae_mono hl (hf.1 j).2⟩,fun T => ?_⟩
  have he' : (fun x => matchingDist (f x) T) =ᵐ[μU] fun x => matchingDist (g x) T :=
    he.mono fun x hx => congrArg (matchingDist · T) hx
  refine ⟨((hf.2 T).1.mono_measure hl).ae_eq he',fun j => ?_⟩
  obtain ⟨v,hv,hv',hd⟩ := (hf.2 T).2 j
  exact ⟨v,hv.mono_measure hl,(hv'.mono hs).congr_ae he' EventuallyEq.rfl,ae_mono hl hd⟩

private theorem ae_of_bounded_exhaustion (hb : IsBounded (U : Set (Source m)))
    (hu : U ≤ Ω) {P : Source m → Prop}
    (h : ∀ V : Opens (Source m), U ≤ V → V ≤ Ω → IsBounded (V : Set (Source m)) →
      ∀ᵐ x ∂volume.restrict (V : Set (Source m)), P x) : ∀ᵐ x ∂μΩ, P x := by
  let V (k : ℕ) : Opens (Source m) := U ⊔ (Ω ⊓ ⟨ball 0 k,isOpen_ball⟩)
  have hs : (Ω : Set (Source m)) ⊆ ⋃ k : ℕ, (V k : Set (Source m)) := by
    intro x hx
    obtain ⟨k,hk⟩ := exists_nat_gt (dist x (0:Source m))
    exact mem_iUnion.mpr ⟨k,Or.inr ⟨hx,mem_ball.mpr hk⟩⟩
  refine ae_restrict_of_ae_restrict_of_subset hs ((ae_restrict_iUnion_iff _ _).mpr ?_)
  intro k
  exact h (V k) le_sup_left (sup_le hu inf_le_left)
    (hb.union (isBounded_ball.subset inter_subset_right))

/-- Pasting a competitor on a bounded open subdomain requires no boundedness
of the ambient open set. -/
theorem IsSobolevBound.paste_bounded (hf : IsSobolevBound Ω 2 f b)
    (hb : IsBounded (U : Set (Source m))) (hu : U ≤ Ω)
    (hg : IsSobolevBound U 2 g c) (ht : SameSobolevTrace U g f) :
    IsSobolevBound Ω 2 (dlsPaste U f g) (fun j => dlsPaste U (b j) (c j)) := by
  classical
  have hs := SetLike.coe_subset_coe.mpr hu
  have hloc (V : Opens (Source m)) (hv : U ≤ V) (hv' : V ≤ Ω)
      (hbv : IsBounded (V : Set (Source m))) :=
    IsSobolevBound.paste hbv hv (on_subdomain hf hv' EventuallyEq.rfl) hg ht
  constructor
  · intro j
    constructor
    · exact MemLp.piecewise U.isOpen.measurableSet.nullMeasurableSet
        (by rw [Measure.restrict_restrict_of_subset hs]; exact (hg.1 j).1)
        ((hf.1 j).1.mono_measure Measure.restrict_le_self)
    · exact ae_of_bounded_exhaustion hb hu fun V hv hv' hbv => ((hloc V hv hv' hbv).1 j).2
  intro T
  obtain ⟨w,hw⟩ := ht.paste hu T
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
  refine ⟨(Lp.memLp _).ae_eq hv,fun j => ?_⟩
  let G (x : Source m) := W1p.gradient W x j
  have hG : MemLp G 2 μΩ := (Lp.memLp (W1p.gradient W)).continuousLinearMap_comp
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin m => ℝ) j)
  have hd : IsWeakPartial Ω v G j := dls_weakPartial_of_w1p W hv j
  refine ⟨G,hG,hd,ae_of_bounded_exhaustion hb hu ?_⟩
  intro V huV hvΩ hbV
  obtain ⟨F,hF,hF',hle⟩ := ((hloc V huV hvΩ hbV).2 T).2 j
  have hv' := SetLike.coe_subset_coe.mpr hvΩ
  have hG' := hG.mono_measure (Measure.restrict_mono_set _ hv')
  let : IsFiniteMeasure (volume.restrict (V : Set (Source m))) :=
    isFiniteMeasure_restrict.mpr hbV.measure_lt_top.ne
  have he := IsWeakPartial.ae_eq V.isOpen (hd.mono hv') hF'
    (hG'.integrable (by norm_num)) (hF.integrable (by norm_num))
  filter_upwards [he,hle] with x hx hx' using (congrArg abs hx).trans_le hx'

private theorem paste_right_ae (U : Opens (Source m)) (f g : Source m → Sym (Source n) Q) :
    dlsPaste U f g =ᵐ[volume.restrict (U : Set (Source m))] g := by
  filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx using dlsPaste_of_mem hx f g

private theorem paste_back (U : Opens (Source m)) (f g : Source m → Sym (Source n) Q) :
    dlsPaste U (dlsPaste U f g) f = f := by
  ext x
  by_cases hx : x ∈ U
  · rw [dlsPaste_of_mem hx]
  · rw [dlsPaste_of_notMem hx,dlsPaste_of_notMem hx]

/-- The least directional bounds are pasted exactly, including across
boundaries of positive measure. -/
theorem IsLeastSobolevBound.paste_bounded (hf : IsLeastSobolevBound Ω 2 f b)
    (hb : IsBounded (U : Set (Source m))) (hu : U ≤ Ω)
    (hg : IsLeastSobolevBound U 2 g c) (ht : SameSobolevTrace U g f) :
    IsLeastSobolevBound Ω 2 (dlsPaste U f g) (fun j => dlsPaste U (b j) (c j)) := by
  refine ⟨hf.1.paste_bounded hb hu hg.1 ht,?_⟩
  intro d hd j
  have hin := hg.2 d (on_subdomain hd hu (paste_right_ae U f g)) j
  have htr : SameSobolevTrace U f (dlsPaste U f g) :=
    ht.symm.trans (SameSobolevTrace.of_ae_eq (paste_right_ae U f g).symm)
  have hback := hd.paste_bounded hb hu (on_subdomain hf.1 hu EventuallyEq.rfl) htr
  rw [paste_back] at hback
  have hout := hf.2 _ hback j
  filter_upwards [hout,ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).mp hin)]
    with x hx hx'
  by_cases h : x ∈ U
  · rw [dlsPaste_of_mem h]
    exact hx' h
  · rw [dlsPaste_of_notMem h] at hx ⊢
    exact hx


/-- Restriction to a bounded open subdomain of an arbitrary open set. -/
theorem IsLeastSobolevBound.mono_bounded (hf : IsLeastSobolevBound Ω 2 f b)
    (hb : IsBounded (U : Set (Source m))) (hu : U ≤ Ω) :
    IsLeastSobolevBound U 2 f b := by
  refine ⟨on_subdomain hf.1 hu EventuallyEq.rfl,?_⟩
  intro d hd j
  have h := hf.1.paste_bounded hb hu hd (SameSobolevTrace.refl U f)
  have he : dlsPaste U f f = f := by
    funext x
    by_cases hx : x ∈ U
    · rw [dlsPaste_of_mem hx]
    · rw [dlsPaste_of_notMem hx]
  rw [he] at h
  filter_upwards [ae_restrict_mem U.isOpen.measurableSet,
    ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hu) (hf.2 _ h j)]
    with x hx hx'
  rwa [dlsPaste_of_mem hx] at hx'

private theorem density_integrable' (h : IsLeastSobolevBound Ω 2 f b) :
    IntegrableOn (fun x => ∑ j, (b j x) ^ 2) (Ω : Set (Source m)) volume :=
  integrable_finsetSum _ fun j _ => (h.1.1 j).1.integrable_sq

/-- Exact energy of a bounded variation, also on unbounded domains. -/
theorem HasDirichletEnergy.paste_bounded {D d e : ℝ} (hf : HasDirichletEnergy Ω f D)
    (hb : IsBounded (U : Set (Source m))) (hu : U ≤ Ω) (hd : HasDirichletEnergy U f d)
    (hg : HasDirichletEnergy U g e) (ht : SameSobolevTrace U g f) :
    HasDirichletEnergy Ω (dlsPaste U f g) (D - d + e) := by
  have hs := SetLike.coe_subset_coe.mpr hu
  obtain ⟨hf,b,hb',rfl⟩ := hf
  obtain ⟨-,c,hc,rfl⟩ := hg
  have hp := hb'.paste_bounded hb hu hc ht
  refine ⟨hp.1.memMetric (by norm_num),_,hp,?_⟩
  have hd' : HasDirichletEnergy U f (∫ x in (U : Set (Source m)), ∑ j, (b j x)^2) :=
    ⟨hf.mono hs,b,hb'.mono_bounded hb hu,rfl⟩
  have hin : (∫ x in (U : Set (Source m)), ∑ j, (dlsPaste U (b j) (c j) x)^2) =
      ∫ x in (U : Set (Source m)), ∑ j, (c j x)^2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
    simp only [dlsPaste_of_mem hx]
  have hout : (∫ x in (Ω : Set (Source m)) \ U, ∑ j, (b j x)^2) =
      ∫ x in (Ω : Set (Source m)) \ U, ∑ j, (dlsPaste U (b j) (c j) x)^2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (Ω.isOpen.measurableSet.diff U.isOpen.measurableSet)]
      with x hx
    simp only [dlsPaste_of_notMem hx.2]
  rw [hd.unique hd',← setIntegral_sdiff U.isOpen.measurableSet (density_integrable' hb') hs,
    hout,setIntegral_sdiff U.isOpen.measurableSet (density_integrable' hp) hs,hin,sub_add_cancel]

/-- A global minimizer minimizes on every bounded open subdomain. -/
theorem IsDirMinimizing.mono_bounded (hm : IsDirMinimizing Ω f)
    (hb : IsBounded (U : Set (Source m))) (hu : U ≤ Ω) : IsDirMinimizing U f := by
  obtain ⟨D,hD,hbest⟩ := hm
  have hs := SetLike.coe_subset_coe.mpr hu
  obtain ⟨d,hd,-⟩ := (hD.1.mono hs).existsUnique_dirichletEnergy U.isOpen hb
  refine ⟨d,hd,fun g e hg ht => ?_⟩
  have h := hbest _ _ (hD.paste_bounded hb hu hd hg ht) (ht.paste hu)
  linarith

end LeanGeometry.QValued
