module

public import LeanGeometry.GMT.QValued.DLSApproxDiffDensity
import LeanGeometry.GMT.QValued.LipschitzSobolev

/-! # DLS Definition 2.6 and Corollary 2.7

An approximate derivative is the strong derivative of an extension
from a set of density one. This is equivalent to the local little-o
form on that restriction.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Metric Set Topology Asymptotics
open scoped ENNReal NNReal Pointwise
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {S T : Set (Source m)} {x : Source m}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Source m → Sym E Q} {a : Fin Q → E} {L : Fin Q → Source m →L[ℝ] E}

/-- DLS approximate differentiability with prescribed sheet values and
linear parts. A witness is an extension differentiable at the point. -/
@[expose] def HasApproxQFDerivAt (f : Source m → Sym E Q) (a : Fin Q → E)
    (L : Fin Q → Source m →L[ℝ] E) (x : Source m) : Prop :=
  ∃ S, DLSDensityOne S x ∧ ∃ g, EqOn f g S ∧ HasQFDerivAt g a L x

theorem hasApproxQFDerivAt_iff :
    HasApproxQFDerivAt f a L x ↔ f x = unorderedTuple a ∧
      (∀ i j, a i = a j → L i = L j) ∧
      ∃ S, DLSDensityOne S x ∧
        (fun y => matchingDist (f y) (unorderedTuple (fun i => a i + L i (y-x)))) =o[𝓝[S] x]
          (fun y => y - x) := by
  classical
  constructor
  · rintro ⟨S,hS,g,he,hx,hc,hd⟩
    refine ⟨(he hS.2.1).trans hx,hc,S,hS,(hd.mono nhdsWithin_le_nhds).congr' ?_
      EventuallyEq.rfl⟩
    filter_upwards [self_mem_nhdsWithin] with y hy using congrArg
      (fun z => matchingDist z (unorderedTuple (fun i => a i + L i (y-x)))) (he hy).symm
  rintro ⟨hx,hc,S,hS,h⟩
  let G (y : Source m) := unorderedTuple (fun i => a i + L i (y-x))
  refine ⟨S,hS,S.piecewise f G,(S.piecewise_eqOn f G).symm,
    (S.piecewise_eqOn f G hS.2.1).trans hx,hc,IsLittleO.of_bound ?_⟩
  intro ε hε
  filter_upwards [eventually_nhdsWithin_iff.mp (h.bound hε)] with y hy
  change ‖matchingDist (S.piecewise f G y) (G y)‖ ≤ _
  by_cases hmem : y ∈ S
  · rw [piecewise_eq_of_mem _ _ _ hmem]
    exact hy hmem
  rw [piecewise_eq_of_notMem _ _ _ hmem,matchingDist_self,norm_zero]
  positivity

/-- At a density point, agreement of two unordered maps forces equality
of the derivatives of any two sheets with the same value. -/
theorem HasApproxQFDerivAt.eq_of_eq {b : Fin Q → E} {M : Fin Q → Source m →L[ℝ] E}
    (hf : HasApproxQFDerivAt f a L x) (hg : HasApproxQFDerivAt f b M x)
    (i j : Fin Q) (hij : a i = b j) : L i = M j := by
  obtain ⟨S,hS,g,he,hg'⟩ := hf
  obtain ⟨T,hT,h,he',hh'⟩ := hg
  obtain ⟨_,u,hu,hux,hd⟩ := hasQFDerivAt_iff_selection.mp hg'
  obtain ⟨hc,v,hv,hvx,hd'⟩ := hasQFDerivAt_iff_selection.mp hh'
  refine (hS.inter hT).uniqueDiff.eq (hd i).hasFDerivWithinAt ?_
  apply hasFDerivWithinAt_iff_isLittleO.mpr
  apply IsLittleO.of_bound
  intro ε hε
  have step (k : Fin Q) : ∀ᶠ y in 𝓝 x, u y i = v y k →
      ‖u y i - u x i - M j (y-x)‖ ≤ ε * ‖y-x‖ := by
    by_cases h : u x i = v x k
    · have hm : M j = M k := hc _ _ (by rw [← hij,← hux,h,hvx])
      filter_upwards [(hd' k).isLittleO.bound hε] with y hy heq
      rw [heq,h,hm]
      exact hy
    have hn : ∀ᶠ y in 𝓝 x, u y i ≠ v y k :=
      ((hd i).continuousAt.prodMk_nhds (hd' k).continuousAt)
        (isClosed_diagonal.isOpen_compl.mem_nhds h)
    exact hn.mono fun _ hn heq => (hn heq).elim
  filter_upwards [self_mem_nhdsWithin,
    (eventually_all.mpr step).filter_mono nhdsWithin_le_nhds] with y hy hstep
  have heq := (hu y).trans ((he hy.1).symm.trans ((he' hy.2).trans (hv y).symm))
  obtain ⟨σ,hσ⟩ := enumeration_perm
    (congrArg Subtype.val heq : (List.ofFn (u y) : Multiset E) = List.ofFn (v y))
  exact hstep (σ i) (congrFun hσ i).symm

/-- Uniqueness up to one simultaneous permutation, also at collisions. -/
theorem HasApproxQFDerivAt.unique {b : Fin Q → E} {M : Fin Q → Source m →L[ℝ] E}
    (hf : HasApproxQFDerivAt f a L x) (hg : HasApproxQFDerivAt f b M x) :
    ∃ σ : Equiv.Perm (Fin Q), b ∘ σ = a ∧ M ∘ σ = L := by
  have he := (hasApproxQFDerivAt_iff.mp hf).1.symm.trans (hasApproxQFDerivAt_iff.mp hg).1
  obtain ⟨σ,hσ⟩ := enumeration_perm (congrArg Subtype.val he :
    (List.ofFn a : Multiset E) = List.ofFn b)
  exact ⟨σ,hσ,funext fun i => (hf.eq_of_eq hg i (σ i) (congrFun hσ i).symm).symm⟩

/-- DLS Corollary 2.7. The full-density set can be chosen measurable
and contained in the domain, including for a merely a.e. measurable input. -/
theorem dls_corollary_2_7 {k : ℕ} {Ω : TopologicalSpace.Opens (Source (k+1))}
    (hb : Bornology.IsBounded (Ω : Set (Source (k+1)))) (h : IsDLSLipschitzDomain Ω)
    (hQ : 0 < Q) {p : ℝ≥0∞} {f : Source (k+1) → Sym (Source n) Q}
    (hf : MemMetricSobolev Ω p f) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Source (k+1))),
      ∃ a L, HasApproxQFDerivAt f a L x := by
  let : NeZero Q := ⟨hQ.ne'⟩
  let : MeasurableSpace (Sym (Source n) Q) := borel _
  let : BorelSpace (Sym (Source n) Q) := ⟨rfl⟩
  let : ProperSpace (Sym (Source n) Q) := matching_properSpace
  let μ := volume.restrict (Ω : Set (Source (k+1)))
  obtain ⟨g,K,hg,he⟩ := dls_lipschitz_coincidences hb h hQ hf
  have hm (i : ℕ) : NullMeasurableSet {x | f x = g i x} μ :=
    nullMeasurableSet_eq_fun hf.2.1 (hg i).continuous.measurable.aemeasurable
  choose S hS hs hm' using fun i => (hm i).exists_measurable_subset_ae_eq
  have H (i : ℕ) : ∀ᵐ x ∂μ, f x = g i x → ∃ a L, HasApproxQFDerivAt f a L x := by
    filter_upwards [hm' i,ae_restrict_mem Ω.isOpen.measurableSet,
      ae_restrict_of_ae (dls_ae_density_one ((hs i).inter Ω.isOpen.measurableSet)),
      ae_restrict_of_ae (ae_hasQFDerivAt_of_lipschitzOnWith Ω.isOpen
        (hg i).lipschitzOnWith)] with x hx hxΩ hd hd' heq
    obtain ⟨a,L,H⟩ := hd' hxΩ
    exact ⟨a,L,_,hd ⟨(iff_of_eq hx).mpr heq,hxΩ⟩,g i,fun _ hy => hS i hy.1,H⟩
  filter_upwards [he,ae_all_iff.mpr H] with x hx hall
  obtain ⟨i,hi⟩ := hx
  exact hall i hi

end LeanGeometry.QValued
