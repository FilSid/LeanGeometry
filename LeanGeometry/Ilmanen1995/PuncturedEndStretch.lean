module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph
import LeanGeometry.Ilmanen1995.PuncturedDiscStretch
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum

/-! # Stretching finitely many punctured ends

For Step 4 of Ilmanen (1995), Theorem 1(iii), stretch each truncated end in a
punctured-disc chart. Both directions agree with the identity on the outer
collars. Closedness of the inner regions ensures smoothness across the edges
of the chart sources, including at points outside all the charts.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set TopologicalSpace Topology
open scoped ContDiff Manifold

local notation "IC" => 𝓘(ℝ, ℂ)

variable {X ι : Type*} [TopologicalSpace X]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H X]

private theorem isClosed_truncatedEnd (e : OpenPartialHomeomorph X ℂ)
    {a : ℝ} (ha : a < 1 / 2) (hc : IsClosed {x ∈ e.source | ‖e x‖ ≤ 3 / 4}) :
    IsClosed {x ∈ e.source | ‖e x‖ ≤ a} := by
  have ho : IsOpen {x ∈ e.source | a < ‖e x‖} :=
    e.continuousOn.norm.isOpen_inter_preimage e.open_source isOpen_Ioi
  have heq : {x ∈ e.source | ‖e x‖ ≤ a} =
      {x ∈ e.source | ‖e x‖ ≤ 3 / 4} \ {x ∈ e.source | a < ‖e x‖} := by
    ext x
    exact ⟨fun hx ↦ ⟨⟨hx.1, hx.2.trans (ha.le.trans (by norm_num))⟩,
      fun h ↦ hx.2.not_gt h.2⟩,
      fun hx ↦ ⟨hx.1.1, le_of_not_gt fun h ↦ hx.2 ⟨hx.1.1, h⟩⟩⟩
  rw [heq]
  exact hc.sdiff ho

private noncomputable def patchEnds (e : ι → OpenPartialHomeomorph X ℂ)
    (f : ι → OpenPartialHomeomorph ℂ ℂ) (x : X) : X := by
  classical
  exact if h : ∃ i, x ∈ (e i).source then
    (e h.choose).symm (f h.choose (e h.choose x)) else x

private theorem patchEnds_eq {e : ι → OpenPartialHomeomorph X ℂ}
    (hd : Pairwise (Disjoint on fun i ↦ (e i).source))
    (f : ι → OpenPartialHomeomorph ℂ ℂ) {x : X} {i : ι} (hx : x ∈ (e i).source) :
    patchEnds e f x = (e i).symm (f i (e i x)) := by
  have h : ∃ j, x ∈ (e j).source := ⟨i, hx⟩
  have hi : h.choose = i := by
    by_contra hne
    exact disjoint_left.mp (hd hne) h.choose_spec hx
  rw [patchEnds, dite_eq_left h, hi]

private theorem patchEnds_eq_self {e : ι → OpenPartialHomeomorph X ℂ}
    {f : ι → OpenPartialHomeomorph ℂ ℂ} (hfix : ∀ i z, 3 / 4 ≤ ‖z‖ → f i z = z)
    {x : X} (hx : ∀ i, x ∈ (e i).source → 3 / 4 ≤ ‖e i x‖) :
    patchEnds e f x = x := by
  rw [patchEnds]
  split
  next h =>
    rw [hfix _ _ (hx _ h.choose_spec), (e _).left_inv h.choose_spec]
  next => rfl

private theorem patchEnds_spec [Finite ι] {e : ι → OpenPartialHomeomorph X ℂ}
    (hd : Pairwise (Disjoint on fun i ↦ (e i).source))
    (hf : ∀ i, ContMDiffOn I IC ∞ (e i) (e i).source)
    (hg : ∀ i, ContMDiffOn IC I ∞ (e i).symm (e i).target)
    (hc : ∀ i, IsClosed {x ∈ (e i).source | ‖e i x‖ ≤ 3 / 4})
    (f : ι → OpenPartialHomeomorph ℂ ℂ)
    (hsm : ∀ i, ContDiffOn ℝ ∞ (f i) (f i).source)
    (hfix : ∀ i z, 3 / 4 ≤ ‖z‖ → f i z = z)
    (hsub : ∀ i, (f i).target ⊆ (e i).target)
    {s t : Set X}
    (hs : ∀ i, ∀ x ∈ (e i).source, x ∈ s ↔ e i x ∈ (f i).source)
    (ht : ∀ i, ∀ x ∈ (e i).source, x ∈ t ↔ e i x ∈ (f i).target)
    (hout : ∀ x, (∀ i, x ∉ (e i).source) → (x ∈ s ↔ x ∈ t)) :
    MapsTo (patchEnds e f) s t ∧
    LeftInvOn (patchEnds e (fun i ↦ (f i).symm)) (patchEnds e f) s ∧
    ContMDiffOn I I ∞ (patchEnds e f) s := by
  suffices h : ∀ x ∈ s, patchEnds e f x ∈ t ∧
      patchEnds e (fun i ↦ (f i).symm) (patchEnds e f x) = x ∧
      ContMDiffAt I I ∞ (patchEnds e f) x from
    ⟨fun x hx ↦ (h x hx).1, fun x hx ↦ (h x hx).2.1,
      fun x hx ↦ (h x hx).2.2.contMDiffWithinAt⟩
  intro x hx
  by_cases h : ∃ i, x ∈ (e i).source
  · obtain ⟨i, hi⟩ := h
    have h₁ := (hs i x hi).mp hx
    have h₂ := (f i).map_source h₁
    have h₃ := hsub i h₂
    have h₄ := (e i).map_target h₃
    rw [patchEnds_eq hd f hi]
    refine ⟨(ht i _ h₄).mpr ?_, ?_, ?_⟩
    · rwa [(e i).right_inv h₃]
    · rw [patchEnds_eq hd _ h₄, (e i).right_inv h₃, (f i).left_inv h₁, (e i).left_inv hi]
    · have hchart := (hf i).contMDiffAt ((e i).open_source.mem_nhds hi)
      have hstretch := ((hsm i).contDiffAt ((f i).open_source.mem_nhds h₁)).contMDiffAt
      have hinv := (hg i).contMDiffAt ((e i).open_target.mem_nhds h₃)
      apply (hinv.comp x (hstretch.comp x hchart)).congr_of_eventuallyEq
      exact ((e i).open_source.eventually_mem hi).mono fun _ hy ↦ patchEnds_eq hd f hy
  · have ho : ∀ i, x ∉ (e i).source := not_exists.mp h
    have hnear : patchEnds e f =ᶠ[𝓝 x] id := by
      have hx' : x ∉ ⋃ i, {y ∈ (e i).source | ‖e i y‖ ≤ 3 / 4} := by
        intro hx'
        obtain ⟨i, hi⟩ := mem_iUnion.mp hx'
        exact ho i hi.1
      filter_upwards [(isClosed_iUnion_of_finite hc).isOpen_compl.mem_nhds hx'] with y hy
      exact patchEnds_eq_self hfix fun i hi ↦ le_of_not_gt fun hlt ↦
        hy (mem_iUnion.mpr ⟨i, hi, hlt.le⟩)
    rw [hnear.eq_of_nhds, id_eq]
    exact ⟨(hout x ho).mp hx, by rw [patchEnds, dite_eq_right h],
      contMDiffAt_id.congr_of_eventuallyEq hnear⟩

/-- Stretch the complement of the closed inner parts of a finite family of pairwise
disjoint punctured-disc charts onto the original open set. Both directions fix the
outer collars and the complement of the chart sources. -/
public theorem exists_puncturedEnd_stretch [Finite ι]
    (U : Opens X) (e : ι → OpenPartialHomeomorph X ℂ) (a : ι → ℝ)
    (ht : ∀ i, (e i).target = Metric.ball (0 : ℂ) 1 \ {0})
    (hs : ∀ i, (e i).source ⊆ U)
    (hd : Pairwise (Disjoint on fun i ↦ (e i).source))
    (hf : ∀ i, ContMDiffOn I IC ∞ (e i) (e i).source)
    (hg : ∀ i, ContMDiffOn IC I ∞ (e i).symm (e i).target)
    (ha : ∀ i, 0 < a i) (ha' : ∀ i, a i < 1 / 2)
    (hc : ∀ i, IsClosed {x ∈ (e i).source | ‖e i x‖ ≤ 3 / 4}) :
    ∃ V : Opens X, (V : Set X) = (U : Set X) \ ⋃ i, {x ∈ (e i).source | ‖e i x‖ ≤ a i} ∧
    ∃ F : Diffeomorph I I V U ∞,
      (∀ x : V, (∀ i, x.val ∈ (e i).source → 3 / 4 ≤ ‖e i x.val‖) → (F x).val = x.val) ∧
      (∀ x : U, (∀ i, x.val ∈ (e i).source → 3 / 4 ≤ ‖e i x.val‖) → (F.symm x).val = x.val) := by
  choose f hfs hft hsm hsm' hfix _ using fun i ↦ exists_puncturedDisc_stretch (ha i) (ha' i)
  let V : Opens X :=
    ⟨(U : Set X) \ ⋃ i, {x ∈ (e i).source | ‖e i x‖ ≤ a i},
      U.isOpen.sdiff (isClosed_iUnion_of_finite fun i ↦
        isClosed_truncatedEnd (e i) (ha' i) (hc i))⟩
  have hsub (i : ι) : (f i).source ⊆ (e i).target := by
    rw [hfs, ht]
    intro z hz
    exact ⟨Metric.mem_ball.mpr (by simpa only [dist_zero_right] using hz.2),
      norm_pos_iff.mp ((ha i).trans hz.1)⟩
  have heq (i : ι) : (f i).target = (e i).target := (hft i).trans (ht i).symm
  have hsource (i : ι) (x : X) (hi : x ∈ (e i).source) :
      x ∈ (V : Set X) ↔ e i x ∈ (f i).source := by
    rw [hfs]
    constructor
    · intro hx
      have hz := (e i).map_source hi
      rw [ht] at hz
      exact ⟨lt_of_not_ge fun h ↦ hx.2 (mem_iUnion.mpr ⟨i, hi, h⟩),
        by simpa only [Metric.mem_ball, dist_zero_right] using hz.1⟩
    · intro hx
      refine ⟨hs i hi, ?_⟩
      intro h
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      have hij : i = j := by
        by_contra hne
        exact disjoint_left.mp (hd hne) hi hj.1
      subst j
      exact hx.1.not_ge hj.2
  have htarget (i : ι) (x : X) (hi : x ∈ (e i).source) :
      x ∈ (U : Set X) ↔ e i x ∈ (f i).target := by
    rw [heq]
    exact ⟨fun _ ↦ (e i).map_source hi, fun _ ↦ hs i hi⟩
  have hout (x : X) (hx : ∀ i, x ∉ (e i).source) :
      x ∈ (V : Set X) ↔ x ∈ (U : Set X) := by
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    intro h'
    obtain ⟨i, hi⟩ := mem_iUnion.mp h'
    exact hx i hi.1
  have hfix₁ := fun i z hz ↦ (hfix i z hz).1
  have hfix₂ := fun i z hz ↦ (hfix i z hz).2
  obtain ⟨hVU, hleft, hF⟩ := patchEnds_spec hd hf hg hc f hsm hfix₁
    (fun i ↦ (heq i).subset) hsource htarget hout
  obtain ⟨hUV, hright, hG⟩ := patchEnds_spec hd hf hg hc (fun i ↦ (f i).symm) hsm' hfix₂
    hsub htarget hsource (fun x hx ↦ (hout x hx).symm)
  let F : Diffeomorph I I V U ∞ :=
    { toFun := fun x ↦ ⟨patchEnds e f x.val, hVU x.property⟩
      invFun := fun x ↦ ⟨patchEnds e (fun i ↦ (f i).symm) x.val, hUV x.property⟩
      left_inv := fun x ↦ Subtype.ext (hleft x.property)
      right_inv := fun x ↦ Subtype.ext (hright x.property)
      contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff U _).mp
        (hF.comp_contMDiff contMDiff_subtype_val fun x ↦ x.property)
      contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff V _).mp
        (hG.comp_contMDiff contMDiff_subtype_val fun x ↦ x.property) }
  exact ⟨V, rfl, F, fun _ hx ↦ patchEnds_eq_self hfix₁ hx,
    fun _ hx ↦ patchEnds_eq_self hfix₂ hx⟩

end LeanGeometry.Ilmanen1995
