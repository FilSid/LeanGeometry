module

public import LeanGeometry.Ilmanen1995.VerticalHomotopy
public import LeanGeometry.Ilmanen1995.SmoothCollarAdjustment
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Diffeomorph.Extend
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! # Matching nearby levels in a smooth collar

In product collar coordinates the unperturbed defining function is height.
A small perturbation with positive vertical derivative has a smooth graph of
zeros. Translating that graph back to zero matches the strict sublevels.
-/

namespace LeanGeometry.Ilmanen1995

open Set Filter Function Topology
open scoped ContDiff Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [BoundarylessManifold I M]
    {g : M × ℝ → ℝ} {w ε : ℝ}

/-- Solve for the vertical coordinate in an extended chart, then use uniqueness
in the strip to identify the local implicit solution with the chosen roots. -/
private theorem contMDiff_level_root
    (hg : ∀ x, ∀ t ∈ Ioo (-w) w, ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ g (x,t))
    {u : M → ℝ} (hu : ∀ x, u x ∈ Ioo (-w) w) (hz : ∀ x, g (x,u x) = 0)
    (hd : ∀ x, 0 < deriv (fun s ↦ g (x,s)) (u x))
    (hm : ∀ x, ∀ t ∈ Ioo (-w) w, g (x,t) = 0 → u x = t) :
    ContMDiff I 𝓘(ℝ) ∞ u := by
  intro p
  let e := extChartAt I p
  let G (z : E × ℝ) := g (e.symm z.1,z.2)
  have he : e.symm (e p) = p := e.left_inv (mem_extChartAt_source p)
  have ht : e.target ∈ 𝓝 (e p) :=
    mem_interior_iff_mem_nhds.mp (I.isInteriorPoint_iff.mp BoundarylessManifold.isInteriorPoint)
  have hi : ContMDiffAt 𝓘(ℝ,E) I ∞ e.symm (e p) :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt ht
  have hG : ContDiffAt ℝ ∞ G (e p,u p) := by
    rw [← contMDiffAt_iff_contDiffAt]
    exact (hg p _ (hu p)).comp_of_eq
      ((hi.comp_of_eq contDiffAt_fst.contMDiffAt rfl).prodMk contDiffAt_snd.contMDiffAt)
      (Prod.ext he rfl)
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hinv : (fderiv ℝ G (e p,u p) ∘L .inr ℝ E ℝ).IsInvertible := by
    have h₁ := (hG.differentiableAt hn).hasFDerivAt.comp (u p)
      (hasFDerivAt_prodMk_right (e p) (u p))
    have hpos := hd p
    have h₂ : HasDerivAt (fun t ↦ G (e p,t)) (deriv (fun t ↦ g (p,t)) (u p)) (u p) := by
      simp only [G, he]
      exact (differentiableAt_of_deriv_ne_zero hpos.ne').hasDerivAt
    rw [h₁.unique (hasDerivAt_iff_hasFDerivAt.mp h₂)]
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hpos.ne'),?_⟩
    ext
    simp
  let v (x : M) := hG.implicitFunction hn hinv (e x)
  have hv : ContMDiffAt I 𝓘(ℝ) ∞ v p :=
    (hG.contDiffAt_implicitFunction hn hinv).contMDiffAt.comp p contMDiffAt_extChartAt
  have hvp : v p = u p := hG.implicitFunction_apply_self hn hinv
  apply hv.congr_of_eventuallyEq
  filter_upwards [(continuousAt_extChartAt (I := I) p).preimage_mem_nhds
    (hG.eventually_apply_implicitFunction hn hinv), extChartAt_source_mem_nhds (I := I) p,
    hv.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (hvp.symm ▸ hu p))] with x hx hx' hvx
  change G (e x,v x) = G (e p,u p) at hx
  simp only [G, e.left_inv hx', he, hz] at hx
  exact hm x _ hvx hx

/-- A uniformly small perturbation of height that is increasing with positive
derivative on the strip has a unique small smooth graph of zeros. -/
public theorem exists_smoothLevelGraph (hε : 0 < ε) (hle : ε < w)
    (hg : ∀ x, ∀ t ∈ Ioo (-w) w, ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ g (x,t))
    (hd : ∀ x, ∀ t ∈ Ioo (-w) w, 0 < deriv (fun s ↦ g (x,s)) t)
    (herr : ∀ x, ∀ t ∈ Ioo (-w) w, |g (x,t) - t| < ε) :
    ∃ u : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ u ∧ (∀ x, |u x| < ε) ∧ (∀ x, g (x,u x) = 0) ∧
      ∀ x, ∀ t ∈ Ioo (-w) w, g (x,t) < 0 ↔ t < u x := by
  have hc (x : M) : ContinuousOn (fun t ↦ g (x,t)) (Ioo (-w) w) := fun t ht ↦
    (differentiableAt_of_deriv_ne_zero (hd x t ht).ne').continuousAt.continuousWithinAt
  have hm (x : M) : StrictMonoOn (fun t ↦ g (x,t)) (Ioo (-w) w) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) (hc x) fun t ht ↦ hd x t (interior_subset ht)
  have hsub : Icc (-ε) ε ⊆ Ioo (-w) w := Icc_subset_Ioo (neg_lt_neg hle) hle
  have hroot (x : M) : ∃ t ∈ Icc (-ε) ε, g (x,t) = 0 := by
    have hle' := neg_le_self hε.le
    refine intermediate_value_Icc hle' ((hc x).mono hsub) ?_
    constructor
    · linarith only [(abs_lt.mp (herr x _ (hsub (left_mem_Icc.mpr hle')))).2]
    · linarith only [(abs_lt.mp (herr x _ (hsub (right_mem_Icc.mpr hle')))).1]
  choose u hu hz using hroot
  have hu' (x) := hsub (hu x)
  have hs := contMDiff_level_root hg hu' hz (fun x ↦ hd x _ (hu' x))
    (fun x _ ht ht0 ↦ (hm x).injOn (hu' x) ht ((hz x).trans ht0.symm))
  refine ⟨u,hs,?_,hz,?_⟩
  · intro x
    simpa only [hz,zero_sub,abs_neg] using herr x _ (hu' x)
  · intro x t ht
    rw [← hz x]
    exact (hm x).lt_iff_lt ht (hu' x)

omit [CompleteSpace E] in
/-- Use a given small smooth graph, independently of how it was obtained. -/
private theorem adjust_of_smoothLevelGraph (I : ModelWithCorners ℝ E H)
    [IsManifold I ∞ M] [BoundarylessManifold I M] (hw : 0 < w) :
    ∃ ε > 0, ε < w ∧ ∀ (g : M × ℝ → ℝ) (u : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ u →
      (∀ x, |u x| < ε) → (∀ x, g (x,u x) = 0) →
      (∀ x, ∀ t ∈ Ioo (-w) w, g (x,t) < 0 ↔ t < u x) →
      ∃ e : Diffeomorph (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (M × ℝ) (M × ℝ) ∞,
        (∀ x t, (e (x,t)).1 = x) ∧
        (∀ x t, w / 2 ≤ |t| → e (x,t) = (x,t) ∧ e.symm (x,t) = (x,t)) ∧
        (∀ x, g (e (x,0)) = 0) ∧
        ∀ x, ∀ t ∈ Ioo (-w) w, ((e (x,t)).2 ∈ Ioo (-w) w) ∧
          (g (e (x,t)) < 0 ↔ t < 0) ∧ ((e.symm (x,t)).2 < 0 ↔ g (x,t) < 0) := by
  obtain ⟨δ,hδ,h⟩ := exists_smoothCollarAdjustment (M := M) I (half_pos hw)
  refine ⟨min δ (w / 2),lt_min hδ (half_pos hw),
    (min_le_right _ _).trans_lt (half_lt_self hw),?_⟩
  intro g u hu hsmall hzero hlevel
  obtain ⟨e,hfst,hm,hmid,hfix,hsub,hinv⟩ := h u hu fun x ↦ (lt_min_iff.mp (hsmall x)).1
  refine ⟨e,hfst,hfix,?_,?_⟩
  · intro x
    rw [hmid x 0 (by rw [abs_zero]; exact (half_pos (half_pos hw)).le),zero_add,hzero]
  · intro x t ht
    have hbd := (half_lt_self hw).le.trans (le_abs_self w)
    have hlo := hm x ht.1
    have hhi := hm x ht.2
    dsimp only at hlo hhi
    rw [(hfix x (-w) (by rw [abs_neg]; exact hbd)).1] at hlo
    rw [(hfix x w hbd).1] at hhi
    have he : (e (x,t)).2 ∈ Ioo (-w) w := ⟨hlo,hhi⟩
    refine ⟨he,?_,(hinv x t).trans (hlevel x t ht).symm⟩
    have hpair : e (x,t) = (x,(e (x,t)).2) := Prod.ext (hfst _ _) rfl
    rw [hpair]
    exact (hlevel _ _ he).trans (hsub x t)

/-- Match the strict sublevels on the whole strip. The tolerance is selected
before the perturbation, and the adjustment is supported in the middle half. -/
public theorem exists_smoothLevelAdjustment (I : ModelWithCorners ℝ E H)
    [IsManifold I ∞ M] [BoundarylessManifold I M] (hw : 0 < w) :
    ∃ ε > 0, ∀ g : M × ℝ → ℝ,
      (∀ x, ∀ t ∈ Ioo (-w) w, ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ g (x,t)) →
      (∀ x, ∀ t ∈ Ioo (-w) w, 0 < deriv (fun s ↦ g (x,s)) t) →
      (∀ x, ∀ t ∈ Ioo (-w) w, |g (x,t) - t| < ε) →
      ∃ e : Diffeomorph (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (M × ℝ) (M × ℝ) ∞,
        (∀ x t, w / 2 ≤ |t| → e (x,t) = (x,t) ∧ e.symm (x,t) = (x,t)) ∧
        (∀ x, g (e (x,0)) = 0) ∧
        ∀ x, ∀ t ∈ Ioo (-w) w, ((e (x,t)).2 ∈ Ioo (-w) w) ∧
          (g (e (x,t)) < 0 ↔ t < 0) ∧ ((e.symm (x,t)).2 < 0 ↔ g (x,t) < 0) := by
  obtain ⟨ε,hε,hle,h⟩ := adjust_of_smoothLevelGraph (M := M) I hw
  refine ⟨ε,hε,?_⟩
  intro g hg hd herr
  obtain ⟨u,hu,hsmall,hzero,hlevel⟩ := exists_smoothLevelGraph hε hle hg hd herr
  obtain ⟨e,_,he⟩ := h g u hu hsmall hzero hlevel
  exact ⟨e,he⟩

variable {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
    [TopologicalSpace N] [ChartedSpace G N] [T2Space N] {J : ModelWithCorners ℝ F G}

omit [CompleteSpace E] [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- Transplant a diffeomorphism supported on a compact subset of the chart source
to the ambient manifold. No values outside the chart source enter the formula. -/
private theorem extend_in_chart
    (C : PartialDiffeomorph I J M N ∞) (e : Diffeomorph I I M M ∞)
    {K : Set M} (hK : IsCompact K) (hsub : K ⊆ C.source) (hfix : ∀ x ∉ K, e x = x) :
    ∃ Φ : Diffeomorph J J N N ∞, (∀ x ∈ C.source, Φ (C x) = C (e x)) ∧
      ∀ y ∉ C '' K, Φ y = y := by
  let U : TopologicalSpace.Opens M := ⟨C.source,C.open_source⟩
  let V : TopologicalSpace.Opens N := ⟨C.target,C.open_target⟩
  let ψ : Diffeomorph I J U V ∞ := C.toDiffeomorphSourceTarget
  let χ : U → N := Subtype.val ∘ ψ
  have hχ : IsLocalDiffeomorph I J ∞ χ := fun x ↦
    (ψ.isLocalDiffeomorph x).comp
      (hg := TauCeti.isLocalDiffeomorph_subtype_val (U := V) (I := J) (n := ∞) (ψ x))
  have ho : IsOpenEmbedding χ :=
    V.isOpen.isOpenEmbedding_subtypeVal.comp ψ.toHomeomorph.isOpenEmbedding
  have he (x : M) : x ∈ U ↔ e x ∈ U := by
    constructor
    · intro hx
      by_contra hn
      have heq := e.injective (hfix (e x) (fun h ↦ hn (hsub h)))
      exact hn (heq.symm ▸ hx)
    · intro hx
      by_contra hn
      exact hn (hfix x (fun h ↦ hn (hsub h)) ▸ hx)
  have hclosed : IsClosed (C '' K) :=
    (hK.image_of_continuousOn (C.contMDiffOn.continuousOn.mono hsub)).isClosed
  have hr : C '' K ⊆ range χ := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨x,hsub hx⟩,C.toDiffeomorphSourceTarget_apply_coe _⟩
  obtain ⟨Φ,hΦ,hfixed⟩ := hχ.exists_diffeomorph_extend ho (e.subtype he) hclosed hr
    (fun z hz ↦ Subtype.ext ((e.subtype_apply_coe he z).trans (hfix z.val
      (fun h ↦ hz ⟨z.val,h,(C.toDiffeomorphSourceTarget_apply_coe z).symm⟩))))
  refine ⟨Φ,fun x hx ↦ ?_,hfixed⟩
  let z : U := ⟨x,hx⟩
  have h := hΦ z
  change Φ (C.toDiffeomorphSourceTarget z).val =
    (C.toDiffeomorphSourceTarget (e.subtype he z)).val at h
  rw [C.toDiffeomorphSourceTarget_apply_coe,C.toDiffeomorphSourceTarget_apply_coe,
    e.subtype_apply_coe] at h
  exact h

omit [CompleteSpace E] in
/-- Transfer the graph adjustment to an ambient collar. -/
private theorem match_of_smoothLevelGraph [CompactSpace M]
    (C : PartialDiffeomorph (I.prod 𝓘(ℝ)) J (M × ℝ) N ∞) (hw : 0 < w)
    (hsource : univ ×ˢ Ioo (-w) w ⊆ C.source) {f : N → ℝ}
    (hf : ∀ x, ∀ t ∈ Ioo (-w) w, f (C (x,t)) = t) :
    ∃ ε > 0, ε < w ∧ ∀ (g : N → ℝ) (u : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ u →
      (∀ x, |u x| < ε) → (∀ x, g (C (x,u x)) = 0) →
      (∀ x, ∀ t ∈ Ioo (-w) w, g (C (x,t)) < 0 ↔ t < u x) →
      (∀ y ∉ C '' (univ ×ˢ Ioo (-w) w), g y < 0 ↔ f y < 0) →
      ∃ Φ : Diffeomorph J J N N ∞,
        HasSupportedHomotopy Φ (C '' (univ ×ˢ Icc (-(w / 2)) (w / 2))) ∧
        (∀ y ∉ C '' (univ ×ˢ Icc (-(w / 2)) (w / 2)), Φ y = y ∧ Φ.symm y = y) ∧
        (∀ x, g (Φ (C (x,0))) = 0) ∧
        (∀ y, g (Φ y) < 0 ↔ f y < 0) ∧ (∀ y, f (Φ.symm y) < 0 ↔ g y < 0) := by
  obtain ⟨ε,hε,hle,h⟩ := adjust_of_smoothLevelGraph (M := M) I hw
  refine ⟨ε,hε,hle,?_⟩
  intro g u hu hsmall hz hlevel hout
  obtain ⟨e,hfst,hfix,hzero,hmatch⟩ := h (g ∘ C) u hu hsmall hz hlevel
  let K : Set (M × ℝ) := univ ×ˢ Icc (-(w / 2)) (w / 2)
  have hK : IsCompact K := isCompact_univ.prod isCompact_Icc
  have hsub : K ⊆ univ ×ˢ Ioo (-w) w :=
    prod_mono subset_rfl (Icc_subset_Ioo (neg_lt_neg (half_lt_self hw)) (half_lt_self hw))
  have he (z : M × ℝ) (hz : z ∉ K) : e z = z :=
    (hfix z.1 z.2 (le_of_not_gt fun hlt ↦ hz ⟨mem_univ _,abs_le.mp hlt.le⟩)).1
  obtain ⟨Φ,hΦ,hout'⟩ := extend_in_chart C e hK (hsub.trans hsource) he
  have hhom : HasSupportedHomotopy Φ (C '' K) :=
    HasSupportedHomotopy.of_vertical C.toOpenPartialHomeomorph (hsub.trans hsource)
      e.continuous e.injective hfst he hΦ hout'
  have hlevel (y : N) : g (Φ y) < 0 ↔ f y < 0 := by
    by_cases hy : y ∈ C '' (univ ×ˢ Ioo (-w) w)
    · obtain ⟨⟨x,t⟩,ht,rfl⟩ := hy
      rw [hΦ _ (hsource ht),hf x t ht.2]
      exact (hmatch x t ht.2).2.1
    · rw [hout' y (fun h ↦ hy (image_mono hsub h))]
      exact hout y hy
  refine ⟨Φ,hhom,?_,?_,hlevel,?_⟩
  · intro y hy
    have hfixed := hout' y hy
    exact ⟨hfixed,(congrArg Φ.symm hfixed).symm.trans (Φ.symm_apply_apply _)⟩
  · intro x
    rw [hΦ _ (hsource ⟨mem_univ _,neg_lt_zero.mpr hw,hw⟩)]
    exact hzero x
  · intro y
    simpa only [Φ.apply_symm_apply] using (hlevel (Φ.symm y)).symm

/-- Match the strict sublevels in the ambient manifold. The fixed collar has compact
base and height `f`. Within it only the pullback of `g` is controlled. Outside it
only agreement of signs is needed. Both directions fix the complement of the
closed middle half of the collar. -/
public theorem exists_diffeomorph_matching_sublevels [CompactSpace M]
    (C : PartialDiffeomorph (I.prod 𝓘(ℝ)) J (M × ℝ) N ∞) (hw : 0 < w)
    (hsource : univ ×ˢ Ioo (-w) w ⊆ C.source) {f : N → ℝ}
    (hf : ∀ x, ∀ t ∈ Ioo (-w) w, f (C (x,t)) = t) :
    ∃ ε > 0, ∀ g : N → ℝ,
      (∀ x, ∀ t ∈ Ioo (-w) w, ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (g ∘ C) (x,t)) →
      (∀ x, ∀ t ∈ Ioo (-w) w, 0 < deriv (fun s ↦ g (C (x,s))) t) →
      (∀ x, ∀ t ∈ Ioo (-w) w, |g (C (x,t)) - t| < ε) →
      (∀ y ∉ C '' (univ ×ˢ Ioo (-w) w), g y < 0 ↔ f y < 0) →
      ∃ Φ : Diffeomorph J J N N ∞,
        (∀ y ∉ C '' (univ ×ˢ Icc (-(w / 2)) (w / 2)), Φ y = y ∧ Φ.symm y = y) ∧
        (∀ x, g (Φ (C (x,0))) = 0) ∧
        (∀ y, g (Φ y) < 0 ↔ f y < 0) ∧ (∀ y, f (Φ.symm y) < 0 ↔ g y < 0) := by
  obtain ⟨ε,hε,hle,h⟩ := match_of_smoothLevelGraph C hw hsource hf
  refine ⟨ε,hε,?_⟩
  intro g hg hd herr hout
  obtain ⟨u,hu,hsmall,hzero,hlevel⟩ := exists_smoothLevelGraph hε hle hg hd herr
  obtain ⟨Φ,_,hΦ⟩ := h g u hu hsmall hzero hlevel hout
  exact ⟨Φ,hΦ⟩

end LeanGeometry.Ilmanen1995
