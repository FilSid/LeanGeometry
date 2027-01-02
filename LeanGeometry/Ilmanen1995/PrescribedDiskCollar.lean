module

public import LeanGeometry.Ilmanen1995.CollaredMaterialDiskGluing
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
public import TauCeti.Topology.FilledHull
import LeanGeometry.Ilmanen1995.SmoothRiemannianDiskCollar
import TauCeti.Analysis.Complex.Annulus.Basic
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Filling a prescribed smooth collar in a disk chart

The collar need not agree with the level flow used to recognize the
ambient disk. Schoenflies gives a compact disk bounded by the middle
circle. A connected set escaping the chart determines the exterior side.
Only the collar provides smooth coordinates near the boundary.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "middle" => sphere (0 : ℂ) (3 / 2)
local notation "upper" => Set.ofPred (fun w : ℂ ↦ 3 / 2 < ‖w‖ ∧ ‖w‖ < 9 / 4)
local notation "lower" => Set.ofPred (fun w : ℂ ↦ 1 < ‖w‖ ∧ ‖w‖ < 3 / 2)

variable {M : Type*} [TopologicalSpace M] {X ψ : ℂ → M}

private theorem middle_subset_collar : (middle) ⊆ collarAnnulus := by
  intro w hw
  have h := mem_sphere_zero_iff_norm.mp hw
  exact ⟨by linarith, by linarith⟩

private theorem preconnected_annulus {a b : ℝ} (ha : 0 ≤ a) :
    IsPreconnected {w : ℂ | a < ‖w‖ ∧ ‖w‖ < b} := by
  have h := TauCeti.Complex.isPreconnected_ball_diff_closedBall ha b
  rw [TauCeti.Complex.ball_diff_closedBall_eq_preimage] at h
  exact h

omit [TopologicalSpace M] in
private theorem disjoint_middle {S : Set ℂ} (hs : S ⊆ collarAnnulus)
    (hi : InjOn ψ collarAnnulus) (hne : ∀ w ∈ S, ‖w‖ ≠ 3 / 2) :
    Disjoint (ψ '' S) (ψ '' (middle)) := by
  rw [disjoint_left]
  rintro _ ⟨w, hw, rfl⟩ ⟨z, hz, he⟩
  exact hne w hw (hi (middle_subset_collar hz) (hs hw) he ▸ mem_sphere_zero_iff_norm.mp hz)

variable {A D P : Set M}

/-- A connected set avoiding the boundary lies on a single side. -/
private theorem subset_inside_or_outside (ho : IsOpen A) (hc : IsClosed D) (ha : A ⊆ D)
    (hP : IsPreconnected P) (hd : Disjoint P (D \ A)) : P ⊆ A ∨ P ⊆ Dᶜ := by
  refine hP.subset_or_subset ho hc.isOpen_compl (disjoint_compl_right.mono_left ha) ?_
  intro x hx
  by_cases h : x ∈ A
  · exact Or.inl h
  exact Or.inr (fun hxD ↦ disjoint_left.mp hd hx ⟨hxD, h⟩)

/-- Any connected escape from the outer half of the annulus fixes the
choice of interior. Openness along the middle circle then forces the
other half to lie in the interior. -/
private theorem collar_sides (ho : IsOpen A) (hc : IsClosed D) (ha : A ⊆ D)
    (hcl : D ⊆ closure A) (hb : D \ A = ψ '' (middle))
    (hψ : ContinuousOn ψ collarAnnulus) (hi : InjOn ψ collarAnnulus)
    (hopen : IsOpen (ψ '' collarAnnulus))
    (hext : ∃ z ∈ (upper), ∃ P : Set M, IsPreconnected P ∧ ψ z ∈ P ∧
      Disjoint P (ψ '' (middle)) ∧ ¬ P ⊆ D) :
    ψ '' (upper) ⊆ Dᶜ ∧ ψ '' (lower) ⊆ A := by
  have hu : (upper) ⊆ collarAnnulus := fun _ hw ↦ ⟨by linarith [hw.1], hw.2⟩
  have hl : (lower) ⊆ collarAnnulus := fun _ hw ↦ ⟨hw.1, by linarith [hw.2]⟩
  obtain ⟨z, hz, P, hP, hzp, hdis, hn⟩ := hext
  have hp := (subset_inside_or_outside ho hc ha hP (hb.symm ▸ hdis)).resolve_left
    (fun h ↦ hn (h.trans ha))
  have hu' : ψ '' (upper) ⊆ Dᶜ := by
    have hconn := (preconnected_annulus (by norm_num : (0 : ℝ) ≤ 3 / 2)).image ψ (hψ.mono hu)
    have hd : Disjoint (ψ '' (upper)) (D \ A) := by
      rw [hb]
      exact disjoint_middle hu hi (fun _ hw ↦ hw.1.ne')
    exact (subset_inside_or_outside ho hc ha hconn hd).resolve_left
      (fun h ↦ hp hzp (ha (h (mem_image_of_mem ψ hz))))
  refine ⟨hu', ?_⟩
  have hconn := (preconnected_annulus zero_le_one).image ψ (hψ.mono hl)
  have hd : Disjoint (ψ '' (lower)) (D \ A) := by
    rw [hb]
    exact disjoint_middle hl hi (fun _ hw ↦ hw.2.ne)
  refine (subset_inside_or_outside ho hc ha hconn hd).resolve_right (fun hl' ↦ ?_)
  have hz0 : (3 / 2 : ℂ) ∈ (middle) := by norm_num [mem_sphere_zero_iff_norm]
  have hD : ψ (3 / 2) ∈ D \ A := hb.symm ▸ mem_image_of_mem ψ hz0
  obtain ⟨_, ⟨w, hw, rfl⟩, hwA⟩ := _root_.mem_closure_iff.mp (hcl hD.1)
    (ψ '' collarAnnulus) hopen (mem_image_of_mem ψ (middle_subset_collar hz0))
  rcases lt_trichotomy ‖w‖ (3 / 2) with h | h | h
  · exact hl' ⟨w, ⟨hw.1, h⟩, rfl⟩ (ha hwA)
  · have hm : ψ w ∈ D \ A := by
      rw [hb]
      exact ⟨w, mem_sphere_zero_iff_norm.mpr h, rfl⟩
    exact hm.2 hwA
  exact hu' ⟨w, ⟨h, hw.2⟩, rfl⟩ (ha hwA)

private theorem collar_proper (ho : IsOpen A) (hu : ψ '' (upper) ⊆ Dᶜ) (ha : A ⊆ D)
    (hi : InjOn ψ collarAnnulus)
    (hc : ContinuousOn (invFunOn ψ collarAnnulus) (ψ '' collarAnnulus))
    (K : Set M) (hK : IsCompact K) (hsub : K ⊆ A ∪ ψ '' collarAnnulus) :
    ∃ r : ℝ, r < 9 / 4 ∧ ∀ w : ℂ, r ≤ ‖w‖ → ‖w‖ < 9 / 4 → ψ w ∉ K := by
  have hs : K \ A ⊆ ψ '' collarAnnulus := fun _ h ↦ (hsub h.1).resolve_left h.2
  have hout (w : ℂ) (hw : w ∈ (upper)) (h : ψ w ∈ K) : ψ w ∈ K \ A :=
    ⟨h, fun hz ↦ hu (mem_image_of_mem ψ hw) (ha hz)⟩
  rcases (K \ A).eq_empty_or_nonempty with he | hne
  · refine ⟨2, by norm_num, fun w hw hw' hk ↦ ?_⟩
    exact he.subset (hout w ⟨by linarith, hw'⟩ hk)
  obtain ⟨x, hx, hm⟩ := (hK.diff ho).exists_isMaxOn hne (hc.mono hs).norm
  obtain ⟨u, hu', rfl⟩ := hs hx
  have hlt : ‖invFunOn ψ collarAnnulus (ψ u)‖ < 9 / 4 := by
    rw [hi.leftInvOn_invFunOn hu']
    exact hu'.2
  obtain ⟨r, hr, hr'⟩ := exists_between (max_lt (by norm_num : (3 : ℝ) / 2 < 9 / 4) hlt)
  refine ⟨r, hr', fun w hw hw' hmem ↦ ?_⟩
  have h3 : 3 / 2 < ‖w‖ := (le_max_left _ _).trans_lt (hr.trans_le hw)
  have hbound : ‖invFunOn ψ collarAnnulus (ψ w)‖ ≤ ‖invFunOn ψ collarAnnulus (ψ u)‖ :=
    hm (hout w ⟨h3, hw'⟩ hmem)
  rw [hi.leftInvOn_invFunOn ⟨by linarith, hw'⟩] at hbound
  exact hbound.not_gt ((le_max_right _ _).trans_lt (hr.trans_le hw))

variable [T2Space M]

private theorem contractible_disk_image (hX : IsOpenEmbedding X) :
    ContractibleSpace ↥(X '' closedBall (0 : ℂ) 1) := by
  have : ContractibleSpace ↥(closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace (nonempty_closedBall.mpr zero_le_one)
  let e := (hX.injective.injOn (s := closedBall (0 : ℂ) 1)).bijOn_image.equiv X
  have hc : Continuous e := hX.continuous.continuousOn.mapsToRestrict (mapsTo_image _ _)
  exact (Continuous.homeoOfEquivCompactToT2 (f := e) hc).symm.contractibleSpace

omit [T2Space M] in
private theorem schoenflies_in_chart (hX : IsOpenEmbedding X)
    (hψ : ContinuousOn ψ collarAnnulus) (hi : InjOn ψ collarAnnulus)
    (hs : MapsTo ψ collarAnnulus (range X)) :
    ∃ F : ℂ → M, IsOpenEmbedding F ∧
      F '' sphere 0 1 = ψ '' (middle) ∧
      F '' closedBall 0 1 = X '' TauCeti.filledHull ((invFun X ∘ ψ) '' (middle)) := by
  let g := invFun X ∘ ψ
  have he : EqOn (X ∘ g) ψ (middle) :=
    fun _ hw ↦ invFun_eq (hs (middle_subset_collar hw))
  have hc : ContinuousOn g (middle) :=
    hX.isEmbedding.continuousOn_iff.mpr ((hψ.mono middle_subset_collar).congr he)
  have hg : InjOn g (middle) := by
    intro w hw z hz hwz
    apply hi (middle_subset_collar hw) (middle_subset_collar hz)
    rw [← he hw, ← he hz, comp_apply, comp_apply, hwz]
  have hJ := (TauCeti.isJordanCurve_sphere 0 (by norm_num : (0 : ℝ) < 3 / 2)).image hc hg
  obtain ⟨e, he', _, hdisk⟩ := hJ.exists_homeomorph_image_sphere
  refine ⟨X ∘ e, hX.comp e.isOpenEmbedding, ?_, ?_⟩
  · rw [image_comp, he', ← image_comp, he.image_eq]
  rw [image_comp, hdisk]

variable [SecondCountableTopology M] [ChartedSpace Plane M] [IsManifold IP ∞ M]

private theorem exists_collaredRegion_of_exterior (hX : IsOpenEmbedding X)
    (hψ : IsLocalDiffeomorphOn IC IP ∞ ψ collarAnnulus)
    (hi : InjOn ψ collarAnnulus) (hs : MapsTo ψ collarAnnulus (range X))
    (hext : ∃ z ∈ (upper), ∃ P : Set M, IsPreconnected P ∧ ψ z ∈ P ∧
      Disjoint P (ψ '' (middle)) ∧
        ¬ P ⊆ X '' TauCeti.filledHull ((invFun X ∘ ψ) '' (middle))) :
    ∃ C : CollaredRegion M, C.ψ = ψ ∧ C.U ⊆ range X ∧
      IsOpen (C.SigmaBar \ ψ '' (middle)) ∧ ContractibleSpace ↥C.SigmaBar := by
  obtain ⟨F, hF, hmid, hfilled⟩ := schoenflies_in_chart hX hψ.contMDiffOn.continuousOn hi hs
  let A := F '' ball 0 1
  let D := F '' closedBall 0 1
  let U := D ∪ ψ '' collarAnnulus
  have ho : IsOpen A := hF.isOpenMap _ isOpen_ball
  have hc : IsCompact D := (isCompact_closedBall _ _).image hF.continuous
  have ha : A ⊆ D := image_mono ball_subset_closedBall
  have hD : D ⊆ range X := hfilled.subset.trans (image_subset_range _ _)
  have hcl : D ⊆ closure A := by
    unfold D
    rw [← closure_ball _ one_ne_zero]
    exact image_closure_subset_closure_image hF.continuous
  have hb : D \ A = ψ '' (middle) := by
    rw [← hmid, ← closedBall_sdiff_ball, image_sdiff hF.injective]
  have hopen := hψ.isLocalHomeomorphOn.isOpen_image isOpen_collarAnnulus
  have hcover : U = A ∪ ψ '' collarAnnulus := by
    refine subset_antisymm (union_subset ?_ subset_union_right)
      (union_subset_union_left _ ha)
    intro x hx
    by_cases h : x ∈ A
    · exact Or.inl h
    exact Or.inr (image_mono middle_subset_collar (hb ▸ (show x ∈ D \ A from ⟨hx, h⟩)))
  have hU : IsOpen U := hcover.symm ▸ ho.union hopen
  obtain ⟨hu, hl⟩ := collar_sides ho hc.isClosed ha hcl hb hψ.contMDiffOn.continuousOn hi hopen
    (by unfold D; rwa [hfilled])
  have hmem (w : ℂ) (hw : w ∈ collarAnnulus) : ψ w ∈ D ↔ ‖w‖ ≤ 3 / 2 := by
    refine ⟨fun h ↦ le_of_not_gt (fun hh ↦ hu ⟨w, ⟨hh, hw.2⟩, rfl⟩ h), fun h ↦ ?_⟩
    rcases h.lt_or_eq with h | h
    · exact ha (hl ⟨w, ⟨hw.1, h⟩, rfl⟩)
    have h' : ψ w ∈ D \ A := by
      rw [hb]
      exact ⟨w, mem_sphere_zero_iff_norm.mpr h, rfl⟩
    exact h'.1
  have hinv := hψ.contMDiffOn_invFunOn isOpen_collarAnnulus hi
  refine ⟨{
    U := U
    SigmaBar := D
    hU_open := hU
    hSigma_compact := hc
    hSigma_conn := (isConnected_closedBall zero_le_one).image F hF.continuous.continuousOn
    hSigma_sub := subset_union_left
    ψ := ψ
    hψ_maps := fun w hw ↦ Or.inr ⟨w, hw, rfl⟩
    hψ_emb := ?_
    hψ_smooth := hψ.contMDiffOn
    ψ_inv := invFunOn ψ collarAnnulus
    hψ_left := fun _ hw ↦ hi.leftInvOn_invFunOn hw
    hψ_right := ?_
    hψ_inv_smooth := hinv
    hψ_cover := rfl
    hψ_inter := ?_
    hψ_proper := fun K hK hk ↦ collar_proper ho hu ha hi hinv.continuousOn K hK (hcover ▸ hk)
  }, rfl, union_subset hD hs.image_subset, ?_, contractible_disk_image hF⟩
  · let e := hψ.partialDiffeomorphOfInjOn isOpen_collarAnnulus hi
    apply IsOpenEmbedding.of_comp _ hU.isOpenEmbedding_subtypeVal
    have he : IsOpenEmbedding (e.source.domRestrict e) :=
      e.toOpenPartialHomeomorph.isOpenEmbedding_restrict
    change IsOpenEmbedding (collarAnnulus.domRestrict ψ)
    rw [← hψ.partialDiffeomorphOfInjOn_source isOpen_collarAnnulus hi]
    simpa only [e, IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn] using he
  · rintro _ ⟨w, hw, rfl⟩
    rw [hi.leftInvOn_invFunOn hw]
  · ext x
    constructor
    · rintro ⟨hx, w, hw, rfl⟩
      exact ⟨w, ⟨hw.1, (hmem w hw).mp hx⟩, rfl⟩
    rintro ⟨w, hw, rfl⟩
    have hw' : w ∈ collarAnnulus := ⟨hw.1, by linarith [hw.2]⟩
    exact ⟨(hmem w hw').mpr hw.2, w, hw', rfl⟩
  · change IsOpen (D \ ψ '' (middle))
    rw [← hb, Set.sdiff_sdiff_right_self, inter_eq_right.mpr ha]
    exact ho

/-- Fill the prescribed collar if a point in its outer half lies
in the unbounded complementary component of its middle circle, in
plane coordinates. The ambient plane chart can be global. -/
public theorem exists_collaredRegion_of_unbounded_side (hX : IsOpenEmbedding X)
    (hψ : IsLocalDiffeomorphOn IC IP ∞ ψ collarAnnulus)
    (hi : InjOn ψ collarAnnulus) (hs : MapsTo ψ collarAnnulus (range X))
    (hext : ∃ z ∈ (upper),
      invFun X (ψ z) ∉ TauCeti.filledHull ((invFun X ∘ ψ) '' (middle))) :
    ∃ C : CollaredRegion M, C.ψ = ψ ∧ C.U ⊆ range X ∧
      IsOpen (C.SigmaBar \ ψ '' (middle)) ∧ ContractibleSpace ↥C.SigmaBar := by
  refine exists_collaredRegion_of_exterior hX hψ hi hs ?_
  obtain ⟨z, hz, hn⟩ := hext
  refine ⟨z, hz, {ψ z}, isPreconnected_singleton, rfl, ?_, ?_⟩
  · apply Disjoint.mono_left (singleton_subset_iff.mpr (mem_image_of_mem ψ hz))
    exact disjoint_middle (fun _ hw ↦ ⟨by linarith [hw.1], hw.2⟩) hi (fun _ hw ↦ hw.1.ne')
  · intro h
    obtain ⟨w, hw, he⟩ := h (mem_singleton _)
    apply hn
    rw [← he, Function.leftInverse_invFun hX.injective w]
    exact hw

/-- A prescribed collar inside a plane chart bounds a contractible
collared region in that chart. To specify the exterior side it suffices
to connect one point of the outer half to the complement of the chart
without meeting the middle circle. -/
public theorem exists_collaredRegion_of_disk_chart (hX : IsOpenEmbedding X)
    (hψ : IsLocalDiffeomorphOn IC IP ∞ ψ collarAnnulus)
    (hi : InjOn ψ collarAnnulus) (hs : MapsTo ψ collarAnnulus (range X))
    (hext : ∃ z ∈ (upper), ∃ P : Set M, IsPreconnected P ∧ ψ z ∈ P ∧
      Disjoint P (ψ '' (middle)) ∧ ¬ P ⊆ range X) :
    ∃ C : CollaredRegion M, C.ψ = ψ ∧ C.U ⊆ range X ∧
      IsOpen (C.SigmaBar \ ψ '' (middle)) ∧ ContractibleSpace ↥C.SigmaBar := by
  refine exists_collaredRegion_of_exterior hX hψ hi hs ?_
  obtain ⟨z, hz, P, hP, hzp, hd, hn⟩ := hext
  exact ⟨z, hz, P, hP, hzp, hd, fun h ↦ hn (h.trans (image_subset_range _ _))⟩

private noncomputable def modelDiskHomeomorph : ℂ ≃ₜ CollaredRegion.modelDisk := by
  let e : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall (0 : ℂ) (9 / 4)
  have hs : (univ : Set ℂ) = e.source := (OpenPartialHomeomorph.univBall_source _ _).symm
  have ht : e.target = ball 0 (9 / 4) :=
    OpenPartialHomeomorph.univBall_target _ (by norm_num)
  let L := Complex.equivRealProdCLM.toHomeomorph
  have him : L '' ball 0 (9 / 4) = (CollaredRegion.modelDisk : Set Plane) := by
    rw [L.image_eq_preimage_symm]
    ext x
    exact mem_ball_zero_iff
  exact (Homeomorph.Set.univ ℂ).symm.trans ((Homeomorph.setCongr hs).trans
    (e.toHomeomorphSourceTarget.trans ((Homeomorph.setCongr ht).trans
      ((L.image _).trans (Homeomorph.setCongr him)))))

/-- Replace the old disk coordinates on an open neighborhood by a smaller
smooth disk whose outer coordinates agree with the prescribed collar.
The compact core of the new disk is contractible. -/
public theorem exists_prescribed_disk_of_modelDisk {V : TopologicalSpace.Opens M}
    (e : Diffeomorph IP IP V CollaredRegion.modelDisk ∞)
    (hψ : IsLocalDiffeomorphOn IC IP ∞ ψ collarAnnulus)
    (hi : InjOn ψ collarAnnulus) (hs : MapsTo ψ collarAnnulus V)
    (hext : ∃ z ∈ (upper), ∃ P : Set M, IsPreconnected P ∧ ψ z ∈ P ∧
      Disjoint P (ψ '' (middle)) ∧ ¬ P ⊆ V) :
    ∃ C : CollaredRegion M, C.ψ = ψ ∧ C.U ⊆ V ∧
      IsOpen (C.SigmaBar \ ψ '' (middle)) ∧ ContractibleSpace ↥C.SigmaBar ∧
      ∃ Φ : Diffeomorph IP IP C.uOpen CollaredRegion.modelDisk ∞,
        ∀ (w : ℂ) (hw : 2 ≤ ‖w‖ ∧ ‖w‖ < 9 / 4),
          (Φ ⟨C.ψ w, C.hψ_maps ⟨one_lt_two.trans_le hw.1, hw.2⟩⟩).val =
            Complex.equivRealProdCLM w := by
  let f := modelDiskHomeomorph.trans e.toHomeomorph.symm
  let X := (Subtype.val : V → M) ∘ f
  have hX : IsOpenEmbedding X := V.isOpen.isOpenEmbedding_subtypeVal.comp f.isOpenEmbedding
  have hr : range X = V := by
    unfold X
    rw [range_comp, f.surjective.range_eq, image_univ, Subtype.range_val]
  obtain ⟨C, heq, hsub, ho, hc⟩ := exists_collaredRegion_of_disk_chart hX hψ hi
    (hr.symm ▸ hs) (hr.symm ▸ hext)
  have hχ : TauCeti.eulerChar ↥C.SigmaBar = 1 := TauCeti.eulerChar_of_contractibleSpace
  exact ⟨C, heq, hsub.trans hr.subset, ho, hc,
    C.exists_diffeomorph_ball_plane_agreeing_on_outerCollar hχ⟩

end LeanGeometry.Ilmanen1995
