module

public import LeanGeometry.Ilmanen1995.CollaredMaterialDiskGluing
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import all LeanGeometry.Ilmanen1995.PrescribedDiskCollar
import LeanGeometry.Ilmanen1995.SmoothRiemannianDiskCollar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Filling a prescribed collar inside the compact core of an existing disk

The prescribed collar and the escape test can both be formulated using the
original closed material cut. The new disk neighborhood stays inside that
cut, independently of how far its old auxiliary collar extended.
-/

namespace LeanGeometry.Ilmanen1995

open Function Set Metric Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "middle" => sphere (0 : ℂ) (3 / 2)
local notation "upper" => Set.ofPred (fun w : ℂ ↦ 3 / 2 < ‖w‖ ∧ ‖w‖ < 9 / 4)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M]

private theorem CollaredRegion.outer_half_eq (R : CollaredRegion M) :
    R.ψ '' (upper) = R.U \ R.SigmaBar := by
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hw' : w ∈ collarAnnulus := ⟨by linarith [hw.1], hw.2⟩
    refine ⟨R.hψ_maps hw', fun hx ↦ ?_⟩
    have hmem : R.ψ w ∈ R.SigmaBar ∩ R.ψ '' collarAnnulus := ⟨hx, w, hw', rfl⟩
    rw [R.hψ_inter] at hmem
    obtain ⟨z, hz, he⟩ := hmem
    have heq : z = w := by
      rw [← R.hψ_left z ⟨hz.1, by linarith [hz.2]⟩, he, R.hψ_left w hw']
    exact hw.1.not_ge (heq ▸ hz.2)
  rintro ⟨hx, hs⟩
  rw [R.hψ_cover] at hx
  obtain ⟨w, hw, rfl⟩ := hx.resolve_left hs
  refine ⟨w, ⟨lt_of_not_ge (fun h ↦ hs ?_), hw.2⟩, rfl⟩
  have hmem : R.ψ w ∈ R.SigmaBar ∩ R.ψ '' collarAnnulus := by
    rw [R.hψ_inter]
    exact ⟨w, ⟨hw.1, h⟩, rfl⟩
  exact hmem.1

/-- A compact part of the disk neighborhood whose boundary lies in
the core cannot enter the outer collar. Otherwise it contains the entire
outer half, contradicting properness at its open end. -/
private theorem CollaredRegion.subset_core_of_boundary (R : CollaredRegion M)
    {D A : Set M} (hk : IsCompact D) (hu : D ⊆ R.U) (ho : IsOpen A)
    (ha : A ⊆ D) (hb : D \ A ⊆ R.SigmaBar) :
    D ⊆ R.SigmaBar := by
  have hc : IsPreconnected (R.U \ R.SigmaBar) := by
    rw [← R.outer_half_eq]
    exact (preconnected_annulus (by norm_num : (0 : ℝ) ≤ 3 / 2)).image R.ψ
      (R.hψ_smooth.continuousOn.mono fun _ hw ↦ ⟨by linarith [hw.1], hw.2⟩)
  have hd : Disjoint (R.U \ R.SigmaBar) (D \ A) :=
    disjoint_left.mpr fun _ hx hy ↦ hx.2 (hb hy)
  rcases subset_inside_or_outside ho hk.isClosed ha hc hd with h | h
  · obtain ⟨r, hr, hout⟩ := R.hψ_proper D hk hu
    obtain ⟨s, hs, hs'⟩ := exists_between (max_lt hr (by norm_num : (3 : ℝ) / 2 < 9 / 4))
    have h3 := (le_max_right _ _).trans_lt hs
    have hn : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [← R.outer_half_eq] at h
    exact (hout s (by rw [hn]; exact le_of_lt ((le_max_left _ _).trans_lt hs))
      (by rwa [hn]) (ha (h ⟨s, by rw [Set.mem_ofPred_eq, hn]; exact ⟨h3, hs'⟩, rfl⟩))).elim
  exact fun x hx ↦ by_contra fun h' ↦ h ⟨hu hx, h'⟩ hx

/-- Recognize a disk bounded by the prescribed middle circle in a
previously recognized closed disk. A connected set leaving the old
compact core suffices to identify the exterior side. -/
public theorem CollaredRegion.exists_prescribed_subdisk (R : CollaredRegion M)
    (e : Diffeomorph IP IP R.uOpen CollaredRegion.modelDisk ∞)
    {ψ : ℂ → M} (hψ : IsLocalDiffeomorphOn IC IP ∞ ψ collarAnnulus)
    (hi : InjOn ψ collarAnnulus) (hs : MapsTo ψ collarAnnulus R.SigmaBar)
    (hext : ∃ z ∈ (upper), ∃ P : Set M, IsPreconnected P ∧ ψ z ∈ P ∧
      Disjoint P (ψ '' (middle)) ∧ ¬ P ⊆ R.SigmaBar) :
    ∃ C : CollaredRegion M, C.ψ = ψ ∧ C.U ⊆ R.SigmaBar ∧
      IsOpen (C.SigmaBar \ ψ '' (middle)) ∧ ContractibleSpace ↥C.SigmaBar ∧
      ∃ Φ : Diffeomorph IP IP C.uOpen CollaredRegion.modelDisk ∞,
        ∀ (w : ℂ) (hw : 2 ≤ ‖w‖ ∧ ‖w‖ < 9 / 4),
          (Φ ⟨C.ψ w, C.hψ_maps ⟨one_lt_two.trans_le hw.1, hw.2⟩⟩).val =
            Complex.equivRealProdCLM w := by
  let f := modelDiskHomeomorph.trans e.toHomeomorph.symm
  let X := (Subtype.val : R.uOpen → M) ∘ f
  have hX : IsOpenEmbedding X := R.hU_open.isOpenEmbedding_subtypeVal.comp f.isOpenEmbedding
  have hr : range X = R.U := by
    unfold X
    rw [range_comp, f.surjective.range_eq, image_univ, Subtype.range_val]
    rfl
  have hmap : MapsTo ψ collarAnnulus (range X) := hr.symm ▸ hs.mono_right R.hSigma_sub
  have hmid : ψ '' (middle) ⊆ R.SigmaBar := (image_mono middle_subset_collar).trans hs.image_subset
  have hfill : X '' TauCeti.filledHull ((invFun X ∘ ψ) '' (middle)) ⊆ R.SigmaBar := by
    obtain ⟨F, hF, hb, hd⟩ := schoenflies_in_chart hX hψ.contMDiffOn.continuousOn hi hmap
    have hu := hd.subset.trans ((image_subset_range _ _).trans hr.subset)
    rw [← hd]
    refine R.subset_core_of_boundary ((isCompact_closedBall _ _).image hF.continuous)
      hu (hF.isOpenMap (ball 0 1) isOpen_ball) (image_mono ball_subset_closedBall) ?_
    rw [← image_sdiff hF.injective, closedBall_sdiff_ball, hb]
    exact hmid
  obtain ⟨z, hz, P, hP, hzP, hd, hn⟩ := hext
  obtain ⟨C, heq, hU, ho, hc⟩ := exists_collaredRegion_of_exterior hX hψ hi hmap
    ⟨z, hz, P, hP, hzP, hd, fun h ↦ hn (h.trans hfill)⟩
  have hcore := R.subset_core_of_boundary C.hSigma_compact
    (C.hSigma_sub.trans (hU.trans hr.subset)) ho sdiff_subset
    (by rw [Set.sdiff_sdiff_right_self]; exact inter_subset_right.trans hmid)
  have hnew : C.U ⊆ R.SigmaBar := by
    rw [C.hψ_cover, heq]
    exact union_subset hcore hs.image_subset
  have hχ : TauCeti.eulerChar ↥C.SigmaBar = 1 := TauCeti.eulerChar_of_contractibleSpace
  exact ⟨C, heq, hnew, ho, hc,
    C.exists_diffeomorph_ball_plane_agreeing_on_outerCollar hχ⟩

end LeanGeometry.Ilmanen1995
