module

public import LeanGeometry.Ilmanen1995.BlowupAtlasMacroComponents
public import LeanGeometry.Ilmanen1995.EmbeddedRegularLocusSheetCount
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Euclidean
import LeanGeometry.Ilmanen1995.BlowupAtlasEndFlatness
import Mathlib.Tactic.Linarith

/-! # Tangent control of chords on one of finitely many sheets

Ilmanen (1995), Lemma 12, p. 26. A material point at an intersection
need not be assigned a label in advance. A closed finite support cover
provides a sheet agreeing with the material tangent to first order.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Metric Set Topology
open scoped ContDiff InnerProductSpace Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} {x : E} {ρ : ℝ}

/-- Local inverse projection, with the error of tangent approximation
at most half the ambient chord length. -/
@[expose] public def HasSheetChord (S : Set E) (x : E) (ρ : ℝ) : Prop :=
  ∃ (p : E →L[ℝ] Plane) (F : Plane → E), ContDiffAt ℝ 1 F (p x) ∧
    ∀ y ∈ S ∩ ball x ρ, F (p y) = y ∧
      ‖(y - x) - fderiv ℝ F (p x) (p (y - x))‖ ≤ 1 / 2 * ‖y - x‖

omit [FiniteDimensional ℝ E] in
/-- A centered horizontal graph of slope at most one half gives the
required tangent approximation for all points on the same sheet. -/
public theorem hasSheetChord_of_frameGraphParam
    {S : Set E} (e : OrthonormalBasis (Fin 3) ℝ E) {u : Plane → ℝ} {r : ℝ}
    (hr : 0 < r) (hx : frameGraphParam e u (frameCoord e x) = x)
    (hu : ContDiffOn ℝ 1 u (ball (frameCoord e x) r))
    (h0 : fderiv ℝ u (frameCoord e x) = 0)
    (hb : ∀ t ∈ ball (frameCoord e x) r, ‖fderiv ℝ u t‖ ≤ 1 / 2)
    (hS : S ∩ ball x ρ ⊆ frameGraphParam e u '' ball (frameCoord e x) r) :
    HasSheetChord S x ρ := by
  let p := frameCoord e
  let L : Plane →L[ℝ] E := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (e 0) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (e 1)
  have hh : ContDiffAt ℝ 1 u (p x) := hu.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  have hd : fderiv ℝ (frameGraphParam e u) (p x) = L := by
    have h := (L.hasFDerivAt.add (hh.differentiableAt_one.hasFDerivAt.smul_const (e 2))).fderiv
    change fderiv ℝ (frameGraphParam e u) (p x) = L + (fderiv ℝ u (p x)).smulRight (e 2) at h
    rw [show fderiv ℝ u (p x) = 0 from h0] at h
    simpa using h
  refine ⟨p, frameGraphParam e u, L.contDiff.contDiffAt.add (hh.smul contDiffAt_const), ?_⟩
  intro y hy
  obtain ⟨z, hz, rfl⟩ := hS hy
  have hp : p (frameGraphParam e u z) = z := by
    have h01 := e.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1)
    have h02 := e.orthonormal.2 (by decide : (0 : Fin 3) ≠ 2)
    have h10 := e.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0)
    have h12 := e.orthonormal.2 (by decide : (1 : Fin 3) ≠ 2)
    ext <;> simp [p, frameCoord, frameGraphParam, inner_add_right, inner_smul_right,
      h01, h02, h10, h12, e.orthonormal.1]
  refine ⟨by rw [hp], ?_⟩
  have hL : ‖z - p x‖ ≤ ‖frameGraphParam e u z - x‖ := by
    simpa only [map_sub, hp] using (show ‖p (frameGraphParam e u z - x)‖ ≤ _ from
      norm_frameCoord_le e _)
  have he : (frameGraphParam e u z - x) - L (z - p x) = (u z - u (p x)) • e 2 := by
    have hx' : L (p x) + u (p x) • e 2 = x := hx
    change (L z + u z • e 2 - x) - L (z - p x) = _
    rw [map_sub, sub_smul, ← sub_eq_iff_eq_add.mpr hx'.symm]
    abel
  have h := (convex_ball (frameCoord e x) r).norm_image_sub_le_of_norm_fderiv_le
    (fun t ht ↦ (hu.contDiffAt (isOpen_ball.mem_nhds ht)).differentiableAt_one)
    hb (mem_ball_self hr) hz
  rw [hd, map_sub, hp, he, norm_smul, e.orthonormal.1, mul_one]
  exact h.trans (mul_le_mul_of_nonneg_left hL (by norm_num))

omit [FiniteDimensional ℝ E] in
private theorem exists_matching_sheet {G : Plane → E} {z : Plane} {S : Fin m → Set E}
    (hG : ContDiffAt ℝ 1 G z) (hinj : Injective (fderiv ℝ G z))
    (hS : ∀ j, IsClosed (S j)) (hcov : ∀ᶠ w in 𝓝 z, ∃ j, G w ∈ S j)
    (hr : 0 < ρ) (hc : ∀ j, G z ∈ S j → HasSheetChord (S j) (G z) ρ) :
    ∃ j, G z ∈ S j ∧ ∀ y ∈ S j ∩ ball (G z) ρ,
      ‖(fderiv ℝ G z).rangeᗮ.starProjection (y - G z)‖ ≤ 1 / 2 * ‖y - G z‖ := by
  obtain ⟨r, hpos, hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    ((hG.eventually (by simp)).and hcov)
  let C (j : Fin m) := closedBall z r ∩ G ⁻¹' S j
  have hg : ContinuousOn G (closedBall z r) :=
    fun _ hy ↦ (hsub hy).1.continuousAt.continuousWithinAt
  have hC (j : Fin m) : IsClosed (C j) :=
    hg.preimage_isClosed_of_isClosed isClosed_closedBall (hS j)
  have hcover : ball z r ⊆ ⋃ j, C j := by
    intro y hy
    have hy' := ball_subset_closedBall hy
    obtain ⟨j, hj⟩ := (hsub hy').2
    exact mem_iUnion.mpr ⟨j, hy', hj⟩
  obtain ⟨j, hj⟩ := mem_closure_interior_of_finite_closed_cover isOpen_ball hC hcover z
    (mem_ball_self hpos)
  have hx : G z ∈ S j := ((closure_minimal interior_subset (hC j)) hj).2
  obtain ⟨p, F, hF, hch⟩ := hc j hx
  let f := p ∘ G
  have hf := p.contDiff.contDiffAt.comp z hG
  have hFG : ContDiffAt ℝ 1 (F ∘ f) z := hF.comp z hf
  have hder : fderiv ℝ G z = fderiv ℝ (F ∘ f) z := by
    have : NeBot (𝓝[interior (C j)] z) := mem_closure_iff_nhdsWithin_neBot.mp hj
    refine tendsto_nhds_unique_of_eventuallyEq
      ((hG.continuousAt_fderiv one_ne_zero).tendsto.mono_left (nhdsWithin_le_nhds (s := interior (C j))))
      ((hFG.continuousAt_fderiv one_ne_zero).tendsto.mono_left (nhdsWithin_le_nhds (s := interior (C j)))) ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hG.continuousAt.eventually
        (isOpen_ball.mem_nhds (mem_ball_self hr)))] with w hw hb
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [mem_interior_iff_mem_nhds.mp hw, (hsub (interior_subset hw).1).1.continuousAt.eventually
      (isOpen_ball.mem_nhds hb)] with t ht ht'
    exact (hch _ ⟨ht.2, ht'⟩).1.symm
  rw [fderiv_comp z hF.differentiableAt_one hf.differentiableAt_one] at hder
  have hsur : Surjective (fderiv ℝ f z) := by
    change Surjective (fderiv ℝ f z).toLinearMap
    apply LinearMap.injective_iff_surjective.mp
    intro v w hvw
    apply hinj
    rw [hder]
    exact congrArg (fderiv ℝ F (f z)) hvw
  refine ⟨j, hx, fun y hy ↦ ?_⟩
  obtain ⟨w, hw⟩ := hsur (p (y - G z))
  have hmem : fderiv ℝ F (p (G z)) (p (y - G z)) ∈ (fderiv ℝ G z).range := by
    refine ⟨w, ?_⟩
    rw [hder]
    exact congrArg (fderiv ℝ F (f z)) hw
  have h := ((fderiv ℝ G z).rangeᗮ.norm_starProjection_apply_le _).trans (hch _ hy).2
  rwa [map_sub, (fderiv ℝ G z).range.starProjection_orthogonal_apply_eq_zero hmem, sub_zero] at h

/-- At a material point in a finite closed sheet cover, one of the
labels through the point controls all sufficiently short chords to the
same sheet in the actual normal space of the immersion. -/
public theorem EmbeddedShrinkerChartAtlas.exists_sheet_chord
    (A : EmbeddedShrinkerChartAtlas E) (y : A.manifold) {S : Fin m → Set E}
    (hS : ∀ j, IsClosed (S j))
    (hcov : ∀ᶠ z in 𝓝 (A.immersion y), z ∈ range A.immersion → ∃ j, z ∈ S j)
    (hr : 0 < ρ)
    (hc : ∀ j, A.immersion y ∈ S j → HasSheetChord (S j) (A.immersion y) ρ) :
    ∃ j, A.immersion y ∈ S j ∧ ∀ z ∈ S j ∩ ball (A.immersion y) ρ,
      ‖(TauCeti.normalSubspace IP A.immersion y).starProjection (z - A.immersion y)‖ ≤
        1 / 2 * ‖z - A.immersion y‖ := by
  let i := A.chosenIdx y
  let x := A.sheetChart i y
  let G := A.G i
  have hy : y ∈ (A.sheetChart i).source := mem_chart_source Plane y
  have hx : x ∈ A.V i := by
    rw [← A.sheetChart_target i]
    exact (A.sheetChart i).map_source hy
  have he : G x = A.immersion y := by
    rw [show G x = _ from (atlas_immersion_comp_sheetChart_symm A i hx).symm]
    exact congrArg A.immersion ((A.sheetChart i).left_inv hy)
  have hV := (A.isOpen_V i).mem_nhds hx
  have hG : ContDiffAt ℝ 1 G x := ((A.smooth i).contDiffAt hV).of_le (by simp)
  have hcover : ∀ᶠ w in 𝓝 x, ∃ j, G w ∈ S j := by
    rw [← he] at hcov
    filter_upwards [hV, hG.continuousAt.eventually hcov] with w hw hh
    exact hh ⟨A.ιMap i ⟨w, hw⟩, rfl⟩
  have heq : (A.immersion ∘ (extChartAt IP y).symm) =ᶠ[𝓝 x] G := by
    filter_upwards [hV] with w hw
    exact atlas_immersion_comp_sheetChart_symm A i hw
  have hn := TauCeti.normalSubspace_eq_of_mem_source (I := IP) (x := y) (y := y)
    (f := A.immersion) (by rwa [extChartAt_source]) (hG.differentiableAt_one.congr_of_eventuallyEq heq)
  change TauCeti.normalSubspace IP A.immersion y =
    (fderiv ℝ (A.immersion ∘ (extChartAt IP y).symm) x).rangeᗮ at hn
  rw [heq.fderiv_eq] at hn
  rw [congrArg (fun K : Submodule ℝ E ↦ K.starProjection) hn, ← he]
  exact exists_matching_sheet hG (regular_immersion_fderiv_injective A i hx)
    hS hcover hr (by rwa [he])

end LeanGeometry.Ilmanen1995
