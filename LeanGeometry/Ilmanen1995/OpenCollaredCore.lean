module

public import LeanGeometry.Ilmanen1995.CollaredCoreBall
import all LeanGeometry.Ilmanen1995.CollaredCoreBall
import Mathlib.Tactic.Linarith

/-! # Interior of a material disk with its prescribed outer collar -/

namespace LeanGeometry.Ilmanen1995.CollaredRegion

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
    (C : CollaredRegion M)

private theorem interior_core_iff {x : M} (hx : x ∈ C.SigmaBar) :
    x ∈ interior C.SigmaBar ↔ x ∉ C.ψ '' sphere (0:ℂ) (3/2) := by
  constructor
  · rintro hi ⟨z,hz,rfl⟩
    rw [mem_sphere,dist_zero_right] at hz
    have hu : collarAnnulus ∈ 𝓝 z := by
      exact ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).mem_nhds
          (show 1 < ‖z‖ ∧ ‖z‖ < 9/4 from ⟨by linarith,by linarith⟩)
    have hn := (C.hψ_smooth.continuousOn.continuousAt hu)
      (mem_interior_iff_mem_nhds.mp hi)
    have hh : z ∈ interior (closedBall (0:ℂ) (3/2)) := by
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [hu,hn] with w hw hw'
      rw [mem_closedBall,dist_zero_right]
      exact (C.sigma_iff hw).mp hw'
    rw [interior_closedBall' _ _,mem_ball,dist_zero_right] at hh
    exact hh.ne hz
  intro hi
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (ℝ × ℝ) M
  obtain ⟨K,hK,hxK,hKU⟩ := exists_compact_subset C.hU_open (C.hSigma_sub hx)
  obtain ⟨R,hR,hψ⟩ := C.hψ_proper K hK hKU
  let B := {z : ℂ | 3/2 ≤ ‖z‖ ∧ ‖z‖ ≤ R}
  have hB : IsCompact B := by
    refine (isCompact_closedBall (0:ℂ) R).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) ?_
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    exact hz.2
  have hsub : B ⊆ collarAnnulus :=
    fun _ hz ↦ ⟨by linarith [hz.1],hz.2.trans_lt hR⟩
  have hcl := (hB.image_of_continuousOn (C.hψ_smooth.continuousOn.mono hsub)).isClosed
  have hxB : x ∉ C.ψ '' B := by
    rintro ⟨z,hz,rfl⟩
    apply hi
    exact ⟨z,mem_sphere.mpr ((dist_zero_right _).trans
      (le_antisymm ((C.sigma_iff (hsub hz)).mp hx) hz.1)),rfl⟩
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [mem_interior_iff_mem_nhds.mp hxK,hcl.isOpen_compl.mem_nhds hxB] with w hw hw'
  rcases (show w ∈ C.SigmaBar ∪ C.ψ '' collarAnnulus by rw [← C.hψ_cover]; exact hKU hw)
    with hw'' | ⟨z,hz,rfl⟩
  · exact hw''
  apply (C.sigma_iff hz).mpr
  by_contra! h
  exact hw' ⟨z,⟨h.le,le_of_not_gt fun hh ↦ hψ z hh.le hz.2 hw⟩,rfl⟩

private theorem expand_boundary_iff {x : M} (hx : x ∈ C.SigmaBar) :
    C.expand x ∈ C.ψ '' sphere (0:ℂ) 2 ↔ x ∈ C.ψ '' sphere (0:ℂ) (3/2) := by
  constructor
  · rintro ⟨z,hz,he⟩
    rw [mem_sphere,dist_zero_right] at hz
    obtain ⟨w,hw,rfl⟩ := stretch_bij.surjOn (show z ∈ band 2 from ⟨by linarith,hz.le⟩)
    rw [← C.expand_of_mem hw] at he
    exact ⟨w,mem_sphere.mpr ((dist_zero_right _).trans (by linarith [norm_stretch hw])),
      C.expand_bij.injOn (C.band_mem hw) hx he⟩
  rintro ⟨z,hz,rfl⟩
  rw [mem_sphere,dist_zero_right] at hz
  have hw : z ∈ band (3/2) := ⟨by linarith,hz.le⟩
  exact ⟨stretch z,mem_sphere.mpr ((dist_zero_right _).trans (by linarith [norm_stretch hw])),
    (C.expand_of_mem hw).symm⟩

local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

/-- The actual interior of the core is an open round disk in these coordinates. -/
public theorem open_disk_of_outer_coordinates
    (e : Diffeomorph IP IP C.uOpen modelDisk ∞)
    (he : ∀ (w : ℂ) (hw : 2 ≤ ‖w‖ ∧ ‖w‖ < 9/4),
      (e ⟨C.ψ w, C.hψ_maps ⟨one_lt_two.trans_le hw.1,hw.2⟩⟩).val =
        Complex.equivRealProdCLM w) :
    Nonempty (↥(interior C.SigmaBar) ≃ₜ ↥(ball (0:ℂ) 2)) := by
  let F (x : C.uOpen) := Complex.equivRealProdCLM.symm (e x).val
  have hf (x : C.uOpen) : ‖F x‖ < 9/4 := (e x).property
  have hfi : Injective F := fun _ _ h ↦
    e.injective (Subtype.ext (Complex.equivRealProdCLM.symm.injective h))
  have he' (w : ℂ) (hw : 2 ≤ ‖w‖ ∧ ‖w‖ < 9/4) :
      F ⟨C.ψ w,C.hψ_maps ⟨one_lt_two.trans_le hw.1,hw.2⟩⟩ = w := by
    unfold F
    rw [he w hw,ContinuousLinearEquiv.symm_apply_apply]
  have hiff (x : C.uOpen) : x.val ∈ C.coreTwo ↔ F x ∈ closedBall (0:ℂ) 2 := by
    rw [mem_closedBall,dist_zero_right]
    constructor
    · intro hx
      by_contra! hn
      exact hx.2 ⟨F x,⟨hn,hf x⟩,congrArg Subtype.val (hfi (he' (F x) ⟨hn.le,hf x⟩))⟩
    intro hx
    refine ⟨x.property,?_⟩
    rintro ⟨w,hw,hwx⟩
    have hh := he' w ⟨hw.1.le,hw.2⟩
    rw [show (⟨C.ψ w,C.hψ_maps ⟨one_lt_two.trans_le hw.1.le,hw.2⟩⟩ : C.uOpen) = x
      from Subtype.ext hwx] at hh
    exact hw.1.not_ge (hh ▸ hx)
  let G (x : C.SigmaBar) : C.uOpen := ⟨C.expand x,(C.expand_bij.mapsTo x.property).1⟩
  let J (x : C.SigmaBar) : ↥(closedBall (0:ℂ) 2) :=
    ⟨F (G x),(hiff (G x)).mp (C.expand_bij.mapsTo x.property)⟩
  have hj : Bijective J := by
    constructor
    · intro x y hxy
      have hh : F (G x) = F (G y) := congrArg Subtype.val hxy
      exact Subtype.ext (C.expand_bij.injOn x.property y.property (congrArg Subtype.val (hfi hh)))
    intro w
    have hw : ‖w.val‖ ≤ 2 := by simpa only [mem_closedBall,dist_zero_right] using w.property
    let v : ↥modelDisk := ⟨Complex.equivRealProdCLM w.val,mem_modelDisk_iff.mpr (by
      rw [ContinuousLinearEquiv.symm_apply_apply]; linarith)⟩
    let x := e.symm v
    have hx : F x = w.val := by
      unfold F x
      rw [e.apply_symm_apply]
      exact Complex.equivRealProdCLM.symm_apply_apply _
    obtain ⟨y,hy,hyx⟩ := C.expand_bij.surjOn ((hiff x).mpr (hx.symm ▸ w.property))
    exact ⟨⟨y,hy⟩,Subtype.ext ((congrArg F (show G ⟨y,hy⟩ = x from Subtype.ext hyx)).trans hx)⟩
  let _ := isCompact_iff_compactSpace.mp C.hSigma_compact
  have hG : Continuous G := C.expand_cont.domRestrict.subtype_mk _
  have hF : Continuous F :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_subtype_val.comp e.continuous)
  have hJ : Continuous (Equiv.ofBijective J hj) := (hF.comp hG).subtype_mk _
  let f := hJ.homeoOfEquivCompactToT2
  have hbd (x : C.SigmaBar) : x.val ∈ interior C.SigmaBar ↔ (f x).val ∈ ball (0:ℂ) 2 := by
    rw [C.interior_core_iff x.property,← C.expand_boundary_iff x.property]
    change _ ↔ dist (F (G x)) 0 < 2
    rw [dist_zero_right]
    constructor
    · intro h
      have hle : ‖F (G x)‖ ≤ 2 := by
        simpa only [mem_closedBall,dist_zero_right] using (hiff (G x)).mp (C.expand_bij.mapsTo x.property)
      exact hle.lt_of_ne fun heq ↦ h
        ⟨_,mem_sphere.mpr ((dist_zero_right _).trans heq),
          congrArg Subtype.val (hfi (he' (F (G x)) ⟨heq.ge,hf (G x)⟩))⟩
    rintro h ⟨z,hz,heq⟩
    rw [mem_sphere,dist_zero_right] at hz
    have hu := he' z ⟨hz.ge,by linarith⟩
    have hx' : F (G x) = z := (congrArg F (Subtype.ext heq.symm)).trans hu
    exact h.ne ((congrArg norm hx').trans hz)
  have h1 : interior C.SigmaBar ⊆ range (Subtype.val : C.SigmaBar → M) := by
    rw [Subtype.range_coe]
    exact interior_subset
  have h2 : ball (0:ℂ) 2 ⊆ range (Subtype.val : ↥(closedBall (0:ℂ) 2) → ℂ) := by
    rw [Subtype.range_coe]
    exact ball_subset_closedBall
  exact ⟨((IsEmbedding.subtypeVal.homeomorphOfSubsetRange h1).symm.trans
    (f.subtype (p := fun x ↦ x.val ∈ interior C.SigmaBar)
      (q := fun z ↦ z.val ∈ ball (0:ℂ) 2) hbd)).trans
        (IsEmbedding.subtypeVal.homeomorphOfSubsetRange h2)⟩

end LeanGeometry.Ilmanen1995.CollaredRegion
