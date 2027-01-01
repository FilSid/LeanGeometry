module

public import LeanGeometry.Ilmanen1995.MaterialSheetDisks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The compact core of a recognized material disk

The recognition map agrees with the collar from radius 2 onwards.
The given compact core stops at radius 3/2. Expanding just the collar
band [5/4,3/2] identifies the exact core with a closed round disk.
-/

namespace LeanGeometry.Ilmanen1995.CollaredRegion

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private def band (r : ℝ) : Set ℂ := {z | 5/4 ≤ ‖z‖ ∧ ‖z‖ ≤ r}
private def stretch (z : ℂ) : ℂ := ((3*‖z‖ - 5/2) / ‖z‖) • z
private def shrink (z : ℂ) : ℂ := ((‖z‖ + 5/2) / (3*‖z‖)) • z

private theorem band_sub {r : ℝ} (hr : r ≤ 2) : band r ⊆ collarAnnulus := by
  intro z hz
  exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

private theorem norm_stretch {z : ℂ} (hz : z ∈ band (3/2)) :
    ‖stretch z‖ = 3*‖z‖ - 5/2 := by
  have h : 0 < ‖z‖ := by linarith [hz.1]
  unfold stretch
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith [hz.1]) h.le),
    div_mul_cancel₀ _ h.ne']

private theorem stretch_bij : BijOn stretch (band (3/2)) (band 2) := by
  have hl : LeftInvOn shrink stretch (band (3/2)) := by
    intro z hz
    unfold shrink
    rw [norm_stretch hz]
    unfold stretch
    rw [smul_smul]
    have h : 0 < ‖z‖ := by linarith [hz.1]
    have h' : 0 < 3*‖z‖ - 5/2 := by linarith [hz.1]
    convert one_smul ℝ z using 2
    rw [sub_add_cancel]
    generalize 3*‖z‖ - 5/2 = w at h' ⊢
    field_simp
  refine ⟨?_,hl.injOn,?_⟩
  · intro z hz
    exact ⟨by linarith [norm_stretch hz,hz.1], by linarith [norm_stretch hz,hz.2]⟩
  intro z hz
  have h : 0 < ‖z‖ := by linarith [hz.1]
  have he : ‖shrink z‖ = (‖z‖ + 5/2)/3 := by
    unfold shrink
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  refine ⟨shrink z,⟨by linarith [hz.1],by linarith [hz.2]⟩,?_⟩
  unfold stretch
  rw [he]
  unfold shrink
  rw [smul_smul]
  convert one_smul ℝ z using 2
  field_simp
  ring

private theorem stretch_cont : ContinuousOn stretch (band (3/2)) := by
  unfold stretch
  exact (((continuous_const.mul continuous_norm).sub continuous_const).continuousOn.div
    continuous_norm.continuousOn (fun _ h ↦ by linarith [h.1])).smul continuousOn_id

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
    (C : CollaredRegion M)

private def coreTwo : Set M := C.U \ C.ψ '' {z | 2 < ‖z‖ ∧ ‖z‖ < 9/4}

private def expand : M → M := by
  classical
  exact fun x ↦ if x ∈ C.ψ '' band (3/2) then C.ψ (stretch (C.ψ_inv x)) else x

private theorem expand_of_mem {z : ℂ} (hz : z ∈ band (3/2)) :
    C.expand (C.ψ z) = C.ψ (stretch z) := by
  classical
  rw [expand, ite_eq_left (mem_image_of_mem _ hz), C.hψ_left z (band_sub (by norm_num) hz)]

private theorem expand_off {x : M} (hx : x ∉ C.ψ '' band (3/2)) : C.expand x = x := by
  classical
  rw [expand, ite_eq_right hx]

private theorem band_mem {z : ℂ} (hz : z ∈ band (3/2)) : C.ψ z ∈ C.SigmaBar := by
  have h : C.ψ z ∈ C.SigmaBar ∩ C.ψ '' collarAnnulus := by
    rw [C.hψ_inter]
    exact ⟨z,⟨by linarith [hz.1],hz.2⟩,rfl⟩
  exact h.1

private theorem core_band {z : ℂ} (hz : z ∈ band 2) : C.ψ z ∈ C.coreTwo := by
  refine ⟨C.hψ_maps (band_sub le_rfl hz), ?_⟩
  rintro ⟨w,hw,he⟩
  have hn := congrArg C.ψ_inv he
  rw [C.hψ_left w ⟨by linarith [hw.1],hw.2⟩,
      C.hψ_left z (band_sub le_rfl hz)] at hn
  exact hw.1.not_ge (hn.symm ▸ hz.2)

private theorem sigma_iff {z : ℂ} (hz : z ∈ collarAnnulus) :
    C.ψ z ∈ C.SigmaBar ↔ ‖z‖ ≤ 3/2 := by
  constructor
  · intro h
    have hh : C.ψ z ∈ C.SigmaBar ∩ C.ψ '' collarAnnulus :=
      ⟨h,mem_image_of_mem _ hz⟩
    rw [C.hψ_inter] at hh
    obtain ⟨w,hw,he⟩ := hh
    have hn := congrArg C.ψ_inv he
    rw [C.hψ_left w ⟨hw.1,by linarith [hw.2]⟩, C.hψ_left z hz] at hn
    exact hn ▸ hw.2
  intro h
  have hh : C.ψ z ∈ C.SigmaBar ∩ C.ψ '' collarAnnulus := by
    rw [C.hψ_inter]
    exact ⟨z,⟨hz.1,h⟩,rfl⟩
  exact hh.1

private theorem expand_bij : BijOn C.expand C.SigmaBar C.coreTwo := by
  have hsub : C.ψ '' band (3/2) ⊆ C.ψ '' band 2 :=
    image_mono (fun _ hz ↦ ⟨hz.1,by linarith [hz.2]⟩)
  have hc (x : M) (hx : x ∈ C.SigmaBar) (h : x ∈ C.ψ '' band 2) :
      x ∈ C.ψ '' band (3/2) := by
    obtain ⟨z,hz,rfl⟩ := h
    exact ⟨z,⟨hz.1,(C.sigma_iff (band_sub le_rfl hz)).mp hx⟩,rfl⟩
  refine ⟨?_,?_,?_⟩
  · intro x hx
    by_cases h : x ∈ C.ψ '' band (3/2)
    · obtain ⟨z,hz,rfl⟩ := h
      rw [C.expand_of_mem hz]
      exact C.core_band (stretch_bij.mapsTo hz)
    rw [C.expand_off h]
    refine ⟨C.hSigma_sub hx,?_⟩
    rintro ⟨z,hz,rfl⟩
    have := (C.sigma_iff (z := z) ⟨by linarith [hz.1],hz.2⟩).mp hx
    linarith [hz.1]
  · intro x hx y hy hxy
    by_cases h : x ∈ C.ψ '' band (3/2)
    · obtain ⟨z,hz,rfl⟩ := h
      rw [C.expand_of_mem hz] at hxy
      by_cases h' : y ∈ C.ψ '' band (3/2)
      · obtain ⟨w,hw,rfl⟩ := h'
        rw [C.expand_of_mem hw] at hxy
        have hn := congrArg C.ψ_inv hxy
        rw [C.hψ_left _ (band_sub le_rfl (stretch_bij.mapsTo hz)),
          C.hψ_left _ (band_sub le_rfl (stretch_bij.mapsTo hw))] at hn
        exact congrArg C.ψ (stretch_bij.injOn hz hw hn)
      rw [C.expand_off h'] at hxy
      exact (h' (hc y hy ⟨_,stretch_bij.mapsTo hz,hxy⟩)).elim
    rw [C.expand_off h] at hxy
    by_cases h' : y ∈ C.ψ '' band (3/2)
    · obtain ⟨w,hw,rfl⟩ := h'
      rw [C.expand_of_mem hw] at hxy
      exact (h (hc x hx ⟨_,stretch_bij.mapsTo hw,hxy.symm⟩)).elim
    rwa [C.expand_off h'] at hxy
  intro x hx
  by_cases h : x ∈ C.ψ '' band 2
  · obtain ⟨z,hz,rfl⟩ := h
    obtain ⟨w,hw,rfl⟩ := stretch_bij.surjOn hz
    exact ⟨_,C.band_mem hw,C.expand_of_mem hw⟩
  refine ⟨x,?_,C.expand_off (mt (@hsub x) h)⟩
  rcases (show x ∈ C.SigmaBar ∪ C.ψ '' collarAnnulus by rw [← C.hψ_cover]; exact hx.1)
    with hmem|⟨w,hw,rfl⟩
  · exact hmem
  rw [C.sigma_iff hw]
  have he : ‖w‖ ≤ 2 := le_of_not_gt fun h' ↦ hx.2 ⟨w,⟨h',hw.2⟩,rfl⟩
  by_contra! hn
  exact h ⟨w,⟨by linarith,he⟩,rfl⟩

private theorem expand_cont : ContinuousOn C.expand C.SigmaBar := by
  let B := C.ψ '' band (3/2)
  let D := {z : ℂ | 5/4 < ‖z‖ ∧ ‖z‖ < 9/4}
  have hk : IsCompact (band (3/2)) := by
    refine (isCompact_closedBall (0:ℂ) (3/2)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) ?_
    intro z hz
    simpa only [mem_closedBall, dist_zero_right] using hz.2
  have hB : IsClosed B :=
    (hk.image_of_continuousOn (C.hψ_smooth.continuousOn.mono (band_sub (by norm_num)))).isClosed
  have hD : IsOpen (C.ψ '' D) := by
    have ho : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
    have he : C.ψ '' D = (fun x : ↥collarAnnulus ↦ C.ψ x.val) '' ((↑) ⁻¹' D) := by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨⟨z,by linarith [hz.1],hz.2⟩,hz,rfl⟩
      rintro ⟨z,hz,rfl⟩
      exact ⟨z.val,hz,rfl⟩
    rw [he]
    exact (C.hU_open.isOpenEmbedding_subtypeVal.comp C.hψ_emb).isOpenMap _
      (ho.preimage continuous_subtype_val)
  have hU : C.SigmaBar ⊆ B ∪ (C.ψ '' D)ᶜ := by
    intro x hx
    by_cases h : x ∈ C.ψ '' D
    · obtain ⟨z,hz,rfl⟩ := h
      exact Or.inl ⟨z,⟨hz.1.le,(C.sigma_iff ⟨by linarith [hz.1],hz.2⟩).mp hx⟩,rfl⟩
    exact Or.inr h
  have hright : ContinuousOn C.expand (C.ψ '' D)ᶜ := by
    refine continuousOn_id.congr ?_
    intro x hx
    by_cases h : x ∈ B
    · obtain ⟨z,hz,rfl⟩ := h
      have he : ‖z‖ = 5/4 := le_antisymm
        (le_of_not_gt fun h' ↦ hx ⟨z,⟨h',by linarith [hz.2]⟩,rfl⟩) hz.1
      rw [C.expand_of_mem hz]
      simp only [stretch,he]
      norm_num
    exact C.expand_off h
  have hleft : ContinuousOn C.expand B := by
    have hi : MapsTo C.ψ_inv B (band (3/2)) := by
      rintro _ ⟨z,hz,rfl⟩
      rwa [C.hψ_left _ (band_sub (by norm_num) hz)]
    have hi' : ContinuousOn C.ψ_inv B :=
      C.hψ_inv_smooth.continuousOn.mono (image_mono (band_sub (by norm_num)))
    have he := stretch_cont.comp hi' hi
    refine (C.hψ_smooth.continuousOn.comp he
      (fun _ h ↦ band_sub le_rfl (stretch_bij.mapsTo (hi h)))).congr ?_
    rintro _ ⟨z,hz,rfl⟩
    rw [C.expand_of_mem hz]
    simp only [comp_apply,C.hψ_left _ (band_sub (by norm_num) hz)]
  exact (hleft.union_of_isClosed hright hB hD.isClosed_compl).mono hU

local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

/-- The original compact core has closed disk topology. No enlargement
of the core into the annular collar appears in the conclusion. -/
public theorem closed_disk_of_outer_coordinates
    (e : Diffeomorph IP IP C.uOpen modelDisk ∞)
    (he : ∀ (w : ℂ) (hw : 2 ≤ ‖w‖ ∧ ‖w‖ < 9/4),
      (e ⟨C.ψ w, C.hψ_maps ⟨one_lt_two.trans_le hw.1,hw.2⟩⟩).val =
        Complex.equivRealProdCLM w) :
    Nonempty (↥C.SigmaBar ≃ₜ ↥(closedBall (0:ℂ) 2)) := by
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
  exact ⟨hJ.homeoOfEquivCompactToT2⟩

end
end LeanGeometry.Ilmanen1995.CollaredRegion
