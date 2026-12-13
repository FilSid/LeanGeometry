module

public import LeanGeometry.Ilmanen1995.LowDefectSurfaceSlice
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Smooth local inverse charts for a fixed material projection -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped ContDiff Topology

/-- An invertible derivative at a point gives a local diffeomorphism whose
entire source lies in the prescribed open domain and whose inverse has the
given regularity throughout its target. -/
public theorem exists_contDiffOn_projection_inverse_chart
    {X P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n : ℕ∞ω} (hn : n ≠ 0) {U : Set X} (hU : IsOpen U) {G : X → P}
    (hG : ContDiffOn ℝ n G U) {z : X} (hz : z ∈ U)
    (hI : (fderiv ℝ G z).IsInvertible) :
    ∃ b : OpenPartialHomeomorph X P, z ∈ b.source ∧ b.source ⊆ U ∧ (b : X → P) = G ∧
      ContDiffOn ℝ n b b.source ∧ ContDiffOn ℝ n b.symm b.target := by
  have hzG := hG.contDiffAt (hU.mem_nhds hz)
  have hnear : U ∩ {w | (fderiv ℝ G w).IsInvertible} ∈ 𝓝 z :=
    inter_mem (hU.mem_nhds hz) ((hzG.continuousAt_fderiv hn).preimage_mem_nhds
      (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hI))
  obtain ⟨W, hW, hWo, hzW⟩ := mem_nhds_iff.mp hnear
  obtain ⟨L, hL⟩ := hI
  have hdr : HasFDerivAt G (L : X →L[ℝ] P) z := hL.symm ▸ (hzG.differentiableAt hn).hasFDerivAt
  let d := hzG.toOpenPartialHomeomorph G hdr hn
  let b := d.restrOpen W hWo
  have hsrc : b.source = d.source ∩ W := OpenPartialHomeomorph.restrOpen_source ..
  have hEq : (b : X → P) = G := by
    rw [OpenPartialHomeomorph.coe_restrOpen, ContDiffAt.toOpenPartialHomeomorph_coe]
  have hBsub : b.source ⊆ U := fun w hw ↦ (hW (hsrc ▸ hw).2).1
  refine ⟨b, hsrc.symm ▸ ⟨hzG.mem_toOpenPartialHomeomorph_source hdr hn, hzW⟩, hBsub, hEq,
    hEq.symm ▸ hG.mono hBsub, ?_⟩
  intro y hy
  have hw := b.map_target hy
  have hGw := hG.contDiffAt (hU.mem_nhds (hBsub hw))
  obtain ⟨K, hK⟩ := (hW (hsrc ▸ hw).2).2
  have hk : HasFDerivAt G (K : X →L[ℝ] P) (b.symm y) :=
    hK.symm ▸ (hGw.differentiableAt hn).hasFDerivAt
  exact (b.contDiffAt_symm hy (hEq ▸ hk) (hEq ▸ hGw)).contDiffWithinAt

namespace ProperImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A full-rank fixed projection of a proper immersed surface has an actual
C² local inverse in the original material coordinates. Both the material
source and the projected target may be confined to prescribed open sets. -/
public theorem exists_local_C2_projection_chart
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (S : ProperImmersedSurfaceSlice M E) (π : E →L[ℝ] P) (hDim : Module.finrank ℝ P = 2)
    {V : Set M} {B : Set P} (hV : IsOpen V) (hB : IsOpen B)
    {i : ℕ} {m : M} (hmV : m ∈ V) (hmB : π (S.position m) ∈ B)
    (hm : m ∈ (S.charts i).source)
    (hD : Injective (fderiv ℝ (π ∘ (S.position ∘ S.inverse i)) (S.charts i m))) :
    ∃ e : OpenPartialHomeomorph M P, m ∈ e.source ∧ e.source ⊆ V ∩ (S.charts i).source ∧
      e.target ⊆ B ∧ EqOn e (π ∘ S.position) e.source ∧
      ContDiffOn ℝ 2 (S.charts i ∘ e.symm) e.target ∧
      ContDiffOn ℝ 2 (S.position ∘ e.symm) e.target := by
  let a := S.charts i
  let F := S.position ∘ S.inverse i
  let G := π ∘ F
  let z := a m
  have hz : z ∈ a.target := a.map_source hm
  have hInv (w : M) (hw : w ∈ a.source) : S.inverse i (a w) = w :=
    (S.inverse_eq i (a.map_source hw)).trans (a.left_inv hw)
  have hg : ContDiffOn ℝ 2 G a.target :=
    π.contDiff.comp_contDiffOn (S.smooth i)
  let A := a.target ∩ a.symm ⁻¹' V
  have hA : IsOpen A := a.isOpen_inter_preimage_symm hV
  let U := A ∩ G ⁻¹' B
  have hUA : U ⊆ A := inter_subset_left
  have hUT : U ⊆ a.target := hUA.trans inter_subset_left
  have hU : IsOpen U := (hg.continuousOn.mono inter_subset_left).isOpen_inter_preimage hA hB
  have hzV : a.symm (a m) ∈ V := by rwa [a.left_inv hm]
  have hzB : G z ∈ B := by
    change π (S.position (S.inverse i (a m))) ∈ B
    rwa [hInv m hm]
  have hzU : z ∈ U := ⟨⟨hz, hzV⟩, hzB⟩
  let D := fderiv ℝ G z
  have hRank : Module.finrank ℝ Plane = Module.finrank ℝ P := by
    rw [hDim]
    simp [Module.finrank_prod]
  let L := (LinearEquiv.ofInjectiveOfFinrankEq D.toLinearMap hD hRank).toContinuousLinearEquiv
  have hL : D.IsInvertible := ⟨L, rfl⟩
  obtain ⟨b, hbz, hbU, hbEq, _, hbDiff⟩ :=
    exists_contDiffOn_projection_inverse_chart (by norm_num) hU (hg.mono hUT) hzU hL
  let e := a.trans b
  have hem : m ∈ e.source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hm, hbz⟩
  have hsource (w : M) (hw : w ∈ e.source) : w ∈ a.source ∧ a w ∈ b.source := by
    simpa only [e, OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage] using hw
  have htarget : e.target ⊆ b.target := by
    rw [show e.target = b.target ∩ b.symm ⁻¹' a.target from OpenPartialHomeomorph.trans_target ..]
    exact inter_subset_left
  have hcoord : EqOn (a ∘ e.symm) b.symm e.target := by
    intro y hy
    have hby := b.map_target (htarget hy)
    change a (a.symm (b.symm y)) = b.symm y
    exact a.right_inv (hUT (hbU hby))
  have hPos : EqOn (S.position ∘ e.symm) (F ∘ b.symm) e.target := by
    intro y hy
    have hby := b.map_target (htarget hy)
    change S.position (a.symm (b.symm y)) = S.position (S.inverse i (b.symm y))
    rw [S.inverse_eq i (hUT (hbU hby))]
  refine ⟨e, hem, ?_, ?_, ?_, (hbDiff.mono htarget).congr hcoord, ?_⟩
  · intro w hw
    obtain ⟨hwa, hwb⟩ := hsource w hw
    have hVw : a.symm (a w) ∈ V := (hUA (hbU hwb)).2
    exact ⟨a.left_inv hwa ▸ hVw, hwa⟩
  · intro y hy
    have hyb := htarget hy
    have hyB : G (b.symm y) ∈ B := (hbU (b.map_target hyb)).2
    rwa [← hbEq, b.right_inv hyb] at hyB
  · intro w hw
    change b (a w) = (π ∘ S.position) w
    rw [hbEq]
    simp only [G, F, comp_apply, hInv w (hsource w hw).1]
  · exact ((S.smooth i).comp (hbDiff.mono htarget)
      (fun _ hy ↦ hUT (hbU (b.map_target (htarget hy))))).congr hPos

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
