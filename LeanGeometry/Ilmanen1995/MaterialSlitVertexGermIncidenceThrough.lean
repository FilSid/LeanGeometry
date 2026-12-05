module

public import LeanGeometry.Ilmanen1995.MaterialSlitVertexGermIncidence
import all LeanGeometry.Ilmanen1995.MaterialFinalFaces
import Mathlib.Analysis.Normed.Module.Normalize

/-! # Antipodal ends of the actual slit passing through an internal vertex -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Metric Set Topology

local notation "S¹" => AddCircle (1 : ℝ)
local notation "I" => Icc (0 : ℝ) 1

/-- A nonzero straight chart direction passing into the removed slit
set is a genuine nodal direction of the radial bank basis. -/
public theorem MaterialSlitRadialBankBasis.exists_node_dir_of_straight_point_not_mem
    {M : Type*} [TopologicalSpace M] {A : Set M} {x : M} {m : ℕ}
    (B : MaterialSlitRadialBankBasis A x m)
    {v : ℂ} (hv : ‖v‖ = 1) {t : ℝ} (ht : t ∈ Ioo 0 B.radius)
    (hOutside : B.chart (t • v) ∉ A) :
    ∃ i : Fin m, ((slitRayDirection B.base (B.nodes i.castSucc : S¹) : Circle) : ℂ) = v := by
  let z := t • v
  have hz : z ∈ ball (0 : ℂ) B.radius := by
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht.1,hv,mul_one]
    exact ht.2
  have hR : z ∈ slitRadialRays B.base B.radius (slitNodalRayPhases B.nodes) := by
    by_contra hNot
    have hCut : z ∈ ball (0 : ℂ) B.radius \ slitRadialRays B.base B.radius (slitNodalRayPhases B.nodes) :=
      ⟨hz,hNot⟩
    rw [← iUnion_slitOpenRadialSector_eq_ball_sdiff B.nonzero B.nodes B.strictMono_nodes
      B.first_node B.last_node B.base B.radius_pos] at hCut
    obtain ⟨i,hi⟩ := mem_iUnion.mp hCut
    exact hOutside ((B.cover ▸ mem_iUnion.mpr ⟨i,mem_image_of_mem B.chart hi⟩ :
      B.chart z ∈ (B.chart '' ball (0 : ℂ) B.radius) ∩ A)).2
  obtain ⟨⟨u,θ⟩,⟨hu,i,rfl⟩,he⟩ := hR
  have hUT : u = t := by
    simpa only [z,norm_smul,Real.norm_eq_abs,abs_of_nonneg hu.1,abs_of_pos ht.1,hv,mul_one,
      Circle.norm_coe] using congrArg norm he
  have he' : u • ((slitRayDirection B.base (B.nodes i.castSucc : S¹) : Circle) : ℂ) =
      t • v := he
  rw [hUT] at he'
  exact ⟨i,smul_right_injective ℂ ht.1.ne' he'⟩

namespace MaterialFaceSlitFamily

variable {M ι : Type*} [TopologicalSpace M] {U V : Set M}
  (F : MaterialFaceSlitFamily U) (α : ι → ℝ → M)
  {n : ι ⊕ F.Cut → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n p)
  (f : ConnectedComponents ↥U)

local notation "Γ" => Sum.elim α F.path
local notation "Edge" => (Σ i, Fin (n i))
local notation "Ends(" x ")" => {d : Edge × Bool // periodicEdgeEndpoint Γ p d = x}

include data in
/-- At every internal slit vertex the two opposite directions of the
unique original open slit appear as two distinct actual outgoing labels.
Both are refined pieces of that same original slit, even when later
crosscuts terminate at precisely this point. -/
public theorem exists_internalSlit_antipodal_endpoint_pair
    (hU : IsOpen U) {x : M} (hx : x ∈ connectedComponentIn U (F.representative f).val)
    (hSlit : x ∈ ⋃ d : F.Cut, F.path d '' I)
    {m : ℕ} (B : MaterialSlitRadialBankBasis (F.finalFace f) x m)
    (order : Fin m ≃ Ends(x))
    (hChart : ∀ z, B.chart z = (F.chart f).symm ((F.chart f) x+z))
    (hRay : ∀ (i : Fin m) (t : ℝ), t ∈ Ioc 0 B.radius →
      B.chart (t • ((slitRayDirection B.base (B.nodes i.castSucc : S¹) : Circle) : ℂ)) ∈
        periodicGraphOpenEdge Γ p (order i).val.1) :
    ∃ (d : F.Cut) (i j : Fin m), x ∈ F.path d '' Ioo (0 : ℝ) 1 ∧
      i ≠ j ∧
      ((slitRayDirection B.base (B.nodes j.castSucc : S¹) : Circle) : ℂ) =
        -((slitRayDirection B.base (B.nodes i.castSucc : S¹) : Circle) : ℂ) ∧
      (order i).val.1.1 = Sum.inr d ∧ (order j).val.1.1 = Sum.inr d := by
  obtain ⟨d,hd,_⟩ := F.existsUnique_open_path_of_mem_slitCarrier hU
    (connectedComponentIn_subset U _ hx) hSlit
  obtain ⟨u,hu,huX⟩ := hd
  have hCopy := F.open_path_subset_face d ⟨u,hu,huX⟩
  have hLabel : d.1 = f := (F.original_label hCopy).symm.trans (F.original_label hx)
  obtain ⟨f',k⟩ := d
  change f' = f at hLabel
  subst f'
  let a := ((F.cuts f)[k.val]).1
  let b := ((F.cuts f)[k.val]).2
  let L : ℝ →ᵃ[ℝ] ℂ := lineMap a b
  have hAB : a ≠ b := by
    intro he
    have hVal : (F.chart f).symm (L 0) = (F.chart f).symm (L 1) :=
      congrArg (F.chart f).symm ((lineMap_apply_zero a b).trans (he.trans (lineMap_apply_one a b).symm))
    exact zero_ne_one (congrArg Subtype.val
      ((F.embedding f k).injective (a₁ := (0 : unitInterval)) (a₂ := (1 : unitInterval)) hVal))
  have hLX : L u = (F.chart f) x := by
    have hT := F.segment_target f k (lineMap_mem_segment ℝ a b (Ioo_subset_Icc_self hu))
    exact ((F.chart f).right_inv hT).symm.trans (congrArg (F.chart f) huX)
  let v := b-a
  have hv : v ≠ 0 := sub_ne_zero.mpr hAB.symm
  let w := NormedSpace.normalize v
  have hw : ‖w‖ = 1 := NormedSpace.norm_normalize hv
  have hNorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let ε := min u (min (1-u) (B.radius/‖v‖)) / 2
  have hMin : 0 < min u (min (1-u) (B.radius/‖v‖)) :=
    lt_min hu.1 (lt_min (sub_pos.mpr hu.2) (div_pos B.radius_pos hNorm))
  have hε : 0 < ε := half_pos hMin
  have hεu : ε < u := (half_lt_self hMin).trans_le (min_le_left _ _)
  have hεone : ε < 1-u := (half_lt_self hMin).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεR : ε < B.radius/‖v‖ :=
    (half_lt_self hMin).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let t := ε * ‖v‖
  have ht : t ∈ Ioo 0 B.radius := ⟨mul_pos hε hNorm,(lt_div_iff₀ hNorm).mp hεR⟩
  have hScaled : t • w = ε • v := by
    change (ε * ‖v‖) • NormedSpace.normalize v = _
    rw [mul_smul,NormedSpace.norm_smul_normalize]
  have hPlus : B.chart (t • w) = F.path ⟨f,k⟩ (u+ε) := by
    rw [hChart,hScaled,← hLX]
    apply congrArg (F.chart f).symm
    change L u + ε • v = L (u+ε)
    simp only [L,lineMap_apply_module',add_smul,v]
    abel
  have hMinus : B.chart (t • -w) = F.path ⟨f,k⟩ (u-ε) := by
    rw [hChart,smul_neg,hScaled,← hLX]
    apply congrArg (F.chart f).symm
    change L u + -(ε • v) = L (u-ε)
    simp only [L,lineMap_apply_module',sub_smul,v]
    abel
  have hUPlus : u + ε ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1],by linarith⟩
  have hUMinus : u - ε ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hεu,by linarith [hu.2]⟩
  have hPlusSlit : B.chart (t • w) ∈ F.path ⟨f,k⟩ '' I := ⟨_, Ioo_subset_Icc_self hUPlus,hPlus.symm⟩
  have hMinusSlit : B.chart (t • -w) ∈ F.path ⟨f,k⟩ '' I := ⟨_, Ioo_subset_Icc_self hUMinus,hMinus.symm⟩
  have hOut {z : M} (hz : z ∈ F.path ⟨f,k⟩ '' I) : z ∉ F.finalFace f :=
    fun hy ↦ (F.finalFace_subset_finalRegion f hy).2 (mem_iUnion.mpr ⟨⟨f,k⟩,hz⟩)
  obtain ⟨i,hi⟩ := B.exists_node_dir_of_straight_point_not_mem hw ht (hOut hPlusSlit)
  obtain ⟨j,hj⟩ := B.exists_node_dir_of_straight_point_not_mem (by simpa only [norm_neg] using hw) ht (hOut hMinusSlit)
  have hOwner (l : Fin m)
      (h : B.chart (t • ((slitRayDirection B.base (B.nodes l.castSucc : S¹) : Circle) : ℂ)) ∈
        F.path ⟨f,k⟩ '' I) : (order l).val.1.1 = Sum.inr ⟨f,k⟩ := by
    let u : ι ⊕ F.Cut := Sum.inr ⟨f,k⟩
    have hU : B.chart (t • ((slitRayDirection B.base (B.nodes l.castSucc : S¹) : Circle) : ℂ)) ∈ Γ u '' I := h
    obtain ⟨c,hc⟩ := mem_iUnion.mp (data.cover u ▸ hU)
    have he : (order l).val.1 = ⟨u,c⟩ := by
      by_contra hn
      exact disjoint_left.mp (data.avoids_other _ _ hn) (hRay l t (Ioo_subset_Ioc_self ht)) hc
    exact congrArg Sigma.fst he
  refine ⟨⟨f,k⟩,i,j,⟨u,hu,huX⟩,?_,hj.trans (congrArg Neg.neg hi.symm),
    hOwner i (hi.symm ▸ hPlusSlit),hOwner j (hj.symm ▸ hMinusSlit)⟩
  intro heq
  have hww : w = -w := hi.symm.trans (heq.symm ▸ hj)
  have hw0 : w = 0 := by
    apply Complex.ext
    · have h := congrArg Complex.re hww
      simp only [Complex.neg_re,Complex.zero_re] at h ⊢
      linarith
    · have h := congrArg Complex.im hww
      simp only [Complex.neg_im,Complex.zero_im] at h ⊢
      linarith
  rw [hw0,norm_zero] at hw
  exact zero_ne_one hw

end MaterialFaceSlitFamily

end LeanGeometry.Ilmanen1995
