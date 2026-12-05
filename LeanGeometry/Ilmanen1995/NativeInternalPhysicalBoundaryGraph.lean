module

public import LeanGeometry.Ilmanen1995.RadialBankInwardCone
public import LeanGeometry.Ilmanen1995.PhysicalBoundaryGraph
import all LeanGeometry.Ilmanen1995.RadialPiecewiseInward
import Mathlib.Topology.Algebra.Module.Equiv.Prod

/-! # Actual internal radial graph patches in one common material chart -/

namespace LeanGeometry.Ilmanen1995

open Function Metric Set Topology

local notation "π" => Real.pi
local notation "I" => Icc (0 : ℝ) 1

namespace MaterialFaceSlitFamily

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] {U V : Set M}
  (F : MaterialFaceSlitFamily U) (α : ι → ℝ → M)
  {n : ι ⊕ F.Cut → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n p)
  (f : ConnectedComponents ↥U)

local notation "Γ" => Sum.elim α F.path
local notation "E" => Σ i, Fin (n i)
local notation "K" => Σ j : Fin (F.cuts f).length, Fin (n (Sum.inr (Sigma.mk f j)))
local notation "lift" => fun d : K ↦ (Sigma.mk (Sum.inr (Sigma.mk f (Sigma.fst d))) (Sigma.snd d) : E)
local notation "D(" x ")" => {a : K × Bool // periodicEdgeEndpoint Γ p (lift (Prod.fst a),Prod.snd a) = x}

include data in
private theorem exists_aligned_radial_bank_basis
    [Finite ι] [Finite (ConnectedComponents ↥U)]
    (hU : IsOpen U) (hOutside : ∀ j, Disjoint (α j '' I) U)
    {x : M} (hx : x ∈ connectedComponentIn U (F.representative f).val) (hMark : x ∈ V)
    (hCut : ∃ j : Fin (F.cuts f).length, x ∈ F.path ⟨f,j⟩ '' I) :
    ∃ (m : ℕ) (B : MaterialSlitRadialBankBasis (F.finalFace f) x m), 2 ≤ m ∧
      ∀ z, B.chart z = (F.chart f).symm ((F.chart f) x + z) := by
  obtain ⟨j,t,ht,he⟩ := F.exists_mem_open_path_of_mem_internal_closed_path f hU
    (connectedComponentIn_subset U _ hx) hCut
  obtain ⟨l,r,_,hl,hr⟩ := F.exists_refinedSlit_adjacent_children_at_interior_mark α data f j ht
    (he.symm ▸ hMark)
  let d₁ : D(x) := ⟨(⟨j,l⟩,true),hl.trans he⟩
  let d₂ : D(x) := ⟨(⟨j,r⟩,false),hr.trans he⟩
  have hNe : d₁ ≠ d₂ := by
    intro h
    have hFlags : true = false := congrArg (fun d : D(x) ↦ d.val.2) h
    cases hFlags
  obtain ⟨e,m,hm,order,nodes,base,R,hR,hMon,hFirst,hLast,hAligned,hZero,hSource,hFace,
    _,_,_,_,hCover,_,_,_,_,_,_⟩ :=
    F.exists_commonSlitGraph_final_sector_patches α data f hU hOutside x hx hMark d₁
  have hm₂ : 2 ≤ m := by
    have hNE : order.symm d₁ ≠ order.symm d₂ := fun h ↦ hNe (order.symm.injective h)
    have hVal : (order.symm d₁).val ≠ (order.symm d₂).val := fun h ↦ hNE (Fin.ext h)
    have h₁ := (order.symm d₁).isLt
    have h₂ := (order.symm d₂).isLt
    omega
  have hWFace : e '' ball (0 : ℂ) R ⊆ connectedComponentIn U (F.representative f).val :=
    (image_mono ball_subset_closedBall).trans hFace
  have hFinal : (e '' ball (0 : ℂ) R) ∩ F.finalFace f = F.finalRegion ∩ (e '' ball (0 : ℂ) R) := by
    rw [F.finalFace_eq_inter_finalRegion,← inter_assoc,inter_eq_left.mpr hWFace,inter_comm]
  exact ⟨m,⟨e,R,hR,hSource,hZero,hm,base,nodes,hMon,hFirst,hLast,hCover.symm.trans hFinal.symm⟩,
    hm₂,hAligned⟩

end MaterialFaceSlitFamily

namespace MaterialFaceSlitFamily

variable {M : Type*} [TopologicalSpace M] [T2Space M] [LocallyConnectedSpace M] {U : Set M}
  [Finite (ConnectedComponents ↥U)] (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U)

/-- The actual internal cut-open visit has a radial graph product
whose physical projection in the original common chart is exactly
translation by the visit's center. All visits use the same face chart. -/
public theorem exists_commonChart_lifted_inwardProduct_of_internal_boundary
    (hU : IsOpen U)
    (hLocal : ∀ z : ↥(closure (F.finalFace f)), ∃ J : Type, Finite J ∧
      Nonempty (MaterialCenteredBankFamily (F.finalFace f) z.val J))
    (q : MaterialCutOpen (F.finalFace f)) (hq : q ∈ MaterialCutOpen.boundary (F.finalFace f))
    (hx : q.project.val ∈ connectedComponentIn U (F.representative f).val) :
    ∃ (m : ℕ) (B : MaterialSlitRadialBankBasis (F.finalFace f) q.project.val m)
      (i : Fin m) (r : ℝ),
      let G := slitBankInwardProduct B.base (B.nodes i.castSucc) (B.nodes i.succ)
      let W : Set (ℝ × ℝ) := {w | ‖G w‖ < r ∧ 0 ≤ w.2}
      let U' := MaterialCutOpen.lift (A := F.finalFace f) (B.window r) (B.bank B.radius i)
      2 ≤ m ∧ B.nodes i.succ - B.nodes i.castSucc < 1 ∧ 0 < r ∧ r < B.radius ∧
        IsOpen U' ∧ ∃ H : W ≃ₜ U',
          (∀ w, (H w).val.project.val = B.chart (G w.val)) ∧
          (∀ w, (F.chart f) (H w).val.project.val = (F.chart f) q.project.val + G w.val) ∧
          (∀ w, (H w).val ∈ MaterialCutOpen.boundary (F.finalFace f) ↔ w.val.2 = 0) ∧
          ∀ w : W, w.val = 0 → (H w).val = q := by
  let x := q.project.val
  let C := connectedComponentIn U (F.representative f).val
  let V := insert x F.endpoints
  let β : Empty → ℝ → M := Empty.elim
  let Γ' := Sum.elim β F.path
  have hC : IsOpen C := hU.connectedComponentIn
  have hCut : ∃ j : Fin (F.cuts f).length, x ∈ F.path ⟨f,j⟩ '' I := by
    change x ∈ frontier (F.finalFace f) at hq
    rw [F.frontier_finalFace f hC] at hq
    exact mem_iUnion.mp (hq.resolve_left fun h ↦ (hC.frontier_eq ▸ h).2 hx)
  obtain ⟨m,p,data⟩ := exists_common_materialIntervalSubdivision Γ' V
    (F.finite_endpoints.insert x)
    (by
      rintro (d|d)
      · exact d.elim
      · exact continuousOn_iff_continuous_domRestrict.mpr (F.embedding d.1 d.2).continuous)
    (by
      rintro (d|d)
      · exact d.elim
      · intro t ht u hu htu
        exact congrArg Subtype.val ((F.embedding d.1 d.2).injective
          (a₁ := ⟨t,ht⟩) (a₂ := ⟨u,hu⟩) htu))
    (by
      rintro (d|d) (c|c) hne
      · exact d.elim
      · exact d.elim
      · exact c.elim
      · exact (F.inter_closed_paths_subset_endpoints (fun h ↦ hne (congrArg Sum.inr h))).trans
          (subset_insert _ _))
  obtain ⟨k,B,hk,hAlign⟩ :=
    F.exists_aligned_radial_bank_basis β data f hU (fun j ↦ j.elim) hx (mem_insert _ _) hCut
  let c := F.chart f
  have hxS : x ∈ c.source := F.closure_source f (subset_closure hx)
  obtain ⟨δ,hδ,hδS⟩ := Metric.isOpen_iff.mp c.open_target (c x) (c.map_source hxS)
  let r := min δ (B.radius / 2)
  have hr : 0 < r := lt_min hδ (half_pos B.radius_pos)
  have hrR : r < B.radius := (min_le_right _ _).trans_lt (half_lt_self B.radius_pos)
  have hFace : IsOpen (F.finalFace f) := by
    rw [F.finalFace_eq_inter_finalRegion]
    exact hC.inter (F.isOpen_finalRegion hU)
  obtain ⟨i,hi,_⟩ := q.side.existsUnique_isOn_bank (B.localBanks B.radius_pos le_rfl)
    (B.localBanks B.radius_pos le_rfl).mem_window
  have hWidth := B.width_lt_one_of_two_le hk i
  obtain ⟨hOpen,H,hRead,hBoundary,hOrigin⟩ :=
    B.exists_lifted_inwardProduct hFace i hWidth hLocal hr hrR
  refine ⟨k,B,i,r,hk,hWidth,hr,hrR,hOpen,H,hRead,?_,hBoundary,?_⟩
  · intro w
    rw [hRead,hAlign,c.right_inv]
    apply hδS
    have hw := w.property.1.trans_le (min_le_left δ (B.radius / 2))
    rw [mem_ball,dist_eq_norm]
    change ‖c x + slitBankInwardProduct B.base (B.nodes i.castSucc) (B.nodes i.succ) w.val - c x‖ < δ
    rw [add_sub_cancel_left]
    exact hw
  · intro w hw
    exact hOrigin w hw q ⟨(B.localBanks hr hrR.le).mem_window,hi⟩ rfl

end MaterialFaceSlitFamily

private noncomputable def slitBankGraphLinear (base : Circle) (a b : ℝ) : (ℝ × ℝ) ≃L[ℝ] ℂ :=
  ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans Complex.equivRealProdCLM.symm).trans
    (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℂ) (slitBankBisector base a b))

private noncomputable def slitBankGraphHeight (a b u : ℝ) : ℝ :=
  Real.cos (π*(b-a)) / Real.sin (π*(b-a)) * |u|

private theorem slitBankGraphLinear_apply (base : Circle) (a b : ℝ) (w : ℝ × ℝ) :
    slitBankGraphLinear base a b w =
      (slitBankBisector base a b : ℂ) * (Complex.ofReal w.2 + Complex.ofReal w.1 * Complex.I) := by
  change (slitBankBisector base a b : ℂ) * Complex.equivRealProdCLM.symm (w.2,w.1) = _
  rw [Complex.equivRealProdCLM_symm_apply]

private theorem abs_fst_le_norm_slitBankGraphLinear (base : Circle) (a b : ℝ) (w : ℝ × ℝ) :
    |w.1| ≤ ‖slitBankGraphLinear base a b w‖ := by
  rw [slitBankGraphLinear_apply,norm_mul,Circle.norm_coe,one_mul]
  have h := Complex.abs_im_le_norm (Complex.ofReal w.2 + Complex.ofReal w.1 * Complex.I)
  simpa only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
    Complex.I_im,mul_one,zero_mul,add_zero,zero_add] using h

namespace MaterialFaceSlitFamily

variable {M : Type*} [TopologicalSpace M] [T2Space M] [LocallyConnectedSpace M] {U : Set M}
  [Finite (ConnectedComponents ↥U)] (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U)

/-- The true cut-open visit over an internal slit point admits a
Lipschitz boundary graph in the original common material chart.
The graph distinguishes the visited shore even if another shore
lies over the same physical point. -/
public theorem exists_physicalBoundaryGraph_of_internal_boundary
    (hU : IsOpen U)
    (hLocal : ∀ z : ↥(closure (F.finalFace f)), ∃ J : Type, Finite J ∧
      Nonempty (MaterialCenteredBankFamily (F.finalFace f) z.val J))
    (q : MaterialCutOpen (F.finalFace f)) (hq : q ∈ MaterialCutOpen.boundary (F.finalFace f))
    (hx : q.project.val ∈ connectedComponentIn U (F.representative f).val) :
    Nonempty (PhysicalBoundaryGraph (fun z : MaterialCutOpen (F.finalFace f) ↦ (F.chart f) z.project.val)
      {z | z.project.val ∈ F.finalFace f} q) := by
  obtain ⟨m,B,i,r,_,_,hr,_,hOpen,H,_,hRead,hBoundary,hOrigin⟩ :=
    F.exists_commonChart_lifted_inwardProduct_of_internal_boundary f hU hLocal q hq hx
  let a := B.nodes i.castSucc
  let b := B.nodes i.succ
  let G := slitBankInwardProduct B.base a b
  let L := slitBankGraphLinear B.base a b
  let φ := slitBankGraphHeight a b
  let S : Set (ℝ × ℝ) := {w | ‖G w‖ < r ∧ 0 ≤ w.2}
  let W : Set (ℝ × ℝ) := {w | ‖L w‖ < r}
  let W' : Set (ℝ × ℝ) := W ∩ {z | φ z.1 ≤ z.2}
  let k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := G.trans L.toHomeomorph.symm
  have hk (w : ℝ × ℝ) : k w = (w.1,φ w.1+w.2) := by
    apply L.injective
    change L (L.symm (G w)) = _
    rw [L.apply_symm_apply,slitBankGraphLinear_apply]
    rfl
  have hW0 : 0 ∈ W := by
    change ‖L 0‖ < r
    simpa using hr
  have hφ0 : φ 0 = 0 := by simp [φ,slitBankGraphHeight]
  have hRestr (w : ℝ × ℝ) : w ∈ S ↔ k w ∈ W' := by
    have hL : L (k w) = G w := L.apply_symm_apply _
    have hLt : k w ∈ W ↔ ‖G w‖ < r := by
      change ‖L (k w)‖ < r ↔ _
      rw [hL]
    change (‖G w‖ < r ∧ 0 ≤ w.2) ↔ k w ∈ W ∧ φ (k w).1 ≤ (k w).2
    rw [hLt]
    simp only [hk w,le_add_iff_nonneg_right]
  let e : S ≃ₜ W' := k.subtype hRestr
  let C := e.symm.trans H
  have hCenter : (C ⟨0,hW0,by change φ 0 ≤ 0; rw [hφ0]⟩).val = q := by
    apply hOrigin
    apply k.injective
    change k (k.symm 0) = k 0
    rw [k.apply_symm_apply,hk]
    change ((0 : ℝ),(0 : ℝ)) = (0,φ 0 + 0)
    rw [hφ0,add_zero]
  have hA : IsOpen (F.finalFace f) := by
    rw [F.finalFace_eq_inter_finalRegion]
    exact (hU.connectedComponentIn).inter (F.isOpen_finalRegion hU)
  refine ⟨{ linear := L
            r := r
            r_pos := hr
            height := φ
            height_zero := hφ0
            height_lipschitz := ⟨_,(slitBankGraph_lipschitz (π*(b-a))).lipschitzOnWith⟩
            window := W
            window_open := (L.continuous.norm.isOpen_preimage _ isOpen_Iio)
            window_zero := hW0
            window_x := ?_
            patch := _
            patch_open := hOpen
            coord := C
            coord_zero := hCenter
            read := ?_
            side := ?_ }⟩
  · intro w hw
    exact abs_lt.mp ((abs_fst_le_norm_slitBankGraphLinear B.base a b w).trans_lt hw)
  · intro z
    change (F.chart f) (H (e.symm z)).val.project.val = (F.chart f) q.project.val + L z.val
    rw [hRead]
    have he := congrArg Subtype.val (e.apply_symm_apply z)
    change k (e.symm z).val = z.val at he
    rw [← he]
    exact congrArg ((F.chart f) q.project.val + ·) (L.apply_symm_apply _).symm
  · intro z
    let w := e.symm z
    have he := congrArg Subtype.val (e.apply_symm_apply z)
    change k w.val = z.val at he
    rw [hk] at he
    have hB := hBoundary w
    change (H w).val.project.val ∈ frontier (F.finalFace f) ↔ w.val.2 = 0 at hB
    rw [hA.frontier_eq] at hB
    change (H w).val.project.val ∈ closure (F.finalFace f) ∧
      (H w).val.project.val ∉ F.finalFace f ↔ w.val.2 = 0 at hB
    rw [and_iff_right (H w).val.project.property] at hB
    change (H w).val.project.val ∈ F.finalFace f ↔ φ z.val.1 < z.val.2
    rw [← he]
    constructor
    · intro hp
      exact lt_add_of_pos_right _ (lt_of_le_of_ne w.property.2 (fun h ↦ (hB.mpr h.symm) hp))
    · intro hp
      have hPos : 0 < w.val.2 := by simpa only [lt_add_iff_pos_right] using hp
      have hn := hPos.ne'
      by_contra hnA
      exact hn (hB.mp hnA)

end MaterialFaceSlitFamily

end LeanGeometry.Ilmanen1995
