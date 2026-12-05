module

public import LeanGeometry.Ilmanen1995.CollarPolygonExterior
public import LeanGeometry.Ilmanen1995.OrientedPolygonCollarCore
import LeanGeometry.Ilmanen1995.GraphFaceFrontier

/-! # The bounded region enclosed by the actual collar zero section -/

namespace LeanGeometry.Ilmanen1995

open Set Function Topology Schoenflies Bornology Geometry AffineMap
open scoped ContDiff

local notation "Plane" => Schoenflies.Plane
local notation "S¹" => AddCircle (1 : ℝ)

private theorem collar_open_band_connected
    (e : OpenPartialHomeomorph Plane (S¹ × ℝ))
    (a b : S¹ → ℝ) (haC : Continuous a) (hbC : Continuous b) (hab : ∀ θ, a θ < b θ)
    (hT : {z : S¹ × ℝ | z.2 ∈ Ioo (a z.1) (b z.1)} ⊆ e.target) :
    IsConnected (e.symm '' {z : S¹ × ℝ | z.2 ∈ Ioo (a z.1) (b z.1)}) := by
  let D : Set (S¹ × ℝ) := {z | z.2 ∈ Ioo (a z.1) (b z.1)}
  let F (z : S¹ × ℝ) := (z.1,a z.1 + (b z.1-a z.1)*z.2)
  let J : Set (S¹ × ℝ) := univ ×ˢ Ioo (0 : ℝ) 1
  have hF : Continuous F := continuous_fst.prodMk
    ((haC.comp continuous_fst).add (((hbC.sub haC).comp continuous_fst).mul continuous_snd))
  have hEq : F '' J = D := by
    apply subset_antisymm
    · rintro _ ⟨⟨θ,t⟩,ht,rfl⟩
      have hD := sub_pos.mpr (hab θ)
      change a θ < a θ+(b θ-a θ)*t ∧ a θ+(b θ-a θ)*t < b θ
      exact ⟨lt_add_of_pos_right _ (mul_pos hD ht.2.1),
        by linarith [mul_lt_mul_of_pos_left ht.2.2 hD]⟩
    · rintro ⟨θ,s⟩ hs
      let t := (s-a θ)/(b θ-a θ)
      have hd := sub_pos.mpr (hab θ)
      have hts : t ∈ Ioo (0 : ℝ) 1 := ⟨div_pos (sub_pos.mpr hs.1) hd,
        (div_lt_iff₀ hd).mpr (by linarith [hs.2])⟩
      refine ⟨(θ,t),⟨mem_univ _,hts⟩,Prod.ext rfl ?_⟩
      change a θ+(b θ-a θ)*((s-a θ)/(b θ-a θ)) = s
      rw [mul_comm (b θ-a θ),div_mul_cancel₀ _ hd.ne']
      ring
  have hJD : IsConnected D := hEq ▸ (isConnected_univ.prod (isConnected_Ioo zero_lt_one)).image _ hF.continuousOn
  exact hJD.image _ (e.continuousOn_symm.mono hT)

private theorem exterior_connected_of_collar_near_frontier
    {U W V₀ : Set Plane} (hU : IsClosed U) (hUn : U.Nonempty) (hW : IsOpen W)
    (hFront : frontier U ⊆ W) (hV : W ∩ Uᶜ = V₀) (hVConn : IsConnected V₀) :
    IsConnected Uᶜ := by
  let V := Uᶜ
  have hSub : V₀ ⊆ V := hV ▸ inter_subset_right
  obtain ⟨y₀,hy₀⟩ := hVConn.nonempty
  have hWhole : connectedComponentIn V y₀ = V := by
    apply subset_antisymm (connectedComponentIn_subset _ _)
    intro x hx
    let C := connectedComponentIn V x
    have hCOpen : IsOpen C := hU.isOpen_compl.connectedComponentIn
    have hCV : C ⊆ V := connectedComponentIn_subset _ _
    have hCne : C ≠ univ := by
      obtain ⟨w,hw⟩ := hUn
      intro he
      exact hCV (he.symm ▸ mem_univ w) hw
    obtain ⟨w,hw⟩ := nonempty_frontier_iff.mpr ⟨⟨x,mem_connectedComponentIn hx⟩,hCne⟩
    have hwV : w ∉ V := by
      intro hh
      have hc : w ∈ C := closure_connectedComponentIn_inter_subset ⟨hw.1,hh⟩
      exact hw.2 (hCOpen.interior_eq.symm ▸ hc)
    have hwFV : w ∈ frontier V := ⟨closure_mono hCV hw.1,fun h ↦ hwV (interior_subset h)⟩
    have hwW : w ∈ W := hFront (frontier_compl U ▸ hwFV)
    obtain ⟨z,hzW,hzC⟩ := mem_closure_iff.mp hw.1 W hW hwW
    have hzV₀ : z ∈ V₀ := hV ▸ ⟨hzW,hCV hzC⟩
    have hzIn : V₀ ⊆ C := by
      change V₀ ⊆ connectedComponentIn V x
      rw [connectedComponentIn_eq hzC]
      exact hVConn.isPreconnected.subset_connectedComponentIn hzV₀ hSub
    exact (connectedComponentIn_eq (hzIn hy₀)).symm ▸ mem_connectedComponentIn hx
  change IsConnected V
  rw [← hWhole]
  exact isConnected_connectedComponentIn_iff.mpr (hSub hy₀)

private theorem collarGraphStrip_sdiff_zero_eq_between
    (e : OpenPartialHomeomorph Plane (S¹ × ℝ)) {R : ℝ} (hR : 0 < R)
    (hT : (univ : Set S¹) ×ˢ Ioo (-R) R ⊆ e.target)
    (g : S¹ → ℝ) (hg : ∀ θ, g θ ∈ Ioo (-R) 0) :
    collarGraphStrip e g \ range (fun θ : S¹ ↦ e.symm (θ,0)) =
      collarBetweenGraphsFrom e (fun _ ↦ 0) g := by
  have hIn (θ : S¹) : g θ ∈ Ioo (-R) R := ⟨(hg θ).1,(hg θ).2.trans hR⟩
  have hZero (θ : S¹) : (θ,(0 : ℝ)) ∈ e.target := hT ⟨mem_univ _,neg_lt_zero.mpr hR,hR⟩
  have hMem (z : S¹ × ℝ) (hz : z.2 ∈ Icc (g z.1) 0) : z ∈ e.target :=
    hT ⟨mem_univ _,(hg z.1).1.trans_le hz.1,hz.2.trans_lt hR⟩
  apply subset_antisymm
  · rintro y ⟨⟨hy,hh⟩,hn⟩
    refine ⟨e y,⟨?_,?_⟩,e.left_inv hy⟩
    · change (e y).2 ∈ uIcc 0 (g (e y).1)
      rwa [uIcc_comm,uIcc_of_le (hg (e y).1).2.le]
    · intro hz
      have he : (e y).2 = 0 := hz
      apply hn
      refine ⟨(e y).1,?_⟩
      change e.symm ((e y).1,0) = y
      rw [← he]
      exact e.left_inv hy
  · rintro _ ⟨z,hz,rfl⟩
    have hz' : z.2 ∈ Icc (g z.1) 0 := by
      simpa only [uIcc_comm,uIcc_of_le (hg z.1).2.le] using hz.1
    have hzT := hMem z hz'
    refine ⟨?_,?_⟩
    · change e.symm z ∈ e.source ∧ (e (e.symm z)).2 ∈ Icc (g (e (e.symm z)).1) 0
      rw [e.right_inv hzT]
      exact ⟨e.map_target hzT,hz'⟩
    · rintro ⟨θ,he⟩
      have he' := e.symm.injOn (hZero θ) hzT he
      exact hz.2 (by rw [← he']; rfl)

/-- The polygonal core filled in by its exact exterior collar band
is precisely the closed bounded component enclosed by the outer zero
section. The whole open exterior is a single connected component. -/
public theorem polygon_inside_union_collar_eq_closed_inside_zero
    (e : OpenPartialHomeomorph Plane (S¹ × ℝ)) {R : ℝ} (hR : 0 < R)
    (hT : (univ : Set S¹) ×ˢ Ioo (-R) R ⊆ e.target)
    (g : S¹ → ℝ) (hgC : Continuous g) (hg : ∀ θ, g θ ∈ Ioo (-R) 0)
    {P : Set Plane} (hP : P = range (fun θ ↦ e.symm (θ,g θ))) (hSep : IsSeparating P)
    (hOutZero : ∀ θ : S¹, e.symm (θ,0) ∈ outside P) :
    let Z := range (fun θ : S¹ ↦ e.symm (θ,0))
    let U := closure (inside P) ∪ collarGraphStrip e g
    U = closure (inside Z) ∧ frontier U = Z ∧ IsConnected Uᶜ := by
  intro Z U
  let A := collarGraphStrip e g
  let K := closure (inside P)
  let W := e.symm '' ((univ : Set S¹) ×ˢ Ioo (-R) R)
  let Low := e.symm '' {z : S¹ × ℝ | z.2 ∈ Ioo (-R) (g z.1)}
  let High := e.symm '' {z : S¹ × ℝ | z.2 ∈ Ioo (g z.1) R}
  let Neg := e.symm '' ((univ : Set S¹) ×ˢ Ioo (-R) 0)
  let Pos := e.symm '' ((univ : Set S¹) ×ˢ Ioo 0 R)
  have hWO : IsOpen W := e.isOpen_image_symm_of_subset_target (isOpen_univ.prod isOpen_Ioo) hT
  have hNegO : IsOpen Neg := e.isOpen_image_symm_of_subset_target (isOpen_univ.prod isOpen_Ioo)
    (fun z hz ↦ hT ⟨mem_univ _,hz.2.1,hz.2.2.trans hR⟩)
  have hLowT : {z : S¹ × ℝ | z.2 ∈ Ioo (-R) (g z.1)} ⊆ e.target :=
    fun z hz ↦ hT ⟨mem_univ _,hz.1,hz.2.trans ((hg z.1).2.trans hR)⟩
  have hHighT : {z : S¹ × ℝ | z.2 ∈ Ioo (g z.1) R} ⊆ e.target :=
    fun z hz ↦ hT ⟨mem_univ _,(hg z.1).1.trans hz.1,hz.2⟩
  have hGraphT (θ : S¹) : (θ,g θ) ∈ e.target := hT ⟨mem_univ _,(hg θ).1,(hg θ).2.trans hR⟩
  have hZW : Z ⊆ W := by
    rintro _ ⟨θ,rfl⟩
    exact ⟨(θ,0),⟨mem_univ _,neg_lt_zero.mpr hR,hR⟩,rfl⟩
  have hPN : P ⊆ Neg := by
    rw [hP]
    rintro _ ⟨θ,rfl⟩
    exact ⟨(θ,g θ),⟨mem_univ _,hg θ⟩,rfl⟩
  have hZHigh : Z ⊆ High := by
    rintro _ ⟨θ,rfl⟩
    exact ⟨(θ,0),⟨(hg θ).2,hR⟩,rfl⟩
  have hLowC : IsConnected Low := collar_open_band_connected e (fun _ ↦ -R) g
    continuous_const hgC (fun θ ↦ (hg θ).1) hLowT
  have hHighC : IsConnected High := collar_open_band_connected e g (fun _ ↦ R)
    hgC continuous_const (fun θ ↦ (hg θ).2.trans hR) hHighT
  have hSideDisj (D : Set (S¹ × ℝ)) (hDT : D ⊆ e.target)
      (hNe : ∀ z ∈ D, z.2 ≠ g z.1) : Disjoint (e.symm '' D) P := by
    rw [hP,Set.disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ ⟨θ,h⟩
    have he := e.symm.injOn (hGraphT θ) (hDT hz) h
    exact hNe z hz (by rw [← he])
  have hLowD : Disjoint Low P := hSideDisj _ hLowT (fun _ hz ↦ hz.2.ne)
  have hHighD : Disjoint High P := hSideDisj _ hHighT (fun _ hz ↦ hz.1.ne')
  have hCov (S : Set Plane) (hs : Disjoint S P) : S ⊆ inside P ∪ outside P := by
    rw [inside_union_outside]
    exact fun _ hx ↦ Set.disjoint_left.mp hs hx
  have hHighOut : High ⊆ outside P :=
    hHighC.isPreconnected.subset_right_of_subset_union hSep.isOpen_inside hSep.isOpen_outside
      disjoint_inside_outside (hCov _ hHighD) ⟨_,hZHigh (mem_range_self 0),hOutZero 0⟩
  have hLowIn : Low ⊆ inside P := by
    obtain ⟨w,hw⟩ : P.Nonempty := hP.symm ▸ range_nonempty _
    have hwW : w ∈ W := by
      obtain ⟨θ,rfl⟩ := hP ▸ hw
      exact ⟨(θ,g θ),⟨mem_univ _,(hg θ).1,(hg θ).2.trans hR⟩,rfl⟩
    have hwC : w ∈ closure (inside P) := frontier_subset_closure (hSep.frontier_inside.symm ▸ hw)
    obtain ⟨_,⟨z,hz,rfl⟩,hyIn⟩ := mem_closure_iff.mp hwC W hWO hwW
    rcases lt_trichotomy z.2 (g z.1) with hlo | he | hhi
    · exact hLowC.isPreconnected.subset_left_of_subset_union hSep.isOpen_inside hSep.isOpen_outside
        disjoint_inside_outside (hCov _ hLowD) ⟨_,⟨z,⟨hz.2.1,hlo⟩,rfl⟩,hyIn⟩
    · have hyP : e.symm z ∈ P := by
        rw [hP]
        refine ⟨z.1,?_⟩
        change e.symm (z.1,g z.1) = e.symm z
        rw [← he]
      exact (inside_subset_compl hyIn hyP).elim
    · exact (Set.disjoint_left.mp disjoint_inside_outside hyIn
        (hHighOut ⟨z,⟨hhi,hz.2.2⟩,rfl⟩)).elim
  have hK : K = inside P ∪ P := (IsRegionOf.inside P).closure_eq hSep
  have hOutK {x : Plane} (hx : x ∈ outside P) : x ∉ K := by
    rw [hK]
    exact fun h ↦ h.elim (fun hi ↦ Set.disjoint_left.mp disjoint_inside_outside hi hx)
      (outside_subset_compl hx)
  have hLocal (z : S¹ × ℝ) (hz : z.2 ∈ Ioo (-R) R) : e.symm z ∈ U ↔ z.2 ≤ 0 := by
    have hzT := hT ⟨mem_univ _,hz⟩
    constructor
    · intro hy
      by_contra! hp
      have hPos := hHighOut ⟨z,⟨(hg z.1).2.trans hp,hz.2⟩,rfl⟩
      rcases hy with hyK | hyA
      · exact hOutK hPos hyK
      · have h := hyA.2.2
        rw [e.right_inv hzT] at h
        exact hp.not_ge h
    · intro hh
      rcases lt_or_ge z.2 (g z.1) with hlo | hup
      · exact Or.inl (subset_closure (hLowIn ⟨z,⟨hz.1,hlo⟩,rfl⟩))
      · refine Or.inr ⟨e.map_target hzT,?_⟩
        rw [e.right_inv hzT]
        exact ⟨hup,hh⟩
  have hNegInt : Neg ⊆ interior U := by
    apply hNegO.subset_interior_iff.mpr
    rintro _ ⟨z,hz,rfl⟩
    exact (hLocal z ⟨hz.2.1,hz.2.2.trans hR⟩).mpr hz.2.2.le
  have hWPos : W ∩ Uᶜ = Pos := by
    apply subset_antisymm
    · rintro _ ⟨⟨z,hz,rfl⟩,hy⟩
      exact ⟨z,⟨mem_univ _,lt_of_not_ge (fun hh ↦ hy ((hLocal z hz.2).mpr hh)),hz.2.2⟩,rfl⟩
    · rintro _ ⟨z,hz,rfl⟩
      have hz' : z.2 ∈ Ioo (-R) R := ⟨(neg_lt_zero.mpr hR).trans hz.2.1,hz.2.2⟩
      exact ⟨mem_image_of_mem _ ⟨mem_univ _,hz'⟩,fun hy ↦ hz.2.1.not_ge ((hLocal z hz').mp hy)⟩
  obtain ⟨hEmb,hRange,_⟩ := collarGraphInterpolation_embedding e hR hT hgC hg
  let : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hAc : IsCompact A := by
    change IsCompact (collarGraphStrip e g)
    rw [← hRange]
    exact isCompact_range hEmb.continuous
  have hUc : IsCompact U := hSep.isBounded_inside.isCompact_closure.union hAc
  have hFront : frontier U = Z := by
    apply subset_antisymm
    · intro x hx
      have hSub : frontier U ⊆ P ∪ (P ∪ Z) := by
        refine (frontier_union_subset K A).trans (Set.union_subset_union ?_ ?_)
        · exact inter_subset_left.trans (frontier_closure_subset.trans hSep.frontier_inside.subset)
        · refine inter_subset_right.trans ?_
          change frontier (collarGraphStrip e g) ⊆ P ∪ Z
          rw [frontier_collarGraphStrip e hR hT hgC hg,← hP]
      rcases hSub hx with hxP | hxP | hxZ
      · exact (hx.2 (hNegInt (hPN hxP))).elim
      · exact (hx.2 (hNegInt (hPN hxP))).elim
      · exact hxZ
    · rintro _ ⟨θ,rfl⟩
      let path (r : ℝ) := e.symm (θ,r)
      have hAt : ContinuousAt path 0 :=
        (e.continuousAt_symm (hT ⟨mem_univ _,neg_lt_zero.mpr hR,hR⟩)).comp_of_eq
          (continuous_const.prodMk continuous_id).continuousAt rfl
      have hZeroU : path 0 ∈ U := (hLocal (θ,0) ⟨neg_lt_zero.mpr hR,hR⟩).mpr le_rfl
      have hZeroPlus : (0 : ℝ) ∈ closure (Ioo 0 R) := by rw [closure_Ioo hR.ne]; exact ⟨le_rfl,hR.le⟩
      have hExt : path '' Ioo 0 R ⊆ Uᶜ := by
        rintro _ ⟨r,hr,rfl⟩ hy
        exact hr.1.not_ge ((hLocal (θ,r) ⟨(neg_lt_zero.mpr hR).trans hr.1,hr.2⟩).mp hy)
      refine ⟨subset_closure hZeroU,fun hi ↦ ?_⟩
      have ha : path 0 ∉ closure Uᶜ := by rwa [closure_compl,mem_compl_iff,not_not]
      exact ha (closure_mono hExt (mem_closure_image hAt hZeroPlus))
  have hZK : Disjoint Z K := by
    rw [Set.disjoint_left]
    rintro _ ⟨θ,rfl⟩
    exact hOutK (hOutZero θ)
  have hAopen : IsConnected (A \ Z) := by
    rw [collarGraphStrip_sdiff_zero_eq_between e hR hT g hg]
    exact isConnected_collarBetweenGraphsFrom e hT (fun _ ↦ 0) g continuous_const hgC
      (fun _ ↦ ⟨neg_lt_zero.mpr hR,hR⟩) (fun θ ↦ ⟨(hg θ).1,(hg θ).2.trans hR⟩)
      (fun θ ↦ (hg θ).2.ne')
  have hInt : interior U = K ∪ (A \ Z) := by
    rw [← closure_sdiff_frontier, hUc.isClosed.closure_eq,hFront]
    change (K ∪ A) \ Z = _
    rw [union_sdiff_distrib,hZK.symm.sdiff_eq_left]
  have hKAc : (K ∩ (A \ Z)).Nonempty := by
    obtain ⟨y,hy⟩ : P.Nonempty := hP.symm ▸ range_nonempty _
    have hKA := collarGraphStrip_inter_closed_inside_eq_inner e hR hT g hgC hg hP hSep
      ⟨0,hOutZero 0⟩
    have hm : y ∈ A ∩ K := hKA.symm ▸ hy
    exact ⟨y,hm.2,hm.1,fun hz ↦ Set.disjoint_left.mp hZK hz hm.2⟩
  have hIntC : IsConnected (interior U) :=
    hInt.symm ▸ IsConnected.union hKAc hSep.isConnected_inside.closure hAopen
  have hPosC : IsConnected Pos :=
    (isConnected_univ.prod (isConnected_Ioo hR)).image _
      (e.continuousOn_symm.mono (fun z hz ↦ hT ⟨mem_univ _,(neg_lt_zero.mpr hR).trans hz.2.1,hz.2.2⟩))
  have hUC : IsConnected Uᶜ := exterior_connected_of_collar_near_frontier hUc.isClosed
    (hIntC.nonempty.mono interior_subset) hWO (hFront.symm ▸ hZW) hWPos hPosC
  have hCover : interior U ∪ Uᶜ = Zᶜ := by
    rw [← hFront,hUc.isClosed.frontier_eq,Set.compl_sdiff,union_comm]
  have hSubI : interior U ⊆ Zᶜ := hCover ▸ subset_union_left
  have hSubO : Uᶜ ⊆ Zᶜ := hCover ▸ subset_union_right
  have hIntComp {x : Plane} (hx : x ∈ interior U) : connectedComponentIn Zᶜ x = interior U := by
    apply subset_antisymm ?_ (hIntC.isPreconnected.subset_connectedComponentIn hx hSubI)
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_interior
      hUc.isClosed.isOpen_compl (disjoint_left.mpr (fun _ h₁ h₂ ↦ h₂ (interior_subset h₁)))
      (hCover.symm ▸ connectedComponentIn_subset _ _) ⟨x,mem_connectedComponentIn (hSubI hx),hx⟩
  have hOutComp {x : Plane} (hx : x ∈ Uᶜ) : connectedComponentIn Zᶜ x = Uᶜ := by
    apply subset_antisymm ?_ (hUC.isPreconnected.subset_connectedComponentIn hx hSubO)
    exact isPreconnected_connectedComponentIn.subset_right_of_subset_union isOpen_interior
      hUc.isClosed.isOpen_compl (disjoint_left.mpr (fun _ h₁ h₂ ↦ h₂ (interior_subset h₁)))
      (hCover.symm ▸ connectedComponentIn_subset _ _) ⟨x,mem_connectedComponentIn (hSubO hx),hx⟩
  have hUnbounded : ¬ IsBounded Uᶜ := by
    intro hb
    exact NormedSpace.unbounded_univ ℝ Plane (by simpa only [union_compl_self] using hUc.isBounded.union hb)
  have hInside : inside Z = interior U := by
    apply subset_antisymm
    · intro x hx
      have hx' : x ∈ interior U ∪ Uᶜ := hCover.symm ▸ inside_subset_compl hx
      exact hx'.elim id (fun ho ↦ (hUnbounded (hOutComp ho ▸ hx.2)).elim)
    · intro x hx
      exact ⟨hSubI hx,hIntComp hx ▸ hUc.isBounded.subset interior_subset⟩
  have hCl : U = closure (interior U) := by
    refine subset_antisymm ?_ (closure_minimal interior_subset hUc.isClosed)
    intro y hy
    by_cases hin : y ∈ interior U
    · exact subset_closure hin
    have hz : y ∈ Z := hFront ▸ ⟨subset_closure hy,hin⟩
    obtain ⟨θ,rfl⟩ := hz
    let path (s : ℝ) := e.symm (θ,s)
    have hAt : ContinuousAt path 0 :=
      (e.continuousAt_symm (hT ⟨mem_univ _,neg_lt_zero.mpr hR,hR⟩)).comp_of_eq
        (continuous_const.prodMk continuous_id).continuousAt rfl
    have h0 : (0 : ℝ) ∈ closure (Ioo (-R) 0) := by
      rw [closure_Ioo (neg_lt_zero.mpr hR).ne]
      exact ⟨(neg_lt_zero.mpr hR).le,le_rfl⟩
    have hN : path '' Ioo (-R) 0 ⊆ Neg := fun _ ⟨s,hs,he⟩ ↦ ⟨(θ,s),⟨mem_univ _,hs⟩,he⟩
    exact closure_mono (hN.trans hNegInt) (mem_closure_image hAt h0)
  exact ⟨hInside.symm ▸ hCl,hFront,hUC⟩

/-- The finite core and its actual smooth collar triangles cover the
closed bounded region of the original zero section. The target uses the
original collar even if the construction reverses its normal. -/
public theorem exists_uniform_periodicCollar_core_and_triangles_cover_zero_inside
    {k : ℕ∞ω} (hk : 1 ≤ k)
    (e : OpenPartialHomeomorph Plane (S¹ × ℝ)) {R h : ℝ} (hR : 0 < R)
    (hT : (univ : Set S¹) ×ˢ Ioo (-R) R ⊆ e.target) (hh : h ∈ Ioo (-R) 0)
    (hAngle : ContDiffOn ℝ k
      (fun y ↦ (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
        (e y).1 : ℂ)) e.source)
    (hHeight : ContDiffOn ℝ k (fun y ↦ (e y).2) e.source)
    (hInverse : ContDiffOn ℝ k (fun z : ℝ × ℝ ↦ e.symm ((z.1 : S¹),z.2))
      {z : ℝ × ℝ | ((z.1 : S¹),z.2) ∈ e.target}) :
    let Z := range (fun θ : S¹ ↦ e.symm (θ,0))
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ m : ℕ, N₀ ≤ m+3 →
      ∃ (d : OpenPartialHomeomorph Plane (S¹ × ℝ)) (P : PrePolygon m)
        (K : SimplicialComplex ℝ Plane) (n : ZMod (m+3) → ℕ) (p : ∀ i, Fin (n i+1) → ℝ),
        let u (f : Σ i, Fin (n i)) :=
          lineMap (P.vertex f.1) (P.vertex (f.1+1)) (p f.1 f.2.castSucc)
        let v (f : Σ i, Fin (n i)) :=
          lineMap (P.vertex f.1) (P.vertex (f.1+1)) (p f.1 f.2.succ)
        let F (f : Σ i, Fin (n i)) := periodicCollarChordBand d (u f) (v f)
        let G (f : Σ i, Fin (n i)) := F f ∘ radialWedgeFlip
        let Δ := standardCoordinateTriangle
        let U := K.space ∪ ⋃ f, F f '' Δ ∪ G f '' Δ
        (d = e ∨ d = reversePeriodicCollarNormal e) ∧
        K.faces.Finite ∧ K.space = closure (inside P.carrier) ∧
        (∀ f, ({u f,v f} : Finset Plane) ∈ K.faces) ∧
        (∀ f, ∀ H ∈ ({F f,G f} : Set ((ℝ × ℝ) → Plane)), ∃ V : Set (ℝ × ℝ),
          IsOpen V ∧ Δ ⊆ V ∧ ContDiffOn ℝ k H V ∧
          IsClosedEmbedding (fun z : Δ ↦ H z.val) ∧ ∀ z ∈ Δ, Injective (fderiv ℝ H z)) ∧
        (∀ f, (F f '' Δ ∪ G f '' Δ) ∩ K.space = segment ℝ (u f) (v f)) ∧
        U = closure (inside Z) ∧ frontier U = Z ∧ IsConnected Uᶜ := by
  intro Z
  obtain ⟨N₀,hN,hMesh⟩ := exists_uniform_oriented_periodicCollar_refined_core
    hk e hR hT hh hAngle hHeight hInverse
  refine ⟨N₀,hN,fun m hm ↦ ?_⟩
  obtain ⟨d,P,g,K,n,p,_,_,hd,_,hgC,hg,hWall,hOut,hF,hK,_,_,_,_,hEdge,_,_,hRegion,hTri,hImages⟩ :=
    hMesh m hm
  have hdT : (univ : Set S¹) ×ˢ Ioo (-R) R ⊆ d.target :=
    hd.elim (fun he ↦ he.symm ▸ hT) (fun he ↦ he.symm ▸ reversePeriodicCollarNormal_band e hT)
  have hZ : range (fun θ : S¹ ↦ d.symm (θ,0)) = Z := by
    rcases hd with he | he
    · rw [he]
    · rw [he]
      congr 1
      funext θ
      change e.symm (θ,-(0 : ℝ)) = _
      rw [neg_zero]
  have hFill := polygon_inside_union_collar_eq_closed_inside_zero
    d hR hdT g hgC hg hWall P.isSeparating_carrier hOut
  refine ⟨d,P,K,n,p,hd,hF,hK,hEdge,fun f ↦ (hTri f).1,fun f ↦ ?_,?_⟩
  · rw [(hTri f).2.1]
    exact (hRegion f).2
  · rw [hImages,hK]
    exact hZ ▸ hFill

end LeanGeometry.Ilmanen1995
