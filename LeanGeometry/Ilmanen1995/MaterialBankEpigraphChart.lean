module

public import LeanGeometry.Ilmanen1995.PhysicalBoundaryGraph
public import LeanGeometry.Ilmanen1995.MaterialConvexBankLift
public import LeanGeometry.Ilmanen1995.MaterialSideLiftContinuity

/-! # A physical epigraph on a selected lifted material bank -/

namespace LeanGeometry.Ilmanen1995.MaterialCutOpen

open Filter Function Metric Set Topology
open scoped NNReal

local notation "Plane" => ℝ × ℝ

variable {M : Type*} [TopologicalSpace M] [T2Space M] {A : Set M} {J : Type}

/-- A local physical epigraph on an actual selected material bank lifts
homeomorphically to an open patch of the cut-open face. The smaller chart
has the original affine readout and keeps the chosen visit at its origin. -/
public theorem exists_physicalBoundaryGraph_of_bank_epigraph_bounds
    (v : MaterialCutOpen A) (B : MaterialCenteredBankFamily A v.project.val J) (i : J)
    (hv : v.side.IsOn (B.banks.bank i)) (L : Plane ≃L[ℝ] ℂ) (p : M → ℂ)
    (c : OpenPartialHomeomorph Plane M) (r : ℝ) (φ : ℝ → ℝ) (K : ℝ≥0) (W : Set Plane)
    (hr : 0 < r) (hφ : φ 0 = 0) (hLip : LipschitzOnWith K φ (Icc (-r) r))
    (hW : IsOpen W) (h0 : 0 ∈ W) (hWS : W ⊆ c.source) (hWindow : c '' W ⊆ B.banks.window)
    (hC0 : c 0 = v.project.val) (hRead : ∀ z ∈ W, p (c z) = p v.project.val + L z)
    (hBank : ∀ z ∈ W, (c z ∈ B.banks.bank i → φ z.1 < z.2) ∧ (φ z.1 < z.2 → c z ∈ A))
    (hLocal : ∀ x : ↥(closure A), ∃ J : Type, Finite J ∧ Nonempty (MaterialCenteredBankFamily A x.val J)) :
    Nonempty (PhysicalBoundaryGraph (fun q : MaterialCutOpen A ↦ p q.project.val) {q | q.project.val ∈ A} v) := by
  classical
  let clip (s : ℝ) := max (-r) (min r s)
  have hclip : MapsTo clip univ (Icc (-r) r) := fun s _ ↦
    ⟨le_max_left _ _, max_le ((neg_neg_of_pos hr).le.trans hr.le) (min_le_left _ _)⟩
  let ψ := φ ∘ clip
  have hψ : Continuous ψ := hLip.continuousOn.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id)) (fun s ↦ hclip (mem_univ s))
  have hψφ {s : ℝ} (hs : s ∈ Ioo (-r) r) : ψ s = φ s := by
    change φ (max (-r) (min r s)) = φ s
    rw [min_eq_right hs.2.le,max_eq_right hs.1.le]
  let F : Plane ≃ₜ Plane :=
    { toFun := fun z ↦ (z.1,z.2 + ψ z.1)
      invFun := fun z ↦ (z.1,z.2 - ψ z.1)
      left_inv := fun z ↦ Prod.ext rfl (add_sub_cancel_right _ _)
      right_inv := fun z ↦ Prod.ext rfl (sub_add_cancel _ _)
      continuous_toFun := continuous_fst.prodMk (continuous_snd.add (hψ.comp continuous_fst))
      continuous_invFun := continuous_fst.prodMk (continuous_snd.sub (hψ.comp continuous_fst)) }
  have hF0 : F 0 = 0 := by
    apply Prod.ext
    · rfl
    · change (0 : ℝ) + ψ 0 = 0
      rw [hψφ ⟨neg_neg_of_pos hr,hr⟩,hφ,add_zero]
  have hU : W ∩ Prod.fst ⁻¹' Ioo (-r) r ∈ 𝓝 (0 : Plane) :=
    (hW.inter (isOpen_Ioo.preimage continuous_fst)).mem_nhds ⟨h0,neg_neg_of_pos hr,hr⟩
  obtain ⟨δ,hδ,hδU⟩ := Metric.mem_nhds_iff.mp
    (F.continuous.continuousAt.preimage_mem_nhds (hF0.symm ▸ hU))
  let D := ball (0 : Plane) δ
  let R := D ∩ Prod.snd ⁻¹' Ioi (0 : ℝ)
  let U := F '' D
  have hUW : U ⊆ W := (image_subset_iff.mpr hδU).trans inter_subset_left
  have hUR : U ⊆ Prod.fst ⁻¹' Ioo (-r) r := (image_subset_iff.mpr hδU).trans inter_subset_right
  have hUO : IsOpen U := F.isOpenMap _ isOpen_ball
  have h0U : (0 : Plane) ∈ U := ⟨0,mem_ball_self hδ,hF0⟩
  let d := F.transOpenPartialHomeomorph c
  have hDS : D ⊆ d.source := fun z hz ↦ hWS (hUW (mem_image_of_mem F hz))
  have hRS : R ⊆ d.source := inter_subset_left.trans hDS
  let G := c '' U
  have hG : G = d '' D := by rw [show G = c '' (F '' D) from rfl,image_image]; rfl
  have hGO : IsOpen G := c.isOpen_image_of_subset_source hUO (hUW.trans hWS)
  have hGB : G ⊆ B.banks.window := (image_mono hUW).trans hWindow
  have hSide (z : Plane) (hz : z ∈ D) : φ (F z).1 < (F z).2 ↔ 0 < z.2 := by
    change φ z.1 < z.2 + ψ z.1 ↔ 0 < z.2
    have hx : (F z).1 ∈ Ioo (-r) r := hUR (mem_image_of_mem F hz)
    have hx' : z.1 ∈ Ioo (-r) r := hx
    rw [hψφ hx',lt_add_iff_pos_left]
  have hRA : d '' R ⊆ B.banks.window ∩ A := by
    rintro _ ⟨z,⟨hz,ht⟩,rfl⟩
    exact ⟨hGB (hG.symm ▸ mem_image_of_mem _ hz),
      (hBank _ (hUW (mem_image_of_mem _ hz))).2 ((hSide z hz).mpr ht)⟩
  have hWithin : G ∩ B.banks.bank i ⊆ d '' R := by
    rintro _ ⟨⟨w,⟨z,hz,rfl⟩,rfl⟩,h⟩
    exact mem_image_of_mem _ ⟨hz,(hSide z hz).mp ((hBank _ (hUW (mem_image_of_mem _ hz))).1 h)⟩
  have hRC : Convex ℝ R := (convex_ball _ _).inter
    ((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.snd ℝ ℝ ℝ))
  have hAtG : v.project.val ∈ G := hC0 ▸ mem_image_of_mem c h0U
  obtain ⟨q,hqG,hqB⟩ := mem_closure_iff.mp (B.approaches i) G hGO hAtG
  have hQR : q ∈ d '' R := hWithin ⟨hqG,hqB⟩
  have hRB : d '' R ⊆ B.banks.bank i := by
    have hPre := hRC.isPreconnected.image d (d.continuousOn.mono hRS)
    have hSub := hPre.subset_connectedComponentIn hQR hRA
    rwa [B.banks.connectedComponentIn_window_eq_bank i hqB] at hSub
  have hRRead : d '' R = G ∩ B.banks.bank i :=
    subset_antisymm (subset_inter (hG.symm ▸ image_mono inter_subset_left) hRB) hWithin
  let E := U ∩ {z : Plane | φ z.1 ≤ z.2}
  let T : Set (MaterialCutOpen A) := lift G (B.banks.bank i)
  have hTO : IsOpen T := isOpen_lift hGO (B.banks.open_bank i)
  have hBaseCl (z : E) : c z.val ∈ closure (B.banks.bank i) := by
    obtain ⟨u,hu,he⟩ := z.property.1
    have hPos : 0 ≤ u.2 := by
      have h := z.property.2
      rw [← he] at h
      change φ u.1 ≤ u.2 + ψ u.1 at h
      have hx : (F u).1 ∈ Ioo (-r) r := hUR (mem_image_of_mem F hu)
      have hx' : u.1 ∈ Ioo (-r) r := hx
      rwa [hψφ hx',le_add_iff_nonneg_left] at h
    have hCl : u ∈ closure R := by
      have hhalf : u ∈ closure (Prod.snd ⁻¹' Ioi (0 : ℝ) : Set Plane) := by
        have hHalf : (Prod.snd ⁻¹' Ioi (0 : ℝ) : Set Plane) = (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := by
          ext z
          simp
        rw [hHalf,closure_prod_eq,closure_univ,closure_Ioi]
        exact ⟨mem_univ _,hPos⟩
      exact isOpen_ball.inter_closure ⟨hu,hhalf⟩
    exact closure_mono (hRRead ▸ inter_subset_right)
      (he ▸ mem_closure_image (d.continuousAt (hDS hu)) hCl)
  have hBA : B.banks.bank i ⊆ A := (subset_iUnion B.banks.bank i).trans
    (B.banks.union_bank ▸ inter_subset_right)
  let β (z : E) : ↥(closure A) := ⟨c z.val,closure_mono hBA (hBaseCl z)⟩
  have hβ (z : E) : (β z).val ∈ G := mem_image_of_mem _ z.property.1
  have hUnique (z : E) : ∃! g : MaterialBankGerm A (β z).val, g.IsOn (B.banks.bank i) := by
    obtain ⟨J,_,⟨C⟩⟩ := hLocal (β z)
    apply MaterialBankGerm.existsUnique_isOn_of_connected_restrictions B.banks i C
      (hGB (hβ z)) (hBaseCl z)
    intro W' hW' hzW'
    obtain ⟨u,hu,he⟩ := z.property.1
    have heP : d u = (β z).val := congrArg c he
    have hYC : d u ∈ closure (d '' R) := by
      rw [heP,hRRead]
      exact hGO.inter_closure ⟨hβ z,hBaseCl z⟩
    obtain ⟨N,hN,hNz,hSub,hConn⟩ := MaterialOpenChart.exists_connected_window_inter_image_convex
      d hRC hRS (hDS hu) hYC (hW'.inter hGO) (heP.symm ▸ ⟨hzW',hβ z⟩)
    have hNG : N ⊆ G := hSub.trans inter_subset_right
    have hEq : N ∩ d '' R = N ∩ B.banks.bank i := by
      rw [hRRead,← inter_assoc,inter_eq_left.mpr hNG]
    exact ⟨N,hN,heP ▸ hNz,hSub.trans inter_subset_left,hEq ▸ hConn⟩
  let H (z : E) : T := ⟨⟨β z,(hUnique z).exists.choose⟩,hβ z,(hUnique z).exists.choose_spec⟩
  have hH (z : E) : (H z).val.project.val = c z.val := rfl
  have hHC : Continuous H := by
    have hβC : Continuous β := (c.continuousOn.comp_continuous continuous_subtype_val
      (fun z : E ↦ hWS (hUW z.property.1))).subtype_mk _
    apply Continuous.subtype_mk
    refine continuous_of_unique_project_on_bank hβC (fun z ↦ (H z).val) (fun _ ↦ rfl)
      B.banks i (fun z ↦ ⟨hGB (hβ z),(H z).property.2⟩) ?_ (isProperMap_project hLocal).isClosedMap
    rintro z ⟨w,g⟩ hw hg
    change w = β z at hw
    subst w
    exact congrArg (MaterialCutOpen.mk (β z)) ((hUnique z).unique hg.2 (hUnique z).exists.choose_spec)
  have hTtarget (q : T) : q.val.project.val ∈ c.target := by
    obtain ⟨z,hz,he⟩ := q.property.1
    exact he ▸ c.map_source (hWS (hUW hz))
  have hTcoord (q : T) : c.symm q.val.project.val ∈ U := by
    obtain ⟨z,hz,he⟩ := q.property.1
    rwa [← he,c.left_inv (hWS (hUW hz))]
  have hTclosed (q : T) : φ (c.symm q.val.project.val).1 ≤ (c.symm q.val.project.val).2 := by
    let z := c.symm q.val.project.val
    have hz := hTcoord q
    have hPhi : ContinuousAt φ z.1 := hLip.continuousOn.continuousAt
      (mem_of_superset (isOpen_Ioo.mem_nhds (hUR hz)) Ioo_subset_Icc_self)
    have hc := c.symm.continuousAt (hTtarget q)
    by_contra! hNeg
    have hh : ∀ᶠ y in 𝓝 q.val.project.val, (c.symm y).2 < φ (c.symm y).1 :=
      hc.snd.eventually_lt (hPhi.comp_of_eq hc.fst rfl) hNeg
    have hNB : ∀ᶠ y in 𝓝 q.val.project.val, y ∈ G := hGO.mem_nhds q.property.1
    obtain ⟨y,hy,hyNeg,hyG⟩ := ((mem_closure_iff_frequently.mp
      (MaterialBankGerm.mem_closure_of_isOn q.property.2)).and_eventually (hh.and hNB)).exists
    obtain ⟨w,hw,rfl⟩ := hyG
    rw [c.left_inv (hWS (hUW hw))] at hyNeg
    exact (lt_asymm hyNeg ((hBank w (hUW hw)).1 hy)).elim
  let I (q : T) : E := ⟨c.symm q.val.project.val,hTcoord q,hTclosed q⟩
  have hIC : Continuous I := (c.continuousOn_symm.comp_continuous
    ((continuous_subtype_val.comp continuous_project).comp continuous_subtype_val) hTtarget).subtype_mk _
  have hLInv (z : E) : I (H z) = z := Subtype.ext (c.left_inv (hWS (hUW z.property.1)))
  have hRInv (q : T) : H (I q) = q := by
    have hEq : β (I q) = q.val.project := Subtype.ext (c.right_inv (hTtarget q))
    rcases q with ⟨⟨y,g⟩,hg⟩
    generalize hh : I ⟨⟨y,g⟩,hg⟩ = z at hEq ⊢
    change β z = y at hEq
    subst y
    exact Subtype.ext (congrArg (MaterialCutOpen.mk (β z))
      ((hUnique z).unique (hUnique z).exists.choose_spec hg.2))
  let e : E ≃ₜ T := ⟨⟨H,I,hLInv,hRInv⟩,hHC,hIC⟩
  let z₀ : E := ⟨0,h0U,by change φ 0 ≤ 0; rw [hφ]⟩
  have hvT : v ∈ T := ⟨hC0 ▸ mem_image_of_mem _ h0U,hv⟩
  have hZero : (e z₀).val = v := by
    have he : I ⟨v,hvT⟩ = z₀ := Subtype.ext ((congrArg c.symm hC0).symm.trans (c.left_inv (hWS h0)))
    exact congrArg Subtype.val ((congrArg H he).symm.trans (hRInv ⟨v,hvT⟩))
  refine ⟨⟨L,r,hr,φ,hφ,⟨K,hLip.mono Ioo_subset_Icc_self⟩,U,hUO,h0U,hUR,T,hTO,e,hZero,
    fun z ↦ (congrArg p (hH z)).trans (hRead z.val (hUW z.property.1)),?_⟩⟩
  intro z
  change c z.val ∈ A ↔ _
  refine ⟨fun h ↦ (hBank z.val (hUW z.property.1)).1 ?_,
    (hBank z.val (hUW z.property.1)).2⟩
  exact B.banks.closure_bank_inter_window_face i ▸ ⟨hBaseCl z,hGB (hβ z),h⟩

/-- An exact strict-epigraph readout yields the selected visit chart. -/
public theorem exists_physicalBoundaryGraph_of_bank_epigraph
    (v : MaterialCutOpen A) (B : MaterialCenteredBankFamily A v.project.val J) (i : J)
    (hv : v.side.IsOn (B.banks.bank i)) (L : Plane ≃L[ℝ] ℂ) (p : M → ℂ)
    (c : OpenPartialHomeomorph Plane M) (r : ℝ) (φ : ℝ → ℝ) (K : ℝ≥0) (W : Set Plane)
    (hr : 0 < r) (hφ : φ 0 = 0) (hLip : LipschitzOnWith K φ (Icc (-r) r))
    (hW : IsOpen W) (h0 : 0 ∈ W) (hWS : W ⊆ c.source) (hWindow : c '' W ⊆ B.banks.window)
    (hC0 : c 0 = v.project.val) (hRead : ∀ z ∈ W, p (c z) = p v.project.val + L z)
    (hBank : ∀ z ∈ W, c z ∈ B.banks.bank i ↔ φ z.1 < z.2)
    (hLocal : ∀ x : ↥(closure A), ∃ J : Type, Finite J ∧ Nonempty (MaterialCenteredBankFamily A x.val J)) :
    Nonempty (PhysicalBoundaryGraph (fun q : MaterialCutOpen A ↦ p q.project.val) {q | q.project.val ∈ A} v) := by
  have hBA : B.banks.bank i ⊆ A := (subset_iUnion B.banks.bank i).trans
    (B.banks.union_bank ▸ inter_subset_right)
  exact exists_physicalBoundaryGraph_of_bank_epigraph_bounds v B i hv L p c r φ K W hr hφ hLip
    hW h0 hWS hWindow hC0 hRead (fun z hz ↦ ⟨(hBank z hz).mp,fun h ↦ hBA ((hBank z hz).mpr h)⟩) hLocal

end LeanGeometry.Ilmanen1995.MaterialCutOpen
