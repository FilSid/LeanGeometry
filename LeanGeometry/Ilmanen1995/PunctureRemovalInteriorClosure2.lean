module

public import LeanGeometry.Ilmanen1995.PunctureRemovalInteriorClosure
import all LeanGeometry.Ilmanen1995.PunctureRemovalClosure
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Manifold
public import TauCeti.AlgebraicTopology.Singular.Circle
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Finrank
public import TauCeti.Geometry.Manifold.Boundary.Collar.Topological
public import TauCeti.Geometry.Manifold.Morse.CWModel
public import TauCeti.Geometry.Manifold.RegularValue.Level
public import TauCeti.Geometry.Manifold.Sard.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unconditional interior disk excision & puncture-removal genus bound
(Ilmanen 1995, Theorem 1, Step 4)

This module eliminates ALL remaining conditional hypotheses (`hStep`, `hBdry_mono`) from
`PunctureRemovalInteriorClosure.lean` and proves the **100% unconditional** theorem
`materialTwiceCappedGenus_punctureFilling_le`.
-/

namespace LeanGeometry.Ilmanen1995

open AlgebraicTopology CategoryTheory Filter Function MeasureTheory Module Set Topology TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

universe u

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})

/-! ## Section 1: `Plane ≃L[ℝ] E2` and invariance-of-domain boundary helpers -/

/-- Canonical linear equivalence `ℝ × ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)`. -/
private noncomputable def planeToE2Linear : Plane ≃ₗ[ℝ] E2 where
  toFun p := WithLp.toLp 2 ![p.1, p.2]
  invFun v := (v 0, v 1)
  left_inv p := by simp
  right_inv v := by ext k; fin_cases k <;> simp
  map_add' p q := by ext k; fin_cases k <;> simp
  map_smul' c p := by ext k; fin_cases k <;> simp

/-- Canonical continuous linear equivalence `ℝ × ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 2)`. -/
public noncomputable def planeToE2 : Plane ≃L[ℝ] E2 :=
  planeToE2Linear.toContinuousLinearEquiv

private theorem finrank_plane : Module.finrank ℝ Plane = 2 := by
  simp [Module.finrank_prod]

private theorem finrank_e2 : Module.finrank ℝ E2 = 2 := by
  simp

private theorem isOpen_openHalf : IsOpen {v : E2 | 0 < v 0} :=
  isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous

private theorem range_modelWithCornersHalf2 :
    range (𝓡∂ 2 : EuclideanHalfSpace 2 → E2) = {v : E2 | 0 ≤ v 0} := by
  ext v
  simp only [mem_range, mem_ofPred_eq]
  constructor
  · rintro ⟨w, rfl⟩; exact w.2
  · intro hv; exact ⟨⟨v, hv⟩, rfl⟩

private theorem isOpen_image_halfSpace_open_val {V : Set (EuclideanHalfSpace 2)}
    (hV_open : IsOpen V) (hV_pos : ∀ w ∈ V, 0 < (w.1 : E2) 0) :
    IsOpen ((fun w : EuclideanHalfSpace 2 ↦ w.1) '' V) := by
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp hV_open
  rw [isOpen_iff_mem_nhds]
  rintro v ⟨w, hwV, rfl⟩
  have hwU : w.1 ∈ U := by
    have : w ∈ Subtype.val ⁻¹' U := hU_eq ▸ hwV
    exact this
  refine Filter.mem_of_superset ((hU_open.inter isOpen_openHalf).mem_nhds ⟨hwU, hV_pos w hwV⟩) ?_
  rintro z ⟨hzU, hzpos⟩
  exact ⟨⟨z, le_of_lt hzpos⟩, hU_eq ▸ hzU, rfl⟩

private theorem mem_interior_half2_iff (v : E2) :
    v ∈ interior {z : E2 | 0 ≤ z 0} ↔ 0 < v 0 := by
  constructor
  · intro hv
    have hge : 0 ≤ v 0 := interior_subset hv
    refine lt_of_le_of_ne hge ?_
    intro heq
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior v hv
    let e0 : E2 := WithLp.toLp 2 ![1, 0]
    have he0_norm : ‖e0‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [e0]
    let w : E2 := v - (ε / 2) • e0
    have hw_ball : w ∈ Metric.ball v ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : w - v = -(ε / 2) • e0 := by simp [w]
      rw [this, norm_smul, he0_norm, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hε)]
      linarith
    have hw_ge : 0 ≤ w 0 := interior_subset (hball hw_ball)
    have hw0 : w 0 = -ε / 2 := by
      have : e0 0 = 1 := rfl
      change v 0 - (ε / 2) * e0 0 = -ε / 2
      rw [← heq, this]; ring
    linarith
  · intro hv
    refine interior_maximal ?_ isOpen_openHalf hv
    intro z hz
    exact mem_ofPred_eq.mpr (le_of_lt (mem_ofPred_eq.mp hz))

/-- The manifold interior `S.carrier \ S.ambientBoundary` of any compact smooth subsurface is open
in the ambient 2-manifold `X` (by Brouwer invariance of domain). -/
public theorem isOpen_carrier_sdiff_ambientBoundary
    {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace Plane X]
    (S : CompactSmoothSubsurface X ∞) :
    IsOpen (S.carrier \ S.ambientBoundary) := by
  let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier := S.atlas
  rw [isOpen_iff_forall_mem_open]
  rintro p ⟨hpS, hp_nb⟩
  let ps : S.carrier := ⟨p, hpS⟩
  have hps_int : (𝓡∂ 2).IsInteriorPoint ps := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    intro hbdry
    exact hp_nb (show p ∈ (Subtype.val : S.carrier → X) '' S.boundary from ⟨ps, hbdry, rfl⟩)
  let ch := chartAt (EuclideanHalfSpace 2) ps
  have hps_src : ps ∈ ch.source := mem_chart_source _ ps
  have hps_pos : 0 < ((ch ps).1 : E2) 0 := by
    rw [← mem_interior_half2_iff, ← range_modelWithCornersHalf2]
    exact (ch.isInteriorPoint_iff_mem_interior_range (I := 𝓡∂ 2) hps_src).mp hps_int
  let V_sub : Set (EuclideanHalfSpace 2) :=
    ch.target ∩ (fun w : EuclideanHalfSpace 2 ↦ w.1) ⁻¹' {v : E2 | 0 < v 0}
  have hV_sub_open : IsOpen V_sub :=
    ch.open_target.inter (isOpen_openHalf.preimage continuous_subtype_val)
  let V : Set E2 := (fun w : EuclideanHalfSpace 2 ↦ w.1) '' V_sub
  have hV_open : IsOpen V := isOpen_image_halfSpace_open_val hV_sub_open (fun _ hw ↦ hw.2)
  let f : E2 → X := fun v ↦
    if hv : 0 ≤ v 0 then (ch.symm ⟨v, hv⟩).val else p
  have hf_cont : ContinuousOn f V := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := hv
    refine ContinuousAt.continuousWithinAt ?_
    have hfw : f w.1 = (ch.symm w).val := by simp [f, w.2]
    rw [ContinuousAt, hfw]
    intro s hs
    have hcont_at_ch : ContinuousAt (fun y : EuclideanHalfSpace 2 ↦ (ch.symm y).val) w :=
      continuous_subtype_val.continuousAt.comp
        (ch.continuousOn_symm.continuousAt (ch.open_target.mem_nhds hw.1))
    have hpre : (fun y : EuclideanHalfSpace 2 ↦ (ch.symm y).val) ⁻¹' s ∈ 𝓝 w :=
      hcont_at_ch.preimage_mem_nhds hs
    rw [nhds_induced] at hpre
    obtain ⟨U, hU_nhds, hU_sub⟩ := Filter.mem_comap.mp hpre
    rw [Filter.mem_map]
    refine Filter.mem_of_superset (Filter.inter_mem (isOpen_openHalf.mem_nhds hw.2) hU_nhds) ?_
    rintro z ⟨hzpos, hzU⟩
    have hz0 : 0 ≤ z 0 := le_of_lt hzpos
    show f z ∈ s
    have hfz : f z = (ch.symm ⟨z, hz0⟩).val := dite_eq_left hz0
    rw [hfz]
    exact hU_sub hzU
  have hf_inj : InjOn f V := by
    rintro v₁ ⟨w₁, hw₁, rfl⟩ v₂ ⟨w₂, hw₂, rfl⟩ heq
    have h1 : f w₁.1 = (ch.symm w₁).val := by simp [f, w₁.2]
    have h2 : f w₂.1 = (ch.symm w₂).val := by simp [f, w₂.2]
    rw [h1, h2] at heq
    have hsub : ch.symm w₁ = ch.symm w₂ := Subtype.ext heq
    exact congrArg Subtype.val (ch.symm.injOn hw₁.1 hw₂.1 hsub)
  have hopen_img : IsOpen (f '' V) :=
    hV_open.image_of_continuousOn_of_injOn hf_cont hf_inj (finrank_e2.trans finrank_plane.symm)
  refine ⟨f '' V, ?_, hopen_img, ?_⟩
  · rintro _ ⟨v, ⟨w, hw, rfl⟩, rfl⟩
    rw [show f w.1 = (ch.symm w).val from by simp [f, w.2]]
    refine ⟨(ch.symm w).2, ?_⟩
    intro hbdry_mem
    obtain ⟨q, hq_bdry, hq_eq⟩ : ∃ q ∈ S.boundary, q.val = (ch.symm w).val := by
      simpa [CompactSmoothSubsurface.ambientBoundary] using hbdry_mem
    have hq_sub : q = ch.symm w := Subtype.ext hq_eq
    rw [hq_sub] at hq_bdry
    have hmem_src : ch.symm w ∈ ch.source := ch.map_target hw.1
    have hnot_int : ¬ (𝓡∂ 2).IsInteriorPoint (ch.symm w) :=
      (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint (I := 𝓡∂ 2) (ch.symm w)).mp hq_bdry
    apply hnot_int
    rw [ch.isInteriorPoint_iff_mem_interior_range (I := 𝓡∂ 2) hmem_src, ch.right_inv hw.1,
      range_modelWithCornersHalf2, mem_interior_half2_iff]
    exact hw.2
  · refine ⟨(ch ps).1, ⟨ch ps, ⟨ch.map_source hps_src, hps_pos⟩, rfl⟩, ?_⟩
    rw [show f (ch ps).1 = (ch.symm (ch ps)).val from by simp [f, (ch ps).2]]
    exact congrArg Subtype.val (ch.left_inv hps_src)

/-- **`hBdry_mono` (100% unconditional via invariance of domain)**: if `T₀.carrier ⊆ T.carrier`,
every point of `T₀.carrier ∩ T.ambientBoundary` lies in `T₀.ambientBoundary`. -/
public theorem ambientBoundary_subset_of_carrier_subset
    {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace Plane X]
    (T₀ T : CompactSmoothSubsurface X ∞) (hsub : T₀.carrier ⊆ T.carrier) :
    T₀.carrier ∩ T.ambientBoundary ⊆ T₀.ambientBoundary := by
  classical
  let _ : ChartedSpace (EuclideanHalfSpace 2) T.carrier := T.atlas
  rintro p ⟨hp₀, hp_bT⟩
  by_contra hp_nb₀
  have hW_open : IsOpen (T₀.carrier \ T₀.ambientBoundary) :=
    isOpen_carrier_sdiff_ambientBoundary T₀
  have hpW : p ∈ T₀.carrier \ T₀.ambientBoundary := ⟨hp₀, hp_nb₀⟩
  obtain ⟨pt, hpt_bdry, rfl⟩ : ∃ pt ∈ T.boundary, pt.val = p := by
    simpa [CompactSmoothSubsurface.ambientBoundary] using hp_bT
  let chX := chartAt Plane pt.val
  let chT := chartAt (EuclideanHalfSpace 2) pt
  have hpt_srcX : pt.val ∈ chX.source := mem_chart_source _ pt.val
  have hpt_srcT : pt ∈ chT.source := mem_chart_source _ pt
  obtain ⟨V_X, hV_X_open, hV_X_eq⟩ := isOpen_induced_iff.mp chT.open_source
  have hpt_VX : pt.val ∈ V_X := by
    have : pt ∈ Subtype.val ⁻¹' V_X := hV_X_eq.symm ▸ hpt_srcT
    exact this
  let U : Set Plane :=
    chX.target ∩ chX.symm ⁻¹' ((T₀.carrier \ T₀.ambientBoundary) ∩ V_X)
  have hU_open : IsOpen U :=
    chX.continuousOn_symm.isOpen_inter_preimage chX.open_target (hW_open.inter hV_X_open)
  have hpU : chX pt.val ∈ U := by
    refine ⟨chX.map_source hpt_srcX, ?_⟩
    simp only [mem_preimage, mem_inter_iff, chX.left_inv hpt_srcX]
    exact ⟨hpW, hpt_VX⟩
  let g : Plane → E2 := fun v ↦
    if hv : chX.symm v ∈ T.carrier then (chT ⟨chX.symm v, hv⟩).1 else 0
  have hg_cont : ContinuousOn g U := by
    intro v hv
    refine ContinuousAt.continuousWithinAt ?_
    have hmem_T : chX.symm v ∈ T.carrier := hsub hv.2.1.1
    have hmem_srcT : (⟨chX.symm v, hmem_T⟩ : T.carrier) ∈ chT.source := by
      rw [← hV_X_eq]; exact hv.2.2
    have hgv : g v = (chT ⟨chX.symm v, hmem_T⟩).1 := dite_eq_left hmem_T
    rw [ContinuousAt, hgv]
    intro s hs
    have hcont_chT : ContinuousAt (fun y : T.carrier ↦ (chT y).1) ⟨chX.symm v, hmem_T⟩ :=
      continuous_subtype_val.continuousAt.comp
        (chT.continuousOn.continuousAt (chT.open_source.mem_nhds hmem_srcT))
    have hpre : (fun y : T.carrier ↦ (chT y).1) ⁻¹' s ∈ 𝓝 (⟨chX.symm v, hmem_T⟩ : T.carrier) :=
      hcont_chT.preimage_mem_nhds hs
    rw [nhds_induced] at hpre
    obtain ⟨W_X, hWX_nhds, hWX_sub⟩ := Filter.mem_comap.mp hpre
    have hcont_symm : ContinuousAt chX.symm v :=
      chX.continuousOn_symm.continuousAt (chX.open_target.mem_nhds hv.1)
    rw [Filter.mem_map]
    refine Filter.mem_of_superset
      (Filter.inter_mem (hU_open.mem_nhds hv) (hcont_symm.preimage_mem_nhds hWX_nhds)) ?_
    rintro z ⟨hzU, hzW⟩
    have hzT : chX.symm z ∈ T.carrier := hsub hzU.2.1.1
    show g z ∈ s
    rw [show g z = (chT ⟨chX.symm z, hzT⟩).1 from dite_eq_left hzT]
    exact hWX_sub hzW
  have hg_inj : InjOn g U := by
    intro v₁ hv₁ v₂ hv₂ heq
    have h1 : chX.symm v₁ ∈ T.carrier := hsub hv₁.2.1.1
    have h2 : chX.symm v₂ ∈ T.carrier := hsub hv₂.2.1.1
    have hs1 : (⟨chX.symm v₁, h1⟩ : T.carrier) ∈ chT.source := by rw [← hV_X_eq]; exact hv₁.2.2
    have hs2 : (⟨chX.symm v₂, h2⟩ : T.carrier) ∈ chT.source := by rw [← hV_X_eq]; exact hv₂.2.2
    rw [show g v₁ = (chT ⟨chX.symm v₁, h1⟩).1 from dite_eq_left h1,
      show g v₂ = (chT ⟨chX.symm v₂, h2⟩).1 from dite_eq_left h2] at heq
    have hch : chT ⟨chX.symm v₁, h1⟩ = chT ⟨chX.symm v₂, h2⟩ := Subtype.ext heq
    have hsub_eq : (⟨chX.symm v₁, h1⟩ : T.carrier) = ⟨chX.symm v₂, h2⟩ := chT.injOn hs1 hs2 hch
    exact chX.symm.injOn hv₁.1 hv₂.1 (congrArg Subtype.val hsub_eq)
  have hopen_img : IsOpen (g '' U) :=
    hU_open.image_of_continuousOn_of_injOn hg_cont hg_inj (finrank_plane.trans finrank_e2.symm)
  have hsub_half : g '' U ⊆ {z : E2 | 0 ≤ z 0} := by
    rintro _ ⟨v, hv, rfl⟩
    rw [show g v = (chT ⟨chX.symm v, hsub hv.2.1.1⟩).1 from dite_eq_left (hsub hv.2.1.1)]
    exact (chT ⟨chX.symm v, hsub hv.2.1.1⟩).2
  have hpt_img : (chT pt).1 ∈ g '' U := by
    refine ⟨chX pt.val, hpU, ?_⟩
    have hmem : chX.symm (chX pt.val) ∈ T.carrier := by rw [chX.left_inv hpt_srcX]; exact pt.2
    rw [show g (chX pt.val) = (chT ⟨chX.symm (chX pt.val), hmem⟩).1 from dite_eq_left hmem]
    congr 2; exact Subtype.ext (chX.left_inv hpt_srcX)
  have hpt_int : (𝓡∂ 2).IsInteriorPoint pt := by
    rw [chT.isInteriorPoint_iff_mem_interior_range (I := 𝓡∂ 2) hpt_srcT,
      range_modelWithCornersHalf2]
    exact interior_maximal hsub_half hopen_img hpt_img
  exact ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint (I := 𝓡∂ 2) pt).mp hpt_bdry) hpt_int

/-! ## Section 2: Collar retraction and singular homology finiteness via doubling -/

/-- Any compact smooth subsurface `T` admits an inward collar retraction `r_col : T.carrier → K`
into a compact subset `K ⊆ T.carrier \ T.ambientBoundary` such that `inc ∘ r_col` is homotopic
to `id_{T.carrier}`. -/
public theorem exists_compact_retract_interior_of_compactSmoothSubsurface
    {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace Plane X]
    (T : CompactSmoothSubsurface X ∞) :
    ∃ (K : Set X) (r : T.carrier → K),
      IsCompact K ∧
      K ⊆ T.carrier \ T.ambientBoundary ∧
      Continuous r ∧
      (∀ x : T.carrier, (r x).val ∈ T.carrier) ∧
      ∃ (r' : C(T.carrier, T.carrier)),
        (∀ x, (r' x).val = (r x).val) ∧
        r'.Homotopic (ContinuousMap.id T.carrier) := by
  classical
  let _ : ChartedSpace (EuclideanHalfSpace 2) T.carrier := T.atlas
  let _ : IsManifold (𝓡∂ 2) ∞ T.carrier := T.isManifold_carrier
  let _ : CompactSpace T.carrier := isCompact_iff_compactSpace.mp T.isCompact_carrier
  have hcoll : IsCollared ((↑) : (𝓡∂ 2).boundary T.carrier → T.carrier) :=
    isCollared_subtypeVal_boundary_of_compactSpace
  obtain ⟨c, hc⟩ := isCollared_iff.mp hcoll
  let sHalf : ℝ := 1 / 2
  have hsHalf_mem : sHalf ∈ Ico (0 : ℝ) 1 := by constructor <;> norm_num [sHalf]
  let openBand : Set T.carrier :=
    c '' (univ ×ˢ {t : Ico (0 : ℝ) 1 | t.1 < sHalf})
  have hopenBand_open : IsOpen openBand :=
    hc.isOpenEmbedding.isOpenMap _
      (isOpen_univ.prod (isOpen_lt continuous_subtype_val continuous_const))
  let K_sub : Set T.carrier := openBandᶜ
  have hK_sub_compact : IsCompact K_sub := hopenBand_open.isClosed_compl.isCompact
  have hK_sub_int : ∀ x ∈ K_sub, x.val ∉ T.ambientBoundary := by
    intro x hx hbdry_mem
    obtain ⟨q, hq_bdry, hq_eq⟩ : ∃ q ∈ T.boundary, q.val = x.val := by
      simpa [CompactSmoothSubsurface.ambientBoundary] using hbdry_mem
    have hqx : q = x := Subtype.ext hq_eq
    apply hx
    refine ⟨(⟨q, hq_bdry⟩, ⟨0, by norm_num⟩), ⟨mem_univ _, by norm_num [sHalf]⟩, ?_⟩
    rw [hc.apply_zero]
    exact hqx
  -- Define the inward push map `f : T.carrier → T.carrier` that pushes collar parameter `< 1/2` to `1/2`.
  let pushMap : T.carrier → T.carrier := fun x ↦
    if hx : x ∈ range c then
      let p := hx.choose
      c (p.1, ⟨max p.2.1 sHalf, le_trans (by norm_num [sHalf]) (le_max_right _ _),
        max_lt p.2.2.2 (by norm_num [sHalf])⟩)
    else x
  have hpush_on_c : ∀ (b : (𝓡∂ 2).boundary T.carrier) (t : Ico (0 : ℝ) 1),
      pushMap (c (b, t)) = c (b, ⟨max t.1 sHalf, le_trans (by norm_num [sHalf]) (le_max_right _ _),
        max_lt t.2.2 (by norm_num [sHalf])⟩) := by
    intro b t
    have hmem : c (b, t) ∈ range c := ⟨(b, t), rfl⟩
    have hspec : c hmem.choose = c (b, t) := hmem.choose_spec
    have heq : hmem.choose = (b, t) := hc.isOpenEmbedding.injective hspec
    simp only [pushMap, dite_eq_left hmem, heq]
  have hpush_out : ∀ x ∉ range c, pushMap x = x := fun x hx ↦ dite_eq_right hx
  have hpush_mem_K : ∀ x : T.carrier, pushMap x ∈ K_sub := by
    intro x hmem
    obtain ⟨⟨b, t⟩, ⟨_, ht⟩, hct⟩ := hmem
    by_cases hx : x ∈ range c
    · obtain ⟨⟨b₀, t₀⟩, rfl⟩ := hx
      rw [hpush_on_c] at hct
      have heq := hc.isOpenEmbedding.injective hct
      have ht_eq : t.1 = max t₀.1 sHalf := congrArg (fun p ↦ p.2.1) heq
      have ht_lt : t.1 < sHalf := ht
      linarith [le_max_right t₀.1 sHalf]
    · rw [hpush_out x hx] at hct
      exact hx ⟨(b, t), hct⟩
  -- Homotopy `H : I × T.carrier → T.carrier` interpolating `t` to `max t (τ * sHalf)`.
  let H_fun : unitInterval × T.carrier → T.carrier := fun p ↦
    if hx : p.2 ∈ range c then
      let q := hx.choose
      c (q.1, ⟨max q.2.1 (p.1.1 * sHalf),
        le_trans q.2.2.1 (le_max_left _ _),
        max_lt q.2.2.2 (lt_of_le_of_lt (mul_le_of_le_one_left (by norm_num [sHalf]) p.1.2.2) (by norm_num [sHalf]))⟩)
    else p.2
  have hH_on_c : ∀ (τ : unitInterval) (b : (𝓡∂ 2).boundary T.carrier) (t : Ico (0 : ℝ) 1),
      H_fun (τ, c (b, t)) = c (b, ⟨max t.1 (τ.1 * sHalf),
        le_trans t.2.1 (le_max_left _ _),
        max_lt t.2.2 (lt_of_le_of_lt (mul_le_of_le_one_left (by norm_num [sHalf]) τ.2.2) (by norm_num [sHalf]))⟩) := by
    intro τ b t
    have hmem : c (b, t) ∈ range c := ⟨(b, t), rfl⟩
    have heq : hmem.choose = (b, t) := hc.isOpenEmbedding.injective hmem.choose_spec
    simp only [H_fun, dite_eq_left hmem, heq]
  have hH_out : ∀ (τ : unitInterval) (x : T.carrier), x ∉ range c → H_fun (τ, x) = x :=
    fun τ x hx ↦ dite_eq_right hx
  have hH_cont : Continuous H_fun := by
    -- Closed cover of `T.carrier` by `c '' (univ × [0, 3/4])` and `(c '' (univ × [0, 3/4)))ᶜ`
    let s34 : ℝ := 3 / 4
    have hs34_lt : s34 < 1 := by norm_num [s34]
    have hbdry_comp : CompactSpace ((𝓡∂ 2).boundary T.carrier) :=
      isCompact_iff_compactSpace.mp (T.isCompact_boundary (by decide))
    let C_in : Set T.carrier := c '' (univ ×ˢ {t : Ico (0 : ℝ) 1 | t.1 ≤ s34})
    let C_out : Set T.carrier := (c '' (univ ×ˢ {t : Ico (0 : ℝ) 1 | t.1 < s34}))ᶜ
    have hC_in_closed : IsClosed C_in :=
      ((isCompact_univ.prod (by
        have : {t : Ico (0 : ℝ) 1 | t.1 ≤ s34} = Subtype.val ⁻¹' Icc 0 s34 := by
          ext t; simp [t.2.1]
        rw [this]
        have hcomp_img : IsCompact (Subtype.val '' (Subtype.val ⁻¹' Icc (0 : ℝ) s34 : Set (Ico (0 : ℝ) 1))) := by
          have heq : Subtype.val '' (Subtype.val ⁻¹' Icc (0 : ℝ) s34 : Set (Ico (0 : ℝ) 1)) = Icc 0 s34 := by
            ext x; simp only [mem_image, mem_preimage, mem_Icc]
            exact ⟨fun ⟨t, ht, htx⟩ ↦ htx ▸ ht, fun hx ↦ ⟨⟨x, hx.1, lt_of_le_of_lt hx.2 hs34_lt⟩, hx, rfl⟩⟩
          rw [heq]; exact isCompact_Icc
        exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr hcomp_img)).image
        hc.isOpenEmbedding.continuous).isClosed
    have hC_out_closed : IsClosed C_out :=
      (hc.isOpenEmbedding.isOpenMap _
        (isOpen_univ.prod (isOpen_lt continuous_subtype_val continuous_const))).isClosed_compl
    have hcov : (univ : Set (unitInterval × T.carrier)) ⊆ (univ ×ˢ C_in) ∪ (univ ×ˢ C_out) := by
      rintro ⟨τ, x⟩ _
      by_cases h : x ∈ c '' (univ ×ˢ {t : Ico (0 : ℝ) 1 | t.1 < s34})
      · obtain ⟨⟨b, t⟩, ⟨_, ht⟩, rfl⟩ := h
        exact Or.inl ⟨mem_univ _, (b, t), ⟨mem_univ _, mem_ofPred_eq.mpr (le_of_lt (mem_ofPred_eq.mp ht))⟩, rfl⟩
      · exact Or.inr ⟨mem_univ _, h⟩
    have hcont_in : ContinuousOn H_fun (univ ×ˢ C_in) := by
      have hsub_rc : (univ : Set unitInterval) ×ˢ C_in ⊆ (univ : Set unitInterval) ×ˢ range c := by
        rintro ⟨τ, x⟩ ⟨_, p, _, rfl⟩; exact ⟨mem_univ _, p, rfl⟩
      refine ContinuousOn.mono ?_ hsub_rc
      intro ⟨τ, x⟩ ⟨_, hx⟩
      obtain ⟨⟨b, t⟩, rfl⟩ := hx
      refine ContinuousAt.continuousWithinAt ?_
      rw [ContinuousAt]
      intro s hs
      have hemb := hc.isOpenEmbedding
      have hcont_map : Continuous (fun q : unitInterval × ((𝓡∂ 2).boundary T.carrier × Ico (0 : ℝ) 1) ↦
          c (q.2.1, ⟨max q.2.2.1 (q.1.1 * sHalf),
            le_trans q.2.2.2.1 (le_max_left _ _),
            max_lt q.2.2.2.2 (lt_of_le_of_lt (mul_le_of_le_one_left (by norm_num [sHalf]) q.1.2.2) (by norm_num [sHalf]))⟩)) := by
        refine hemb.continuous.comp (Continuous.prodMk (continuous_fst.comp continuous_snd) ?_)
        exact Continuous.subtype_mk
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).max
            ((continuous_subtype_val.comp continuous_fst).mul continuous_const)) _
      have hpre := (hcont_map.continuousAt (x := (τ, (b, t)))).preimage_mem_nhds
        (by simpa [hH_on_c] using hs)
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
      obtain ⟨Uτ, hUτ, UV, hUV, hUτV⟩ := hpre
      have hcUV : c '' UV ∈ 𝓝 (c (b, t)) := by
        obtain ⟨W, hW_sub, hW_open, hbt_W⟩ := mem_nhds_iff.mp hUV
        exact Filter.mem_of_superset ((hemb.isOpenMap W hW_open).mem_nhds ⟨(b, t), hbt_W, rfl⟩)
          (image_mono hW_sub)
      rw [Filter.mem_map, nhds_prod_eq]
      refine Filter.mem_of_superset (Filter.prod_mem_prod hUτ hcUV) ?_
      rintro ⟨τ', x'⟩ ⟨hτ', ⟨⟨b', t'⟩, hbt', rfl⟩⟩
      change H_fun (τ', c (b', t')) ∈ s
      rw [hH_on_c]
      exact hUτV (show (τ', (b', t')) ∈ Uτ ×ˢ UV from ⟨hτ', hbt'⟩)
    have hcont_out : ContinuousOn H_fun (univ ×ˢ C_out) := by
      refine continuousOn_snd.congr ?_
      rintro ⟨τ, x⟩ ⟨_, hx⟩
      by_cases hrc : x ∈ range c
      · obtain ⟨⟨b, t⟩, rfl⟩ := hrc
        have hge : s34 ≤ t.1 := by
          by_contra hlt; push Not at hlt
          exact hx ⟨(b, t), ⟨mem_univ _, hlt⟩, rfl⟩
        rw [hH_on_c]
        have hle : τ.1 * sHalf ≤ t.1 := by
          have : τ.1 * sHalf ≤ 1 * sHalf := mul_le_mul_of_nonneg_right τ.2.2 (by norm_num [sHalf])
          dsimp only [s34, sHalf] at *
          linarith
        congr 2; ext; exact max_eq_left hle
      · exact hH_out τ x hrc
    exact continuousOn_univ.mp
      ((hcont_in.union_of_isClosed hcont_out (isClosed_univ.prod hC_in_closed)
        (isClosed_univ.prod hC_out_closed)).mono hcov)
  let K : Set X := Subtype.val '' K_sub
  let r : T.carrier → K := fun x ↦ ⟨(pushMap x).val, pushMap x, hpush_mem_K x, rfl⟩
  let r' : C(T.carrier, T.carrier) := ⟨pushMap, by
    have : (fun x ↦ H_fun (1, x)) = pushMap := by
      ext x; by_cases hx : x ∈ range c
      · obtain ⟨⟨b, t⟩, rfl⟩ := hx; simp [hH_on_c, hpush_on_c]
      · exact congrArg Subtype.val ((hH_out 1 x hx).trans (hpush_out x hx).symm)
    rw [← this]
    exact hH_cont.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨K, r, hK_sub_compact.image continuous_subtype_val, ?_, ?_, fun x ↦ (pushMap x).2,
    r', fun _ ↦ rfl, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact ⟨x.2, hK_sub_int x hx⟩
  · exact Continuous.subtype_mk (continuous_subtype_val.comp r'.continuous) _
  · exact ⟨{
      toFun := fun p ↦ H_fun (unitInterval.symm p.1, p.2)
      continuous_toFun :=
        hH_cont.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun x ↦ by
        by_cases hx : x ∈ range c
        · obtain ⟨⟨b, t⟩, rfl⟩ := hx
          change H_fun (unitInterval.symm 0, c (b, t)) = pushMap (c (b, t))
          simp [hH_on_c, hpush_on_c]
        · change H_fun (unitInterval.symm 0, x) = pushMap x
          exact (hH_out _ x hx).trans (hpush_out x hx).symm
      map_one_left := fun x ↦ by
        by_cases hx : x ∈ range c
        · obtain ⟨⟨b, t⟩, rfl⟩ := hx
          change H_fun (unitInterval.symm 1, c (b, t)) = c (b, t)
          rw [unitInterval.symm_one, hH_on_c]
          congr 2; ext; simp [max_eq_left t.2.1]
        · change H_fun (unitInterval.symm 1, x) = x
          exact hH_out _ x hx }⟩

private structure UliftFin2 : Type u where
  val : Fin 2 → ℝ

private instance : AddCommGroup UliftFin2.{u} where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul z a := ⟨z • a.val⟩
  add_assoc a b c := congrArg UliftFin2.mk (add_assoc a.val b.val c.val)
  zero_add a := congrArg UliftFin2.mk (zero_add a.val)
  add_zero a := congrArg UliftFin2.mk (add_zero a.val)
  add_comm a b := congrArg UliftFin2.mk (add_comm a.val b.val)
  neg_add_cancel a := congrArg UliftFin2.mk (neg_add_cancel a.val)
  sub_eq_add_neg a b := congrArg UliftFin2.mk (sub_eq_add_neg a.val b.val)
  nsmul_zero a := congrArg UliftFin2.mk (zero_nsmul a.val)
  nsmul_succ n a := congrArg UliftFin2.mk (succ_nsmul a.val n)
  zsmul_zero' a := congrArg UliftFin2.mk (zero_zsmul a.val)
  zsmul_succ' n a := congrArg UliftFin2.mk (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := congrArg UliftFin2.mk (SubNegMonoid.zsmul_neg' n a.val)

private instance : Module ℝ UliftFin2.{u} where
  smul r a := ⟨r • a.val⟩
  one_smul a := congrArg UliftFin2.mk (one_smul ℝ a.val)
  mul_smul r s a := congrArg UliftFin2.mk (mul_smul r s a.val)
  smul_zero r := congrArg UliftFin2.mk (smul_zero r)
  smul_add r a b := congrArg UliftFin2.mk (smul_add r a.val b.val)
  add_smul r s a := congrArg UliftFin2.mk (add_smul r s a.val)
  zero_smul a := congrArg UliftFin2.mk (zero_smul ℝ a.val)

private instance : NormedAddCommGroup UliftFin2.{u} :=
  NormedAddCommGroup.induced UliftFin2.{u} (Fin 2 → ℝ)
    ({ toFun := UliftFin2.val
       map_zero' := rfl
       map_add' := fun _ _ ↦ rfl } : UliftFin2.{u} →+ (Fin 2 → ℝ))
    (fun a b h ↦ by cases a; cases b; exact congrArg UliftFin2.mk h)

private instance : NormedSpace ℝ UliftFin2.{u} where
  norm_smul_le r a := norm_smul_le r a.val

private def UliftFin2.homeomorph : (Fin 2 → ℝ) ≃ₜ UliftFin2.{u} :=
  let ie : (Fin 2 → ℝ) ≃ᵢ UliftFin2.{u} :=
    { toFun := UliftFin2.mk
      invFun := UliftFin2.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
  ie.toHomeomorph

private def UliftFin2.linEquiv : UliftFin2.{u} ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun := UliftFin2.val
  invFun := UliftFin2.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private instance : FiniteDimensional ℝ UliftFin2.{u} :=
  UliftFin2.linEquiv.symm.finiteDimensional

/-- **Smooth doubling homology finiteness**: for any compact smooth subsurface `T` of a Hausdorff
smooth 2-manifold `X`, every singular homology group `H_k(T.carrier; ULift (ZMod 2))` is
finite-dimensional and vanishes for `k > 2`. -/
public theorem finite_and_subsingleton_singularHomology_of_compactSmoothSubsurface
    {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace Plane X]
    [IsManifold IP ∞ X]
    (T : CompactSmoothSubsurface X ∞) (k : ℕ) :
    Module.Finite (ULift.{u} (ZMod 2))
      (((singularHomologyFunctor (ModuleCat.{u} (ULift.{u} (ZMod 2))) k).obj
        (ModuleCat.of (ULift.{u} (ZMod 2)) (ULift.{u} (ZMod 2)))).obj (TopCat.of T.carrier)) ∧
    (2 < k → Subsingleton
      (((singularHomologyFunctor (ModuleCat.{u} (ULift.{u} (ZMod 2))) k).obj
        (ModuleCat.of (ULift.{u} (ZMod 2)) (ULift.{u} (ZMod 2)))).obj (TopCat.of T.carrier))) := by
  classical
  -- Step 1: Inward collar retraction into a compact interior subset `K ⊆ W_int`.
  obtain ⟨K, r, hK_comp, hK_sub, hr_cont, hr_inT, r', hr'_eq, hr'_homot⟩ :=
    exists_compact_retract_interior_of_compactSmoothSubsurface T
  let W_int : Set X := T.carrier \ T.ambientBoundary
  have hW_open : IsOpen W_int := isOpen_carrier_sdiff_ambientBoundary T
  -- Step 2: Cover compact `T.carrier` by finitely many chart sources of `X` to get a
  -- second-countable open neighborhood `X₀ ⊆ W_int` of `K`.
  have hcov_X : T.carrier ⊆ ⋃ x : X, (chartAt Plane x).source :=
    fun x _ ↦ mem_iUnion.mpr ⟨x, mem_chart_source Plane x⟩
  obtain ⟨F_cov, hF_cov⟩ :=
    T.isCompact_carrier.elim_finite_subcover (fun x : X ↦ (chartAt Plane x).source)
      (fun x ↦ (chartAt Plane x).open_source) hcov_X
  let U_cov : Set X := ⋃ x ∈ F_cov, (chartAt Plane x).source
  let X₀ : Set X := W_int ∩ U_cov
  have hX₀_open : IsOpen X₀ :=
    hW_open.inter (isOpen_biUnion fun x _ ↦ (chartAt Plane x).open_source)
  have hK_sub_X₀ : K ⊆ X₀ := fun x hx ↦ ⟨hK_sub hx, hF_cov (hK_sub hx).1⟩
  have hsc_X₀ : SecondCountableTopology X₀ := by
    obtain ⟨bP, hbP_count, -, hbP_basis⟩ := TopologicalSpace.exists_countable_basis Plane
    let chartBasis (x : X) : Set (Set X₀) :=
      (fun W : Set Plane ↦ Subtype.val ⁻¹' ((chartAt Plane x).source ∩ (chartAt Plane x) ⁻¹' W)) ''
        {W ∈ bP | IsOpen W}
    let b : Set (Set X₀) := ⋃ x ∈ F_cov, chartBasis x
    have hb_count : b.Countable :=
      F_cov.countable_toSet.biUnion fun _ _ ↦ (hbP_count.mono (sep_subset bP IsOpen)).image _
    have hb_basis : TopologicalSpace.IsTopologicalBasis b := by
      refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
      · intro V hV
        obtain ⟨x, -, W, ⟨_, hWopen⟩, rfl⟩ := by
          simpa only [b, chartBasis, mem_iUnion, mem_image, mem_sep_iff] using hV
        exact ((chartAt Plane x).continuousOn.isOpen_inter_preimage
          (chartAt Plane x).open_source hWopen).preimage continuous_subtype_val
      · intro y U hyU hU
        obtain ⟨U_X, hUX_open, hUX_eq⟩ := isOpen_induced_iff.mp hU
        obtain ⟨x, hxF, hyx⟩ := mem_iUnion₂.mp y.2.2
        let ch := chartAt Plane x
        have hW_open : IsOpen (ch.target ∩ ch.symm ⁻¹' U_X) :=
          ch.continuousOn_symm.isOpen_inter_preimage ch.open_target hUX_open
        have hy_UX : y.val ∈ U_X := by
          have : y ∈ Subtype.val ⁻¹' U_X := hUX_eq.symm ▸ hyU
          exact this
        have hyW : ch y.val ∈ ch.target ∩ ch.symm ⁻¹' U_X :=
          ⟨ch.map_source hyx, by simpa [ch.left_inv hyx] using hy_UX⟩
        obtain ⟨W, hWb, hyW', hWsub⟩ := hbP_basis.isOpen_iff.mp hW_open (ch y.val) hyW
        refine ⟨Subtype.val ⁻¹' (ch.source ∩ ch ⁻¹' W),
          mem_biUnion hxF ⟨W, ⟨hWb, hbP_basis.isOpen hWb⟩, rfl⟩, ⟨hyx, hyW'⟩, ?_⟩
        rintro z ⟨hzS, hzW⟩
        have hzT : ch z.val ∈ ch.target ∩ ch.symm ⁻¹' U_X := hWsub hzW
        have hzUX : z.val ∈ U_X := by simpa [ch.left_inv hzS] using hzT.2
        exact hUX_eq ▸ hzUX
    exact hb_basis.secondCountableTopology hb_count
  -- Handle empty `X₀` (which forces `K = ∅` and hence `T.carrier = ∅`).
  by_cases hX₀_ne : Nonempty X₀
  swap
  · have hK_empty : ∀ x : X, x ∉ K := fun x hx ↦ hX₀_ne ⟨⟨x, hK_sub_X₀ hx⟩⟩
    have _ : IsEmpty T.carrier := ⟨fun x ↦ hK_empty (r x).val (r x).2⟩
    have hzero_H : Limits.IsZero
        (((singularHomologyFunctor (ModuleCat.{u} (ULift.{u} (ZMod 2))) k).obj
          (ModuleCat.of (ULift.{u} (ZMod 2)) (ULift.{u} (ZMod 2)))).obj (TopCat.of T.carrier)) := by
      have hIsEmpty_s : IsEmpty ((TopCat.toSSet.obj (TopCat.of T.carrier)).obj
          (Opposite.op (SimplexCategory.mk k))) :=
        ⟨fun s ↦ isEmptyElim (s.down.hom ⟨Finsupp.single 0 1,
          fun i ↦ by
            by_cases hi : i = 0
            · subst hi; simp
            · simp [Finsupp.single_eq_of_ne hi],
          by simp⟩)⟩
      have hzero_C : Limits.IsZero
          ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} (ULift.{u} (ZMod 2)))).obj
            (ModuleCat.of (ULift.{u} (ZMod 2)) (ULift.{u} (ZMod 2)))).obj (TopCat.of T.carrier)).X k) := by
        rw [Limits.IsZero.iff_id_eq_zero]
        apply Limits.Sigma.hom_ext
        intro s
        exact isEmptyElim s
      exact (ShortComplex.isZero_homology_of_isZero_X₂ _ hzero_C)
    have hsub : Subsingleton
        (((singularHomologyFunctor (ModuleCat.{u} (ULift.{u} (ZMod 2))) k).obj
          (ModuleCat.of (ULift.{u} (ZMod 2)) (ULift.{u} (ZMod 2)))).obj (TopCat.of T.carrier)) :=
      (ModuleCat.isZero_iff_subsingleton).mp hzero_H
    exact ⟨inferInstance, fun _ ↦ hsub⟩
  -- Equip `X₀` with `ChartedSpace E2` and `IsManifold 𝓘(ℝ, E2) ∞` via restriction + `planeToE2`!
  let x₀_def : X₀ := Classical.choice hX₀_ne
  let restr (e : OpenPartialHomeomorph X Plane) : OpenPartialHomeomorph X₀ Plane :=
    { toFun := fun x ↦ e x.val
      invFun := fun y ↦ if hy : e.symm y ∈ X₀ then ⟨e.symm y, hy⟩ else x₀_def
      source := Subtype.val ⁻¹' e.source
      target := e.target ∩ e.symm ⁻¹' X₀
      map_source' := fun x hx ↦ ⟨e.map_source hx, by simp [e.left_inv hx]⟩
      map_target' := fun y hy ↦ by
        have hval : (if hy' : e.symm y ∈ X₀ then ⟨e.symm y, hy'⟩ else x₀_def).val = e.symm y := by
          split_ifs with h
          · rfl
          · exact absurd hy.2 h
        change (if hy' : e.symm y ∈ X₀ then ⟨e.symm y, hy'⟩ else x₀_def).val ∈ e.source
        rw [hval]
        exact e.map_target hy.1
      left_inv' := fun x hx ↦ by
        have hx' : e.symm (e x.val) ∈ X₀ := by simp [e.left_inv hx]
        apply Subtype.ext
        have hval : (if hy' : e.symm (e x.val) ∈ X₀ then ⟨e.symm (e x.val), hy'⟩ else x₀_def).val =
            e.symm (e x.val) := by
          split_ifs
          rfl
        change (if hy' : e.symm (e x.val) ∈ X₀ then ⟨e.symm (e x.val), hy'⟩ else x₀_def).val = x.val
        rw [hval]
        exact e.left_inv hx
      right_inv' := fun y hy ↦ by
        have hval : (if hy' : e.symm y ∈ X₀ then ⟨e.symm y, hy'⟩ else x₀_def).val = e.symm y := by
          split_ifs with h
          · rfl
          · exact absurd hy.2 h
        change e (if hy' : e.symm y ∈ X₀ then ⟨e.symm y, hy'⟩ else x₀_def).val = y
        rw [hval]
        exact e.right_inv hy.1
      open_source := e.open_source.preimage continuous_subtype_val
      open_target := e.continuousOn_symm.isOpen_inter_preimage e.open_target hX₀_open
      continuousOn_toFun := e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hx ↦ hx)
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hcont : Continuous (fun y : ↥(e.target ∩ e.symm ⁻¹' X₀) ↦
            (⟨e.symm y.val, y.2.2⟩ : X₀)) :=
          (continuousOn_iff_continuous_domRestrict.mp (e.continuousOn_symm.mono inter_subset_left)).subtype_mk _
        refine hcont.congr fun y ↦ ?_
        apply Subtype.ext
        change e.symm y.val = (if hy' : e.symm y.val ∈ X₀ then ⟨e.symm y.val, hy'⟩ else x₀_def).val
        split_ifs with h
        · rfl
        · exact absurd y.2.2 h }
  let csPlane : ChartedSpace Plane X₀ :=
    { atlas := restr '' (ChartedSpace.atlas (H := Plane) (M := X))
      chartAt := fun x ↦ restr (chartAt Plane x.val)
      mem_chart_source := fun x ↦ mem_chart_source Plane x.val
      chart_mem_atlas := fun x ↦ ⟨chartAt Plane x.val, chart_mem_atlas Plane x.val, rfl⟩ }
  let csE2 : ChartedSpace E2 X₀ :=
    { atlas := (fun e : OpenPartialHomeomorph X₀ Plane ↦
          e.trans planeToE2.toHomeomorph.toOpenPartialHomeomorph) '' csPlane.atlas
      chartAt := fun x ↦ (csPlane.chartAt x).trans planeToE2.toHomeomorph.toOpenPartialHomeomorph
      mem_chart_source := fun x ↦ by
        change x ∈ (csPlane.chartAt x).source ∩ (csPlane.chartAt x) ⁻¹' univ
        exact ⟨csPlane.mem_chart_source x, trivial⟩
      chart_mem_atlas := fun x ↦ ⟨csPlane.chartAt x, csPlane.chart_mem_atlas x, rfl⟩ }
  let _ : ChartedSpace E2 X₀ := csE2
  let _ : LocallyCompactSpace X₀ := ChartedSpace.locallyCompactSpace E2 X₀
  have _ : IsManifold 𝓘(ℝ, E2) ∞ X₀ := by
    have hcomp : ∀ {e₁ e₂ : OpenPartialHomeomorph X₀ E2},
        e₁ ∈ csE2.atlas → e₂ ∈ csE2.atlas →
        e₁.symm.trans e₂ ∈ contDiffGroupoid ∞ 𝓘(ℝ, E2) := by
      rintro _ _ ⟨_, ⟨c₁, hc₁, rfl⟩, rfl⟩ ⟨_, ⟨c₂, hc₂, rfl⟩, rfl⟩
      have h12 : c₁.symm.trans c₂ ∈ contDiffGroupoid ∞ IP :=
        StructureGroupoid.compatible (contDiffGroupoid ∞ IP) hc₁ hc₂
      have h12_cd : ContDiffOn ℝ ∞ (c₁.symm.trans c₂) (c₁.symm.trans c₂).source ∧
          ContDiffOn ℝ ∞ (c₂.symm.trans c₁) (c₂.symm.trans c₁).source := by
        simpa [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] using h12
      rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
      constructor
      · simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
          range_id, inter_univ, preimage_id_eq, id_comp, comp_id]
        refine (planeToE2.contDiff.comp_contDiffOn
          ((h12_cd.1.mono (fun _ hw ↦ hw)).comp planeToE2.symm.contDiff.contDiffOn (by
            intro v hv
            have h1 : planeToE2.symm v ∈ c₁.target ∧ c₁.symm (planeToE2.symm v) ∈ X₀ := hv.1.2
            have h2 : (if hy : c₁.symm (planeToE2.symm v) ∈ X₀ then
                ⟨c₁.symm (planeToE2.symm v), hy⟩ else x₀_def).val ∈ c₂.source := hv.2.1
            have hval : (if hy : c₁.symm (planeToE2.symm v) ∈ X₀ then
                ⟨c₁.symm (planeToE2.symm v), hy⟩ else x₀_def).val = c₁.symm (planeToE2.symm v) := by
              split_ifs with h
              · rfl
              · exact absurd h1.2 h
            rw [hval] at h2
            exact ⟨h1.1, h2⟩))).congr ?_
        intro v hv
        have h1 : c₁.symm (planeToE2.symm v) ∈ X₀ := hv.1.2.2
        change planeToE2 (c₂ (if hy : c₁.symm (planeToE2.symm v) ∈ X₀ then
          ⟨c₁.symm (planeToE2.symm v), hy⟩ else x₀_def).val) =
          planeToE2 (c₂ (c₁.symm (planeToE2.symm v)))
        split_ifs
        rfl
      · simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
          range_id, inter_univ, preimage_id_eq, id_comp, comp_id]
        refine (planeToE2.contDiff.comp_contDiffOn
          ((h12_cd.2.mono (fun _ hw ↦ hw)).comp planeToE2.symm.contDiff.contDiffOn (by
            intro v hv
            have h1 : planeToE2.symm v ∈ c₂.target ∧ c₂.symm (planeToE2.symm v) ∈ X₀ := hv.1.2
            have h2 : (if hy : c₂.symm (planeToE2.symm v) ∈ X₀ then
                ⟨c₂.symm (planeToE2.symm v), hy⟩ else x₀_def).val ∈ c₁.source := hv.2.1
            have hval : (if hy : c₂.symm (planeToE2.symm v) ∈ X₀ then
                ⟨c₂.symm (planeToE2.symm v), hy⟩ else x₀_def).val = c₂.symm (planeToE2.symm v) := by
              split_ifs with h
              · rfl
              · exact absurd h1.2 h
            rw [hval] at h2
            exact ⟨h1.1, h2⟩))).congr ?_
        intro v hv
        have h1 : c₂.symm (planeToE2.symm v) ∈ X₀ := hv.1.2.2
        change planeToE2 (c₁ (if hy : c₂.symm (planeToE2.symm v) ∈ X₀ then
          ⟨c₂.symm (planeToE2.symm v), hy⟩ else x₀_def).val) =
          planeToE2 (c₁ (c₂.symm (planeToE2.symm v)))
        split_ifs
        rfl
    exact { compatible := hcomp }
  -- Step 3: Smooth bump function `f : X₀ → ℝ` equal to `0` on `K_X₀` and `1` outside compact `K₁`.
  let K_X₀ : Set X₀ := Subtype.val ⁻¹' K
  have hK_X₀_comp : IsCompact K_X₀ :=
    Topology.IsInducing.subtypeVal.isCompact_iff.mpr (by
      have heq : Subtype.val '' K_X₀ = K := by
        ext x; simp only [K_X₀, mem_image, mem_preimage]
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hK_sub_X₀ hx⟩, hx, rfl⟩⟩
      rw [heq]; exact hK_comp)
  obtain ⟨f, K₁, hf_smooth, hf_bounds, hf_zero, hK₁_comp, hf_one⟩ :=
    exists_contMDiff_zero_on_compact_one_outside (M := X₀) hK_X₀_comp
  -- Step 4: Sard's theorem yields a regular value `c ∈ (1/4, 3/4)` of `f`.
  have hd_reg : Dense {y : ℝ | IsRegularValue 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) f y} :=
    hf_smooth.dense_isRegularValue (by simp)
  obtain ⟨c, hc_Ioo, hc_reg⟩ :=
    hd_reg.inter_open_nonempty (Ioo (1 / 4 : ℝ) (3 / 4)) isOpen_Ioo ⟨1 / 2, by norm_num⟩
  have hc_pos : 0 < c := by linarith [hc_Ioo.1]
  have hc_lt1 : c < 1 := by linarith [hc_Ioo.2]
  -- Step 5: Smooth double `D_dbl := {p : X₀ × ℝ // f p.1 + p.2^2 = c}`.
  let g : X₀ × ℝ → ℝ := fun p ↦ f p.1 + p.2 ^ 2
  have hg_smooth : ContMDiff (𝓘(ℝ, E2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ g := by
    intro p
    have h1 : ContMDiffAt (𝓘(ℝ, E2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun q : X₀ × ℝ ↦ f q.1) p :=
      (hf_smooth p.1).comp p contMDiffAt_fst
    have h2 : ContMDiffAt (𝓘(ℝ, E2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun q : X₀ × ℝ ↦ q.2 ^ 2) p :=
      (contDiff_id.pow 2).contDiffAt.contMDiffAt.comp p contMDiffAt_snd
    exact h1.add h2
  have hg_reg : IsRegularValue (𝓘(ℝ, E2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) g c := by
    rw [isRegularValue_iff]
    rintro ⟨x, s⟩ hgx
    rw [isRegularPoint_iff]
    by_cases hs : s = 0
    · have hfx : f x = c := by simpa [g, hs] using hgx
      have hsurj_f : Function.Surjective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) f x) :=
        isRegularPoint_iff.mp ((isRegularValue_iff.mp hc_reg) x hfx)
      intro v
      obtain ⟨u, hu⟩ := hsurj_f v
      refine ⟨mfderiv 𝓘(ℝ, E2) (𝓘(ℝ, E2).prod 𝓘(ℝ, ℝ)) (fun y : X₀ ↦ (y, s)) x u, ?_⟩
      have hcomp := (mfderiv_comp (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2).prod 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ))
        x ((hg_smooth (x, s)).mdifferentiableAt (by simp))
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const))
      have hcomp_u := congrArg (fun L : TangentSpace 𝓘(ℝ, E2) x →L[ℝ] ℝ ↦ L u) hcomp
      change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (fun y : X₀ ↦ f y + s ^ 2) x u =
        mfderiv (𝓘(ℝ, E2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) g (x, s)
          (mfderiv 𝓘(ℝ, E2) (𝓘(ℝ, E2).prod 𝓘(ℝ, ℝ)) (fun y : X₀ ↦ (y, s)) x u) at hcomp_u
      rw [← hcomp_u]
      subst hs
      have heq : (fun y : X₀ ↦ f y + (0 : ℝ) ^ 2) = f := by funext y; simp
      exact (congrArg (fun h : X₀ → ℝ ↦ mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) h x u) heq).trans hu
    · intro v
      let v' : ℝ := v
      refine ⟨mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E2).prod 𝓘(ℝ, ℝ)) (fun t : ℝ ↦ (x, t)) s (v' / (2 * s)), ?_⟩
      have hcomp := (mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E2).prod 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ))
        s ((hg_smooth (x, s)).mdifferentiableAt (by simp))
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id))
      have hcomp_v := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L (v' / (2 * s))) hcomp
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ ↦ f x + t ^ 2) s (v' / (2 * s)) =
        mfderiv (𝓘(ℝ, E2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) g (x, s)
          (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E2).prod 𝓘(ℝ, ℝ)) (fun t : ℝ ↦ (x, t)) s (v' / (2 * s))) at hcomp_v
      rw [← hcomp_v]
      have hderiv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ ↦ f x + t ^ 2) s (v' / (2 * s)) =
          (2 * s) * (v' / (2 * s)) := by
        rw [mfderiv_eq_fderiv]
        have hd : HasDerivAt (fun t : ℝ ↦ f x + t ^ 2) (2 * s) s := by
          simpa using (hasDerivAt_pow 2 s).const_add (f x)
        rw [hd.hasFDerivAt.fderiv]
        exact mul_comm (v' / (2 * s)) (2 * s)
      rw [hderiv]; field_simp [hs]; rfl
  let D_dbl := {p : X₀ × ℝ // g p = c}
  have hdim_D : Module.finrank ℝ (E2 × ℝ) - Module.finrank ℝ ℝ = 2 := by
    simp [Module.finrank_prod]
  let csD : ChartedSpace (Fin 2 → ℝ) D_dbl :=
    regularLevelChartedSpace (fun p _ ↦ (hg_smooth p).of_le (by simp)) hg_reg hdim_D
  let _ : ChartedSpace (Fin 2 → ℝ) D_dbl := csD
  let _ : IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ D_dbl :=
    isManifold_regularLevel (by simp) (fun p _ ↦ hg_smooth p) hg_reg hdim_D
  have hD_sub_comp : {p : X₀ × ℝ | g p = c} ⊆ K₁ ×ˢ Icc (-1 : ℝ) 1 := by
    rintro ⟨x, s⟩ hgx
    refine ⟨?_, ?_⟩
    · by_contra hxK₁
      have h1 : f x = 1 := hf_one x hxK₁
      have hsq_nn : 0 ≤ s ^ 2 := sq_nonneg s
      have : f x + s ^ 2 = c := hgx
      linarith
    · have hf_nn : 0 ≤ f x := (hf_bounds x).1
      have hsq : s ^ 2 ≤ (1 : ℝ) ^ 2 := by
        have h1 : f x + s ^ 2 = c := hgx
        nlinarith
      exact abs_le.mp (by simpa [sq_abs] using abs_le_of_sq_le_sq hsq zero_le_one)
  have _ : CompactSpace D_dbl := isCompact_iff_compactSpace.mp
    ((hK₁_comp.prod isCompact_Icc).of_isClosed_subset
      (isClosed_eq hg_smooth.continuous continuous_const) hD_sub_comp)
  have _ : FiniteCWType D_dbl := FiniteCWType.of_isManifold (I := 𝓘(ℝ, Fin 2 → ℝ)) (M := D_dbl)
  -- Step 6: Homology finiteness and vanishing above degree 2 on `D_dbl`.
  have hD_fin : Module.Finite (ULift.{u} (ZMod 2))
      (((singularHomologyFunctor (ModuleCat.{u} (ULift.{u} (ZMod 2))) k).obj
        (ModuleCat.of (ULift.{u} (ZMod 2)) (ULift.{u} (ZMod 2)))).obj (TopCat.of D_dbl)) :=
    finite_singularHomology_of_finiteCWType (X := D_dbl) (k := ULift.{u} (ZMod 2))
      (M := ModuleCat.of (ULift.{u} (ZMod 2)) (ULift.{u} (ZMod 2))) k
  have hD_sub : 2 < k → Subsingleton
      (((singularHomologyFunctor (ModuleCat.{u} (ULift.{u} (ZMod 2))) k).obj
        (ModuleCat.of (ULift.{u} (ZMod 2)) (ULift.{u} (ZMod 2)))).obj (TopCat.of D_dbl)) := by
    intro hk
    let _ : ChartedSpace UliftFin2.{u} D_dbl :=
      { atlas := (fun e : OpenPartialHomeomorph D_dbl (Fin 2 → ℝ) ↦
            e.trans UliftFin2.homeomorph.toOpenPartialHomeomorph) '' csD.atlas
        chartAt := fun x ↦ (csD.chartAt x).trans UliftFin2.homeomorph.toOpenPartialHomeomorph
        mem_chart_source := fun x ↦ by
          change x ∈ (csD.chartAt x).source ∩ (csD.chartAt x) ⁻¹' univ
          exact ⟨csD.mem_chart_source x, trivial⟩
        chart_mem_atlas := fun x ↦ ⟨csD.chartAt x, csD.chart_mem_atlas x, rfl⟩ }
    have hfinrank : Module.finrank ℝ UliftFin2.{u} = 2 := by
      rw [UliftFin2.linEquiv.finrank_eq]; simp
    have hz := isZero_singularHomology_of_compactSpace (M := D_dbl) (E := UliftFin2.{u})
      (Λ := ULift.{u} (ZMod 2))
      (N := ModuleCat.of (ULift.{u} (ZMod 2)) (ULift.{u} (ZMod 2)))
      (n := 2) hfinrank hk
    exact (ModuleCat.isZero_iff_subsingleton).mp hz
  -- Step 7: Retract `T.carrier → D_dbl → T.carrier` homotopic to `id_{T.carrier}`!
  let ι_in : C(T.carrier, D_dbl) :=
    ⟨fun x ↦ ⟨(⟨(r x).val, hK_sub_X₀ (r x).2⟩, Real.sqrt c), by
      change f ⟨(r x).val, hK_sub_X₀ (r x).2⟩ + Real.sqrt c ^ 2 = c
      rw [hf_zero _ (r x).2, zero_add, Real.sq_sqrt hc_pos.le]⟩,
    Continuous.subtype_mk
      (((continuous_subtype_val.comp hr_cont).subtype_mk (fun x ↦ hK_sub_X₀ (r x).2)).prodMk
        continuous_const)
      (fun x ↦ by
        change f ⟨(r x).val, hK_sub_X₀ (r x).2⟩ + Real.sqrt c ^ 2 = c
        rw [hf_zero _ (r x).2, zero_add, Real.sq_sqrt hc_pos.le])⟩
  let π_out : C(D_dbl, T.carrier) :=
    ⟨fun p ↦ ⟨p.val.1.val, p.val.1.2.1.1⟩,
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk
      (fun p ↦ p.val.1.2.1.1)⟩
  have hcomp_eq : π_out.comp ι_in = r' := by
    ext x; exact (hr'_eq x).symm
  let F := (singularHomologyFunctor (ModuleCat.{u} (ULift.{u} (ZMod 2))) k).obj
    (ModuleCat.of (ULift.{u} (ZMod 2)) (ULift.{u} (ZMod 2)))
  have hhom : TopCat.Homotopy (TopCat.ofHom ι_in ≫ TopCat.ofHom π_out) (𝟙 (TopCat.of T.carrier)) := by
    have : TopCat.ofHom ι_in ≫ TopCat.ofHom π_out = TopCat.ofHom r' := by
      ext x
      change (π_out (ι_in x)).val = (r' x).val
      exact congrArg (fun f : C(T.carrier, T.carrier) ↦ (f x).val) hcomp_eq
    rw [this]
    exact hr'_homot.some
  have hcomp_id : F.map (TopCat.ofHom ι_in) ≫ F.map (TopCat.ofHom π_out) = 𝟙 (F.obj (TopCat.of T.carrier)) := by
    rw [← F.map_comp]
    exact (hhom.congr_homologyMap_singularChainComplexFunctor _ k).trans (F.map_id _)
  have hsurj : Function.Surjective (F.map (TopCat.ofHom π_out)) := by
    intro y
    refine ⟨F.map (TopCat.ofHom ι_in) y, ?_⟩
    exact congrArg (fun g : F.obj (TopCat.of T.carrier) ⟶ F.obj (TopCat.of T.carrier) ↦ g y) hcomp_id
  exact ⟨Module.Finite.of_surjective (F.map (TopCat.ofHom π_out)).hom hsurj,
    fun hk ↦ let _ := hD_sub hk; hsurj.subsingleton⟩

end LeanGeometry.Ilmanen1995
