module

public import LeanGeometry.Ilmanen1995.StrictMaterialInward
public import LeanGeometry.Ilmanen1995.PhysicalBoundaryGraphSwitchLocal
public import LeanGeometry.Ilmanen1995.PhysicalBoundaryParameter
public import LeanGeometry.Ilmanen1995.PiecewiseLongitudinalPolygon
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Order.IntermediateValue

/-! # The physical affine phase at a constant-direction collar corner -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Filter Function Metric Set Topology

local notation "S¹" => AddCircle (1 : ℝ)

private theorem coeAddCircle_injOn_centeredIcc {x δ : ℝ} (hδ : δ < 1/2) :
    InjOn (fun t : ℝ ↦ (t : S¹)) (Icc (x-δ) (x+δ)) := by
  have hI : Icc (x-δ) (x+δ) ⊆ Ico (x-δ) ((x-δ)+1) := by
    intro t ht
    exact ⟨ht.1, ht.2.trans_lt (by linarith)⟩
  exact fun _ ha _ hb he ↦ (AddCircle.coe_eq_coe_iff_of_mem_Ico (hI ha) (hI hb)).1 he

private theorem continuousOn_restrict_inverse {Y : Type*} [TopologicalSpace Y]
    {s : Set Y} {t : Set ℝ} [DecidablePred (· ∈ s)] (h : s ≃ₜ t) :
    ContinuousOn (fun y : Y ↦ if hy : y ∈ s then (h ⟨y,hy⟩).val else 0) s := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  convert continuous_subtype_val.comp h.continuous using 1
  funext y
  exact dite_eq_left y.property

variable {X : Type*} [TopologicalSpace X] {p : X → ℂ} {V : Set X}

/-- When the physical inward field is constant near a chosen boundary visit,
the phase of the entire nearby collar band is a strictly increasing
reparameterization of one affine scalar. The scalar annihilates the fixed
inward displacement, so the same readout applies to chords between nearby
phases without differentiating the two joined boundary traces. -/
public theorem PhysicalBoundaryGraph.exists_affine_phase_readout_of_const_inward
    (hp : Continuous p) (phase : S¹ ≃ₜ ↥Vᶜ) (d : ↥Vᶜ → ℂ) {x s : ℝ}
    (G : PhysicalBoundaryGraph p V (phase (x : S¹)).val)
    (hd : d =ᶠ[𝓝 (phase (x : S¹))] fun _ ↦ d (phase (x : S¹)))
    (hInward : IsStrictMaterialInward p V (phase (x : S¹)).val (d (phase (x : S¹))))
    (e : OpenPartialHomeomorph (S¹ × ℝ) ℂ) (depth : ℝ → ℝ)
    (hTrack : ∀ u ∈ e.source, e u = p (phase u.1).val + depth u.2 • d (phase u.1))
    (hx : ((x : S¹),s) ∈ e.source) {T : Set ℂ} (hT : IsOpen T) (hxT : e ((x : S¹),s) ∈ T) :
    ∃ (W : Set ℂ) (q : ℂ → ℝ) (L : ℂ →ᵃ[ℝ] ℝ) (k : ℝ → ℝ),
      IsOpen W ∧ e ((x : S¹),s) ∈ W ∧ W ⊆ T ∩ e.target ∧
      EqOn (fun y ↦ (q y : S¹)) (fun y ↦ (e.symm y).1) W ∧
      q ∘ (fun t : ℝ ↦ e ((t : S¹),s)) =ᶠ[𝓝 x] id ∧
      EqOn q (k ∘ L) W ∧ ContinuousOn k (L '' W) ∧ StrictMonoOn k (L '' W) ∧
      L.linear (d (phase (x : S¹))) = 0 := by
  classical
  let b := phase (x : S¹)
  let v := d b
  let z₀ := p b.val
  obtain ⟨a,η,ha,haG,hη,hMargin⟩ := G.exists_transverse_secant_of_strictMaterialInward hInward
  obtain ⟨H,_,hV,_⟩ := G.exists_regraph_at_vertical_on
    (a := (G.linear.symm v).1) (b := (G.linear.symm v).2) ha haG hη hMargin
  have hv : H.linear (0,1) = v := hV.trans (G.linear.apply_symm_apply _)
  obtain ⟨J,horiz,hJo,hJ0,_,hE,_,hRead,hRead0⟩ := H.exists_boundaryParameter b.property
  let ℓ : ℂ →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp H.linear.symm.toContinuousLinearMap
  have hℓv : ℓ v = 0 := by
    change (H.linear.symm v).1 = 0
    rw [← hv,H.linear.symm_apply_apply]
  let u (t : ℝ) := ℓ (p (phase (t : S¹)).val - z₀)
  have hU : Continuous u :=
    ℓ.continuous.comp (((hp.comp continuous_subtype_val).comp
      (phase.continuous.comp (AddCircle.continuous_mk' (1 : ℝ)))).sub continuous_const)
  have hAt (t : J) : ℓ (p (horiz t).val-z₀) = t.val := by
    rw [hRead t,show p b.val = z₀ from rfl,add_sub_cancel_left]
    change (H.linear.symm (H.linear (t.val,H.height t.val))).1 = _
    rw [H.linear.symm_apply_apply]
  have hNear : ∀ᶠ t : ℝ in 𝓝 x, phase (t : S¹) ∈ range horiz ∧ d (phase (t : S¹)) = v ∧
      ((t : S¹), s) ∈ e.source := by
    have hBase : Continuous (fun t : ℝ ↦ phase (t : S¹)) :=
      phase.continuous.comp (AddCircle.continuous_mk' (1 : ℝ))
    have hX : b ∈ range horiz := ⟨⟨0,hJ0⟩,hRead0 _ rfl⟩
    have hNearChart : ∀ᶠ t : ℝ in 𝓝 x, phase (t : S¹) ∈ range horiz :=
      hBase.continuousAt.preimage_mem_nhds (hE.isOpen_range.mem_nhds hX)
    have hNearConst : ∀ᶠ t : ℝ in 𝓝 x, d (phase (t : S¹)) = v :=
      hBase.continuousAt.eventually hd
    refine hNearChart.and (hNearConst.and ?_)
    exact ((AddCircle.continuous_mk' (1 : ℝ)).prodMk continuous_const).continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds hx)
  obtain ⟨δ₀,hδ₀,hδNear⟩ := Metric.mem_nhds_iff.mp hNear
  let δ := min δ₀ (1/2) / 2
  let I := Icc (x-δ) (x+δ)
  let J₀ := Ioo (x-δ) (x+δ)
  have hδ : 0 < δ := half_pos (lt_min hδ₀ (by norm_num))
  have hδSmall : δ < min δ₀ (1/2) := half_lt_self (lt_min hδ₀ (by norm_num))
  have hI : I ⊆ ball x δ₀ := by
    intro t ht
    rw [mem_ball,Real.dist_eq,abs_lt]
    have hSmall := hδSmall.trans_le (min_le_left _ _)
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hIinj : InjOn (fun t : ℝ ↦ (t : S¹)) I :=
    coeAddCircle_injOn_centeredIcc (hδSmall.trans_le (min_le_right _ _))
  have hUinj : InjOn u I := by
    intro a ha b' hb' he
    obtain ⟨r,hr⟩ := (hδNear (hI ha)).1
    obtain ⟨t,ht⟩ := (hδNear (hI hb')).1
    have hra : u a = r.val := by
      change ℓ (p (phase (a : S¹)).val-z₀) = r.val
      rw [← hr]
      exact hAt r
    have htb : u b' = t.val := by
      change ℓ (p (phase (b' : S¹)).val-z₀) = t.val
      rw [← ht]
      exact hAt t
    have hrt : r = t := Subtype.ext (hra.symm.trans (he.trans htb))
    exact hIinj ha hb' (phase.injective (hr.symm.trans (hrt ▸ ht)))
  have hxJ : x ∈ J₀ := by change x-δ < x ∧ x < x+δ; constructor <;> linarith
  have hIntervals : x-δ ≤ x+δ := by linarith
  obtain ⟨σ,hσ,hm⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ StrictMonoOn (fun t ↦ σ*u t) I := by
    rcases hU.continuousOn.strictMonoOn_of_injOn_Icc' hIntervals hUinj with h | h
    · exact ⟨1,Or.inl rfl,by simpa only [one_mul] using h⟩
    · refine ⟨-1,Or.inr rfl,?_⟩
      intro a ha b hb hab
      simpa only [neg_mul,one_mul] using neg_lt_neg (h ha hb hab)
  let L : ℂ →ᵃ[ℝ] ℝ :=
    { toFun := fun z ↦ σ * ℓ (z-z₀)
      linear := σ • ℓ.toLinearMap
      map_vadd' := by
        intro z w
        simp only [vadd_eq_add,LinearMap.smul_apply,smul_eq_mul,ContinuousLinearMap.coe_coe]
        rw [add_sub_assoc,map_add,mul_add] }
  have hLv : L.linear v = 0 := by
    change σ * ℓ v = 0
    rw [hℓv,mul_zero]
  let f (t : I) := σ*u t.val
  have hf : IsClosedEmbedding f := by
    let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
    exact (continuous_const.mul (hU.comp continuous_subtype_val)).isClosedEmbedding hm.injOn.injective
  let E := hf.isEmbedding.toHomeomorph
  let k (w : ℝ) := if hw : w ∈ range f then (E.symm ⟨w,hw⟩).val else 0
  have hKInv (t : I) : k (f t) = t.val := by
    dsimp only [k]
    rw [dite_eq_left (mem_range_self t)]
    exact congrArg Subtype.val (E.symm_apply_apply t)
  have hKC : ContinuousOn k (range f) :=
    continuousOn_restrict_inverse E.symm
  have hKM : StrictMonoOn k (range f) := by
    rintro _ ⟨t,rfl⟩ _ ⟨w,rfl⟩ hlt
    rw [hKInv,hKInv]
    exact (hm.lt_iff_lt t.property w.property).mp hlt
  let coeI (t : I) : S¹ := (t.val : S¹)
  have hE₀ : IsClosedEmbedding coeI := by
    let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
    exact ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val).isClosedEmbedding hIinj.injective
  let C₀ := hE₀.isEmbedding.toHomeomorph
  let q₀ (θ : S¹) := if hθ : θ ∈ range coeI then (C₀.symm ⟨θ,hθ⟩).val else 0
  have hQInv (t : I) : q₀ (coeI t) = t.val := by
    dsimp only [q₀]
    rw [dite_eq_left (mem_range_self t)]
    exact congrArg Subtype.val (C₀.symm_apply_apply t)
  let A : Set S¹ := (fun t : ℝ ↦ (t : S¹)) '' J₀
  have hA : IsOpen A := (QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (1 : ℝ))) _ isOpen_Ioo
  let W := T ∩ (e.target ∩ (e.symm ⁻¹' (Prod.fst ⁻¹' A)))
  have hW : IsOpen W := hT.inter (e.isOpen_inter_preimage_symm (hA.preimage continuous_fst))
  have hxW : e ((x : S¹),s) ∈ W := by
    refine ⟨hxT,e.map_source hx,?_⟩
    change (e.symm (e ((x : S¹),s))).1 ∈ A
    rw [e.left_inv hx]
    exact ⟨x,hxJ,rfl⟩
  let q (z : ℂ) := q₀ (e.symm z).1
  have hReadW (z : ℂ) (hz : z ∈ W) :
      ∃ t : I, coeI t = (e.symm z).1 ∧ q z = t.val ∧ L z = f t := by
    have hzA : (e.symm z).1 ∈ A := hz.2.2
    obtain ⟨t,ht,he⟩ := hzA
    let t' : I := ⟨t,Ioo_subset_Icc_self ht⟩
    have hCe : coeI t' = (e.symm z).1 := he
    have hEq : z = p (phase (t : S¹)).val + depth (e.symm z).2 • v := by
      calc
        z = e (e.symm z) := (e.right_inv hz.2.1).symm
        _ = _ := by rw [hTrack _ (e.map_target hz.2.1), ← he, (hδNear (hI t'.property)).2.1]
    have hQ : q z = t := by
      change q₀ (e.symm z).1 = t
      rw [← he]
      exact hQInv t'
    have hLv' : L z = f t' := by
      change σ * ℓ (z-z₀) = σ * ℓ (p (phase (t : S¹)).val-z₀)
      rw [hEq,add_comm,add_sub_assoc,map_add,map_smul,hℓv,smul_zero,zero_add]
    exact ⟨t',hCe,hQ,hLv'⟩
  have hLRange : L '' W ⊆ range f := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨t,_,_,he⟩ := hReadW z hz
    exact ⟨t,he.symm⟩
  refine ⟨W,q,L,k,hW,hxW,fun _ hz ↦ ⟨hz.1,hz.2.1⟩,?_,?_,?_,
    hKC.mono hLRange,hKM.mono hLRange,hLv⟩
  · intro z hz
    obtain ⟨t,he,hq,_⟩ := hReadW z hz
    simpa only [hq] using he
  · filter_upwards [isOpen_Ioo.mem_nhds hxJ] with t ht
    let t' : I := ⟨t,Ioo_subset_Icc_self ht⟩
    have htE := (hδNear (hI t'.property)).2.2
    change q₀ (e.symm (e ((t : S¹),s))).1 = t
    rw [e.left_inv htE]
    exact hQInv t'
  · intro z hz
    obtain ⟨t,_,hq,hL⟩ := hReadW z hz
    change q z = k (L z)
    rw [hq,hL,hKInv]

/-- Actual short chords on a positive-depth rail preserve their two
original phase endpoints and run strictly monotonically through the
whole intervening interval, including chords straddling a corner. -/
public theorem PhysicalBoundaryGraph.exists_ordered_collar_chords_of_const_inward
    (hp : Continuous p) (phase : S¹ ≃ₜ ↥Vᶜ) (d : ↥Vᶜ → ℂ) {x s : ℝ}
    (G : PhysicalBoundaryGraph p V (phase (x : S¹)).val)
    (hd : d =ᶠ[𝓝 (phase (x : S¹))] fun _ ↦ d (phase (x : S¹)))
    (hInward : IsStrictMaterialInward p V (phase (x : S¹)).val (d (phase (x : S¹))))
    (e : OpenPartialHomeomorph (S¹ × ℝ) ℂ) (depth : ℝ → ℝ)
    (hTrack : ∀ u ∈ e.source, e u = p (phase u.1).val + depth u.2 • d (phase u.1))
    (hRail : ∀ θ : S¹, (θ,s) ∈ e.source) {T : Set ℂ} (hT : IsOpen T) (hxT : e ((x : S¹),s) ∈ T) :
    let γ (t : ℝ) := e ((t : S¹),s)
    ∃ δ > 0, ∀ a ∈ ball x δ, ∀ b ∈ ball x δ, a < b →
      let l := lineMap (γ a) (γ b)
      ∃ q : ℂ → ℝ, MapsTo l (Icc (0 : ℝ) 1) (T ∩ e.target) ∧
        EqOn (fun t ↦ (q (l t) : S¹)) (fun t ↦ (e.symm (l t)).1) (Icc (0 : ℝ) 1) ∧
        StrictMonoOn (q ∘ l) (Icc (0 : ℝ) 1) ∧ q (γ a) = a ∧ q (γ b) = b ∧
        (q ∘ l) '' Icc (0 : ℝ) 1 = Icc a b := by
  intro γ
  have hγ : Continuous γ := e.continuousOn.comp_continuous
    ((AddCircle.continuous_mk' (1 : ℝ)).prodMk continuous_const) (fun t ↦ hRail (t : S¹))
  obtain ⟨W,q,L,k,hW,hAt,hWT,hPhase,hCore,hAff,hK,hM,_⟩ :=
    G.exists_affine_phase_readout_of_const_inward hp phase d hd hInward e depth hTrack (hRail _) hT hxT
  obtain ⟨δ,hδ,hChord⟩ :=
    exists_longitudinal_chord_neighborhood_of_affine_readout hγ hW hAt hCore L k hAff hK hM
  refine ⟨δ,hδ,fun a ha b hb hab ↦ ?_⟩
  intro l
  obtain ⟨hMap,hMono,ha',hb',hImage⟩ := hChord a ha b hb hab
  exact ⟨q,hMap.mono_right hWT,fun t ht ↦ hPhase (hMap ht),hMono,ha',hb',hImage⟩

end LeanGeometry.Ilmanen1995
