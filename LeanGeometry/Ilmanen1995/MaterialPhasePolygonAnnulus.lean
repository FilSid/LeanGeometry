module

public import LeanGeometry.Ilmanen1995.PiecewiseInnerPolygonAnnulus
public import LeanGeometry.Ilmanen1995.CollarOuterTrimAnnulus
public import LeanGeometry.Ilmanen1995.RegularBallPositivePolygon
import Mathlib.Tactic.FieldSimp

/-! # The literal material annulus from original visits to the phase polygon -/

namespace LeanGeometry.Ilmanen1995

open Function Set Topology Schoenflies
open scoped unitInterval

local notation "S¹" => AddCircle (1 : ℝ)
local notation "Q" => Schoenflies.Plane

private theorem depth_mem_Icc {L d : ℝ} (hL : 0 < L) (hd : d ∈ Icc 0 L) :
    d / L ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg hd.1 hL.le,(div_le_one₀ hL).mpr hd.2⟩

private theorem collar_signed_height_mem {g R : ℝ} (hg : g ∈ Ioo (-R) 0) (u : I) :
    (1-u.val)*g ∈ Ioo (-R) R := by
  have hh : (1-u.val)*g ∈ Icc g 0 := by
    have hs : 0 ≤ 1-u.val := sub_nonneg.mpr u.property.2
    have hs₁ : 1-u.val ≤ 1 := by linarith [u.property.1]
    exact ⟨by simpa only [one_mul] using mul_le_mul_of_nonpos_right hs₁ hg.2.le,
      mul_nonpos_of_nonneg_of_nonpos hs hg.2.le⟩
  exact ⟨hg.1.trans_le hh.1,hh.2.trans_lt (by linarith [hg.1,hg.2])⟩

/-- The trim annulus and the positive part of the same collar combine
into the literal variable-depth material annulus. The material core
is the retained polygonal side, and meets the combined annulus only
at the inner polygon ring. -/
public theorem exists_materialPhaseAnnulus_of_collarPolygon
    {X : Type*} [TopologicalSpace X] [T2Space X] {V : Set X}
    (p : X → Q) (hp : InjOn p V)
    (c : S¹ × I → X) (hc : IsClosedEmbedding c)
    (hPos : ∀ t (u : I), c (t,u) ∈ V ↔ 0 < u)
    (hZero : ∀ x ∉ V, ∃ t, c (t,0) = x)
    {a : I} (ha : 0 < a)
    (e : OpenPartialHomeomorph Q (S¹ × ℝ)) {R h : ℝ} {m : ℕ}
    (mesh : PiecewiseCollarPolygon e R h m)
    (hBand : (univ : Set S¹) ×ˢ Ioo (-R) R ⊆ e.target)
    (hTarget : e.target = (univ : Set S¹) ×ˢ Ioo (a.val-1) a.val)
    (hTrack : ∀ t (u : I), 0 < u → u < 1 →
      p (c (t,u)) = e.symm (t,a.val-u.val))
    (hRetained : p '' (V \ c '' ((univ : Set S¹) ×ˢ Iio a)) =
      closure (inside (range (fun t : S¹ ↦ e.symm (t,0))))) :
    let Core := (V \ c '' ((univ : Set S¹) ×ˢ Iio a)) ∩
      p ⁻¹' mesh.triangulation.space
    ∃ A : S¹ × I → X, IsClosedEmbedding A ∧
      (∀ t u, ∃ d : I, d.val = u.val*(a.val-mesh.height t) ∧ A (t,u) = c (t,d)) ∧
      (∀ t, A (t,0) = c (t,0)) ∧
      (∀ t, p (A (t,1)) = e.symm (t,mesh.height t)) ∧
      (∀ t, ∃ u : I, u.val = a.val/(a.val-mesh.height t) ∧ A (t,u) = c (t,a)) ∧
      p '' range (fun t : S¹ ↦ A (t,1)) = mesh.polygon.carrier ∧
      p '' Core = mesh.triangulation.space ∧
      Core ∩ range A = range (fun t : S¹ ↦ A (t,1)) ∧ Core ∪ range A = univ := by
  intro Core
  let S := c '' ((univ : Set S¹) ×ˢ Iio a)
  let T := V \ S
  let G := collarGraphInterpolation e mesh.height
  let D := mesh.triangulation.space
  have hR : 0 < R := by
    have h := mesh.height_mem (0 : S¹)
    linarith [h.1,h.2]
  have hDepth (t : S¹) : a.val < a.val - mesh.height t ∧ a.val - mesh.height t < 1 := by
    have hg := mesh.height_mem t
    have ht : (t,mesh.height t) ∈ e.target := hBand ⟨mem_univ t,hg.1,hg.2.trans hR⟩
    rw [hTarget] at ht
    exact ⟨by linarith [hg.2],by linarith [ht.2.1]⟩
  let L (t : S¹) : I := ⟨a.val-mesh.height t,
    a.property.1.trans (hDepth t).1.le,(hDepth t).2.le⟩
  let A (z : S¹ × I) := c (z.1,inwardDepth (L z.1) z.2)
  have hL : Continuous L := (continuous_const.sub mesh.continuousHeight).subtype_mk _
  have hA : IsClosedEmbedding A := by
    let j (z : S¹ × I) := (z.1,inwardDepth (L z.1) z.2)
    have hcj : Continuous j := continuous_fst.prodMk
      (((continuous_subtype_val.comp (hL.comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
    have hj : Injective j := by
      rintro ⟨t,u⟩ ⟨s,w⟩ he
      have ht : t = s := congrArg Prod.fst he
      subst s
      have hEq : (L t).val*u.val = (L t).val*w.val :=
        congrArg (fun z : S¹ × I ↦ z.2.val) he
      have hLpos : 0 < (L t).val := (show 0 < a.val from ha).trans (hDepth t).1
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel₀ hLpos.ne' hEq))
    exact (hc.continuous.comp hcj).isClosedEmbedding (hc.injective.comp hj)
  have hAZero (t : S¹) : A (t,0) = c (t,0) := by
    change c (t,inwardDepth (L t) 0) = _
    rw [inwardDepth_zero]
  have hAOne (t : S¹) : A (t,1) = c (t,L t) := by
    change c (t,inwardDepth (L t) 1) = _
    rw [inwardDepth_one]
  have hDepthIn (t : S¹) {d : I} (hd : d ≤ L t) : c (t,d) ∈ range A := by
    have hLpos : 0 < (L t).val := (show 0 < a.val from ha).trans (hDepth t).1
    let u : I := ⟨d.val/(L t).val,depth_mem_Icc hLpos ⟨d.property.1,hd⟩⟩
    have he : inwardDepth (L t) u = d := by
      apply Subtype.ext
      change (L t).val*(d.val/(L t).val) = d.val
      rw [mul_comm,div_mul_cancel₀ _ hLpos.ne']
    exact ⟨(t,u),congrArg (fun d ↦ c (t,d)) he⟩
  have hAnnulusBottom (t : S¹) : G (t,0) = e.symm (t,mesh.height t) := by
    change e.symm (t,(1-(0 : ℝ))*mesh.height t) = _
    rw [sub_zero,one_mul]
  have hProjectOne (t : S¹) : p (A (t,1)) = e.symm (t,mesh.height t) := by
    rw [hAOne,hTrack t (L t) (ha.trans (hDepth t).1) (hDepth t).2]
    change e.symm (t,a.val-(a.val-mesh.height t)) = _
    rw [sub_sub_cancel]
  have hAProjectRing : p '' range (fun t : S¹ ↦ A (t,1)) = mesh.polygon.carrier := by
    rw [← mesh.carrier]
    ext z
    constructor
    · rintro ⟨_,⟨t,rfl⟩,rfl⟩
      exact ⟨t,(hAnnulusBottom t).trans (hProjectOne t).symm⟩
    · rintro ⟨t,rfl⟩
      exact ⟨A (t,1),mem_range_self t,(hProjectOne t).trans (hAnnulusBottom t).symm⟩
  have hTrim (t : S¹) : ∃ u : I, u.val = a.val/(a.val-mesh.height t) ∧ A (t,u) = c (t,a) := by
    have hLpos : 0 < (L t).val := (show 0 < a.val from ha).trans (hDepth t).1
    let u : I := ⟨a.val/(L t).val,depth_mem_Icc hLpos ⟨a.property.1,(hDepth t).1.le⟩⟩
    refine ⟨u,rfl,congrArg (fun w ↦ c (t,w)) (Subtype.ext ?_)⟩
    change (L t).val*(a.val/(L t).val) = a.val
    rw [mul_comm,div_mul_cancel₀ _ hLpos.ne']
  have hBelow (t : S¹) {d : I} (hd : d < a) : c (t,d) ∈ S :=
    ⟨(t,d),⟨mem_univ _,hd⟩,rfl⟩
  have hAbove (t : S¹) {d : I} (hd : a ≤ d) : c (t,d) ∈ T := by
    refine ⟨(hPos _ _).mpr (ha.trans_le hd),?_⟩
    rintro ⟨⟨s,u⟩,hu,he⟩
    have hEq : u = d := congrArg Prod.snd (hc.injective he)
    exact (not_lt_of_ge hd) (hEq ▸ hu.2)
  have hElem (t : S¹) (u : I) :
      ∃ d : I, a ≤ d ∧ d ≤ L t ∧ p (c (t,d)) = G (t,u) := by
    let h' := (1-u.val)*mesh.height t
    have hs := collar_signed_height_mem (mesh.height_mem t) u
    have ht : (t,h') ∈ e.target := hBand ⟨mem_univ t,hs⟩
    rw [hTarget] at ht
    have hd0 : a.val ≤ a.val-h' := by
      dsimp [h']
      have hN := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr u.property.2) (mesh.height_mem t).2.le
      linarith
    have hd1 : a.val-h' < 1 := by linarith [ht.2.1]
    let d : I := ⟨a.val-h',a.property.1.trans hd0,hd1.le⟩
    have hdL : d ≤ L t := by
      change a.val-h' ≤ a.val-mesh.height t
      have hh : h' ≥ mesh.height t := by
        dsimp [h']
        simpa only [one_mul] using mul_le_mul_of_nonpos_right
          (show 1-u.val ≤ 1 by linarith [u.property.1]) (mesh.height_mem t).2.le
      linarith
    refine ⟨d,hd0,hdL,?_⟩
    rw [hTrack t d (ha.trans_le hd0) hd1]
    change e.symm (t,a.val-(a.val-h')) = e.symm (t,h')
    rw [sub_sub_cancel]
  have hProj (t : S¹) {d : I} (hd : a ≤ d) (hdL : d ≤ L t) :
      p (c (t,d)) ∈ range G := by
    have hDen : 0 < (L t).val-a.val := sub_pos.mpr (hDepth t).1
    let u : I := ⟨((L t).val-d.val)/((L t).val-a.val),
      div_nonneg (sub_nonneg.mpr hdL) hDen.le,
      (div_le_one₀ hDen).mpr (by linarith [show a.val ≤ d.val from hd])⟩
    have hd1 : d < 1 := hdL.trans_lt (hDepth t).2
    refine ⟨(t,u),?_⟩
    rw [hTrack t d (ha.trans_le hd) hd1]
    change e.symm (t,(1-((L t).val-d.val)/((L t).val-a.val))*mesh.height t) =
      e.symm (t,a.val-d.val)
    congr 2
    have hG : (L t).val-a.val = -mesh.height t := by
      change a.val-mesh.height t-a.val = _
      ring
    rw [← neg_eq_iff_eq_neg.mpr hG]
    field_simp [hDen.ne']
    ring
  have hTopo : D ∪ range G = p '' T := by
    change mesh.triangulation.space ∪ range G = p '' (V \ c '' _)
    rw [mesh.triangulation_space,hRetained]
    exact mesh.fill
  have hCoverCore : p '' Core = D := by
    apply subset_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact hx.2
    · intro z hz
      have hz' : z ∈ p '' T := hTopo ▸ Or.inl hz
      obtain ⟨x,hx,he⟩ := hz'
      refine ⟨x,⟨hx,?_⟩,he⟩
      change p x ∈ D
      rwa [he]
  refine ⟨A,hA,?_,hAZero,hProjectOne,hTrim,hAProjectRing,hCoverCore,?_,?_⟩
  · intro t u
    exact ⟨inwardDepth (L t) u,mul_comm _ _,rfl⟩
  · ext x
    constructor
    · rintro ⟨hx,⟨⟨t,u⟩,rfl⟩⟩
      let d := inwardDepth (L t) u
      have hd : a ≤ d := le_of_not_gt (fun h ↦ hx.1.2 (hBelow _ h))
      have hdL : d ≤ L t := mul_le_of_le_one_right (L t).property.1 u.property.2
      have hQ : p (A (t,u)) ∈ mesh.polygon.carrier := by
        have h := mesh.meet
        rw [← mesh.triangulation_space] at h
        exact h ▸ ⟨hx.2,hProj t hd hdL⟩
      obtain ⟨s,hs⟩ := mesh.carrier.symm ▸ hQ
      have he : p (A (t,u)) = p (A (s,1)) :=
        hs.symm.trans ((hAnnulusBottom s).trans (hProjectOne s).symm)
      have hv' : A (s,1) ∈ V := hAOne s ▸ (hAbove s (hDepth s).1.le).1
      exact ⟨s,(hp hx.1.1 hv' he).symm⟩
    · rintro ⟨t,rfl⟩
      have hV : A (t,1) ∈ T := hAOne t ▸ hAbove t (hDepth t).1.le
      have hQ : p (A (t,1)) ∈ mesh.polygon.carrier :=
        mesh.carrier ▸ ⟨t,(hAnnulusBottom t).trans (hProjectOne t).symm⟩
      have hD : p (A (t,1)) ∈ D := by
        have he := mesh.meet
        rw [← mesh.triangulation_space] at he
        exact (he.symm ▸ hQ).1
      exact ⟨⟨hV,hD⟩,mem_range_self (t,1)⟩
  · apply eq_univ_of_forall
    intro x
    obtain ⟨_,_,_,hOuter⟩ := collar_outer_annulus_meets_trim c hc ha
    have hx : x ∈ range (fun z : S¹ × I ↦ c (z.1,inwardDepth a z.2)) ∪ Sᶜ := hOuter ▸ mem_univ x
    rcases hx with ⟨⟨t,u⟩,rfl⟩ | hShallow
    · have hd : inwardDepth a u ≤ a := mul_le_of_le_one_right a.property.1 u.property.2
      exact Or.inr (hDepthIn t (hd.trans (hDepth t).1.le))
    · have hxV : x ∈ V := by
        by_contra hv'
        obtain ⟨t,ht⟩ := hZero x hv'
        exact hShallow (ht ▸ hBelow t ha)
      have hxT : x ∈ T := ⟨hxV,hShallow⟩
      have hz : p x ∈ D ∪ range G := hTopo.symm ▸ mem_image_of_mem _ hxT
      rcases hz with hD | ⟨⟨t,u⟩,hu⟩
      · exact Or.inl ⟨hxT,hD⟩
      · obtain ⟨d,hd,hdL,he⟩ := hElem t u
        exact Or.inr ((hp (hAbove t hd).1 hxV (he.trans hu)) ▸ hDepthIn t hdL)

namespace RegularBallCoordinateArrangement

variable {M : Type*} [TopologicalSpace M] [T2Space M] {U : Set M}
  (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U)

/-- A retained phase polygon gives a compact material core, homeomorphic
by the actual projection to its finite triangulated polygonal core.
A single variable-depth annulus joins that core to the original
cut-open visits, and the union covers the whole cut-open face. -/
public theorem HasParametrizedPhasePolygonsFrom.exists_material_annulus_core
    [CompactSpace (MaterialCutOpen (F.finalFace f))]
    (hA : IsOpen (F.finalFace f))
    {n m₀ m : ℕ} {γ : Fin n → ℝ → ℂ}
    {phase : S¹ ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace f))}
    (data : HasParametrizedPhasePolygonsFrom F f phase γ m₀) (hm : m₀ ≤ m) :
    let X := MaterialCutOpen (F.finalFace f)
    let V : Set X := {z | z.project.val ∈ F.finalFace f}
    let p (x : X) := complexToSchoenfliesPlane (F.chart f x.project.val)
    ∃ (a : I) (c : S¹ × I → X) (e : OpenPartialHomeomorph Q (S¹ × ℝ)) (R h : ℝ)
      (mesh : PiecewiseCollarPolygon e R h m) (A : S¹ × I → X),
      let Core := (V \ c '' ((univ : Set S¹) ×ˢ Iio a)) ∩ p ⁻¹' mesh.triangulation.space
      0 < a ∧ IsClosedEmbedding c ∧ IsClosedEmbedding A ∧ IsCompact Core ∧
        (∀ t u, ∃ d : I, d.val = u.val*(a.val-mesh.height t) ∧ A (t,u) = c (t,d)) ∧
        (∀ t, A (t,0) = (phase t).val) ∧
        (∀ t, p (A (t,1)) = e.symm (t,mesh.height t)) ∧
        (∀ t, ∃ u : I, u.val = a.val/(a.val-mesh.height t) ∧ A (t,u) = c (t,a)) ∧
        p '' range (fun t : S¹ ↦ A (t,1)) = mesh.polygon.carrier ∧
        Core ∩ range A = range (fun t : S¹ ↦ A (t,1)) ∧ Core ∪ range A = univ ∧
        ∃ E : Core ≃ₜ mesh.triangulation.space, ∀ x, (E x).val = p x.val := by
  unfold HasParametrizedPhasePolygonsFrom at data
  intro X V p
  let : T2Space X := MaterialCutOpen.t2Space
  obtain ⟨a,η,c,v,ha,_,_,hc,hZero,hp,hInj,hOpen,hPos,hMove,_,δ,R,h,e,_,_,_,_,
    hTarget,hBand,hSigned,hRetained,P,hP,hMeshes⟩ := data
  obtain ⟨mesh⟩ := hMeshes m hm
  have hZero' : ∀ x ∉ V, ∃ t, c (t,0) = x := by
    intro x hx
    have hxB : x ∈ MaterialCutOpen.boundary (F.finalFace f) := by
      change x.project.val ∈ frontier (F.finalFace f)
      rw [hA.frontier_eq]
      exact ⟨x.project.property,hx⟩
    obtain ⟨t,ht⟩ := phase.surjective ⟨x,hxB⟩
    exact ⟨t,(hZero t).trans (congrArg Subtype.val ht)⟩
  have hTrack (t : S¹) (u : I) (hu : 0 < u) (hu₁ : u < 1) :
      p (c (t,u)) = e.symm (t,a.val-u.val) := by
    have hT : (t,a.val-u.val) ∈ e.target := by
      rw [hTarget]
      exact ⟨mem_univ _,by linarith [show u.val < 1 from hu₁],
        by linarith [show 0 < u.val from hu]⟩
    have hMoved := hMove t u
    change p (c (t,u)) = _ at hMoved
    rw [hSigned _ hT,hMoved]
    simp only [sub_sub_cancel]
  obtain ⟨A,hAEmbed,hHeight,hOrigin,hOne,hTrim,hRing,hProjCore,hMeet,hCover⟩ :=
    exists_materialPhaseAnnulus_of_collarPolygon p hInj c hc hPos hZero' ha e mesh
      hBand hTarget hTrack hRetained
  let S := c '' ((univ : Set S¹) ×ˢ Iio a)
  let K := mesh.triangulation.space
  let C := (V \ S) ∩ p ⁻¹' K
  have hComplement : V \ S = Sᶜ := by
    apply subset_antisymm (sdiff_subset_compl _ _)
    intro x hx
    refine ⟨?_,hx⟩
    by_contra hn
    obtain ⟨t,rfl⟩ := hZero' x hn
    exact hx ⟨(t,0),⟨mem_univ _,ha⟩,rfl⟩
  have hK : IsClosed K := by
    change IsClosed mesh.triangulation.space
    rw [mesh.triangulation_space]
    exact isClosed_closure
  have hC : IsCompact C := ((hComplement ▸ hOpen.isClosed_compl : IsClosed (V \ S)).inter
    (hK.preimage hp)).isCompact
  let proj : C → K := fun x ↦ ⟨p x.val,x.property.2⟩
  have hCont : Continuous proj := (hp.comp continuous_subtype_val).subtype_mk _
  have hIn : Injective proj := by
    intro x y he
    exact Subtype.ext (hInj x.property.1.1 y.property.1.1 (congrArg Subtype.val he))
  have hSurj : Surjective proj := by
    intro z
    have hz : z.val ∈ p '' C := hProjCore.symm ▸ z.property
    obtain ⟨x,hx,h⟩ := hz
    exact ⟨⟨x,hx⟩,Subtype.ext h⟩
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let E := (Equiv.ofBijective proj ⟨hIn,hSurj⟩).toHomeomorphOfContinuousClosed
    hCont hCont.isClosedMap
  exact ⟨a,c,e,R,h,mesh,A,ha,hc,hAEmbed,hC,hHeight,
    fun t ↦ (hOrigin t).trans (hZero t),hOne,hTrim,hRing,hMeet,hCover,E,fun _ ↦ rfl⟩

end RegularBallCoordinateArrangement

end LeanGeometry.Ilmanen1995
