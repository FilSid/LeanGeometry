module

public import LeanGeometry.Ilmanen1995.InscribedPolygonCollar
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The closed strip between an inner polygon and its collar curve -/

namespace LeanGeometry.Ilmanen1995

open Function Set Topology
open scoped ContDiff

local notation "S¹" => AddCircle (1 : ℝ)
local notation "I" => Icc (0 : ℝ) 1

/-- The closed portion of a collar between a height graph and its zero section. -/
@[expose] public def collarGraphStrip {X C : Type*} [TopologicalSpace X] [TopologicalSpace C]
    (e : OpenPartialHomeomorph X (C × ℝ)) (g : C → ℝ) : Set X :=
  {y ∈ e.source | (e y).2 ∈ Icc (g (e y).1) 0}

/-- Interpolate from the height graph to the zero section along each collar fiber. -/
@[expose] public noncomputable def collarGraphInterpolation
    {X C : Type*} [TopologicalSpace X] [TopologicalSpace C]
    (e : OpenPartialHomeomorph X (C × ℝ)) (g : C → ℝ) (z : C × I) : X :=
  e.symm (z.1, (1 - z.2.val) * g z.1)

/-- Negative heights in a genuine two-sided collar bound an embedded
closed strip. Fiberwise interpolation gives its exact image and
coordinates, including both boundary sections. -/
public theorem collarGraphInterpolation_embedding
    {X C : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace C] [CompactSpace C]
    (e : OpenPartialHomeomorph X (C × ℝ)) {R : ℝ} (hR : 0 < R)
    (hBand : (univ : Set C) ×ˢ Ioo (-R) R ⊆ e.target)
    {g : C → ℝ} (hg : Continuous g) (hG : ∀ a, g a ∈ Ioo (-R) 0) :
    IsClosedEmbedding (collarGraphInterpolation e g) ∧
      range (collarGraphInterpolation e g) = collarGraphStrip e g ∧
      ∀ z : C × I, e (collarGraphInterpolation e g z) = (z.1,(1-z.2.val)*g z.1) := by
  let J := collarGraphInterpolation e g
  let F (z : C × I) := (z.1,(1-z.2.val)*g z.1)
  have hF (z : C × I) : (F z).2 ∈ Icc (g z.1) 0 := by
    have hNeg := (hG z.1).2.le
    have hLo := mul_le_mul_of_nonpos_right (show 1-z.2.val ≤ 1 by linarith [z.2.property.1]) hNeg
    have hHi := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr z.2.property.2) hNeg
    exact ⟨by simpa [F,one_mul] using hLo,hHi⟩
  have hTarget (z : C × I) : F z ∈ e.target :=
    hBand ⟨mem_univ _,(hG z.1).1.trans_le (hF z).1,(hF z).2.trans_lt hR⟩
  have hEq (z : C × I) : e (J z) = F z := e.right_inv (hTarget z)
  have hC : Continuous F :=
    continuous_fst.prodMk ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
      (hg.comp continuous_fst))
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have hInj : Injective J := by
    intro z z' h
    have hE : F z = F z' := (hEq z).symm.trans ((congrArg e h).trans (hEq z'))
    have h1 : z.1 = z'.1 := congrArg (Prod.fst : C × ℝ → C) hE
    have h2 := congrArg Prod.snd hE
    change (1-z.2.val)*g z.1 = (1-z'.2.val)*g z'.1 at h2
    rw [← h1] at h2
    have hT := mul_right_cancel₀ (hG z.1).2.ne h2
    exact Prod.ext h1 (Subtype.ext (by linarith))
  refine ⟨(e.continuousOn_symm.comp_continuous hC hTarget).isClosedEmbedding hInj,?_,hEq⟩
  apply subset_antisymm
  · rintro _ ⟨z,rfl⟩
    refine ⟨e.map_target (hTarget z),?_⟩
    rw [hEq z]
    exact hF z
  · intro y hy
    let a := (e y).1
    let v := (e y).2
    have hLow : g a ≤ v := hy.2.1
    have hHigh : v ≤ 0 := hy.2.2
    have hgn := (hG a).2
    have hRatio : v / g a ∈ Icc 0 1 :=
      ⟨(le_div_iff_of_neg hgn).mpr (by simpa only [zero_mul] using hHigh),
        (div_le_iff_of_neg hgn).mpr (by rwa [one_mul])⟩
    let t : I := ⟨1-v/g a, ⟨by linarith [hRatio.2],by linarith [hRatio.1]⟩⟩
    refine ⟨(a,t),?_⟩
    have hf : F (a,t) = e y := by
      refine Prod.ext (show (F (a,t)).1 = (e y).1 from rfl) ?_
      change (1-(1-v/g a))*g a = v
      rw [sub_sub_cancel,div_mul_cancel₀ _ hgn.ne]
    change e.symm (F (a,t)) = y
    rw [hf,e.left_inv hy.1]

private theorem interior_collarGraphStrip
    {X C : Type*} [TopologicalSpace X] [TopologicalSpace C]
    (e : OpenPartialHomeomorph X (C × ℝ)) {R : ℝ} (hR : 0 < R)
    (hBand : (univ : Set C) ×ˢ Ioo (-R) R ⊆ e.target)
    {g : C → ℝ} (hg : Continuous g) (hG : ∀ a, g a ∈ Ioo (-R) 0) :
    interior (collarGraphStrip e g) = {y ∈ e.source | (e y).2 ∈ Ioo (g (e y).1) 0} := by
  let V : Set (C × ℝ) := {z | z.2 ∈ Ioo (g z.1) 0}
  have hV : IsOpen V := (isOpen_lt (hg.comp continuous_fst) continuous_snd).inter
    (isOpen_lt continuous_snd continuous_const)
  refine subset_antisymm ?_ ?_
  · intro y hy
    have hyA := interior_subset hy
    have hyS : y ∈ e.source := hyA.1
    let a := (e y).1
    let v := (e y).2
    have hv : v ∈ Icc (g a) 0 := hyA.2
    have hB : v ∈ Ioo (-R) R := ⟨(hG a).1.trans_le hv.1,hv.2.trans_lt hR⟩
    let L (s : ℝ) := (a,s)
    let path := e.symm ∘ L
    have hL : Continuous L := continuous_const.prodMk continuous_id
    have hPath : ContinuousAt path v :=
      (e.continuousAt_symm (hBand ⟨mem_univ _,hB⟩)).comp_of_eq hL.continuousAt rfl
    have hPathVal : path v = y := e.left_inv hyS
    have hNearA : path ⁻¹' collarGraphStrip e g ∈ 𝓝 v := by
      apply hPath.preimage_mem_nhds
      rw [hPathVal]
      exact mem_interior_iff_mem_nhds.mp hy
    have hIcc : Icc (g a) 0 ∈ 𝓝 v := by
      filter_upwards [hNearA,isOpen_Ioo.mem_nhds hB] with s hs hsB
      have hsA : (e (path s)).2 ∈ Icc (g (e (path s)).1) 0 := hs.2
      rw [show e (path s) = (a,s) from e.right_inv (hBand ⟨mem_univ _,hsB⟩)] at hsA
      exact hsA
    have hInside : v ∈ interior (Icc (g a) 0) := mem_interior_iff_mem_nhds.mpr hIcc
    rw [interior_Icc] at hInside
    exact ⟨hyS,hInside⟩
  · apply (e.continuousOn.isOpen_inter_preimage e.open_source hV).subset_interior_iff.mpr
    intro y hy
    exact ⟨hy.1,Ioo_subset_Icc_self hy.2⟩

/-- The ambient frontier of the closed collar strip is exactly the
negative height graph and the original zero section. -/
public theorem frontier_collarGraphStrip
    {X C : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace C] [CompactSpace C]
    (e : OpenPartialHomeomorph X (C × ℝ)) {R : ℝ} (hR : 0 < R)
    (hBand : (univ : Set C) ×ˢ Ioo (-R) R ⊆ e.target)
    {g : C → ℝ} (hg : Continuous g) (hG : ∀ a, g a ∈ Ioo (-R) 0) :
    frontier (collarGraphStrip e g) =
      range (fun a : C ↦ e.symm (a,g a)) ∪ range (fun a : C ↦ e.symm (a,0)) := by
  obtain ⟨hEmb,hRange,_⟩ := collarGraphInterpolation_embedding e hR hBand hg hG
  have hClose : IsClosed (collarGraphStrip e g) := hRange ▸ hEmb.isClosed_range
  rw [frontier, hClose.closure_eq, interior_collarGraphStrip e hR hBand hg hG]
  apply subset_antisymm
  · intro y hy
    have hs : y ∈ e.source := hy.1.1
    have ht : (e y).2 ∈ Icc (g (e y).1) 0 := hy.1.2
    rcases ht.1.eq_or_lt with h | h
    · refine Or.inl ⟨(e y).1,?_⟩
      change e.symm ((e y).1,g (e y).1) = y
      rw [h]
      exact e.left_inv hs
    · rcases ht.2.eq_or_lt with h' | h'
      · refine Or.inr ⟨(e y).1,?_⟩
        change e.symm ((e y).1,(0 : ℝ)) = y
        rw [← h']
        exact e.left_inv hs
      · exact (hy.2 ⟨hs,h,h'⟩).elim
  · intro y hy
    rcases hy with ⟨a,rfl⟩ | ⟨a,rfl⟩
    · have hT : (a,g a) ∈ e.target :=
        hBand ⟨mem_univ _,(hG a).1,(hG a).2.trans hR⟩
      have hs := e.map_target hT
      have hInv := e.right_inv hT
      refine ⟨⟨hs,?_⟩,fun hy ↦ ?_⟩
      · rw [hInv]
        exact ⟨le_rfl,(hG a).2.le⟩
      · have ht := hy.2
        rw [hInv] at ht
        exact lt_irrefl _ ht.1
    · have hT : (a,0) ∈ e.target := hBand ⟨mem_univ _,neg_lt_zero.mpr hR,hR⟩
      have hs := e.map_target hT
      have hInv := e.right_inv hT
      refine ⟨⟨hs,?_⟩,fun hy ↦ ?_⟩
      · rw [hInv]
        exact ⟨(hG a).2.le,le_rfl⟩
      · have ht := hy.2
        rw [hInv] at ht
        exact lt_irrefl _ ht.2

/-- A compact wall in the inner side whose angular projection is a
homeomorphism provides the actual negative height graph. Its graph is
the inner boundary of the collar strip, and the zero section is the outer
boundary. -/
public theorem exists_collarGraphStrip_of_inner_wall
    {X C : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace C] [CompactSpace C]
    (e : OpenPartialHomeomorph X (C × ℝ)) {R : ℝ} (hR : 0 < R)
    (hBand : (univ : Set C) ×ˢ Ioo (-R) R ⊆ e.target)
    {P : Set X} (hPS : P ⊆ e.source) (hPheight : ∀ y ∈ P, (e y).2 ∈ Ioo (-R) 0)
    (p : P ≃ₜ C) (hp : ∀ z : P, p z = (e z.val).1) :
    ∃ g : C → ℝ, Continuous g ∧ (∀ a, g a ∈ Ioo (-R) 0) ∧
      IsClosedEmbedding (collarGraphInterpolation e g) ∧
      range (collarGraphInterpolation e g) = collarGraphStrip e g ∧
      range (fun a : C ↦ collarGraphInterpolation e g (a,⟨0,le_rfl,zero_le_one⟩)) = P ∧
      range (fun a : C ↦ collarGraphInterpolation e g (a,⟨1,zero_le_one,le_rfl⟩)) =
        range (fun a : C ↦ e.symm (a,0)) := by
  let g (a : C) := (e ((p.symm a).val)).2
  have hgc : Continuous g := continuous_snd.comp
    ((e.continuousOn.comp_continuous (continuous_subtype_val.comp p.symm.continuous))
      (fun a ↦ hPS (p.symm a).property))
  have hG (a : C) : g a ∈ Ioo (-R) 0 := hPheight _ (p.symm a).property
  obtain ⟨hEmb,hImage,_⟩ := collarGraphInterpolation_embedding e hR hBand hgc hG
  refine ⟨g,hgc,hG,hEmb,hImage,?_,?_⟩
  · have hEq (a : C) : collarGraphInterpolation e g (a,⟨0,le_rfl,zero_le_one⟩) = (p.symm a).val := by
      have ha := hp (p.symm a)
      rw [p.apply_symm_apply] at ha
      change e.symm (a,(1-0)*g a) = (p.symm a).val
      rw [sub_zero,one_mul]
      have hPair : (a,g a) = e (p.symm a).val := by
        refine Prod.ext ?_ ?_
        · exact ha
        · rfl
      exact (congrArg e.symm hPair).trans (e.left_inv (hPS (p.symm a).property))
    simp_rw [hEq]
    exact p.symm.surjective.range_comp _ |>.trans Subtype.range_coe
  · congr 1
    funext a
    simp [collarGraphInterpolation]

/-- A smooth circular collar produces a simple polygon on its inner side
by using inscribed chords of a fixed negative level. The polygon and the
original zero section are the actual two boundary circles of one embedded
closed annulus in the collar. This works for every sufficiently fine
uniform mesh. -/
public theorem exists_uniform_innerPolygon_annulus
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph E (S¹ × ℝ)) {R h : ℝ} (hR : 0 < R)
    (hBand : (univ : Set S¹) ×ˢ Ioo (-R) R ⊆ e.target)
    (hh : h ∈ Ioo (-R) 0)
    (hAngular : ContDiffOn ℝ 1
      (fun y ↦ (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
        (e y).1 : ℂ)) e.source)
    (hCurve : ContDiff ℝ 1 (fun t : ℝ ↦ e.symm ((t : S¹),h))) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N ≥ N₀,
      let γ := fun t : ℝ ↦ e.symm ((t : S¹),h)
      let node := fun k : ℕ ↦ (k : ℝ) / (N : ℝ)
      let edge := fun i : Fin N ↦ segment ℝ (γ (node i.val)) (γ (node (i.val+1)))
      let P := ⋃ i, edge i
      P ⊆ {y ∈ e.source | (e y).2 ∈ Ioo (-R) 0} ∧
      (∀ i j : Fin N, i ≠ j → edge i ∩ edge j =
        {γ (node i.val),γ (node (i.val+1))} ∩ {γ (node j.val),γ (node (j.val+1))}) ∧
      ∃ g : S¹ → ℝ, Continuous g ∧ (∀ a, g a ∈ Ioo (-R) 0) ∧
        IsClosedEmbedding (collarGraphInterpolation e g) ∧
        range (collarGraphInterpolation e g) = collarGraphStrip e g ∧
        range (fun a : S¹ ↦ collarGraphInterpolation e g (a,⟨0,le_rfl,zero_le_one⟩)) = P ∧
        range (fun a : S¹ ↦ collarGraphInterpolation e g (a,⟨1,zero_le_one,le_rfl⟩)) =
          range (fun a : S¹ ↦ e.symm (a,0)) ∧
        frontier (collarGraphStrip e g) = P ∪ range (fun a : S¹ ↦ e.symm (a,0)) := by
  let ec := AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
  let γ := fun t : ℝ ↦ e.symm ((t : S¹),h)
  let U : Set E := e.source ∩ (fun y ↦ (e y).2) ⁻¹' Ioo (-R) 0
  let σ (y : E) : Circle := ec (e y).1
  let ρ := ec.symm ∘ σ
  have hU : IsOpen U := (continuous_snd.comp_continuousOn e.continuousOn).isOpen_inter_preimage
    e.open_source isOpen_Ioo
  have hTarget (t : ℝ) : ((t : S¹),h) ∈ e.target :=
    hBand ⟨mem_univ _,hh.1,hh.2.trans hR⟩
  have hΓ (t : ℝ) : e (γ t) = ((t : S¹),h) := e.right_inv (hTarget t)
  have hΓU : MapsTo γ I U := by
    intro t _
    exact ⟨e.map_target (hTarget t),by change (e (γ t)).2 ∈ Ioo (-R) 0; rw [hΓ]; exact hh⟩
  have hRead (t : ℝ) : σ (γ t) = Circle.exp ((2 * Real.pi) * t) := by
    show ec (e (γ t)).1 = _
    rw [hΓ,show ec = AddCircle.homeomorphCircle one_ne_zero from rfl,
      AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,div_one]
  have hClosed : γ 0 = γ 1 := by
    change e.symm (((0 : ℝ) : S¹),h) = e.symm (((1 : ℝ) : S¹),h)
    simp only [AddCircle.coe_zero,AddCircle.coe_period]
  obtain ⟨hρ,hLifts⟩ :=
    exists_longitudinal_lifts_of_circle_collar hCurve.continuous hU hΓU σ
      (hAngular.mono inter_subset_left) hRead
  have hρe (y : E) : ρ y = (e y).1 := ec.symm_apply_apply _
  obtain ⟨N₀,hN₀,hFine⟩ := exists_uniform_mesh_simple_inscribed_polygon hCurve hClosed
    ρ hρ hLifts
  refine ⟨N₀,hN₀,fun N hN ↦ ?_⟩
  obtain ⟨hPU,hMeet,p,hp⟩ := hFine N hN
  intro _ _ _ P
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  refine ⟨hPU,hMeet,?_⟩
  obtain ⟨g,hgc,hG,hEmb,hRange,hInner,hOuter⟩ := exists_collarGraphStrip_of_inner_wall e hR hBand
    (fun y hy ↦ (hPU hy).1) (fun y hy ↦ (hPU hy).2) p (fun z ↦ (hp z).trans (hρe z.val))
  refine ⟨g,hgc,hG,hEmb,hRange,hInner,hOuter,?_⟩
  have hIn : range (fun a : S¹ ↦ e.symm (a,g a)) = P := by
    simpa only [collarGraphInterpolation,sub_zero,one_mul] using hInner
  rw [frontier_collarGraphStrip e hR hBand hgc hG,hIn]

end LeanGeometry.Ilmanen1995
