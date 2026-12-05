module

public import LeanGeometry.Ilmanen1995.RegularProductCharts
public import LeanGeometry.Ilmanen1995.TransverseCornerCharts
public import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two local material patches at a slit

The two copies of a slit have one material trace. Reflection of one
rectangle gives the two sides as separate smooth parametrizations,
including their shared trace and their endpoints.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ

/-- The two occurrences of one coordinate slit, parametrized on the
same nonnegative transverse interval. -/
@[expose] public noncomputable def slitHalfEdgePatch
    {M : Type*} [TopologicalSpace M] (e : OpenPartialHomeomorph M Plane)
    (positive : Bool) (z : Plane) : M :=
  e.symm (z.1, if positive then z.2 else -z.2)

private def slitReflection (positive : Bool) : Plane →L[ℝ] Plane :=
  if positive then ContinuousLinearMap.id ℝ Plane
  else (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem slitReflection_apply (positive : Bool) (z : Plane) :
    slitReflection positive z = (z.1, if positive then z.2 else -z.2) := by
  cases positive <;> rfl

private theorem slitReflection_involutive (positive : Bool) :
    Involutive (slitReflection positive) := by
  intro z
  cases positive <;> simp [slitReflection_apply]

private theorem slitHalfEdgePatch_eq_comp {M : Type*} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M Plane) (positive : Bool) :
    slitHalfEdgePatch e positive = e.symm ∘ slitReflection positive := by
  funext z
  simp [slitHalfEdgePatch, slitReflection_apply]

private theorem mapsTo_slitReflection_closed {a b δ : ℝ} (hδ : 0 ≤ δ) (positive : Bool) :
    MapsTo (slitReflection positive) (Icc a b ×ˢ Icc 0 δ) (Icc a b ×ˢ Icc (-δ) δ) := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  rw [slitReflection_apply]
  refine ⟨hx,?_⟩
  cases positive
  · exact ⟨neg_le_neg hy.2, (neg_nonpos.mpr hy.1).trans hδ⟩
  · exact ⟨(neg_nonpos.mpr hδ).trans hy.1, hy.2⟩

/-- Each half-edge patch is an injective C² parametrization with
bijective derivative, including on the slit and the short end edges. -/
public theorem contDiffOn_slitHalfEdgePatch
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : OpenPartialHomeomorph X Plane)
    (he : ContDiffOn ℝ 2 e e.source) (heInv : ContDiffOn ℝ 2 e.symm e.target)
    {a b δ : ℝ} (hδ : 0 ≤ δ) (hBox : Icc a b ×ˢ Icc (-δ) δ ⊆ e.target)
    (positive : Bool) :
    let C := Icc a b ×ˢ Icc 0 δ
    ContDiffOn ℝ 2 (slitHalfEdgePatch e positive) C ∧
      InjOn (slitHalfEdgePatch e positive) C ∧
      ∀ z ∈ C, Bijective (fderiv ℝ (slitHalfEdgePatch e positive) z) := by
  intro C
  let L := slitReflection positive
  have hForm : slitHalfEdgePatch e positive = e.symm ∘ L :=
    slitHalfEdgePatch_eq_comp e positive
  have hMap : MapsTo L C e.target := fun _ hz ↦ hBox (mapsTo_slitReflection_closed hδ positive hz)
  have hBij : Bijective L := (slitReflection_involutive positive).bijective
  rw [hForm]
  refine ⟨heInv.comp L.contDiff.contDiffOn hMap, fun x hx y hy hxy ↦
    hBij.1 (e.symm.injOn (hMap hx) (hMap hy) hxy), ?_⟩
  intro z hz
  have hLz := hMap hz
  have hD := ((heInv.contDiffAt (e.open_target.mem_nhds hLz)).differentiableAt (by simp))
  have hD' := ((he.contDiffAt (e.open_source.mem_nhds (e.map_target hLz))).differentiableAt (by simp))
  rw [(hD.hasFDerivAt.comp z L.hasFDerivAt).fderiv]
  exact (bijective_fderiv_symm_of_differentiableAt e hLz hD' hD).comp hBij

private theorem image_reflection_open_rect {a b δ : ℝ} (positive : Bool) :
    slitReflection positive '' (Ioo a b ×ˢ Ioo 0 δ) =
      Ioo a b ×ˢ rectangularChartHalf δ positive := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,hEq⟩
    rw [slitReflection_apply] at hEq
    obtain rfl : u = x := congrArg Prod.fst hEq
    obtain rfl : (if positive then v else -v) = y := congrArg Prod.snd hEq
    exact ⟨hu, by
      cases positive
      · exact ⟨neg_lt_neg hv.2, neg_lt_zero.mpr hv.1⟩
      · exact hv⟩
  · rintro ⟨hx,hy⟩
    cases positive
    · refine ⟨(x,-y),⟨hx,?_⟩,by simp [slitReflection_apply]⟩
      exact ⟨neg_pos.mpr hy.2, neg_lt.mp hy.1⟩
    · exact ⟨(x,y),⟨hx,hy⟩,rfl⟩

private theorem slitHalfEdgePatch_image_open_rect {M : Type*} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M Plane) {a b δ : ℝ} (positive : Bool) :
    slitHalfEdgePatch e positive '' (Ioo a b ×ˢ Ioo 0 δ) =
      e.symm '' (Ioo a b ×ˢ rectangularChartHalf δ positive) := by
  rw [← image_reflection_open_rect, ← image_comp]
  rw [slitHalfEdgePatch_eq_comp]

/-- The two open patches are exactly the material rectangle with the
slit removed. They are disjoint open connected sets. -/
public theorem slitHalfEdgePatches_open_complement
    {M : Type*} [TopologicalSpace M] (e : OpenPartialHomeomorph M Plane)
    {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    (hBox : Ioo a b ×ˢ Ioo (-δ) δ ⊆ e.target) :
    let O := fun s ↦ slitHalfEdgePatch e s '' (Ioo a b ×ˢ Ioo 0 δ)
    (∀ s, IsOpen (O s) ∧ IsConnected (O s)) ∧ Disjoint (O true) (O false) ∧
      e.symm '' ((Ioo a b ×ˢ Ioo (-δ) δ) \ (Ioo a b ×ˢ ({0} : Set ℝ))) = O true ∪ O false := by
  intro O
  have hUpper : Ioo a b ×ˢ Ioo 0 δ ⊆ Ioo a b ×ˢ Ioo (-δ) δ := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    exact ⟨hx,(neg_neg_of_pos hδ).trans hy.1,hy.2⟩
  have hLower : Ioo a b ×ˢ Ioo (-δ) 0 ⊆ Ioo a b ×ˢ Ioo (-δ) δ := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    exact ⟨hx,hy.1,hy.2.trans hδ⟩
  have hu : O true = e.symm '' (Ioo a b ×ˢ Ioo 0 δ) :=
    slitHalfEdgePatch_image_open_rect e true
  have hl : O false = e.symm '' (Ioo a b ×ˢ Ioo (-δ) 0) :=
    slitHalfEdgePatch_image_open_rect e false
  refine ⟨?_,?_,?_⟩
  · intro s
    cases s
    · rw [hl]
      exact ⟨e.isOpen_image_symm_of_subset_target (isOpen_Ioo.prod isOpen_Ioo) (hLower.trans hBox),
        ((isConnected_Ioo hab).prod (isConnected_Ioo (neg_neg_of_pos hδ))).image _
          (e.continuousOn_symm.mono (hLower.trans hBox))⟩
    · rw [hu]
      exact ⟨e.isOpen_image_symm_of_subset_target (isOpen_Ioo.prod isOpen_Ioo) (hUpper.trans hBox),
        ((isConnected_Ioo hab).prod (isConnected_Ioo hδ)).image _
          (e.continuousOn_symm.mono (hUpper.trans hBox))⟩
  · rw [hu,hl]
    refine disjoint_left.mpr ?_
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,hEq⟩
    obtain rfl := e.symm.injOn (hBox (hLower hw)) (hBox (hUpper hz)) hEq
    exact (not_lt_of_ge hz.2.1.le) hw.2.2
  · rw [hu,hl,← image_union]
    congr 1
    ext ⟨x,y⟩
    constructor
    · rintro ⟨⟨hx,hy⟩,hn⟩
      have hy₀ : y ≠ 0 := fun h ↦ hn ⟨hx,h⟩
      rcases lt_or_gt_of_ne hy₀ with h | h
      · exact Or.inr ⟨hx,hy.1,h⟩
      · exact Or.inl ⟨hx,h,hy.2⟩
    · rintro (h | h)
      · exact ⟨hUpper h,fun h₀ ↦ (ne_of_gt h.2.1) h₀.2⟩
      · exact ⟨hLower h,fun h₀ ↦ (ne_of_lt h.2.2) h₀.2⟩

/-- The two compact half-edge patches intersect precisely in the slit.
For matching horizontal parameters their two seam maps coincide. -/
public theorem slitHalfEdgePatches_closed_intersection
    {M : Type*} [TopologicalSpace M] (e : OpenPartialHomeomorph M Plane)
    {a b δ : ℝ} (hδ : 0 ≤ δ) (hBox : Icc a b ×ˢ Icc (-δ) δ ⊆ e.target) :
    let C := Icc a b ×ˢ Icc 0 δ
    slitHalfEdgePatch e true '' C ∩ slitHalfEdgePatch e false '' C =
      e.symm '' (Icc a b ×ˢ ({0} : Set ℝ)) ∧
    (∀ t : ℝ, slitHalfEdgePatch e true (t,0) = slitHalfEdgePatch e false (t,0)) := by
  intro C
  refine ⟨?_, fun t ↦ by simp [slitHalfEdgePatch]⟩
  ext x
  constructor
  · rintro ⟨⟨⟨u,v⟩, ⟨hu,hv⟩, rfl⟩, ⟨⟨w,s⟩,⟨hw,hs⟩,hEq⟩⟩
    have huv : (u,v) ∈ e.target :=
      hBox ⟨hu,(neg_nonpos.mpr hδ).trans hv.1,hv.2⟩
    have hws : (w,-s) ∈ e.target :=
      hBox ⟨hw,neg_le_neg hs.2,(neg_nonpos.mpr hs.1).trans hδ⟩
    have h : -s = v := congrArg Prod.snd (e.symm.injOn hws huv hEq)
    have hv0 : v = 0 := le_antisymm (h ▸ neg_nonpos.mpr hs.1) hv.1
    exact ⟨(u,0),⟨hu,rfl⟩,by simp [slitHalfEdgePatch,hv0]⟩
  · rintro ⟨⟨u,v⟩, ⟨hu,hv⟩, rfl⟩
    have hv0 : v = 0 := hv
    subst v
    exact ⟨⟨(u,0),⟨hu,le_rfl,hδ⟩,rfl⟩,
      ⟨(u,0),⟨hu,le_rfl,hδ⟩,by simp [slitHalfEdgePatch]⟩⟩

/-- The closed half-edge parametrization is a topological embedding
even when the material coordinates themselves carry only topology. -/
public theorem isClosedEmbedding_slitHalfEdgePatch
    {M : Type*} [TopologicalSpace M] [T2Space M] (e : OpenPartialHomeomorph M Plane)
    {a b δ : ℝ} (hδ : 0 ≤ δ) (hBox : Icc a b ×ˢ Icc (-δ) δ ⊆ e.target) (s : Bool) :
    IsClosedEmbedding (fun z : ↥(Icc a b ×ˢ Icc 0 δ) ↦ slitHalfEdgePatch e s z.val) := by
  let C := Icc a b ×ˢ Icc 0 δ
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  have hMap : MapsTo (slitReflection s) C e.target :=
    fun _ hz ↦ hBox (mapsTo_slitReflection_closed hδ s hz)
  have hCont : ContinuousOn (slitHalfEdgePatch e s) C := by
    rw [slitHalfEdgePatch_eq_comp]
    exact e.continuousOn_symm.comp (slitReflection s).continuous.continuousOn hMap
  apply hCont.domRestrict.isClosedEmbedding
  intro u v h
  have hVal : slitHalfEdgePatch e s u.val = slitHalfEdgePatch e s v.val := h
  rw [slitHalfEdgePatch_eq_comp] at hVal
  exact Subtype.ext ((slitReflection_involutive s).injective
    (e.symm.injOn (hMap u.property) (hMap v.property) hVal))

/-- Every point of the closed half-edge patch, including the seam and
both ends, lies in the closure of the corresponding open bank. -/
public theorem closure_slitHalfEdgePatch_image
    {M : Type*} [TopologicalSpace M] [T2Space M] (e : OpenPartialHomeomorph M Plane)
    {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    (hBox : Icc a b ×ˢ Icc (-δ) δ ⊆ e.target) (s : Bool) :
    closure (slitHalfEdgePatch e s '' (Ioo a b ×ˢ Ioo 0 δ)) =
      slitHalfEdgePatch e s '' (Icc a b ×ˢ Icc 0 δ) := by
  have hC : closure (Ioo a b ×ˢ Ioo 0 δ) = Icc a b ×ˢ Icc 0 δ := by
    rw [closure_prod_eq, closure_Ioo hab.ne, closure_Ioo hδ.ne]
  have hK : IsCompact (closure (Ioo a b ×ˢ Ioo 0 δ)) :=
    hC.symm ▸ (isCompact_Icc.prod isCompact_Icc)
  have hMap : MapsTo (slitReflection s) (Icc a b ×ˢ Icc 0 δ) e.target :=
    fun _ hz ↦ hBox (mapsTo_slitReflection_closed hδ.le s hz)
  have hCont : ContinuousOn (slitHalfEdgePatch e s) (Icc a b ×ˢ Icc 0 δ) := by
    rw [slitHalfEdgePatch_eq_comp]
    exact e.continuousOn_symm.comp (slitReflection s).continuous.continuousOn hMap
  rw [← hC]
  exact (image_closure_of_isCompact hK (hC.symm ▸ hCont)).symm

/-- Along the common seam, the two patches have opposite transverse
derivatives and the same longitudinal derivative. -/
public theorem fderiv_slitHalfEdgePatch_false_on_seam
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : OpenPartialHomeomorph X Plane) {t : ℝ}
    (he : DifferentiableAt ℝ e.symm (t,0)) (v : Plane) :
    fderiv ℝ (slitHalfEdgePatch e false) (t,0) v =
      fderiv ℝ (slitHalfEdgePatch e true) (t,0) (v.1,-v.2) := by
  have hTrue : slitHalfEdgePatch e true = e.symm := by
    funext z
    rfl
  rw [hTrue, slitHalfEdgePatch_eq_comp]
  have hFixed : slitReflection false (t,0) = (t,0) := by simp [slitReflection_apply]
  have hD := (hFixed.symm ▸ he).hasFDerivAt
  rw [(hD.comp (t,0) (slitReflection false).hasFDerivAt).fderiv]
  simp [slitReflection_apply,hFixed]

/-- At a transverse slit endpoint, the two independent material scalar
fields produce two actual smooth corner patches. The open banks cover
exactly the chosen side of the boundary with the slit removed. Each
bank closes up to its own copy of the slit and one boundary ray. -/
public theorem exists_transverse_slit_endpoint_patches
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [FiniteDimensional ℝ X] (hdim : Module.finrank ℝ X = 2)
    {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) {f g : X → ℝ}
    (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U)
    (hIndep : LinearIndependent ℝ ![fderiv ℝ f x,fderiv ℝ g x]) :
    ∃ (e : OpenPartialHomeomorph X Plane) (δ : ℝ), 0 < δ ∧
      let C := Icc 0 δ ×ˢ Icc 0 δ
      let O := fun s ↦ slitHalfEdgePatch e s '' (Ioo 0 δ ×ˢ Ioo 0 δ)
      let W := e.symm '' (Ioo (-δ) δ ×ˢ Ioo (-δ) δ)
      x ∈ W ∧ IsOpen W ∧ W ⊆ U ∧
      (∀ s, IsOpen (O s) ∧ IsConnected (O s) ∧
        IsClosedEmbedding (fun z : C ↦ slitHalfEdgePatch e s z.val) ∧
        ContDiffOn ℝ 2 (slitHalfEdgePatch e s) C ∧
        (∀ z ∈ C, Bijective (fderiv ℝ (slitHalfEdgePatch e s) z)) ∧
        closure (O s) = slitHalfEdgePatch e s '' C) ∧
      Disjoint (O true) (O false) ∧
      ({z ∈ W | f x < f z} \ {z | g z = g x}) = O true ∪ O false ∧
      (∀ t ∈ Icc 0 δ,
        slitHalfEdgePatch e true (t,0) = slitHalfEdgePatch e false (t,0) ∧
        f (slitHalfEdgePatch e true (t,0)) = f x + t ∧ g (slitHalfEdgePatch e true (t,0)) = g x) ∧
      (∀ s t, t ∈ Icc 0 δ →
        f (slitHalfEdgePatch e s (0,t)) = f x ∧
        g (slitHalfEdgePatch e s (0,t)) = g x + (if s then t else -t)) ∧
      (∀ s, slitHalfEdgePatch e s (0,0) = x) := by
  obtain ⟨e,r,hr,hxS,hSU,hTarget,hx0,hEq,he,heInv⟩ :=
    exists_rectangular_chart_of_independent_scalar_differentials hdim (by simp) hU hx hf hg hIndep
  let δ := r/2
  have hδ : 0 < δ := half_pos hr
  have hδr : δ < r := half_lt_self hr
  let B := Ioo (-δ) δ ×ˢ Ioo (-δ) δ
  have hI : Icc (-δ) δ ⊆ Ioo (-r) r :=
    fun _ ht ↦ ⟨(neg_lt_neg hδr).trans_le ht.1,ht.2.trans_lt hδr⟩
  have hBclosed : Icc (-δ) δ ×ˢ Icc (-δ) δ ⊆ e.target := by
    rw [hTarget]
    exact Set.prod_mono hI hI
  have hB : B ⊆ e.target := (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans hBclosed
  have hPosI : Icc 0 δ ⊆ Icc (-δ) δ :=
    fun _ ht ↦ ⟨(neg_nonpos.mpr hδ.le).trans ht.1,ht.2⟩
  have hBox : Icc 0 δ ×ˢ Icc (-δ) δ ⊆ e.target :=
    (Set.prod_mono hPosI (Subset.refl _)).trans hBclosed
  have hSmallOpen : Ioo 0 δ ×ˢ Ioo (-δ) δ ⊆ e.target :=
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans hBox
  have hLocal (z : Plane) (hz : z ∈ e.target) :
      z = (f (e.symm z) - f x, g (e.symm z) - g x) :=
    (e.right_inv hz).symm.trans (hEq (e.map_target hz))
  have hPhysical :
      e.symm '' ((Ioo 0 δ ×ˢ Ioo (-δ) δ) \ (Ioo 0 δ ×ˢ ({0} : Set ℝ))) =
        {z ∈ e.symm '' B | f x < f z} \ {z | g z = g x} := by
    ext y
    constructor
    · rintro ⟨z,⟨⟨hu,hv⟩,hNo⟩,rfl⟩
      have hc := hLocal z (hSmallOpen ⟨hu,hv⟩)
      have hX : z.1 = f (e.symm z) - f x := congrArg Prod.fst hc
      have hY : z.2 = g (e.symm z) - g x := congrArg Prod.snd hc
      refine ⟨⟨⟨z,⟨⟨(neg_neg_of_pos hδ).trans hu.1,hu.2⟩,hv⟩,rfl⟩,?_⟩,?_⟩
      · exact sub_pos.mp (hX ▸ hu.1)
      · intro heq
        apply hNo
        exact ⟨hu,hY.trans (sub_eq_zero.mpr heq)⟩
    · rintro ⟨⟨⟨z,⟨hu,hv⟩,rfl⟩,hfpos⟩,hgneq⟩
      have hc := hLocal z (hB ⟨hu,hv⟩)
      have hX : z.1 = f (e.symm z) - f x := congrArg Prod.fst hc
      have hY : z.2 = g (e.symm z) - g x := congrArg Prod.snd hc
      have hU0 : 0 < z.1 := hX.symm ▸ sub_pos.mpr hfpos
      refine ⟨z,⟨⟨⟨hU0,hu.2⟩,hv⟩,?_⟩,rfl⟩
      exact fun hz ↦ hgneq (sub_eq_zero.mp (hY.symm.trans hz.2))
  obtain ⟨hOp,hDis,hUnion⟩ := slitHalfEdgePatches_open_complement e hδ hδ hSmallOpen
  have hCenter : e.symm 0 = x := by rw [← hx0,e.left_inv hxS]
  have hZero : (0 : Plane) ∈ B :=
    ⟨⟨neg_neg_of_pos hδ,hδ⟩,⟨neg_neg_of_pos hδ,hδ⟩⟩
  refine ⟨e,δ,hδ,⟨0,hZero,hCenter⟩,
    e.isOpen_image_symm_of_subset_target (isOpen_Ioo.prod isOpen_Ioo) hB,
    ?_,?_,hDis,hPhysical.symm.trans hUnion,?_,?_,?_⟩
  · rintro y ⟨z,hz,rfl⟩
    exact hSU (e.map_target (hB hz))
  · intro s
    obtain ⟨hDiff,_,hRank⟩ := contDiffOn_slitHalfEdgePatch e he heInv hδ.le hBox s
    exact ⟨(hOp s).1,(hOp s).2,isClosedEmbedding_slitHalfEdgePatch e hδ.le hBox s,
      hDiff,hRank,closure_slitHalfEdgePatch_image e hδ hδ hBox s⟩
  · intro t ht
    have htT : (t,0) ∈ e.target := hBox ⟨ht,neg_nonpos.mpr hδ.le,hδ.le⟩
    have hc := hLocal (t,0) htT
    have hF : t = f (e.symm (t,0)) - f x := congrArg Prod.fst hc
    have hG : 0 = g (e.symm (t,0)) - g x := congrArg Prod.snd hc
    simp only [slitHalfEdgePatch, ite_true, Bool.false_eq_true, ite_false, neg_zero, true_and]
    exact ⟨by linarith,by linarith⟩
  · intro s t ht
    have ht0 : (0,t) ∈ Icc 0 δ ×ˢ Icc 0 δ := ⟨⟨le_rfl,hδ.le⟩,ht⟩
    have htT := hBox (mapsTo_slitReflection_closed hδ.le s ht0)
    rw [slitReflection_apply] at htT
    have hc := hLocal _ htT
    have hF : 0 = f (slitHalfEdgePatch e s (0,t)) - f x := congrArg Prod.fst hc
    have hG : (if s then t else -t) = g (slitHalfEdgePatch e s (0,t)) - g x :=
      congrArg Prod.snd hc
    exact ⟨by linarith,by linarith⟩
  · intro s
    simp only [slitHalfEdgePatch, neg_zero, ite_self]
    exact hCenter

/-- A straight slit that enters the positive side of a smooth boundary
is locally the positive part of a second level set. The two differentials
are independent because the slit direction kills the second covector and
has positive pairing with the boundary differential. -/
public theorem exists_scalar_level_of_transverse_straight_slit
    {U : Set Plane} (hU : IsOpen U) {f : Plane → ℝ} (hf : ContDiffOn ℝ 2 f U)
    {p q : Plane} (hp : p ∈ U) (hIn : 0 < fderiv ℝ f p (q-p)) :
    ∃ (W : Set Plane) (g : Plane →L[ℝ] ℝ),
      IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧ LinearIndependent ℝ ![fderiv ℝ f p,g] ∧
      ∀ z ∈ W, z ∈ openSegment ℝ p q ↔ f p < f z ∧ g z = g p := by
  let v := q-p
  have hv : v ≠ 0 := by
    intro h
    have h' : 0 < fderiv ℝ f p v := hIn
    rw [h,map_zero] at h'
    exact (lt_irrefl 0) h'
  let n := v.1^2 + v.2^2
  have hn : 0 < n := by
    by_contra! h
    have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.1,sq_nonneg v.2]
    have h2 : v.2 = 0 := by nlinarith [sq_nonneg v.1,sq_nonneg v.2]
    exact hv (Prod.ext h1 h2)
  let F := ContinuousLinearMap.fst ℝ ℝ ℝ
  let G := ContinuousLinearMap.snd ℝ ℝ ℝ
  let g : Plane →L[ℝ] ℝ := v.1 • G - v.2 • F
  let l : Plane →L[ℝ] ℝ := n⁻¹ • (v.1 • F + v.2 • G)
  have hg (z : Plane) : g z = v.1*z.2 - v.2*z.1 := rfl
  have hl (z : Plane) : l z = (v.1*z.1 + v.2*z.2)/n := by
    change n⁻¹ * (v.1*z.1 + v.2*z.2) = _
    rw [div_eq_mul_inv,mul_comm]
  have hgv : g v = 0 := by rw [hg]; ring
  have hlv : l v = 1 := by
    rw [hl, div_eq_iff hn.ne']
    dsimp only [n]
    ring
  have hgN : g ≠ 0 := by
    intro h
    have h0 : g (-v.2,v.1) = 0 := by rw [h,zero_apply]
    rw [hg] at h0
    change v.1*v.1 - v.2*(-v.2) = 0 at h0
    exact hn.ne' (by dsimp [n]; nlinarith)
  have hDerN : fderiv ℝ f p ≠ 0 := by
    intro h
    rw [h,zero_apply] at hIn
    exact (lt_irrefl 0) hIn
  have hIndep : LinearIndependent ℝ ![fderiv ℝ f p,g] := by
    apply (LinearIndependent.pair_iff' hDerN).mpr
    intro s h
    have hvEq := DFunLike.congr_fun h v
    change s * fderiv ℝ f p v = g v at hvEq
    rw [hgv] at hvEq
    have hs : s = 0 := (mul_eq_zero.mp hvEq).resolve_right hIn.ne'
    rw [hs,zero_smul] at h
    exact hgN h.symm
  have hRecover (z : Plane) (hz : g z = 0) : l z • v = z := by
    rw [hl]
    rw [hg] at hz
    apply Prod.ext
    · change ((v.1*z.1 + v.2*z.2)/n)*v.1 = z.1
      rw [div_mul_eq_mul_div,div_eq_iff hn.ne']
      dsimp only [n]
      linear_combination v.2 * hz
    · change ((v.1*z.1 + v.2*z.2)/n)*v.2 = z.2
      rw [div_mul_eq_mul_div,div_eq_iff hn.ne']
      dsimp only [n]
      linear_combination -v.1 * hz
  let γ (t : ℝ) := p + t • v
  have hγ (t : ℝ) : HasDerivAt γ v t := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const v).const_add p
  have hγC : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ0 : γ 0 = p := by simp [γ]
  have hF : ContinuousAt (fun z : Plane ↦ fderiv ℝ f z v) p :=
    ((hf.contDiffAt (hU.mem_nhds hp)).continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have hO : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U :=
    hγC.continuousAt.preimage_mem_nhds (hγ0.symm ▸ hU.mem_nhds hp)
  have hPositive : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < fderiv ℝ f (γ t) v :=
    (hF.comp_of_eq hγC.continuousAt hγ0).preimage_mem_nhds
      (Ioi_mem_nhds (show 0 < fderiv ℝ f (γ 0) v from hγ0.symm ▸ hIn))
  have hNear : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U ∧ 0 < fderiv ℝ f (γ t) v :=
    hO.and hPositive
  obtain ⟨ε,hε,hεBox⟩ := Metric.mem_nhds_iff.mp hNear
  let d := min ε 1 / 2
  have hd : 0 < d := half_pos (lt_min hε zero_lt_one)
  have hdε : d < ε := (half_lt_self (lt_min hε zero_lt_one)).trans_le (min_le_left _ _)
  have hd1 : d < 1 := (half_lt_self (lt_min hε zero_lt_one)).trans_le (min_le_right _ _)
  have hI (t : ℝ) (ht : t ∈ Ioo (-d) d) : γ t ∈ U ∧ 0 < fderiv ℝ f (γ t) v := by
    apply hεBox
    rw [Real.ball_eq_Ioo,zero_sub,zero_add]
    exact ⟨(neg_lt_neg hdε).trans ht.1,ht.2.trans hdε⟩
  have hMono : StrictMonoOn (f ∘ γ) (Ioo (-d) d) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (hf.continuousOn.comp hγC.continuousOn (fun t ht ↦ (hI t ht).1))
    intro t ht
    rw [isOpen_Ioo.interior_eq] at ht
    have hF := (hf.contDiffAt (hU.mem_nhds (hI t ht).1)).differentiableAt (by simp)
    rw [(hF.hasFDerivAt.comp_hasDerivAt t (hγ t)).deriv]
    exact (hI t ht).2
  have htSign (t : ℝ) (ht : t ∈ Ioo (-d) d) : f p < f (γ t) ↔ 0 < t := by
    rw [← hγ0]
    exact hMono.lt_iff_lt ⟨neg_neg_of_pos hd,hd⟩ ht
  let W := U ∩ (fun z : Plane ↦ l (z-p)) ⁻¹' Ioo (-d) d
  have hSeg : openSegment ℝ p q = γ '' Ioo 0 1 := by
    rw [openSegment_eq_image_lineMap]
    congr 1
    funext t
    rw [AffineMap.lineMap_apply_module',add_comm]
  refine ⟨W,g,hU.inter (isOpen_Ioo.preimage
    (l.continuous.comp (continuous_id.sub continuous_const))),?_,inter_subset_left,hIndep,?_⟩
  · exact ⟨hp,by simpa only [mem_preimage,sub_self,map_zero] using
      (show (0 : ℝ) ∈ Ioo (-d) d from ⟨neg_neg_of_pos hd,hd⟩)⟩
  · intro z hz
    have hParam : ∀ t, l (γ t - p) = t := by
      intro t
      simp [γ,map_smul,hlv]
    rw [hSeg]
    constructor
    · rintro ⟨t,ht,rfl⟩
      have htI : t ∈ Ioo (-d) d := by
        have ht' : l (γ t - p) ∈ Ioo (-d) d := hz.2
        rwa [hParam] at ht'
      refine ⟨(htSign t htI).2 ht.1,?_⟩
      simp [γ,hgv]
    · rintro ⟨hF,hG⟩
      let t := l (z-p)
      have htI : t ∈ Ioo (-d) d := hz.2
      have hzG : g (z-p) = 0 := by rw [map_sub,hG,sub_self]
      have hzt : γ t = z := by
        change p + l (z-p) • v = z
        rw [hRecover (z-p) hzG,add_sub_cancel]
      exact ⟨t,⟨(htSign t htI).1 (hzt ▸ hF),htI.2.trans hd1⟩,hzt⟩

/-- A straight slit entering a regular boundary transversely has two
embedded C² corner patches. Their open banks partition the actual
local superlevel with the segment removed. -/
public theorem exists_transverse_straight_slit_endpoint_patches
    {U : Set Plane} (hU : IsOpen U) {f : Plane → ℝ} (hf : ContDiffOn ℝ 2 f U)
    {p q : Plane} (hp : p ∈ U) (hIn : 0 < fderiv ℝ f p (q-p)) :
    ∃ (e : OpenPartialHomeomorph Plane Plane) (δ : ℝ), 0 < δ ∧
      let C := Icc 0 δ ×ˢ Icc 0 δ
      let O := fun s ↦ slitHalfEdgePatch e s '' (Ioo 0 δ ×ˢ Ioo 0 δ)
      let W := e.symm '' (Ioo (-δ) δ ×ˢ Ioo (-δ) δ)
      p ∈ W ∧ IsOpen W ∧ W ⊆ U ∧
      (∀ s, IsOpen (O s) ∧ IsConnected (O s) ∧
        IsClosedEmbedding (fun z : C ↦ slitHalfEdgePatch e s z.val) ∧
        ContDiffOn ℝ 2 (slitHalfEdgePatch e s) C ∧
        (∀ z ∈ C, Bijective (fderiv ℝ (slitHalfEdgePatch e s) z)) ∧
        closure (O s) = slitHalfEdgePatch e s '' C) ∧
      Disjoint (O true) (O false) ∧
      ({z ∈ W | f p < f z} \ openSegment ℝ p q) = O true ∪ O false ∧
      (∀ t ∈ Icc 0 δ,
        slitHalfEdgePatch e true (t,0) = slitHalfEdgePatch e false (t,0) ∧
        f (slitHalfEdgePatch e true (t,0)) = f p + t) ∧
      (∀ s t, t ∈ Icc 0 δ → f (slitHalfEdgePatch e s (0,t)) = f p) ∧
      ∀ s, slitHalfEdgePatch e s (0,0) = p := by
  obtain ⟨V,g,hV,hpV,hVU,hI,hTrace⟩ := exists_scalar_level_of_transverse_straight_slit hU hf hp hIn
  have hIndep : LinearIndependent ℝ ![fderiv ℝ f p, fderiv ℝ g p] := by
    rw [g.hasFDerivAt.fderiv]
    exact hI
  have hDim : Module.finrank ℝ Plane = 2 := by simp [Module.finrank_prod]
  obtain ⟨e,δ,hδ,hpW,hWo,hWV,hBanks,hDis,hPhysical,hSeam,hRays,hTip⟩ :=
    exists_transverse_slit_endpoint_patches hDim hV hpV (hf.mono hVU) g.contDiff.contDiffOn hIndep
  refine ⟨e,δ,hδ,hpW,hWo,hWV.trans hVU,hBanks,hDis,?_,
    fun t ht ↦ ⟨(hSeam t ht).1,(hSeam t ht).2.1⟩,
    fun s t ht ↦ (hRays s t ht).1,hTip⟩
  rw [← hPhysical]
  ext z
  constructor
  · rintro ⟨⟨hz,hfpos⟩,hn⟩
    exact ⟨⟨hz,hfpos⟩,fun hg ↦ hn ((hTrace z (hWV hz)).2 ⟨hfpos,hg⟩)⟩
  · rintro ⟨⟨hz,hfpos⟩,hn⟩
    exact ⟨⟨hz,hfpos⟩,fun hs ↦ hn ((hTrace z (hWV hz)).1 hs).2⟩

end LeanGeometry.Ilmanen1995
