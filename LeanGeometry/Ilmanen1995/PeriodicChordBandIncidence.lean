module

public import LeanGeometry.Ilmanen1995.PeriodicChordCoreIncidence
public import LeanGeometry.Ilmanen1995.FaceGeodesicCurvature
import all LeanGeometry.Ilmanen1995.PeriodicChordCoreIncidence
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Incidence and orientations across periodic collar bands -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Set Topology Geometry

local notation "Circle₁" => AddCircle (1 : ℝ)
local notation "Plane" => ℝ × ℝ
local notation "I" => Icc (0 : ℝ) 1
local notation "Sq" => I ×ˢ I
local notation "Δ" => standardCoordinateTriangle

private theorem periodicChordTriangles_subset_region
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) (g : Circle₁ → ℝ)
    {R : ℝ} (hR : 0 < R)
    (hTarget : (univ : Set Circle₁) ×ˢ Ioo (-R) R ⊆ e.target)
    (hNeg : ∀ θ, g θ ∈ Ioo (-R) 0) (p q : E)
    (hGraph : ∀ t ∈ I, (e (lineMap p q t)).2 = g (e (lineMap p q t)).1) :
    let P := periodicCollarChordBand e p q
    let B := periodicCollarChordBandRegion e p q
    P '' Δ ⊆ B ∧ (P ∘ radialWedgeFlip) '' Δ ⊆ B := by
  intro P B
  have hCover : P '' Sq = B := by
    change P '' Sq = periodicCollarChordBandRegion e p q
    rw [periodicCollarChordBandRegion_eq_stripOver e g p q hGraph]
    exact periodic_collar_chord_interpolation_image_eq_stripOver e g hR hTarget hNeg p q hGraph
  rw [← hCover]
  refine ⟨image_mono triangle_subset_closed_unit_square,?_⟩
  intro y hy
  obtain ⟨z,hz,rfl⟩ := hy
  exact mem_image_of_mem P (flip_triangle_subset_closed_unit_square z hz)

/-- If consecutive bands meet along their one common normal face,
the four pairs of actual triangles meet respectively at the inner
corner, at the whole normal edge, at no point, and at the outer
corner. This is the facewise incidence needed to glue across the
annular seam. -/
public theorem periodicChordTriangles_inter_consecutive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) (g : Circle₁ → ℝ)
    {R : ℝ} (hR : 0 < R)
    (hTarget : (univ : Set Circle₁) ×ˢ Ioo (-R) R ⊆ e.target)
    (hNeg : ∀ θ, g θ ∈ Ioo (-R) 0) (p q r : E)
    (hSL : MapsTo (lineMap p q) I e.source) (hSR : MapsTo (lineMap q r) I e.source)
    (hGL : ∀ t ∈ I, (e (lineMap p q t)).2 = g (e (lineMap p q t)).1)
    (hGR : ∀ t ∈ I, (e (lineMap q r t)).2 = g (e (lineMap q r t)).1)
    (hIL : InjOn (fun t ↦ (e (lineMap p q t)).1) I)
    (hIR : InjOn (fun t ↦ (e (lineMap q r t)).1) I)
    (hMeet : periodicCollarChordBandRegion e p q ∩ periodicCollarChordBandRegion e q r =
      periodicCollarNormalFiber e g (e q).1) :
    let PL := periodicCollarChordBand e p q '' Δ
    let QL := (periodicCollarChordBand e p q ∘ radialWedgeFlip) '' Δ
    let PR := periodicCollarChordBand e q r '' Δ
    let QR := (periodicCollarChordBand e q r ∘ radialWedgeFlip) '' Δ
    PL ∩ PR = {q} ∧ QL ∩ PR = periodicCollarNormalFiber e g (e q).1 ∧
      PL ∩ QR = ∅ ∧ QL ∩ QR = {e.symm ((e q).1,0)} := by
  intro PL QL PR QR
  let A := periodicCollarChordBandRegion e p q
  let B := periodicCollarChordBandRegion e q r
  let F := periodicCollarNormalFiber e g (e q).1
  let w := e.symm ((e q).1,0)
  have hL := periodicChordTriangles_inter_endFibers e g hR hTarget hNeg p q hSL hGL hIL
  have hR' := periodicChordTriangles_inter_endFibers e g hR hTarget hNeg q r hSR hGR hIR
  have hPL : PL ∩ F = {q} := hL.2.2.1
  have hQL : QL ∩ F = F := hL.2.2.2
  have hPR : PR ∩ F = F := hR'.1
  have hQR : QR ∩ F = {w} := hR'.2.1
  have hI (L R' : Set E) (hL : L ⊆ A) (hR' : R' ⊆ B) :
      L ∩ R' = (L∩F) ∩ (R'∩F) := by
    ext x
    constructor
    · rintro ⟨h₁,h₂⟩
      have hF : x ∈ F := by
        change x ∈ periodicCollarNormalFiber e g (e q).1
        rw [← hMeet]
        exact ⟨hL h₁,hR' h₂⟩
      exact ⟨⟨h₁,hF⟩,h₂,hF⟩
    · exact fun h ↦ ⟨h.1.1,h.2.1⟩
  have hSubL := periodicChordTriangles_subset_region e g hR hTarget hNeg p q hGL
  have hSubR := periodicChordTriangles_subset_region e g hR hTarget hNeg q r hGR
  have hwF : w ∈ F := ⟨((e q).1,0),⟨rfl,(hNeg (e q).1).2.le,le_rfl⟩,rfl⟩
  have hqF : q ∈ F := by
    have h0 : (0 : ℝ) ∈ I := left_mem_Icc.mpr zero_le_one
    have hS : q ∈ e.source := by simpa only [lineMap_apply_zero] using hSR h0
    have hN : (e q).2 = g (e q).1 := by simpa only [lineMap_apply_zero] using hGR 0 h0
    exact ⟨e q,⟨rfl,hN.ge,hN.trans_le (hNeg (e q).1).2.le⟩,e.left_inv hS⟩
  have hNe : q ≠ w := by
    intro hEq
    have hNe' : (e q).2 ≠ 0 := by
      have hN := hGR 0 (left_mem_Icc.mpr zero_le_one)
      rw [lineMap_apply_zero] at hN
      rw [hN]
      exact (hNeg (e q).1).2.ne
    have hT : ((e q).1,(0 : ℝ)) ∈ e.target :=
      hTarget ⟨mem_univ _,neg_lt_zero.mpr hR,hR⟩
    exact hNe' (congrArg (Prod.snd : Circle₁ × ℝ → ℝ)
      ((congrArg e hEq).trans (e.right_inv hT)))
  refine ⟨?_,?_,?_,?_⟩
  · rw [hI _ _ hSubL.1 hSubR.1,hPL,hPR]
    exact inter_eq_left.mpr (singleton_subset_iff.mpr hqF)
  · rw [hI _ _ hSubL.2 hSubR.1,hQL,hPR,inter_self]
  · rw [hI _ _ hSubL.1 hSubR.2,hPL,hQR]
    exact Set.disjoint_iff_inter_eq_empty.mp (disjoint_singleton.mpr hNe)
  · rw [hI _ _ hSubL.2 hSubR.2,hQL,hQR]
    exact inter_eq_right.mpr (singleton_subset_iff.mpr hwF)

/-- The intersection of two actual closed chord bands can be read
directly from their angular endpoint sets, including a cyclic wrap. -/
public theorem periodicCollarChordBandRegion_inter_of_ordered_arcs
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) (g : Circle₁ → ℝ)
    {R : ℝ} (hR : 0 < R)
    (hTarget : (univ : Set Circle₁) ×ˢ Ioo (-R) R ⊆ e.target)
    (hNeg : ∀ θ, g θ ∈ Ioo (-R) 0) (p q r s : E)
    (hGL : ∀ t ∈ I, (e (lineMap p q t)).2 = g (e (lineMap p q t)).1)
    (hGR : ∀ t ∈ I, (e (lineMap r s t)).2 = g (e (lineMap r s t)).1)
    {a b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hc : 0 ≤ c) (hd : d ≤ 1)
    (hab : a ≤ b) (hcd : c ≤ d) (hOrder : b ≤ c ∨ d ≤ a)
    (hArcL : (Prod.fst ∘ e) '' segment ℝ p q = ((↑) : ℝ → Circle₁) '' Icc a b)
    (hArcR : (Prod.fst ∘ e) '' segment ℝ r s = ((↑) : ℝ → Circle₁) '' Icc c d) :
    periodicCollarChordBandRegion e p q ∩ periodicCollarChordBandRegion e r s =
      ⋃ θ : {θ : Circle₁ // θ ∈ ({(a : Circle₁),(b : Circle₁)} : Set Circle₁) ∩
        {(c : Circle₁),(d : Circle₁)}}, periodicCollarNormalFiber e g θ.val := by
  rw [periodicCollarChordBandRegion_eq_stripOver e g p q hGL,
    periodicCollarChordBandRegion_eq_stripOver e g r s hGR,hArcL,hArcR]
  exact collarGraphStripOver_periodicArcs_inter e g hR hTarget hNeg ha hb hc hd hab hcd hOrder

/-- If the two sets of endpoints share only one angle, the resulting
intersection is just the original material normal segment at that
angle. -/
public theorem iUnion_periodicCollarNormalFiber_singleton
    {E : Type*} [TopologicalSpace E]
    (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) (g : Circle₁ → ℝ) (θ : Circle₁) :
    (⋃ z : {z : Circle₁ // z ∈ ({θ} : Set Circle₁)}, periodicCollarNormalFiber e g z.val) =
      periodicCollarNormalFiber e g θ := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨z,hz⟩ := mem_iUnion.mp hx
    have he : z.val = θ := z.property
    rwa [he] at hz
  · exact fun x hx ↦ mem_iUnion.mpr ⟨⟨θ,mem_singleton θ⟩,hx⟩

/-- The two actual triangular maps of a band, indexed by lower/upper. -/
@[expose] public noncomputable def periodicCollarBandFace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) (p q : E) (upper : Bool) :
    Plane → E :=
  if upper then periodicCollarChordBand e p q ∘ radialWedgeFlip
  else periodicCollarChordBand e p q

/-- The pairing of all triangle-side occurrences. Interior labels are
the diagonals and the successive normal seams. The two remaining
boundary labels are the inner and outer side of each band. -/
@[expose] public def periodicCollarSidePairing {ι : Type*} (next : Equiv.Perm ι) :
    ((ι × Bool) × Fin 3) ≃ (((ι ⊕ ι) × Fin 2) ⊕ (ι × Bool)) where
  toFun := fun ((i,upper),j) ↦
    if j = 0 then Sum.inr (i,upper)
    else if j = 1 then Sum.inl (Sum.inl i, if upper then 1 else 0)
    else if upper then Sum.inl (Sum.inr i,0) else Sum.inl (Sum.inr (next.symm i),1)
  invFun := fun
    | .inr (i,upper) => ((i,upper),0)
    | .inl (.inl i,k) => ((i,decide (k = 1)),1)
    | .inl (.inr i,k) => if k = 0 then ((i,true),2) else ((next i,false),2)
  left_inv := by
    rintro ⟨⟨i,b⟩,j⟩
    fin_cases j <;> cases b <;> simp
  right_inv := by
    rintro (⟨i|i,k⟩ | ⟨i,b⟩)
    · fin_cases k <;> simp
    · fin_cases k <;> simp
    · cases b <;> simp

/-- The material side readouts under this pairing. The second
occurrence of each internal label traverses the first occurrence
in the reverse direction. On the inner boundary the original chord
parameter is retained exactly. -/
public theorem periodicCollarSidePairing_readout
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) (p q : ι → E) (next : Equiv.Perm ι)
    (hNext : ∀ i, q i = p (next i))
    (hSource : ∀ i, MapsTo (lineMap (p i) (q i)) I e.source) :
    let F (i : ι) := periodicCollarChordBand e (p i) (q i)
    let face := fun a : ι × Bool ↦ periodicCollarBandFace e (p a.1) (q a.1) a.2
    let side := fun a : (ι × Bool) × Fin 3 ↦ face a.1 ∘ coordinateTriangleEdge a.2
    let inward (label : ι ⊕ ι) (t : ℝ) := match label with
      | .inl i => F i (1-t,t)
      | .inr i => e.symm ((e (q i)).1,(1-t)*(e (q i)).2)
    let boundary (a : ι × Bool) (t : ℝ) :=
      if a.2 then e.symm ((e (lineMap (p a.1) (q a.1) (1-t))).1,0)
      else lineMap (p a.1) (q a.1) t
    (∀ z : (ι ⊕ ι) × Fin 2, EqOn (side ((periodicCollarSidePairing next).symm (.inl z)))
      (fun t ↦ inward z.1 (if z.2 = 0 then t else 1-t)) I) ∧
    ∀ z : ι × Bool, EqOn (side ((periodicCollarSidePairing next).symm (.inr z)))
      (boundary z) I := by
  intro F face side inward boundary
  constructor
  · rintro ⟨i|i,k⟩ <;> fin_cases k <;> intro t ht
    · rfl
    · change F i (radialWedgeFlip (1-t,t)) = F i (1-(1-t),1-t)
      rfl
    · change F i (radialWedgeFlip (0,1-t)) = _
      have hFlip : radialWedgeFlip (0,1-t) = (1,t) := by simp [radialWedgeFlip]
      rw [hFlip]
      simp [F,inward,periodicCollarChordBand]
    · change F (next i) (0,1-t) = e.symm ((e (q i)).1,(1-(1-t))*(e (q i)).2)
      simp only [F,periodicCollarChordBand,lineMap_apply_zero,← hNext i]
  · rintro ⟨i,_|_⟩ <;> intro t ht
    · change e.symm ((e (lineMap (p i) (q i) t)).1,(1-0)*(e (lineMap (p i) (q i) t)).2) =
        lineMap (p i) (q i) t
      simpa only [sub_zero,one_mul,Prod.eta] using e.left_inv (hSource i ht)
    · change F i (radialWedgeFlip (t,0)) = _
      have hFlip : radialWedgeFlip (t,0) = (1-t,1) := by simp [radialWedgeFlip]
      rw [hFlip]
      simp [F,boundary,periodicCollarChordBand]

private theorem injective_periodicArc_initial_angles {ι : Type*} (l r : ι → ℝ)
    (hRange : ∀ i, 0 ≤ l i ∧ l i < r i ∧ r i ≤ 1)
    (hOrder : ∀ i j, i ≠ j → r i ≤ l j ∨ r j ≤ l i) :
    Injective (fun i ↦ (l i : Circle₁)) := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  intro i j h
  have hIn (k : ι) : l k ∈ Ico (0 : ℝ) (0+1) := by
    rw [zero_add]
    exact ⟨(hRange k).1,(hRange k).2.1.trans_le (hRange k).2.2⟩
  have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hIn i) (hIn j)).mp h
  by_contra hne
  rcases hOrder i j hne with hO | hO
  · linarith [(hRange i).2.1]
  · linarith [(hRange j).2.1]

/-- All distinct bands in an ordered periodic subdivision have the
prescribed incidences. Successive bands share one full normal edge,
with the exact four triangle intersections; bands separated in both
cyclic directions have disjoint triangles. -/
public theorem periodicCollarBandFamily_intersections
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph E (Circle₁ × ℝ)) (g : Circle₁ → ℝ)
    {R : ℝ} (hR : 0 < R)
    (hTarget : (univ : Set Circle₁) ×ˢ Ioo (-R) R ⊆ e.target)
    (hNeg : ∀ θ, g θ ∈ Ioo (-R) 0) (p q : ι → E) (next : Equiv.Perm ι)
    (hNext : ∀ i, q i = p (next i))
    (hCycle : ∀ i, next i ≠ i ∧ next (next i) ≠ i)
    (hSource : ∀ i, MapsTo (lineMap (p i) (q i)) I e.source)
    (hGraph : ∀ i t, t ∈ I →
      (e (lineMap (p i) (q i) t)).2 = g (e (lineMap (p i) (q i) t)).1)
    (hInj : ∀ i, InjOn (fun t ↦ (e (lineMap (p i) (q i) t)).1) I)
    (l r : ι → ℝ) (hRange : ∀ i, 0 ≤ l i ∧ l i < r i ∧ r i ≤ 1)
    (hOrder : ∀ i j, i ≠ j → r i ≤ l j ∨ r j ≤ l i)
    (hEnds : ∀ i, (e (p i)).1 = (l i : Circle₁) ∧ (e (q i)).1 = (r i : Circle₁))
    (hArcs : ∀ i, (Prod.fst ∘ e) '' segment ℝ (p i) (q i) =
      ((↑) : ℝ → Circle₁) '' Icc (l i) (r i)) :
    let B (i : ι) := periodicCollarChordBandRegion e (p i) (q i)
    let F (i : ι) (upper : Bool) := periodicCollarBandFace e (p i) (q i) upper '' Δ
    (∀ i, B i ∩ B (next i) = periodicCollarNormalFiber e g (e (q i)).1 ∧
      F i false ∩ F (next i) false = {q i} ∧
      F i true ∩ F (next i) false = periodicCollarNormalFiber e g (e (q i)).1 ∧
      F i false ∩ F (next i) true = ∅ ∧
      F i true ∩ F (next i) true = {e.symm ((e (q i)).1,0)}) ∧
    ∀ i j, i ≠ j → next i ≠ j → next j ≠ i →
      B i ∩ B j = ∅ ∧ ∀ u v, Disjoint (F i u) (F j v) := by
  intro B F
  let A (i : ι) : Circle₁ := (l i : Circle₁)
  let D (i j : ι) : Set Circle₁ := ({A i,A (next i)} : Set Circle₁) ∩ {A j,A (next j)}
  have hA : Injective A := injective_periodicArc_initial_angles l r hRange hOrder
  have hRead (i : ι) : (r i : Circle₁) = A (next i) :=
    (hEnds i).2.symm.trans ((congrArg (fun x ↦ (e x).1) (hNext i)).trans (hEnds (next i)).1)
  have hMeet (i j : ι) (hij : i ≠ j) :
      B i ∩ B j = ⋃ θ : {θ // θ ∈ D i j}, periodicCollarNormalFiber e g θ.val := by
    have hM := periodicCollarChordBandRegion_inter_of_ordered_arcs e g hR hTarget hNeg
      (p i) (q i) (p j) (q j) (hGraph i) (hGraph j)
      (hRange i).1 (hRange i).2.2 (hRange j).1 (hRange j).2.2
      (hRange i).2.1.le (hRange j).2.1.le (hOrder i j hij) (hArcs i) (hArcs j)
    rw [hRead i,hRead j] at hM
    exact hM
  have hNeighbor (i : ι) : D i (next i) = {A (next i)} := by
    ext θ
    change θ ∈ ({A i,A (next i)} : Set Circle₁) ∩ {A (next i),A (next (next i))} ↔ _
    simp only [mem_inter_iff,mem_insert_iff,mem_singleton_iff]
    constructor
    · rintro ⟨h₁|h₁,h₂|h₂⟩
      · exact h₂
      · exact ((hCycle i).2 (hA (h₂.symm.trans h₁))).elim
      · exact h₁
      · exact h₁
    · exact fun h ↦ ⟨Or.inr h,Or.inl h⟩
  have hSub (i : ι) (u : Bool) : F i u ⊆ B i := by
    have h := periodicChordTriangles_subset_region e g hR hTarget hNeg (p i) (q i) (hGraph i)
    cases u
    · exact h.1
    · exact h.2
  constructor
  · intro i
    have hM := hMeet i (next i) (hCycle i).1.symm
    have hN : B i ∩ B (next i) = periodicCollarNormalFiber e g (e (q i)).1 := by
      rw [hNeighbor i] at hM
      rw [hM,iUnion_periodicCollarNormalFiber_singleton,(hEnds i).2,hRead i]
    refine ⟨hN,?_⟩
    have hP := periodicChordTriangles_inter_consecutive e g hR hTarget hNeg
      (p i) (q i) (q (next i)) (hSource i) ((hNext i).symm ▸ hSource (next i))
      (hGraph i) ((hNext i).symm ▸ hGraph (next i)) (hInj i)
      ((hNext i).symm ▸ hInj (next i)) ?_
    · simpa [F,periodicCollarBandFace,hNext i] using hP
    · simpa only [B,hNext i] using hN
  · intro i j hij hij' hji'
    have hEmpty : IsEmpty {θ : Circle₁ // θ ∈ D i j} := by
      constructor
      rintro ⟨θ,hθ⟩
      change θ ∈ ({A i,A (next i)} : Set Circle₁) ∩ {A j,A (next j)} at hθ
      simp only [mem_inter_iff,mem_insert_iff,mem_singleton_iff] at hθ
      rcases hθ with ⟨h₁|h₁,h₂|h₂⟩
      · exact hij (hA (h₁.symm.trans h₂))
      · exact hji' (hA (h₂.symm.trans h₁))
      · exact hij' (hA (h₁.symm.trans h₂))
      · exact hij (next.injective (hA (h₁.symm.trans h₂)))
    let := hEmpty
    have hB : B i ∩ B j = ∅ := by rw [hMeet i j hij,iUnion_of_empty]
    exact ⟨hB,fun u v ↦ Disjoint.mono (hSub i u) (hSub j v)
      (Set.disjoint_iff_inter_eq_empty.mpr hB)⟩

end LeanGeometry.Ilmanen1995
