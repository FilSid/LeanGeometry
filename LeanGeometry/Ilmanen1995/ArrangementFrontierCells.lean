module

public import LeanGeometry.Ilmanen1995.MaterialArrangementComponents
import all LeanGeometry.Ilmanen1995.MaterialArrangementComponents
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-! # Finite preconnected frontier pieces from actual rectangular charts -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set SignType
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ

private def signInterval (r : ℝ) (s : SignType) : Set ℝ := Ioo (-r) r ∩ {u | sign u = s}

private def signRectangle (r : ℝ) (s : SignType × SignType) : Set Plane :=
  signInterval r s.1 ×ˢ signInterval r s.2

private theorem signInterval_zero {r : ℝ} (hr : 0 < r) : signInterval r .zero = {0} := by
  ext x
  constructor
  · exact fun hx ↦ sign_eq_zero_iff.mp hx.2
  · intro hx
    have hzero : x = 0 := hx
    subst x
    exact ⟨⟨neg_lt_zero.mpr hr,hr⟩,sign_zero⟩

private theorem signInterval_neg {r : ℝ} (hr : 0 < r) : signInterval r .neg = Ioo (-r) 0 := by
  ext x
  constructor
  · exact fun hx ↦ ⟨hx.1.1,sign_eq_neg_one_iff.mp hx.2⟩
  · exact fun hx ↦ ⟨⟨hx.1,hx.2.trans hr⟩,sign_eq_neg_one_iff.mpr hx.2⟩

private theorem signInterval_pos {r : ℝ} (hr : 0 < r) : signInterval r .pos = Ioo 0 r := by
  ext x
  constructor
  · exact fun hx ↦ ⟨sign_eq_one_iff.mp hx.2,hx.1.2⟩
  · exact fun hx ↦ ⟨⟨(neg_lt_zero.mpr hr).trans hx.1,hx.2⟩,sign_eq_one_iff.mpr hx.1⟩

private theorem signInterval_convex (r : ℝ) (s : SignType) : Convex ℝ (signInterval r s) :=
  (convex_Ioo _ _).inter (convex_sign_fiber s)

private theorem mem_closure_signInterval_of_sameSign {r x y : ℝ} (hr : 0 < r)
    (hy : y ∈ Ioo (-r) r) (heq : sign y = sign x) {s : SignType}
    (hx : x ∈ closure (signInterval r s)) : y ∈ closure (signInterval r s) := by
  cases s with
  | zero =>
    rw [signInterval_zero hr,closure_singleton] at hx ⊢
    exact sign_eq_zero_iff.mp (heq.trans (by simpa only [mem_singleton_iff.mp hx] using sign_zero))
  | neg =>
    rw [signInterval_neg hr,closure_Ioo (neg_lt_zero.mpr hr).ne] at hx ⊢
    refine ⟨hy.1.le,?_⟩
    by_contra hn
    have h : 0 < x := sign_eq_one_iff.mp (heq.symm.trans (sign_eq_one_iff.mpr (lt_of_not_ge hn)))
    exact (not_lt_of_ge hx.2) h
  | pos =>
    rw [signInterval_pos hr,closure_Ioo hr.ne] at hx ⊢
    refine ⟨?_,hy.2.le⟩
    by_contra hn
    have h : x < 0 := sign_eq_neg_one_iff.mp
      (heq.symm.trans (sign_eq_neg_one_iff.mpr (lt_of_not_ge hn)))
    exact (not_lt_of_ge hx.1) h

private theorem mem_closure_rectangles_of_sameSign {r : ℝ} (hr : 0 < r)
    {x y : Plane} (hy : y ∈ Ioo (-r) r ×ˢ Ioo (-r) r)
    (h₁ : sign y.1 = sign x.1) (h₂ : sign y.2 = sign x.2)
    {s : SignType × SignType} (hx : x ∈ closure (signRectangle r s)) :
    y ∈ closure (signRectangle r s) := by
  rw [signRectangle,closure_prod_eq] at hx ⊢
  exact ⟨mem_closure_signInterval_of_sameSign hr hy.1 h₁ hx.1,
    mem_closure_signInterval_of_sameSign hr hy.2 h₂ hx.2⟩

private theorem isOpen_iUnion_selected_signRectangles {M : Type*} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M Plane) {r : ℝ} (hBox : e.target = Ioo (-r) r ×ˢ Ioo (-r) r)
    {A : Set M} (hA : IsOpen A) (V : Set (SignType × SignType))
    (hD : e.IsImage A (⋃ s ∈ V, signRectangle r s)) : IsOpen (⋃ s ∈ V, signRectangle r s) := by
  have hSub : (⋃ s ∈ V, signRectangle r s) ⊆ e.target := by
    rintro w hw
    obtain ⟨s,hs⟩ := mem_iUnion.mp hw
    obtain ⟨_,hwS⟩ := mem_iUnion.mp hs
    rw [hBox]
    exact ⟨hwS.1.1,hwS.2.1⟩
  rw [← inter_eq_right.mpr hSub, ← hD.image_eq]
  exact e.isOpen_image_of_subset_source (e.open_source.inter hA) inter_subset_left

set_option maxHeartbeats 800000 in
/-- Near a normal-crossing chart, the actual frontier of a complementary
component is covered by connected pieces of its coordinate sign cells.
The same statement handles a regular boundary arc or an artificial chart
axis used only to make the rectangular coordinates. -/
public theorem exists_local_frontier_pieces_of_rectangular_sign_chart
    {M : Type*} [TopologicalSpace M] [LocallyConnectedSpace M]
    (e : OpenPartialHomeomorph M Plane) {r : ℝ} (hr : 0 < r)
    (hBox : e.target = Ioo (-r) r ×ˢ Ioo (-r) r)
    {A : Set M} (hA : IsOpen A) (x : M)
    (hSigns : ∀ y ∈ e.source, ∀ z ∈ e.source,
      sign (e y).1 = sign (e z).1 → sign (e y).2 = sign (e z).2 → (y ∈ A ↔ z ∈ A)) :
    ∃ P : SignType × SignType → Set M,
      (∀ s, IsPreconnected (P s) ∧ P s ⊆ frontier (connectedComponentIn A x)) ∧
      frontier (connectedComponentIn A x) ∩ e.source ⊆ ⋃ s, P s := by
  classical
  let C := connectedComponentIn A x
  let B (s : SignType × SignType) := e.symm '' signRectangle r s
  have hSub (s : SignType × SignType) : signRectangle r s ⊆ e.target := by
    rw [hBox]
    exact fun _ h ↦ ⟨h.1.1,h.2.1⟩
  have hBSrc (s : SignType × SignType) : B s ⊆ e.source := by
    intro z hz
    obtain ⟨w,hw,hwz⟩ := hz
    exact hwz ▸ e.map_target (hSub s hw)
  have hPre (s : SignType × SignType) : IsPreconnected (B s) :=
    ((signInterval_convex r s.1).isPreconnected.prod (signInterval_convex r s.2).isPreconnected).image
      _ (e.continuousOn_symm.mono (hSub s))
  have hMatch {s : SignType × SignType} {z : M} (hz : z ∈ e.source) :
      z ∈ B s ↔ e z ∈ signRectangle r s := by
    constructor
    · rintro ⟨w,hw,rfl⟩
      rwa [e.right_inv (hSub s hw)]
    · intro hw
      exact ⟨e z,hw,e.left_inv hz⟩
  have hSat (s : SignType × SignType) (h : (C ∩ B s).Nonempty) : B s ⊆ C := by
    obtain ⟨y,hyC,hyB⟩ := h
    have hyA := connectedComponentIn_subset A x hyC
    have hyS := hBSrc _ hyB
    have hyR := (hMatch hyS).mp hyB
    have hBA : B s ⊆ A := by
      intro z hzB
      have hzS := hBSrc _ hzB
      have hzR := (hMatch hzS).mp hzB
      exact (hSigns y hyS z hzS (hyR.1.2.trans hzR.1.2.symm)
        (hyR.2.2.trans hzR.2.2.symm)).mp hyA
    have hComp := (hPre s).subset_connectedComponentIn hyB hBA
    rwa [← connectedComponentIn_eq hyC] at hComp
  let active := {s : SignType × SignType | (C ∩ B s).Nonempty}
  let D := ⋃ s ∈ active, signRectangle r s
  have hDUnion : D = ⋃ t : active, signRectangle r t.val := by
    ext w
    constructor
    · intro hw
      obtain ⟨s,hs⟩ := mem_iUnion.mp hw
      obtain ⟨hAs,hwS⟩ := mem_iUnion.mp hs
      exact mem_iUnion.mpr ⟨⟨s,hAs⟩,hwS⟩
    · intro hw
      obtain ⟨t,ht⟩ := mem_iUnion.mp hw
      exact mem_iUnion.mpr ⟨t.val,mem_iUnion.mpr ⟨t.property,ht⟩⟩
  have hImage : e.IsImage C D := by
    intro y hyS
    constructor
    · intro hy
      obtain ⟨s,hs⟩ := mem_iUnion.mp hy
      obtain ⟨hActive,hyR⟩ := mem_iUnion.mp hs
      exact hSat s hActive ((hMatch hyS).mpr hyR)
    · intro hyC
      let s := (sign (e y).1, sign (e y).2)
      have hBoxy : e y ∈ Ioo (-r) r ×ˢ Ioo (-r) r := hBox ▸ e.map_source hyS
      have hyR : e y ∈ signRectangle r s := ⟨⟨hBoxy.1,rfl⟩,⟨hBoxy.2,rfl⟩⟩
      exact mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨⟨y,hyC,(hMatch hyS).mpr hyR⟩,hyR⟩⟩
  have hOpenD : IsOpen D := isOpen_iUnion_selected_signRectangles e hBox (hA.connectedComponentIn (x := x))
    active hImage
  have hFront (s : SignType × SignType) (h : (frontier C ∩ B s).Nonempty) : B s ⊆ frontier C := by
    obtain ⟨y,hyF,hyB⟩ := h
    intro z hzB
    have hyS := hBSrc _ hyB
    have hzS := hBSrc _ hzB
    have hyR := (hMatch hyS).mp hyB
    have hzR := (hMatch hzS).mp hzB
    have hyD := (hImage.frontier hyS).mpr hyF
    rw [hOpenD.frontier_eq] at hyD
    have hyC : e y ∈ closure D := hyD.1
    rw [hDUnion, closure_iUnion_of_finite] at hyC
    obtain ⟨t,ht⟩ := mem_iUnion.mp hyC
    have hzP : e z ∈ Ioo (-r) r ×ˢ Ioo (-r) r := hBox ▸ e.map_source hzS
    refine (hImage.frontier hzS).mp ?_
    rw [hOpenD.frontier_eq]
    refine ⟨?_, ?_⟩
    · rw [hDUnion, closure_iUnion_of_finite]
      exact mem_iUnion.mpr ⟨t,mem_closure_rectangles_of_sameSign hr hzP
        (hzR.1.2.trans hyR.1.2.symm) (hzR.2.2.trans hyR.2.2.symm) ht⟩
    · intro hzD
      obtain ⟨t,ht'⟩ := mem_iUnion.mp hzD
      obtain ⟨hta,hzRt⟩ := mem_iUnion.mp ht'
      have heq : s = t := Prod.ext
        (hzR.1.2.symm.trans hzRt.1.2) (hzR.2.2.symm.trans hzRt.2.2)
      exact hyD.2 (mem_iUnion.mpr ⟨t,mem_iUnion.mpr ⟨hta,heq ▸ hyR⟩⟩)
  let P (s : SignType × SignType) := if (frontier C ∩ B s).Nonempty then B s else ∅
  refine ⟨P,?_,?_⟩
  ·
    intro s
    by_cases hs : (frontier C ∩ B s).Nonempty
    · rw [show P s = B s from ite_eq_left hs]
      exact ⟨hPre s,hFront s hs⟩
    · rw [show P s = ∅ from ite_eq_right hs]
      exact ⟨isPreconnected_empty,empty_subset _⟩
  ·
    intro y hy
    let s := (sign (e y).1, sign (e y).2)
    have hP : e y ∈ Ioo (-r) r ×ˢ Ioo (-r) r := hBox ▸ e.map_source hy.2
    have hyR : e y ∈ signRectangle r s := ⟨⟨hP.1,rfl⟩,⟨hP.2,rfl⟩⟩
    have hyB := (hMatch hy.2).mpr hyR
    exact mem_iUnion.mpr ⟨s,by rw [show P s = B s from ite_eq_left ⟨y,hy.1,hyB⟩]; exact hyB⟩

set_option maxHeartbeats 850000 in
/-- An open sign component confined to a compact material window has a
finite cover of its actual frontier by preconnected pieces. The pieces
are selected from the rectangular cells of the proved normal-crossing
charts. The frontier may contain multiple loops or repeated vertices. -/
public theorem exists_finite_frontier_pieces_of_material_sign_component
    {ι M : Type*} [Finite ι] [TopologicalSpace M] [T2Space M] [LocallyConnectedSpace M]
    (a : ℕ → OpenPartialHomeomorph M Plane) (hCover : ∀ x, ∃ j, x ∈ (a j).source)
    (p : ℕ → Plane → M) (hInv : ∀ j, EqOn (p j) (a j).symm (a j).target)
    (f : ι → M → ℝ) (hf : ∀ i j, ContDiffOn ℝ 1 (f i ∘ p j) (a j).target)
    (K : Set M) (hK : IsCompact K) (W : Set (ι → SignType))
    (hOpen : IsOpen {x | (fun i ↦ sign (f i x)) ∈ W})
    (hSub : {x | (fun i ↦ sign (f i x)) ∈ W} ⊆ K)
    (hReg : ∀ j x, x ∈ K → x ∈ (a j).source → ∀ i, f i x = 0 →
      fderiv ℝ (f i ∘ p j) (a j x) ≠ 0)
    (hPair : ∀ j x, x ∈ K → x ∈ (a j).source → ∀ i k, i ≠ k → f i x = 0 → f k x = 0 →
      LinearIndependent ℝ ![fderiv ℝ (f i ∘ p j) (a j x), fderiv ℝ (f k ∘ p j) (a j x)])
    (hNoTriple : ∀ x ∈ K, ∀ i j k, i ≠ j → i ≠ k → j ≠ k → f i x = 0 → f j x = 0 → f k x ≠ 0)
    (x : M) :
    let A := {x | (fun i ↦ sign (f i x)) ∈ W}
    let C := connectedComponentIn A x
    ∃ (n : ℕ) (P : Fin n → Set M),
      (∀ j, IsPreconnected (P j) ∧ P j ⊆ frontier C) ∧ frontier C = ⋃ j, P j := by
  classical
  intro A C
  have hFrontSub : frontier C ⊆ K := frontier_subset_closure.trans
    (closure_minimal ((connectedComponentIn_subset A x).trans hSub) hK.isClosed)
  have hFrontCompact := hK.of_isClosed_subset isClosed_frontier hFrontSub
  have hLocal (y : frontier C) : ∃ (U : Set M) (Q : SignType × SignType → Set M),
      IsOpen U ∧ y.val ∈ U ∧ (∀ j, IsPreconnected (Q j) ∧ Q j ⊆ frontier C) ∧
        frontier C ∩ U ⊆ ⋃ j, Q j := by
    obtain ⟨j,hj⟩ := hCover y.val
    let e := a j
    let F (i : ι) := f i ∘ p j
    have hRep (z : M) (hz : z ∈ e.source) (i : ι) : F i (e z) = f i z := by
      change f i (p j (e z)) = f i z
      rw [hInv j (e.map_source hz),e.left_inv hz]
    obtain ⟨d,r,hr,hyD,hdSub,hdTarget,hSign⟩ :=
      exists_rectangular_chart_determines_arrangement_signs F e.open_target (e.map_source hj)
        (fun i ↦ hf i j)
        (by simpa only [hRep _ hj] using hReg j y.val (hFrontSub y.property) hj)
        (by simpa only [hRep _ hj] using hPair j y.val (hFrontSub y.property) hj)
        (by simpa only [hRep _ hj] using hNoTriple y.val (hFrontSub y.property))
    let b := e.trans d
    have hTarget : b.target = Ioo (-r) r ×ˢ Ioo (-r) r := by
      change (e.trans d).target = _
      rw [OpenPartialHomeomorph.trans_target, ← hdTarget]
      exact inter_eq_left.mpr fun z hz ↦ hdSub (d.map_target hz)
    have hLocalSigns : ∀ z ∈ b.source, ∀ w ∈ b.source,
        sign (b z).1 = sign (b w).1 → sign (b z).2 = sign (b w).2 → (z ∈ A ↔ w ∈ A) := by
      intro z hz w hw h1 h2
      have hzE : z ∈ e.source := hz.1
      have hwE : w ∈ e.source := hw.1
      have hzD : e z ∈ d.source := hz.2
      have hwD : e w ∈ d.source := hw.2
      have hEq : (fun i ↦ sign (f i z)) = (fun i ↦ sign (f i w)) := by
        funext i
        rw [← hRep _ hzE i, ← hRep _ hwE i]
        rcases hSign i with hi | hi | hi
        · exact (hi hzD).trans (hi hwD).symm
        · rw [hi hzD,hi hwD]
          exact h1
        · rw [hi hzD,hi hwD]
          exact h2
      change ((fun i ↦ sign (f i z)) ∈ W) ↔ ((fun i ↦ sign (f i w)) ∈ W)
      rw [hEq]
    obtain ⟨Q,hQ,hC⟩ := exists_local_frontier_pieces_of_rectangular_sign_chart b hr hTarget
      hOpen x hLocalSigns
    exact ⟨b.source,Q,b.open_source,⟨hj,hyD⟩,hQ,hC⟩
  choose U Q hU hxU hQ hUQ using hLocal
  have hAll : frontier C ⊆ ⋃ y : frontier C, U y := fun y hy ↦
    mem_iUnion.mpr ⟨⟨y,hy⟩,hxU ⟨y,hy⟩⟩
  obtain ⟨A₀,hA₀⟩ := hFrontCompact.elim_finite_subcover U hU hAll
  let J := A₀ × (SignType × SignType)
  let eqv : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let P (i : Fin (Fintype.card J)) : Set M := Q (eqv.symm i).1.val (eqv.symm i).2
  refine ⟨Fintype.card J,P,fun i ↦ hQ _ _,subset_antisymm ?_ (iUnion_subset fun i ↦ (hQ _ _).2)⟩
  intro y hy
  obtain ⟨z,hz,hzy⟩ := mem_iUnion₂.mp (hA₀ hy)
  obtain ⟨s,hs⟩ := mem_iUnion.mp (hUQ z ⟨hy,hzy⟩)
  refine mem_iUnion.mpr ⟨eqv (⟨z,hz⟩,s),?_⟩
  simpa only [P,Equiv.symm_apply_apply] using hs

end LeanGeometry.Ilmanen1995
