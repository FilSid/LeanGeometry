module

public import LeanGeometry.Ilmanen1995.RegularEdgeCutoffSeam
public import Mathlib.Topology.Instances.AddCircle.Real
import all LeanGeometry.Ilmanen1995.CrossingVisitTrim -- for the embedded inset parametrization
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.LocallyFinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite seam concatenation of material boundary arcs -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Filter Function Set Topology
open scoped Topology

local notation "Interval" => Icc (0 : ℝ) 1
local notation "start" => (⟨0,by simp⟩ : Interval)
local notation "finish" => (⟨1,by simp⟩ : Interval)

/-- An oriented cyclic adjacency, including the seam from the last
arc to the first. Its second clause also covers a one-piece cycle. -/
@[expose] public def finiteBoundaryAfter {n : ℕ} (i j : Fin n) : Prop :=
  i.val + 1 = j.val ∨ (i.val + 1 = n ∧ j.val = 0)

private def boundarySlab {n : ℕ} (i : Fin n) : Set ℝ :=
  Icc (i.val : ℝ) ((i.val : ℝ) + 1)

private theorem boundarySlab_subset {n : ℕ} (i : Fin n) :
    boundarySlab i ⊆ Icc (0 : ℝ) n := by
  intro t ht
  have h₁ : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  have h₂ : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  exact ⟨h₁.trans ht.1,ht.2.trans h₂⟩

private theorem boundarySlabs_cover {n : ℕ} (hn : 0 < n) :
    ⋃ i : Fin n, boundarySlab i = Icc (0 : ℝ) n := by
  refine Subset.antisymm (iUnion_subset boundarySlab_subset) ?_
  intro t ht
  by_cases he : t = (n : ℝ)
  · subst t
    let j : Fin n := ⟨n-1, by omega⟩
    have hj : j.val + 1 = n := by dsimp [j]; omega
    have hJ : (j.val : ℝ) + 1 = n := by exact_mod_cast hj
    exact mem_iUnion.mpr ⟨j,show (n : ℝ) ∈ boundarySlab j from
      ⟨by linarith [hJ],hJ.ge⟩⟩
  · have hlt : t < (n : ℝ) := lt_of_le_of_ne ht.2 he
    refine mem_iUnion.mpr ⟨⟨⌊t⌋₊,?_⟩,Nat.floor_le ht.1,(Nat.lt_floor_add_one t).le⟩
    exact_mod_cast (Nat.floor_le ht.1).trans_lt hlt

private def boundarySlabParam {n : ℕ} (i : Fin n) {t : ℝ} (ht : t ∈ boundarySlab i) :
    Interval :=
  ⟨t - i.val, sub_nonneg.mpr ht.1, sub_le_iff_le_add.mpr (by simpa [add_comm] using ht.2)⟩

private theorem boundarySlab_overlap {n : ℕ} {i j : Fin n} {t : ℝ}
    (hi : t ∈ boundarySlab i) (hj : t ∈ boundarySlab j) (hLt : i.val < j.val) :
    i.val + 1 = j.val ∧ boundarySlabParam i hi = finish ∧ boundarySlabParam j hj = start := by
  have h₁ : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hLt
  have h₂ : (j.val : ℝ) ≤ (i.val : ℝ) + 1 := hj.1.trans hi.2
  have hEq := le_antisymm h₁ h₂
  have ht : t = (i.val : ℝ) + 1 := by linarith [hi.1,hi.2,hj.1,hEq]
  exact ⟨by exact_mod_cast hEq,Subtype.ext (by change t - i.val = 1; linarith),
    Subtype.ext (by change t - j.val = 0; linarith)⟩

/-- A finite collection of explicitly parametrized arcs with cyclic
endpoint identifications is a simple closed curve when distinct arcs
meet only at their prescribed seams. The normalized parametrization
runs through all arcs in order, and its image is their exact union. -/
public theorem exists_simpleClosedCurve_of_finiteArcSeams {M : Type*} [TopologicalSpace M]
    {n : ℕ} (hn : 0 < n) (A : Fin n → Interval → M)
    (hC : ∀ i, Continuous (A i)) (hI : ∀ i, Injective (A i))
    (hJoin : ∀ i j, finiteBoundaryAfter i j → A i finish = A j start)
    (hMeet : ∀ i j, i ≠ j → range (A i) ∩ range (A j) ⊆
      {x | (finiteBoundaryAfter i j ∧ x = A i finish) ∨
           (finiteBoundaryAfter j i ∧ x = A j finish)}) :
    ∃ γ : ℝ → M, ContinuousOn γ Interval ∧ γ 0 = γ 1 ∧
      InjOn γ (Ico (0 : ℝ) 1) ∧ γ '' Interval = ⋃ i, range (A i) ∧
      ∀ i (s : Interval), γ (((i.val : ℝ) + s.val) / n) = A i s := by
  classical
  let first : Fin n := ⟨0,hn⟩
  let last : Fin n := ⟨n-1,by omega⟩
  have hLast : last.val + 1 = n := by dsimp [last]; omega
  have hLastR : (last.val : ℝ) + 1 = n := by exact_mod_cast hLast
  have hCover : ∀ x ∈ Icc (0 : ℝ) n, ∃ i : Fin n, x ∈ boundarySlab i := by
    intro x hx
    rwa [← boundarySlabs_cover hn,mem_iUnion] at hx
  let F (x : ℝ) : M :=
    if hx : x ∈ Icc (0 : ℝ) n then
      let i := (hCover x hx).choose
      A i (boundarySlabParam i (hCover x hx).choose_spec)
    else A first start
  have hAgree (i j : Fin n) {x : ℝ} (hi : x ∈ boundarySlab i) (hj : x ∈ boundarySlab j) :
      A i (boundarySlabParam i hi) = A j (boundarySlabParam j hj) := by
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · obtain ⟨hAdj,hi1,hj0⟩ := boundarySlab_overlap hi hj hij
      rw [hi1,hj0]
      exact hJoin i j (Or.inl hAdj)
    · have he : i = j := Fin.ext hij
      subst j
      rfl
    · obtain ⟨hAdj,hj1,hi0⟩ := boundarySlab_overlap hj hi hij
      rw [hi0,hj1]
      exact (hJoin j i (Or.inl hAdj)).symm
  have hF (i : Fin n) {x : ℝ} (hx : x ∈ boundarySlab i) :
      F x = A i (boundarySlabParam i hx) := by
    dsimp only [F]
    rw [dite_eq_left (boundarySlab_subset i hx)]
    exact hAgree _ i _ hx
  have hCF : ContinuousOn F (Icc (0 : ℝ) n) := by
    rw [← boundarySlabs_cover hn]
    apply (locallyFinite_of_finite boundarySlab).continuousOn_iUnion (fun _ ↦ isClosed_Icc)
    intro i
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : (boundarySlab i).domRestrict F =
        A i ∘ (fun t : boundarySlab i ↦ boundarySlabParam i t.property) := by
      funext t
      exact hF i t.property
    rw [hEq]
    exact (hC i).comp ((continuous_subtype_val.sub continuous_const).subtype_mk _)
  have hPer (i : Fin n) (s : Interval) :
      F ((i.val : ℝ) + s.val) = A i s := by
    have hi : (i.val : ℝ) + s.val ∈ boundarySlab i :=
      ⟨le_add_of_nonneg_right s.property.1,add_le_add_right s.property.2 _⟩
    rw [hF i hi]
    congr 1
    apply Subtype.ext
    change (i.val : ℝ) + s.val - i.val = s.val
    exact add_sub_cancel_left _ _
  have hFirst : F 0 = A first start := by simpa [first] using hPer first start
  have hEnd : F n = A last finish := by simpa only [hLastR] using hPer last finish
  have hClosed : F 0 = F n := by
    rw [hFirst,hEnd]
    exact (hJoin last first (Or.inr ⟨hLast,rfl⟩)).symm
  have hInj : InjOn F (Ico (0 : ℝ) n) := by
    intro x hx y hy hxy
    obtain ⟨i,hi⟩ := hCover x ⟨hx.1,hx.2.le⟩
    obtain ⟨j,hj⟩ := hCover y ⟨hy.1,hy.2.le⟩
    rw [hF i hi,hF j hj] at hxy
    by_cases hij : i = j
    · subst j
      have h := congrArg Subtype.val (hI i hxy)
      change x - i.val = y - i.val at h
      linarith
    · have hBoth : A i (boundarySlabParam i hi) ∈ range (A i) ∩ range (A j) :=
        ⟨mem_range_self _,⟨_,hxy.symm⟩⟩
      have hParam (i' j' : Fin n) {u v : ℝ} (hu : u ∈ Ico (0 : ℝ) n)
          (hui : u ∈ boundarySlab i') (hvj : v ∈ boundarySlab j')
          (hAdj : finiteBoundaryAfter i' j')
          (hU : boundarySlabParam i' hui = finish)
          (hV : boundarySlabParam j' hvj = start) : u = v := by
        have h₁ : u - i'.val = 1 := congrArg Subtype.val hU
        have h₂ : v - j'.val = 0 := congrArg Subtype.val hV
        rcases hAdj with h | ⟨h,_⟩
        · have hR : (i'.val : ℝ) + 1 = j'.val := by exact_mod_cast h
          linarith
        · have hR : (i'.val : ℝ) + 1 = n := by exact_mod_cast h
          exfalso
          linarith [hu.2]
      rcases hMeet i j hij hBoth with ⟨hAdj,hAi⟩ | ⟨hAdj,hAj⟩
      · have hU := hI i hAi
        have hV := hI j (hxy.symm.trans (hAi.trans (hJoin i j hAdj)))
        exact hParam i j hx hi hj hAdj hU hV
      · have hU := hI j (hxy.symm.trans hAj)
        have hV := hI i (hAj.trans (hJoin j i hAdj))
        exact (hParam j i hy hj hi hAdj hU hV).symm
  let γ (t : ℝ) := F (n * t)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hScale : MapsTo (fun t : ℝ ↦ (n : ℝ) * t) Interval (Icc (0 : ℝ) n) := by
    intro t ht
    exact ⟨mul_nonneg hnR.le ht.1,by simpa using mul_le_mul_of_nonneg_left ht.2 hnR.le⟩
  have hNorm (i : Fin n) (s : Interval) :
      γ (((i.val : ℝ) + s.val) / n) = A i s := by
    dsimp only [γ]
    rw [mul_comm, div_mul_cancel₀ _ hnR.ne']
    exact hPer i s
  refine ⟨γ,hCF.comp (continuous_const.mul continuous_id).continuousOn hScale,?_,?_,?_,hNorm⟩
  · simpa [γ] using hClosed
  · intro x hx y hy h
    have hScale' (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : n * t ∈ Ico (0 : ℝ) n :=
      ⟨mul_nonneg hnR.le ht.1,by simpa using mul_lt_mul_of_pos_left ht.2 hnR⟩
    exact mul_left_cancel₀ hnR.ne' (hInj (hScale' x hx) (hScale' y hy) h)
  · ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨i,hi⟩ := hCover _ (hScale ht)
      exact mem_iUnion.mpr ⟨i,⟨_,(hF i hi).symm⟩⟩
    · intro hx
      obtain ⟨i,s,rfl⟩ := mem_iUnion.mp hx
      have hMem : ((i.val : ℝ) + s.val) / n ∈ Interval := by
        have hi : (i.val : ℝ) + s.val ∈ boundarySlab i :=
          ⟨le_add_of_nonneg_right s.property.1,add_le_add_right s.property.2 _⟩
        have hIcc := boundarySlab_subset i hi
        exact ⟨div_nonneg hIcc.1 hnR.le,(div_le_iff₀ hnR).mpr (by simpa using hIcc.2)⟩
      exact ⟨_,hMem,hNorm i s⟩


/-- Concatenate each corner arc and its outgoing edge connector, in
cyclic order. Intersections between a corner and a connector are
allowed exactly at their incident seams. Two distinct corners and two
distinct connectors must each have disjoint ranges. -/
public theorem exists_simpleClosedCurve_of_alternatingArcSeams
    {M : Type*} [TopologicalSpace M] {n : ℕ} (hn : 0 < n)
    (T C : Fin n → Interval → M)
    (hT : ∀ i, Topology.IsClosedEmbedding (T i)) (hC : ∀ i, Topology.IsClosedEmbedding (C i))
    (hOut : ∀ i, T i finish = C i start)
    (hIn : ∀ i j, finiteBoundaryAfter i j → C i finish = T j start)
    (hTrimDisj : Pairwise (fun i j ↦ Disjoint (range (T i)) (range (T j))))
    (hChordDisj : Pairwise (fun i j ↦ Disjoint (range (C i)) (range (C j))))
    (hCross : ∀ i j, range (T i) ∩ range (C j) ⊆
      {x | (i = j ∧ x = T i finish) ∨
           (finiteBoundaryAfter j i ∧ x = T i start)}) :
    ∃ γ : ℝ → M, ContinuousOn γ Interval ∧ γ 0 = γ 1 ∧
      InjOn γ (Ico (0 : ℝ) 1) ∧
      γ '' Interval = (⋃ i, range (T i)) ∪ ⋃ i, range (C i) ∧
      (∀ i (s : Interval), γ ((2 * (i.val : ℝ) + s.val) / ((n : ℝ) * 2)) = T i s) ∧
      ∀ i (s : Interval), γ ((2 * (i.val : ℝ) + 1 + s.val) / ((n : ℝ) * 2)) = C i s := by
  let idx (i : Fin (n*2)) : Fin n := ⟨i.val / 2,by have := i.isLt; omega⟩
  let even (i : Fin (n*2)) : Prop := i.val % 2 = 0
  let A (i : Fin (n*2)) : Interval → M :=
    if i.val % 2 = 0 then T (idx i) else C (idx i)
  have hEven (i : Fin (n*2)) (hi : even i) : A i = T (idx i) := ite_eq_left hi
  have hOdd (i : Fin (n*2)) (hi : ¬even i) : A i = C (idx i) := ite_eq_right hi
  have hAdj (i j : Fin (n*2)) :
      finiteBoundaryAfter i j ↔
        (even i ∧ ¬even j ∧ idx i = idx j) ∨
        (¬even i ∧ even j ∧ finiteBoundaryAfter (idx i) (idx j)) := by
    have hi := i.isLt
    have hj := j.isLt
    unfold finiteBoundaryAfter even
    rw [Fin.ext_iff]
    change (_ ∨ _) ↔
      (i.val % 2 = 0 ∧ ¬j.val % 2 = 0 ∧ i.val / 2 = j.val / 2) ∨
      (¬i.val % 2 = 0 ∧ j.val % 2 = 0 ∧
        (i.val / 2 + 1 = j.val / 2 ∨ (i.val / 2 + 1 = n ∧ j.val / 2 = 0)))
    omega
  have hSame (i j : Fin (n*2)) (hne : i ≠ j) (hParity : even i ↔ even j) :
      idx i ≠ idx j := by
    intro h
    apply hne
    apply Fin.ext
    have h' := congrArg Fin.val h
    dsimp [idx] at h'
    dsimp [even] at hParity
    omega
  have hEmbed (i : Fin (n*2)) : Topology.IsClosedEmbedding (A i) := by
    by_cases hi : even i
    · rw [hEven i hi]
      exact hT _
    · rw [hOdd i hi]
      exact hC _
  have hJoin (i j : Fin (n*2)) (h : finiteBoundaryAfter i j) : A i finish = A j start := by
    rcases (hAdj i j).mp h with ⟨hi,hj,heq⟩ | ⟨hi,hj,hcyc⟩
    · rw [hEven i hi,hOdd j hj,heq]
      exact hOut _
    · rw [hOdd i hi,hEven j hj]
      exact hIn _ _ hcyc
  have hCross' {i j : Fin (n*2)} (hi : even i) (hj : ¬even j) {x : M}
      (hx : x ∈ range (A i) ∩ range (A j)) :
      (finiteBoundaryAfter i j ∧ x = A i finish) ∨
        (finiteBoundaryAfter j i ∧ x = A j finish) := by
    rw [hEven i hi,hOdd j hj] at hx
    rcases hCross (idx i) (idx j) hx with ⟨hidx,hx⟩ | ⟨hcyc,hx⟩
    · exact Or.inl ⟨(hAdj i j).mpr (Or.inl ⟨hi,hj,hidx⟩),by rwa [hEven i hi]⟩
    · refine Or.inr ⟨(hAdj j i).mpr (Or.inr ⟨hj,hi,hcyc⟩),?_⟩
      rw [hOdd j hj]
      exact hx.trans (hIn _ _ hcyc).symm
  have hMeet (i j : Fin (n*2)) (hne : i ≠ j) : range (A i) ∩ range (A j) ⊆
      {x | (finiteBoundaryAfter i j ∧ x = A i finish) ∨
           (finiteBoundaryAfter j i ∧ x = A j finish)} := by
    intro x hx
    by_cases hi : even i <;> by_cases hj : even j
    · rw [hEven i hi,hEven j hj] at hx
      exact ((Set.disjoint_left.mp (hTrimDisj (hSame i j hne (iff_of_true hi hj)))) hx.1 hx.2).elim
    · exact hCross' hi hj hx
    · exact (hCross' hj hi ⟨hx.2,hx.1⟩).symm
    · rw [hOdd i hi,hOdd j hj] at hx
      exact ((Set.disjoint_left.mp (hChordDisj (hSame i j hne (iff_of_false hi hj)))) hx.1 hx.2).elim
  obtain ⟨γ,hγ,hClosed,hInj,hImage,hArc⟩ := exists_simpleClosedCurve_of_finiteArcSeams
    (n := n*2) (by omega) A (fun i ↦ (hEmbed i).continuous)
    (fun i ↦ (hEmbed i).injective) hJoin hMeet
  let L (i : Fin n) : Fin (n*2) := ⟨2*i.val,by have := i.isLt; omega⟩
  let R (i : Fin n) : Fin (n*2) := ⟨2*i.val+1,by have := i.isLt; omega⟩
  have hL (i : Fin n) : A (L i) = T i := by
    have h : even (L i) := by dsimp [even,L]; omega
    have h' : idx (L i) = i := by apply Fin.ext; dsimp [idx,L]; omega
    rw [hEven _ h,h']
  have hR (i : Fin n) : A (R i) = C i := by
    have h : ¬even (R i) := by dsimp [even,R]; omega
    have h' : idx (R i) = i := by apply Fin.ext; dsimp [idx,R]; omega
    rw [hOdd _ h,h']
  refine ⟨γ,hγ,hClosed,hInj,?_,?_,?_⟩
  · rw [hImage]
    apply Subset.antisymm
    · intro x hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      by_cases h : even i
      · rw [hEven i h] at hi
        exact Or.inl (mem_iUnion.mpr ⟨idx i,hi⟩)
      · rw [hOdd i h] at hi
        exact Or.inr (mem_iUnion.mpr ⟨idx i,hi⟩)
    · rintro x (hx | hx)
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨L i,hL i ▸ hi⟩
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨R i,hR i ▸ hi⟩
  · intro i s
    simpa only [hL, L, Nat.cast_mul, Nat.cast_ofNat] using hArc (L i) s
  · intro i s
    simpa only [hR, R, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hArc (R i) s


/-- The half-open injective parametrization of a closed curve descends
to a closed embedding of the actual additive circle. Its image is
unchanged, including the common endpoint. -/
public theorem simpleClosedCurve_addCircle_embedding {M : Type*}
    [TopologicalSpace M] [T2Space M] (γ : ℝ → M) (hC : ContinuousOn γ Interval)
    (hJoin : γ 0 = γ 1) (hI : InjOn γ (Ico (0 : ℝ) 1)) :
    let J := AddCircle.liftIco (1 : ℝ) 0 γ
    IsClosedEmbedding J ∧ range J = γ '' Interval ∧
      ∀ t ∈ Interval, J (t : AddCircle (1 : ℝ)) = γ t := by
  intro J
  let : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hEval {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : J (t : AddCircle (1 : ℝ)) = γ t :=
    AddCircle.liftIco_zero_coe_apply ht
  have hAll (t : ℝ) (ht : t ∈ Interval) : J (t : AddCircle (1 : ℝ)) = γ t := by
    rcases ht.2.eq_or_lt with he | hl
    · subst t
      rw [AddCircle.coe_period,← AddCircle.coe_zero]
      exact (hEval ⟨le_rfl,zero_lt_one⟩).trans hJoin
    · exact hEval ⟨ht.1,hl⟩
  have hCont : Continuous J := AddCircle.liftIco_zero_continuous hJoin hC
  have hInj : Injective J := by
    intro a b h
    obtain ⟨t,ht,rfl⟩ := AddCircle.eq_coe_Ico a
    obtain ⟨s,hs,rfl⟩ := AddCircle.eq_coe_Ico b
    rw [hEval ht,hEval hs] at h
    exact congrArg ((↑) : ℝ → AddCircle (1 : ℝ)) (hI ht hs h)
  refine ⟨hCont.isClosedEmbedding hInj,?_,hAll⟩
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨t,ht,rfl⟩ := AddCircle.eq_coe_Ico a
    exact ⟨t,Ico_subset_Icc_self ht,(hEval ht).symm⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨(t : AddCircle (1 : ℝ)),hAll t ht⟩

local notation "Plane" => ℝ × ℝ

/-- The inset arc of a visit traversed from its incoming ray. A
vertical incoming ray reverses the original inset parametrization. -/
@[expose] public def orientedCrossingTrimArc {M : Type*} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M Plane) (r δ : ℝ)
    (ray : Bool × Bool) (side : Bool) (t : Interval) : M :=
  e.symm (crossingTrimPoint r δ (crossingChartRayQuadrant ray side)
    (if ray.1 then 1 - t.val else t.val))

private theorem orientedCrossingTrim_time_mem (ray : Bool × Bool) (t : Interval) :
    (if ray.1 then 1 - t.val else t.val) ∈ Interval := by
  cases ray.1
  · exact t.property
  · exact ⟨sub_nonneg.mpr t.property.2,sub_le_self _ t.property.1⟩

/-- The orientation adjustment does not change the actual inset range. -/
public theorem orientedCrossingTrimArc_range {M : Type*} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M Plane) (r δ : ℝ) (ray : Bool × Bool) (side : Bool) :
    range (orientedCrossingTrimArc e r δ ray side) =
      range (fun t : Interval ↦
        e.symm (crossingTrimPoint r δ (crossingChartRayQuadrant ray side) t.val)) := by
  ext y
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨⟨_,orientedCrossingTrim_time_mem ray t⟩,rfl⟩
  · rintro ⟨t,rfl⟩
    refine ⟨⟨_,orientedCrossingTrim_time_mem ray t⟩,?_⟩
    unfold orientedCrossingTrimArc
    by_cases h : ray.1 = true <;> simp [h]

/-- The actual inset arc starts at its incoming offset point and ends
at the offset on the other ray of its quadrant. -/
public theorem orientedCrossingTrimArc_endpoints {M : Type*} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M Plane) (r δ : ℝ) (ray : Bool × Bool) (side : Bool) :
    orientedCrossingTrimArc e r δ ray side start = e.symm (crossingOffsetRayPoint r δ ray side) ∧
      orientedCrossingTrimArc e r δ ray side finish =
        e.symm (crossingOffsetRayPoint r δ (!ray.1,side) ray.2) := by
  constructor
  · unfold orientedCrossingTrimArc
    simpa only [sub_zero] using congrArg e.symm (crossingTrimPoint_offset_endpoint r δ ray side)
  · have hQ : crossingChartRayQuadrant (!ray.1,side) ray.2 = crossingChartRayQuadrant ray side := by
      rcases ray with ⟨a,b⟩
      cases a <;> rfl
    have h := crossingTrimPoint_offset_endpoint r δ (!ray.1,side) ray.2
    rw [hQ] at h
    unfold orientedCrossingTrimArc
    cases hA : ray.1 <;> simp [hA] at h ⊢ <;> exact congrArg e.symm h

/-- The oriented actual inset arc is a closed embedding. -/
public theorem orientedCrossingTrimArc_isClosedEmbedding {M : Type*}
    [TopologicalSpace M] [T2Space M] (e : OpenPartialHomeomorph M Plane)
    {R r δ : ℝ} (hδ : 0 < δ) (hδr : δ < r) (hrR : r < R)
    (hBox : Ioo (-R) R ×ˢ Ioo (-R) R ⊆ e.target)
    (ray : Bool × Bool) (side : Bool) :
    IsClosedEmbedding (orientedCrossingTrimArc e r δ ray side) := by
  let T (t : Interval) := if ray.1 then 1 - t.val else t.val
  let q := crossingChartRayQuadrant ray side
  have hT : Continuous T := by
    cases h : ray.1 <;> simp only [T,h,ite_true,ite_false,Bool.false_eq_true] <;> fun_prop
  have hMap (t : Interval) : crossingTrimPoint r δ q (T t) ∈ e.target := by
    have ht := (crossingTrimPoint_geometry hδ hδr hrR q
      (orientedCrossingTrim_time_mem ray t)).2.1
    exact hBox ⟨⟨(neg_lt_neg hrR).trans_le ht.1.1,ht.1.2.trans_lt hrR⟩,
      ⟨(neg_lt_neg hrR).trans_le ht.2.1,ht.2.2.trans_lt hrR⟩⟩
  have hTimeInj : Injective T := by
    intro t s hEq
    apply Subtype.ext
    cases h : ray.1 <;> simp [T,h] at hEq
    · exact hEq
    · linarith
  have hC : Continuous (orientedCrossingTrimArc e r δ ray side) :=
    e.continuousOn_symm.comp_continuous ((crossingTrimPoint_continuous r δ q).comp hT) hMap
  let : CompactSpace Interval := isCompact_iff_compactSpace.mp isCompact_Icc
  exact hC.isClosedEmbedding (fun s t h ↦ hTimeInj
    (crossingTrimPoint_injective hδr q (e.symm.injOn (hMap s) (hMap t) h)))

/-- The outgoing true affine connector from one corner offset point
to the next, in the actual regular edge collar. -/
@[expose] public def materialOffsetConnector {M : Type*} [TopologicalSpace M]
    (d : OpenPartialHomeomorph Plane M) (x y : M) (t : Interval) : M :=
  d (lineMap (d.symm x) (d.symm y) t.val)


/-- The next visit in cyclic order. -/
@[expose] public def finiteBoundaryNext {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val+1,h⟩ else ⟨0,hn⟩

public theorem finiteBoundaryAfter_iff_next {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    finiteBoundaryAfter i j ↔ finiteBoundaryNext hn i = j := by
  unfold finiteBoundaryNext finiteBoundaryAfter
  have hi := i.isLt
  have hj := j.isLt
  split <;> rw [Fin.ext_iff] <;> dsimp <;> omega

/-- A cyclic sequence of actual material inset arcs and their actual
affine collar connectors has a simple closed realization. The connector
input is its two R16 endpoint equalities and two singleton intersections
with the incident trims. Intersections with nonincident trims and
between different connectors must separately be excluded. -/
public theorem exists_simpleClosedCurve_of_materialOffsetSeams
    {M : Type*} [TopologicalSpace M] [T2Space M] {n : ℕ} (hn : 0 < n)
    (e : Fin n → OpenPartialHomeomorph M Plane) (d : Fin n → OpenPartialHomeomorph Plane M)
    (R r : Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hR : ∀ i, δ < r i ∧ r i < R i)
    (hBox : ∀ i, Ioo (-R i) (R i) ×ˢ Ioo (-R i) (R i) ⊆ (e i).target)
    (ray : Fin n → Bool × Bool) (side : Fin n → Bool) :
    let T := fun i ↦ orientedCrossingTrimArc (e i) (r i) δ (ray i) (side i)
    let P := fun i ↦ (e i).symm (crossingOffsetRayPoint (r i) δ (!(ray i).1,side i) (ray i).2)
    let Q := fun i ↦ (e i).symm (crossingOffsetRayPoint (r i) δ (ray i) (side i))
    let C := fun i ↦ materialOffsetConnector (d i) (P i) (Q (finiteBoundaryNext hn i))
    (∀ i, IsClosedEmbedding (C i) ∧ C i start = P i ∧ C i finish = Q (finiteBoundaryNext hn i) ∧
      range (C i) ∩ range (T i) = {P i} ∧
      range (C i) ∩ range (T (finiteBoundaryNext hn i)) = {Q (finiteBoundaryNext hn i)}) →
    Pairwise (fun i j ↦ Disjoint (range (T i)) (range (T j))) →
    Pairwise (fun i j ↦ Disjoint (range (C i)) (range (C j))) →
    (∀ i j, i ≠ j → i ≠ finiteBoundaryNext hn j → Disjoint (range (T i)) (range (C j))) →
    ∃ (γ : ℝ → M) (J : AddCircle (1 : ℝ) → M),
      ContinuousOn γ Interval ∧ γ 0 = γ 1 ∧ InjOn γ (Ico (0 : ℝ) 1) ∧
      IsClosedEmbedding J ∧ (∀ t ∈ Interval, J (t : AddCircle (1 : ℝ)) = γ t) ∧
      range J = (⋃ i, range (T i)) ∪ ⋃ i, range (C i) ∧
      (∀ i (s : Interval), γ ((2 * (i.val : ℝ) + s.val) / ((n : ℝ) * 2)) = T i s) ∧
      ∀ i (s : Interval), γ ((2 * (i.val : ℝ) + 1 + s.val) / ((n : ℝ) * 2)) = C i s := by
  intro T P Q C hSeams hTdisj hCdisj hNon
  have hT (i : Fin n) : IsClosedEmbedding (T i) :=
    orientedCrossingTrimArc_isClosedEmbedding (e i) hδ (hR i).1 (hR i).2 (hBox i) (ray i) (side i)
  have hTstart (i : Fin n) : T i start = Q i :=
    (orientedCrossingTrimArc_endpoints (e i) (r i) δ (ray i) (side i)).1
  have hTfinish (i : Fin n) : T i finish = P i :=
    (orientedCrossingTrimArc_endpoints (e i) (r i) δ (ray i) (side i)).2
  have hIn (i j : Fin n) (h : finiteBoundaryAfter i j) : C i finish = T j start := by
    have hj := (finiteBoundaryAfter_iff_next hn i j).mp h
    rw [hTstart,← hj]
    exact (hSeams i).2.2.1
  have hCross (i j : Fin n) :
      range (T i) ∩ range (C j) ⊆
        {x | (i = j ∧ x = T i finish) ∨
             (finiteBoundaryAfter j i ∧ x = T i start)} := by
    intro x hx
    have hx' : x ∈ range (C j) ∩ range (T i) := ⟨hx.2,hx.1⟩
    by_cases hi : i = j
    · subst i
      rw [(hSeams j).2.2.2.1] at hx'
      exact Or.inl ⟨rfl,(mem_singleton_iff.mp hx').trans (hTfinish j).symm⟩
    · by_cases hi' : i = finiteBoundaryNext hn j
      · subst i
        rw [(hSeams j).2.2.2.2] at hx'
        exact Or.inr ⟨(finiteBoundaryAfter_iff_next hn j _).mpr rfl,
          (mem_singleton_iff.mp hx').trans (hTstart _).symm⟩
      · exact (Set.disjoint_left.mp (hNon i j hi hi') hx.1 hx.2).elim
  obtain ⟨γ,hγ,hClose,hI,hRange,hEvalT,hEvalC⟩ :=
    exists_simpleClosedCurve_of_alternatingArcSeams hn T C hT (fun i ↦ (hSeams i).1)
      (fun i ↦ (hTfinish i).trans (hSeams i).2.1.symm) hIn hTdisj hCdisj hCross
  obtain ⟨hEmb,hJrange,hJ⟩ := simpleClosedCurve_addCircle_embedding γ hγ hClose hI
  exact ⟨γ,AddCircle.liftIco (1 : ℝ) 0 γ,hγ,hClose,hI,hEmb,hJ,hJrange.trans hRange,hEvalT,hEvalC⟩


/-- Describe the same inset range using its outgoing ray instead of
the incoming ray. This is the form used at the start of the next
affine edge connector. -/
public theorem orientedCrossingTrimArc_range_outgoing {M : Type*} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M Plane) (r δ : ℝ) (ray : Bool × Bool) (side : Bool) :
    range (orientedCrossingTrimArc e r δ ray side) =
      range (fun t : Interval ↦ e.symm (crossingTrimPoint r δ
        (crossingChartRayQuadrant (!ray.1,side) ray.2) t.val)) := by
  have hQ : crossingChartRayQuadrant (!ray.1,side) ray.2 = crossingChartRayQuadrant ray side := by
    rcases ray with ⟨a,b⟩
    cases a <;> rfl
  rw [hQ]
  exact orientedCrossingTrimArc_range e r δ ray side

/-- The actual two-sided crossing-square argument supplies both
endpoint equalities and both singleton intersections needed by
the finite cyclic gluing theorem. The first corner is described by
its incoming ray, so the connector uses that corner's outgoing ray. -/
public theorem eventually_materialOffsetConnector_orientedTrim_seams
    {ι M : Type*} [TopologicalSpace M] [T2Space M]
    {B : ι → Set M} {S : Set M} {Q : ι → Bool → Set M} {v₀ v₁ : M} {owner₀ owner₁ : Bool → ι}
    (e₀ : MaterialGraphCrossingChart B S Q v₀ owner₀)
    (e₁ : MaterialGraphCrossingChart B S Q v₁ owner₁)
    (d : OpenPartialHomeomorph Plane M) (ray₀ ray₁ : Bool × Bool) (side₀ : Bool)
    {p q : Plane} (hpq : p ≠ q)
    {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hr₀R : r₀ < e₀.radius) (hr₁R : r₁ < e₁.radius)
    (hP : p ∈ (d.trans e₀.chart).source) (hQ : q ∈ (d.trans e₁.chart).source)
    (hC₀ : ContDiffOn ℝ 1 (d.trans e₀.chart) (d.trans e₀.chart).source)
    (hI₀ : ContDiffOn ℝ 1 (d.trans e₀.chart).symm (d.trans e₀.chart).target)
    (hC₁ : ContDiffOn ℝ 1 (d.trans e₁.chart) (d.trans e₁.chart).source)
    (hI₁ : ContDiffOn ℝ 1 (d.trans e₁.chart).symm (d.trans e₁.chart).target)
    (hP₀ : e₀.chart.symm (crossingOffsetRayPoint r₀ 0 (!ray₀.1,side₀) ray₀.2) = d p)
    (hQ₀ : e₁.chart.symm (crossingOffsetRayPoint r₁ 0 ray₁ ray₀.2) = d q)
    (hGraph₀ : ∀ᶠ t in 𝓝 (0 : ℝ), d (lineMap p q t) ∈ B (owner₀ (!ray₀.1)))
    (hGraph₁ : ∀ᶠ t in 𝓝 (0 : ℝ), d (lineMap q p t) ∈ B (owner₁ ray₁.1))
    (hCore₀ : ∀ t ∈ Ioc (0 : ℝ) 1, lineMap p q t ∈ d.source ∧
      d (lineMap p q t) ∉ crossingCutoffSquare e₀.chart r₀)
    (hCore₁ : ∀ t ∈ Ioc (0 : ℝ) 1, lineMap q p t ∈ d.source ∧
      d (lineMap q p t) ∉ crossingCutoffSquare e₁.chart r₁) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      let T₀ := orientedCrossingTrimArc e₀.chart r₀ δ ray₀ side₀
      let T₁ := orientedCrossingTrimArc e₁.chart r₁ δ ray₁ ray₀.2
      let x := e₀.chart.symm (crossingOffsetRayPoint r₀ δ (!ray₀.1,side₀) ray₀.2)
      let y := e₁.chart.symm (crossingOffsetRayPoint r₁ δ ray₁ ray₀.2)
      let C := materialOffsetConnector d x y
      IsClosedEmbedding C ∧ C start = x ∧ C finish = y ∧
      range C ∩ range T₀ = {x} ∧ range C ∩ range T₁ = {y} := by
  filter_upwards [eventually_regularEdgeConnector_crossingSquare_seams e₀ e₁ d
    (!ray₀.1,side₀) ray₁ ray₀.2 hpq hr₀ hr₁ hr₀R hr₁R hP hQ hC₀ hI₀ hC₁ hI₁ hP₀ hQ₀
    hGraph₀ hGraph₁ hCore₀ hCore₁] with δ h
  obtain ⟨hStart,hFinish,hEmb,_,_,_,hLeft,hRight⟩ := h
  refine ⟨hEmb,hStart,hFinish,?_,?_⟩
  · rw [orientedCrossingTrimArc_range_outgoing]
    exact hLeft
  · rw [orientedCrossingTrimArc_range]
    exact hRight

end LeanGeometry.Ilmanen1995
