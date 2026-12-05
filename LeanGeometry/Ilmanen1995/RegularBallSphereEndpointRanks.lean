module

public import LeanGeometry.Ilmanen1995.RegularBallOuterShoreEquiv
public import LeanGeometry.Ilmanen1995.PhysicalPanelPathCover
import Mathlib.LinearAlgebra.AffineSpace.Ordered
import Mathlib.Tactic.FieldSimp

/-! # Closed endpoint ranks of the physical sphere edges -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Set
open scoped unitInterval

local notation "Half" => Ico (0 : ℝ) 1

private theorem ordered_halfOpen_cell_mem {n : ℕ} (p : Fin (n+1) → ℝ)
    (hp : StrictMono p) (j : Fin n) (t : Half) :
    lineMap (p j.castSucc) (p j.succ) t.val ∈ Ico (p j.castSucc) (p j.succ) :=
  ⟨(left_le_lineMap_iff_nonneg (hp Fin.castSucc_lt_succ)).mpr t.property.1,
    (lineMap_lt_right_iff_lt_one (hp Fin.castSucc_lt_succ)).mpr t.property.2⟩

private theorem ordered_halfOpen_cell_injective {n : ℕ} (p : Fin (n+1) → ℝ)
    (hp : StrictMono p) :
    Injective (fun z : Fin n × Half ↦ lineMap (p z.1.castSucc) (p z.1.succ) z.2.val) := by
  rintro ⟨j,t⟩ ⟨k,u⟩ h
  let s := lineMap (p j.castSucc) (p j.succ) t.val
  have hj := ordered_halfOpen_cell_mem p hp j t
  have hk : s ∈ Ico (p k.castSucc) (p k.succ) := by
    change s = lineMap (p k.castSucc) (p k.succ) u.val at h
    rw [h]
    exact ordered_halfOpen_cell_mem p hp k u
  have hRank : j = k := Fin.ext (le_antisymm
    (not_lt.mp fun h ↦ (hk.2.trans_le (hp.monotone (show k.succ ≤ j.castSucc from
      Nat.succ_le_of_lt h))).not_ge hj.1)
    (not_lt.mp fun h ↦ (hj.2.trans_le (hp.monotone (show j.succ ≤ k.castSucc from
      Nat.succ_le_of_lt h))).not_ge hk.1))
  subst k
  exact congrArg (Prod.mk j) (Subtype.ext (lineMap_injective ℝ (hp Fin.castSucc_lt_succ).ne h))

private def closed_of_half (t : Half) : I := ⟨t.val,t.property.1,t.property.2.le⟩

private noncomputable def affine_half {n : ℕ} (p : Fin (n+1) → I)
    (hp : StrictMono p) (j : Fin n) (t : Half) : Half :=
  ⟨(unitAffine (p j.castSucc) (p j.succ) (closed_of_half t)).val,
    (unitAffine (p j.castSucc) (p j.succ) (closed_of_half t)).property.1,
    ((ordered_halfOpen_cell_mem (fun i ↦ (p i).val) hp j t).2).trans_le (p j.succ).property.2⟩

private theorem refine_halfOpen_injective {A M : Type*} (path : A → I → M)
    (h : Injective (fun z : A × Half ↦ path z.1 (closed_of_half z.2)))
    (n : A → ℕ) (p : ∀ i, Fin (n i+1) → I) (hp : ∀ i, StrictMono (p i)) :
    Injective (fun z : (Σ i, Fin (n i)) × Half ↦
      path z.1.1 (unitAffine (p z.1.1 z.1.2.castSucc) (p z.1.1 z.1.2.succ) (closed_of_half z.2))) := by
  rintro ⟨⟨i,j⟩,t⟩ ⟨⟨l,k⟩,u⟩ he
  have hEq : (i,affine_half (p i) (hp i) j t) = (l,affine_half (p l) (hp l) k u) := h he
  have hi : i = l := congrArg Prod.fst hEq
  subst l
  have hx : (j,t) = (k,u) := ordered_halfOpen_cell_injective (fun l ↦ (p i l).val) (hp i)
    (congrArg (fun w : A × Half ↦ w.2.val) hEq)
  exact congrArg (fun w : Fin (n i) × Half ↦ ((⟨i,w.1⟩ : Σ a, Fin (n a)),w.2)) hx

private theorem refine_unit_endpoint {A M : Type*} (cycle : Equiv.Perm A) (path : A → I → M)
    (hPath : ∀ i, path i 1 = path (cycle i) 0)
    (n : A → ℕ) (hn : ∀ i, 0 < n i) (p : ∀ i, Fin (n i+1) → I)
    (h0 : ∀ i, p i 0 = 0) (h1 : ∀ i, p i (Fin.last (n i)) = 1) :
    let read (v : Σ i, Fin (n i)) (t : I) :=
      path v.1 (unitAffine (p v.1 v.2.castSucc) (p v.1 v.2.succ) t)
    ∀ v, read v 1 = read (refinedChordSuccessor cycle n hn v) 0 := by
  rintro read ⟨i,j⟩
  have hZero (a b : I) : unitAffine a b 0 = a := Subtype.ext (lineMap_apply_zero _ _)
  have hOne (a b : I) : unitAffine a b 1 = b := Subtype.ext (lineMap_apply_one _ _)
  rw [refinedChordSuccessor_apply]
  by_cases h : j.val+1 < n i
  · rw [dite_eq_left h]
    simp only [read,hOne,hZero]
    rfl
  · rw [dite_eq_right h]
    have hLast : j.succ = Fin.last (n i) := Fin.ext (by have := j.isLt; simp; omega)
    simp only [read,hOne,hZero,hLast,h1]
    change path i 1 = path (cycle i) (p (cycle i) 0)
    rw [h0]
    exact hPath i

namespace RegularBallCoordinateArrangement

variable {M E ι : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

variable (owner : ι → Option (Fin D.n)) {γ : ι → ℝ → M}
  {l u : ι → ℝ} {G : ι → Set M} {n : ι → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}
  (graph : MaterialPeriodicSubdivision γ l u G n p)
  (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
  {m : (Σ i : ι, Fin (n i)) ⊕ F.Cut → ℕ}
  {q : ∀ i : (Σ i : ι, Fin (n i)) ⊕ F.Cut, Fin (m i+1) → ℝ}
  {V : Set M}
  (data : MaterialIntervalSubdivision (Sum.elim (periodicGraphEdgePath γ p) F.path) V m q)

local notation "Gamma" => Sum.elim (periodicGraphEdgePath γ p) F.path
local notation "Edge" => (Σ i : (Σ j : ι, Fin (n j)) ⊕ F.Cut, Fin (m i))
local notation "SphereEdge" => {e : Edge // D.isOuterSphereEdge owner F e}

include graph data in
set_option maxHeartbeats 850000 in
/-- The true sphere child paths are injective on their disjoint initial
half-open intervals. Every terminal point is the initial point of the
actual cyclic successor on the same refined component. The only carrier
separation needed is that of distinct sphere components. -/
public theorem physicalSpherePanelRanks_endpoints {k : ℕ}
    (d : RegularBallSharedChordData F k (materialSlitEdgePath Gamma q))
    (hDisjoint : ∀ i j, owner i = none → owner j = none → i ≠ j → Disjoint (G i) (G j)) :
    let EB := Σ e : SphereEdge, d.physicalPanelRanks e.val
    let read (e : EB) := d.physicalPanelEdgePath ⟨e.1.val,e.2⟩
    Injective (fun z : EB × Half ↦ read z.1 ⟨z.2.val,z.2.property.1,z.2.property.2.le⟩) ∧
    ∃ next : Equiv.Perm EB, ∀ e, read e 1 = read (next e) 0 := by
  intro EB read
  let Old := {e : Σ i : ι, Fin (n i) // owner e.1 = none}
  let rotate : Equiv.Perm (Σ i : ι, Fin (n i)) := Equiv.sigmaCongrRight fun i ↦ finRotate (n i)
  let cycle : Equiv.Perm Old := rotate.subtypeEquiv fun _ ↦ Iff.rfl
  let A (e : Old) (t : I) := periodicGraphEdgePath γ p e.val t.val
  have hAend (e : Old) : A e 1 = A (cycle e) 0 := by
    change γ e.val.1 (lineMap (p e.val.1 e.val.2.castSucc) (p e.val.1 e.val.2.succ) (1 : ℝ)) =
      γ e.val.1 (lineMap (p e.val.1 (finRotate (n e.val.1) e.val.2).castSucc)
        (p e.val.1 (finRotate (n e.val.1) e.val.2).succ) (0 : ℝ))
    simpa only [lineMap_apply_one,lineMap_apply_zero] using graph.next e.val.1 e.val.2
  have hAinj : Injective (fun z : Old × Half ↦ A z.1 (closed_of_half z.2)) := by
    rintro ⟨⟨⟨i,j⟩,hi⟩,s⟩ ⟨⟨⟨l,k⟩,hl⟩,t⟩ h
    let x (u : ι) (o : Fin (n u)) (z : Half) :=
      lineMap (p u o.castSucc) (p u o.succ) z.val
    have hown (u : ι) (o : Fin (n u)) (z : Half) : γ u (x u o z) ∈ G u := by
      rw [graph.cover u]
      exact mem_iUnion.mpr ⟨o,mem_image_of_mem _
        (Ico_subset_Icc_self (ordered_halfOpen_cell_mem (p u) (graph.increasing u) o z))⟩
    change γ i (x i j s) = γ l (x l k t) at h
    have hiEq : i = l := by
      by_contra hne
      exact disjoint_left.mp (hDisjoint i l hi hl hne) (hown i j s)
        (show γ i (x i j s) ∈ G l from h.symm ▸ hown l k t)
    subst l
    have hhalf (j : Fin (n i)) (s : Half) : x i j s ∈ Ico (l i) (u i) := by
      have h0 := (graph.first i) ▸ (graph.increasing i).monotone (Fin.zero_le j.castSucc)
      have h1 := (graph.last i) ▸ (graph.increasing i).monotone (Fin.le_last j.succ)
      have hJ := ordered_halfOpen_cell_mem (p i) (graph.increasing i) j s
      exact ⟨h0.trans hJ.1,hJ.2.trans_le h1⟩
    have hInj : InjOn (γ i) (Ico (l i) (u i)) := by
      intro a ha b hb hab
      rcases eq_or_lt_of_le ha.1 with ha' | ha'
      · rcases eq_or_lt_of_le hb.1 with hb' | hb'
        · exact ha'.symm.trans hb'
        · have he : γ i (u i) = γ i b := (graph.period_seam i).trans (ha' ▸ hab)
          exact (hb.2.ne ((graph.period_injective i ⟨ha.1.trans_lt ha.2,le_rfl⟩ ⟨hb',hb.2.le⟩ he).symm)).elim
      · rcases eq_or_lt_of_le hb.1 with hb' | hb'
        · have he : γ i a = γ i (u i) := (hb' ▸ hab).trans (graph.period_seam i).symm
          exact (ha.2.ne (graph.period_injective i ⟨ha',ha.2.le⟩ ⟨hb.1.trans_lt hb.2,le_rfl⟩ he)).elim
        · exact graph.period_injective i ⟨ha',ha.2.le⟩ ⟨hb',hb.2.le⟩ hab
    have hPair : (j,s) = (k,t) := ordered_halfOpen_cell_injective (p i) (graph.increasing i)
      (show lineMap (p i j.castSucc) (p i j.succ) s.val =
        lineMap (p i k.castSucc) (p i k.succ) t.val from hInj (hhalf j s) (hhalf k t) h)
    exact congrArg (fun z : Fin (n i) × Half ↦ ((⟨⟨i,z.1⟩,hi⟩ : Old),z.2)) hPair
  let nq (e : Old) := m (Sum.inl e.val)
  let pq (e : Old) (j : Fin (nq e+1)) : I :=
    ⟨q (Sum.inl e.val) j,data.node_mem_unitInterval (Sum.inl e.val) j⟩
  let Fine := Σ e : Old, Fin (nq e)
  let base (v : Fine) : SphereEdge := ⟨⟨Sum.inl v.1.val,v.2⟩,v.1.property⟩
  let b : Fine ≃ SphereEdge :=
    ⟨base,fun e ↦ match e with
      | ⟨⟨.inl e,j⟩,h⟩ => ⟨⟨e,h⟩,j⟩
      | ⟨⟨.inr c,j⟩,h⟩ => h.elim,
      by rintro ⟨⟨e,h⟩,j⟩; rfl,
      by rintro ⟨⟨e,j⟩,h⟩; cases e with
        | inl e => rfl
        | inr c => exact h.elim⟩
  have hQ (v : Fine) (t : I) : materialSlitEdgePath Gamma q (base v).val t =
      A v.1 (unitAffine (pq v.1 v.2.castSucc) (pq v.1 v.2.succ) t) := rfl
  have hqMono (e : Old) : StrictMono (pq e) := (data.ordered (Sum.inl e.val)).2.1
  let cycleq := refinedChordSuccessor cycle nq (fun e ↦ (data.ordered (Sum.inl e.val)).1)
  have hQend (v : Fine) : materialSlitEdgePath Gamma q (base v).val 1 =
      materialSlitEdgePath Gamma q (base (cycleq v)).val 0 := by
    rw [hQ,hQ]
    exact refine_unit_endpoint cycle A hAend nq (fun e ↦ (data.ordered (Sum.inl e.val)).1) pq
      (fun e ↦ Subtype.ext (data.ordered (Sum.inl e.val)).2.2.1)
      (fun e ↦ Subtype.ext (data.ordered (Sum.inl e.val)).2.2.2) v
  have hQinj : Injective (fun z : Fine × Half ↦ materialSlitEdgePath Gamma q (base z.1).val
      (closed_of_half z.2)) := by
    intro x y h
    change materialSlitEdgePath Gamma q (base x.1).val (closed_of_half x.2) =
      materialSlitEdgePath Gamma q (base y.1).val (closed_of_half y.2) at h
    rw [hQ,hQ] at h
    exact refine_halfOpen_injective A hAinj nq pq hqMono h
  let pK (_ : Fine) (j : Fin (k+1)) : I := ⟨(j.val : ℝ)/k,div_nonneg (by positivity) (by positivity),
    (div_le_one (by exact_mod_cast (show 0 < k by have h := d.fineness; omega))).mpr
      (by exact_mod_cast Nat.le_of_lt_succ j.isLt)⟩
  let K := Σ _ : Fine, Fin k
  let A₁ (v : K) (t : I) := materialSlitEdgePath Gamma q (base v.1).val (refinedUnitEdgeParameter v.2 t)
  have hk : 0 < k := by have h := d.fineness; omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hK (v : K) (t : I) : refinedUnitEdgeParameter v.2 t =
      unitAffine (pK v.1 v.2.castSucc) (pK v.1 v.2.succ) t := by
    apply Subtype.ext
    simp only [unitAffine,pK,refinedUnitEdgeParameter,Fin.val_castSucc,Fin.val_succ,Nat.cast_add,
      Nat.cast_one,lineMap_apply_ring]
    field_simp
    ring
  let cycleK := refinedChordSuccessor cycleq (fun _ ↦ k) (fun _ ↦ hk)
  have hKend (v : K) : A₁ v 1 = A₁ (cycleK v) 0 := by
    simp only [A₁,hK]
    exact refine_unit_endpoint cycleq (fun v ↦ materialSlitEdgePath Gamma q (base v).val)
      hQend (fun _ ↦ k) (fun _ ↦ hk) pK
      (fun _ ↦ Subtype.ext (by simp [pK])) (fun _ ↦ Subtype.ext (div_self hkR.ne')) v
  have hKinj : Injective (fun z : K × Half ↦ A₁ z.1 (closed_of_half z.2)) := by
    intro x y h
    simp only [A₁,hK] at h
    exact refine_halfOpen_injective (fun v ↦ materialSlitEdgePath Gamma q (base v).val)
      hQinj (fun _ ↦ k) pK (fun _ _ _ h ↦ div_lt_div_of_pos_right (by exact_mod_cast h) hkR) h
  let key (v : K) : Edge × Fin k := ((base v.1).val,v.2)
  let count (v : K) := d.nodes.count (key v)
  let full := Σ v : K, Fin (count v)
  let flatten : full ≃ EB :=
    (show full ≃ Σ v : Fine, d.physicalPanelRanks (base v).val from
      ⟨fun ⟨⟨v,j⟩,u⟩ ↦ ⟨v,j,u⟩,fun ⟨v,j,u⟩ ↦ ⟨⟨v,j⟩,u⟩,fun _ ↦ rfl,fun _ ↦ rfl⟩).trans
        (Equiv.sigmaCongrLeft (β := fun e : SphereEdge ↦ d.physicalPanelRanks e.val) b)
  have hFull (v : full) (t : I) :
      read (flatten v) t = A₁ v.1 (unitAffine (d.nodes.physical (key v.1) v.2.castSucc)
        (d.nodes.physical (key v.1) v.2.succ) t) := rfl
  constructor
  · intro x y h
    obtain ⟨x',hx'⟩ := flatten.surjective x.1
    obtain ⟨y',hy'⟩ := flatten.surjective y.1
    have hxy : (x',x.2) = (y',y.2) :=
      refine_halfOpen_injective A₁ hKinj count (fun v ↦ d.nodes.physical (key v))
        (fun v ↦ d.nodes.increasing (key v)) (by
          change A₁ x'.1 (unitAffine (d.nodes.physical (key x'.1) x'.2.castSucc)
            (d.nodes.physical (key x'.1) x'.2.succ) (closed_of_half x.2)) =
            A₁ y'.1 (unitAffine (d.nodes.physical (key y'.1) y'.2.castSucc)
              (d.nodes.physical (key y'.1) y'.2.succ) (closed_of_half y.2))
          rw [← hFull,← hFull,hx',hy']
          exact h)
    exact Prod.ext (hx'.symm.trans ((congrArg (fun z : full × Half ↦ flatten z.1) hxy).trans hy'))
      (congrArg (fun z : full × Half ↦ z.2) hxy)
  · let next := refinedChordSuccessor cycleK count (fun v ↦ d.nodes.pos (key v))
    refine ⟨flatten.symm.trans (next.trans flatten),?_⟩
    intro z
    obtain ⟨v,rfl⟩ := flatten.surjective z
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply,hFull]
    exact refine_unit_endpoint cycleK A₁ hKend count (fun v ↦ d.nodes.pos (key v))
      (fun v ↦ d.nodes.physical (key v)) (fun v ↦ d.nodes.first (key v))
      (fun v ↦ d.nodes.last (key v)) v

end RegularBallCoordinateArrangement
end LeanGeometry.Ilmanen1995
