module

public import LeanGeometry.Ilmanen1995.CoordinateCircleArrangement
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Coordinate disks relative to prescribed periodic boundary curves

Keep the prescribed boundary curves in the active finite arrangement
from the beginning. When adding a disk, take a regular radius against
all active curves and avoid all their old pairwise intersections.
-/

namespace LeanGeometry.Ilmanen1995

open Function Set
open scoped InnerProductSpace Topology Real

/-- Choose all coordinate circle radii while retaining a prescribed
finite disjoint family of continuous boundary periods. The old periods
may leave any of the individual charts. Every new circle meets each
old boundary transversely in its own chart, each pair of mixed curves
has finite intersection, and no three distinct mixed curves meet.
For two new circles the radial derivative is taken in the chart of
the circle chosen later. -/
public theorem exists_coordinate_circle_arrangement_with_prescribed_boundaries
    {κ ι M : Type*} [Finite κ] [Finite ι] [TopologicalSpace M] [T2Space M]
    (β : κ → ℝ → M) (l u : κ → ℝ) (hβ : ∀ k, Continuous (β k))
    (hdisj : Pairwise (Disjoint on fun k ↦ β k '' Ioc (l k) (u k)))
    (e : ι → OpenPartialHomeomorph M ℂ) (c : ι → ℂ) (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i)
    (hchart : ∀ i, Metric.closedBall (c i) (b i) ⊆ (e i).target)
    (hβdiff : ∀ i k, ∀ t ∈ Icc (l k) (u k), β k t ∈ (e i).source →
      DifferentiableAt ℝ (e i ∘ β k) t)
    (htrans : ∀ i j, i ≠ j → ∀ z ∈ (e j).target, (e j).symm z ∈ (e i).source →
      DifferentiableAt ℝ (e i ∘ (e j).symm) z)
    {P : Set M} (hP : P.Finite) :
    ∃ r : ι → ℝ, (∀ i, r i ∈ Ioo (a i) (b i)) ∧
      let S (i : ι) := (e i).symm '' Metric.sphere (c i) (r i)
      let B : κ ⊕ ι → Set M := Sum.elim (fun k ↦ β k '' Ioc (l k) (u k)) S
      let γ (i : ι) := materialCoordinateCircle (e i) (c i) (r i)
      (∀ p q, p ≠ q → (B p ∩ B q).Finite) ∧
      (∀ p q s, p ≠ q → p ≠ s → q ≠ s → Disjoint (B p) (B q ∩ B s)) ∧
      (∀ i, Disjoint (S i) P) ∧
      (∀ i k, ∀ t ∈ Icc (l k) (u k), β k t ∈ S i →
        ⟪e i (β k t) - c i, deriv (e i ∘ β k) t⟫_ℝ ≠ 0) ∧
      ∀ i j, i ≠ j →
        (∀ t ∈ Icc (-π) π, γ j t ∈ S i →
          ⟪e i (γ j t) - c i, deriv (e i ∘ γ j) t⟫_ℝ ≠ 0) ∨
        (∀ t ∈ Icc (-π) π, γ i t ∈ S j →
          ⟪e j (γ i t) - c j, deriv (e j ∘ γ i) t⟫_ℝ ≠ 0) := by
  classical
  let S (r : ι → ℝ) (i : ι) := (e i).symm '' Metric.sphere (c i) (r i)
  let B (r : ι → ℝ) : κ ⊕ ι → Set M := Sum.elim (fun k ↦ β k '' Ioc (l k) (u k)) (S r)
  let γ (r : ι → ℝ) : κ ⊕ ι → ℝ → M :=
    Sum.elim β (fun i ↦ materialCoordinateCircle (e i) (c i) (r i))
  let first : κ ⊕ ι → ℝ := Sum.elim l (fun _ ↦ -π)
  let last : κ ⊕ ι → ℝ := Sum.elim u (fun _ ↦ π)
  let T (r : ι → ℝ) (i : ι) (p : κ ⊕ ι) :=
    ∀ t ∈ Icc (first p) (last p), γ r p t ∈ S r i →
      ⟪e i (γ r p t) - c i, deriv (e i ∘ γ r p) t⟫_ℝ ≠ 0
  let A₀ (A : Finset ι) : κ ⊕ ι → Prop := Sum.elim (fun _ ↦ True) (fun i ↦ i ∈ A)
  have hInsert (i : ι) (A : Finset ι) (p : κ ⊕ ι) :
      A₀ (insert i A) p ↔ p = Sum.inr i ∨ A₀ A p := by
    rcases p with k | j
    · simp [A₀]
    · simp [A₀,Finset.mem_insert]
  have hSphere (r : ι → ℝ) (i : ι) (hr : r i ∈ Ioo (a i) (b i)) :
      Metric.sphere (c i) (r i) ⊆ (e i).target :=
    (Metric.sphere_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall hr.2.le)).trans (hchart i)
  have hPeriod (r : ι → ℝ) (i : ι) (hr : r i ∈ Ioo (a i) (b i)) :=
    materialCoordinateCircle_period (e i) (c i) ((ha i).trans_lt hr.1) (hSphere r i hr)
  have hBimage (A : Finset ι) (r : ι → ℝ) (hr : ∀ i ∈ A, r i ∈ Ioo (a i) (b i))
      (p : κ ⊕ ι) (hp : A₀ A p) : B r p = γ r p '' Ioc (first p) (last p) := by
    rcases p with k | i
    · rfl
    · exact (hPeriod r i (hr i hp)).2.2.2.symm
  let W (A : Finset ι) (r : ι → ℝ) :=
    (∀ i ∈ A, r i ∈ Ioo (a i) (b i)) ∧
    (∀ p q, A₀ A p → A₀ A q → p ≠ q → (B r p ∩ B r q).Finite) ∧
    (∀ p q s, A₀ A p → A₀ A q → A₀ A s →
      p ≠ q → p ≠ s → q ≠ s → Disjoint (B r p) (B r q ∩ B r s)) ∧
    (∀ i ∈ A, Disjoint (S r i) P) ∧
    (∀ i ∈ A, ∀ k, T r i (Sum.inl k)) ∧
    ∀ i ∈ A, ∀ j ∈ A, i ≠ j → T r i (Sum.inr j) ∨ T r j (Sum.inr i)
  have hchoose : ∀ A : Finset ι, ∃ r, W A r := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      refine ⟨fun _ ↦ 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp
      · rintro (p|p) (q|q) hp hq hne
        · have hd := hdisj (fun h ↦ hne (congrArg Sum.inl h))
          have heq := disjoint_iff_inter_eq_empty.mp hd
          exact heq.symm ▸ finite_empty
        · exact False.elim (Finset.notMem_empty q hq)
        · exact False.elim (Finset.notMem_empty p hp)
        · exact False.elim (Finset.notMem_empty p hp)
      · rintro (p|p) (q|q) (s|s) hp hq hs hpq hps hqs
        all_goals first
        | exact False.elim (Finset.notMem_empty p hp)
        | exact False.elim (Finset.notMem_empty q hq)
        | exact False.elim (Finset.notMem_empty s hs)
        | exact (hdisj (fun h ↦ hpq (congrArg Sum.inl h))).mono_right inter_subset_left
      · simp
      · simp
      · simp
    | @insert i A hi hA =>
      obtain ⟨r,hr,hfin,hthree,hPold,hβold,hTold⟩ := hA
      let J := {p : κ ⊕ ι // A₀ A p}
      let avoid := P ∪ ⋃ w : {p : J × J // p.1.val ≠ p.2.val}, B r w.val.1.val ∩ B r w.val.2.val
      have hAvoidFinite : avoid.Finite :=
        hP.union (finite_iUnion fun w ↦ hfin _ _ w.val.1.property w.val.2.property w.property)
      have hγcont (p : κ ⊕ ι) (hp : A₀ A p) : Continuous (γ r p) := by
        cases p with
        | inl k => exact hβ k
        | inr j => exact (hPeriod r j (hr j hp)).1
      have hγdiff (p : κ ⊕ ι) (hp : A₀ A p) (t : ℝ) (ht : t ∈ Icc (first p) (last p))
          (htgt : γ r p t ∈ (e i).source) : DifferentiableAt ℝ (e i ∘ γ r p) t := by
        cases p with
        | inl k => exact hβdiff i k t ht htgt
        | inr j =>
          let f (x : ℝ) := c j + r j • Complex.exp ((x : ℂ) * Complex.I)
          have hf : DifferentiableAt ℝ f t := by
            dsimp [f]
            fun_prop
          have hfj : f t ∈ (e j).target := hSphere r j (hr j hp) (by
            rw [Metric.mem_sphere,dist_eq_norm]
            change ‖c j + r j • Complex.exp ((t : ℂ) * Complex.I) - c j‖ = r j
            rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
              abs_of_pos ((ha j).trans_lt (hr j hp).1), ← Circle.coe_exp,
              Circle.norm_coe,mul_one])
          exact (htrans i j (fun h ↦ hi (h ▸ hp)) _ hfj htgt).comp t hf
      obtain ⟨v,hv,_,_,havoid,hRadial,hNewFinite⟩ :=
        exists_material_coordinate_ball_with_transverse_boundary (e i) (c i) (ha i) (hab i)
          (hchart i) (fun p : J ↦ Icc (first p.val) (last p.val)) (fun _ ↦ isCompact_Icc)
          (fun p : J ↦ γ r p.val) (fun p ↦ hγcont p.val p.property)
          (fun p ↦ hγdiff p.val p.property) hAvoidFinite
      let s := Function.update r i v
      let new : κ ⊕ ι := Sum.inr i
      have hSnew : S s i = (e i).symm '' Metric.sphere (c i) v := by simp [S,s]
      have hBnew : B s new = (e i).symm '' Metric.sphere (c i) v := hSnew
      have hSkeep (j : ι) (hj : j ∈ A) : S s j = S r j := by
        simp [S,s, show j ≠ i from fun heq ↦ hi (heq ▸ hj)]
      have hBkeep (p : κ ⊕ ι) (hp : A₀ A p) : B s p = B r p := by
        cases p with
        | inl k => rfl
        | inr j => exact hSkeep j hp
      have hγkeep (p : κ ⊕ ι) (hp : A₀ A p) : γ s p = γ r p := by
        cases p with
        | inl k => rfl
        | inr j =>
          have hsj : s j = r j := by simp [s, show j ≠ i from fun heq ↦ hi (heq ▸ hp)]
          change materialCoordinateCircle (e j) (c j) (s j) =
            materialCoordinateCircle (e j) (c j) (r j)
          rw [hsj]
      have hNewPair (p : κ ⊕ ι) (hp : A₀ A p) : (B s p ∩ B s new).Finite := by
        rw [hBkeep p hp,hBnew,hBimage A r hr p hp]
        refine hNewFinite.subset (inter_subset_inter_left _ ?_)
        rintro x ⟨t,ht,rfl⟩
        exact mem_iUnion.mpr ⟨(⟨p,hp⟩ : J),t,Ioc_subset_Icc_self ht,rfl⟩
      have hNewTriple (p q : κ ⊕ ι) (hp : A₀ A p) (hq : A₀ A q) (hne : p ≠ q) :
          Disjoint (B s new) (B s p ∩ B s q) := by
        rw [hBnew,hBkeep p hp,hBkeep q hq]
        refine havoid.mono_right (fun x hx ↦ ?_)
        exact Or.inr (mem_iUnion.mpr ⟨⟨(⟨p,hp⟩,⟨q,hq⟩),hne⟩,hx⟩)
      have hTnew (p : κ ⊕ ι) (hp : A₀ A p) : T s i p := by
        intro t ht htS
        rw [hSnew,hγkeep p hp] at htS
        rw [hγkeep p hp]
        exact hRadial ⟨p,hp⟩ t ht htS
      have hTkeep (j : ι) (hj : j ∈ A) (p : κ ⊕ ι) (hp : A₀ A p) :
          T s j p ↔ T r j p := by
        simp only [T,hSkeep j hj,hγkeep p hp]
      refine ⟨s, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj
        by_cases he : j = i
        · subst j; simpa [s] using hv
        · simpa [s,he] using hr j ((Finset.mem_insert.mp hj).resolve_left he)
      · intro p q hp hq hpq
        rcases (hInsert i A p).mp hp with rfl | hp
        · rw [inter_comm]
          exact hNewPair q ((hInsert i A q).mp hq |>.resolve_left (Ne.symm hpq))
        · rcases (hInsert i A q).mp hq with rfl | hq
          · exact hNewPair p hp
          · rw [hBkeep p hp,hBkeep q hq]
            exact hfin p q hp hq hpq
      · intro p q k hp hq hk hpq hpk hqk
        rcases (hInsert i A p).mp hp with rfl | hp
        · exact hNewTriple q k
            ((hInsert i A q).mp hq |>.resolve_left (Ne.symm hpq))
            ((hInsert i A k).mp hk |>.resolve_left (Ne.symm hpk)) hqk
        · rcases (hInsert i A q).mp hq with rfl | hq
          · refine disjoint_left.mpr fun x hx hxi ↦ ?_
            exact disjoint_left.mp
              (hNewTriple p k hp ((hInsert i A k).mp hk |>.resolve_left (Ne.symm hqk)) hpk)
              hxi.1 ⟨hx,hxi.2⟩
          · rcases (hInsert i A k).mp hk with rfl | hk
            · exact disjoint_left.mpr fun x hx hh ↦
                disjoint_left.mp (hNewTriple p q hp hq hpq) hh.2 ⟨hx,hh.1⟩
            · rw [hBkeep p hp,hBkeep q hq,hBkeep k hk]
              exact hthree p q k hp hq hk hpq hpk hqk
      · intro j hj
        by_cases he : j = i
        · subst j
          rw [hSnew]
          exact havoid.mono_right subset_union_left
        · have hjA := (Finset.mem_insert.mp hj).resolve_left he
          rw [hSkeep j hjA]
          exact hPold j hjA
      · intro j hj k
        by_cases he : j = i
        · subst j
          exact hTnew (.inl k) trivial
        · have hjA := (Finset.mem_insert.mp hj).resolve_left he
          exact (hTkeep j hjA (.inl k) trivial).mpr (hβold j hjA k)
      · intro j hj k hk hjk
        by_cases he : j = i
        · subst j
          exact Or.inl (hTnew (.inr k) ((Finset.mem_insert.mp hk).resolve_left (Ne.symm hjk)))
        · have hjA := (Finset.mem_insert.mp hj).resolve_left he
          by_cases he' : k = i
          · subst k
            exact Or.inr (hTnew (.inr j) hjA)
          · have hkA := (Finset.mem_insert.mp hk).resolve_left he'
            simpa only [hTkeep _ hjA (.inr k) hkA,hTkeep _ hkA (.inr j) hjA] using
              hTold j hjA k hkA hjk
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨r,hr,hfin,hthree,hP',hβ',hT⟩ := hchoose (Finset.univ : Finset ι)
  have hactive (p : κ ⊕ ι) : A₀ Finset.univ p := by cases p <;> simp [A₀]
  exact ⟨r,(fun i ↦ hr i (Finset.mem_univ i)),
    (fun p q ↦ hfin p q (hactive p) (hactive q)),
    (fun p q s ↦ hthree p q s (hactive p) (hactive q) (hactive s)),
    (fun i ↦ hP' i (Finset.mem_univ i)),
    (fun i ↦ hβ' i (Finset.mem_univ i)),
    fun i j ↦ hT i (Finset.mem_univ i) j (Finset.mem_univ j)⟩

/-- A compact covered material region has a finite coordinate disk cover
whose frontiers and the prescribed embedded boundary periods all carry
one common finite embedded edge graph. The cover persists after choosing
the radii. The original boundary curves are unchanged, and their marked
points are vertices of their subdivisions. -/
public theorem exists_coordinate_ball_cover_with_prescribed_boundary_edges {κ M : Type*}
    [Finite κ] [TopologicalSpace M] [T2Space M]
    {K : Set M} (hK : IsCompact K)
    (e : K → OpenPartialHomeomorph M ℂ) (hsource : ∀ x : K, x.val ∈ (e x).source)
    (htrans : ∀ i j : K, i ≠ j → ∀ z ∈ (e j).target, (e j).symm z ∈ (e i).source →
      DifferentiableAt ℝ (e i ∘ (e j).symm) z)
    (β : κ → ℝ → M) (l u : κ → ℝ) (hlu : ∀ k, l k < u k)
    (hβ : ∀ k, Continuous (β k)) (hinj : ∀ k, InjOn (β k) (Ioc (l k) (u k)))
    (hclosed : ∀ k, β k (u k) = β k (l k))
    (hdisj : Pairwise (Disjoint on fun k ↦ β k '' Ioc (l k) (u k)))
    (hβdiff : ∀ (i : K) (k : κ), ∀ t ∈ Icc (l k) (u k), β k t ∈ (e i).source →
      DifferentiableAt ℝ (e i ∘ β k) t)
    {P : Set M} (hP : P.Finite) :
    ∃ (A : Finset K) (r : A → ℝ) (n : κ ⊕ A → ℕ) (p : ∀ i, Fin (n i + 1) → ℝ),
      let c (i : A) := e i.val i.val.val
      let D (i : A) := (e i.val).symm '' Metric.ball (c i) (r i)
      let S (i : A) := frontier (D i)
      let B : κ ⊕ A → Set M := Sum.elim (fun k ↦ β k '' Ioc (l k) (u k)) S
      let γ : κ ⊕ A → ℝ → M := Sum.elim β (fun i ↦ materialCoordinateCircle (e i.val) (c i) (r i))
      let first : κ ⊕ A → ℝ := Sum.elim l (fun _ ↦ -π)
      let last : κ ⊕ A → ℝ := Sum.elim u (fun _ ↦ π)
      let L (f : Σ i, Fin (n i)) := p f.1 f.2.castSucc
      let R (f : Σ i, Fin (n i)) := p f.1 f.2.succ
      let edge (f : Σ i, Fin (n i)) := γ f.1 '' Icc (L f) (R f)
      let edgeInterior (f : Σ i, Fin (n i)) := γ f.1 '' Ioo (L f) (R f)
      let endpoints (f : Σ i, Fin (n i)) : Set M := {γ f.1 (L f), γ f.1 (R f)}
      (∀ i, 0 < r i ∧ IsOpen (D i) ∧ IsCompact (closure (D i)) ∧ Disjoint (S i) P) ∧
      K ⊆ ⋃ i, D i ∧
      (∀ i j, i ≠ j → (B i ∩ B j).Finite) ∧
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k → Disjoint (B i) (B j ∩ B k)) ∧
      (∀ i k, ∀ t ∈ Icc (l k) (u k), β k t ∈ S i →
        ⟪e i.val (β k t) - c i, deriv (e i.val ∘ β k) t⟫_ℝ ≠ 0) ∧
      (∀ i j, i ≠ j →
        (∀ t ∈ Icc (-π) π, γ (Sum.inr j) t ∈ S i →
          ⟪e i.val (γ (Sum.inr j) t) - c i, deriv (e i.val ∘ γ (Sum.inr j)) t⟫_ℝ ≠ 0) ∨
        (∀ t ∈ Icc (-π) π, γ (Sum.inr i) t ∈ S j →
          ⟪e j.val (γ (Sum.inr i) t) - c j, deriv (e j.val ∘ γ (Sum.inr i)) t⟫_ℝ ≠ 0)) ∧
      (∀ i, 2 ≤ n i ∧ StrictMono (p i) ∧ p i 0 = first i ∧ p i (Fin.last (n i)) = last i) ∧
      (∀ i, B i = ⋃ j : Fin (n i), edge ⟨i,j⟩) ∧
      (∀ i, P ∩ B i ⊆ range (γ i ∘ p i)) ∧
      (∀ f, Topology.IsClosedEmbedding (fun t : Icc (L f) (R f) ↦ γ f.1 t.val)) ∧
      (∀ f, edge f = edgeInterior f ∪ endpoints f) ∧
      (∀ f g, Disjoint (edgeInterior f) (endpoints g)) ∧
      (∀ f g, f ≠ g → edge f ∩ edge g = endpoints f ∩ endpoints g) ∧
      ∀ i (j : Fin (n i)), γ i (R ⟨i,j⟩) = γ i (L ⟨i,finRotate (n i) j⟩) := by
  classical
  obtain ⟨A,a,b,hRad,hCover⟩ := exists_finite_coordinate_ball_cover_with_slack hK e hsource
  let c (i : A) := e i.val i.val.val
  let e' (i : A) := e i.val
  obtain ⟨r,hr,hfin,hthree,havoid,hcross,hcross'⟩ :=
    exists_coordinate_circle_arrangement_with_prescribed_boundaries β l u hβ hdisj e' c
      (fun i ↦ a i.val) (fun i ↦ b i.val)
      (fun i ↦ (hRad i i.property).1.le) (fun i ↦ (hRad i i.property).2.1)
      (fun i ↦ (hRad i i.property).2.2) (fun i ↦ hβdiff i.val)
      (fun i j hij ↦ htrans i.val j.val (fun heq ↦ hij (Subtype.ext heq))) hP
  let D (i : A) := (e' i).symm '' Metric.ball (c i) (r i)
  let S (i : A) := (e' i).symm '' Metric.sphere (c i) (r i)
  let γ : κ ⊕ A → ℝ → M := Sum.elim β (fun i ↦ materialCoordinateCircle (e' i) (c i) (r i))
  let first : κ ⊕ A → ℝ := Sum.elim l (fun _ ↦ -π)
  let last : κ ⊕ A → ℝ := Sum.elim u (fun _ ↦ π)
  let B : κ ⊕ A → Set M := Sum.elim (fun k ↦ β k '' Ioc (l k) (u k)) (fun i ↦ frontier (D i))
  have hrpos (i : A) : 0 < r i := (hRad i i.property).1.trans (hr i).1
  have hrsub (i : A) : Metric.closedBall (c i) (r i) ⊆ (e' i).target :=
    (Metric.closedBall_subset_closedBall (hr i).2.le).trans (hRad i i.property).2.2
  have hPlane (i : A) := closure_frontier_material_coordinate_ball (e' i) (c i) (hrpos i) (hrsub i)
  have hperiod (i : A) := materialCoordinateCircle_period (e' i) (c i) (hrpos i)
    (Metric.sphere_subset_closedBall.trans (hrsub i))
  have hB (i : κ ⊕ A) : B i = Sum.elim (fun k ↦ β k '' Ioc (l k) (u k)) S i := by
    cases i with
    | inl k => rfl
    | inr i => exact (hPlane i).2
  have hBimage (i : κ ⊕ A) : B i = γ i '' Ioc (first i) (last i) := by
    cases i with
    | inl k => rfl
    | inr i => exact (hPlane i).2.trans (hperiod i).2.2.2.symm
  have hBfin (i j : κ ⊕ A) (hij : i ≠ j) : (B i ∩ B j).Finite := by
    rw [hB i,hB j]
    exact hfin i j hij
  have hBthree (i j k : κ ⊕ A) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      Disjoint (B i) (B j ∩ B k) := by
    rw [hB i,hB j,hB k]
    exact hthree i j k hij hik hjk
  obtain ⟨n,p,hn,hEdge,hMark,hEmb,hParts,hDist,hMeet,hCycle⟩ :=
    exists_finite_periodic_edge_subdivision γ first last
      (fun i ↦ Sum.casesOn i hlu (fun _ ↦ neg_lt_self Real.pi_pos))
      (fun i ↦ Sum.casesOn i hβ (fun i ↦ (hperiod i).1))
      (fun i ↦ Sum.casesOn i hinj (fun i ↦ (hperiod i).2.1))
      (fun i ↦ Sum.casesOn i hclosed (fun i ↦ (hperiod i).2.2.1))
      (fun i j hij ↦ by rw [← hBimage i,← hBimage j]; exact hBfin i j hij) hP
  refine ⟨A,r,n,p,?_,?_,hBfin,hBthree,?_,?_,hn,?_,?_,hEmb,hParts,hDist,hMeet,hCycle⟩
  · intro i
    refine ⟨hrpos i,
      (e' i).isOpen_image_symm_of_subset_target Metric.isOpen_ball
        (Metric.ball_subset_closedBall.trans (hrsub i)), ?_, ?_⟩
    · rw [(hPlane i).1]
      exact (isCompact_closedBall _ _).image_of_continuousOn
        ((e' i).continuousOn_symm.mono (hrsub i))
    · change Disjoint (frontier (D i)) P
      rw [(show frontier (D i) = S i from (hPlane i).2)]
      exact havoid i
  · let rExt (x : K) : ℝ := if hx : x ∈ A then r ⟨x,hx⟩ else a x
    have hrExt (x : K) (hx : x ∈ A) : rExt x = r ⟨x,hx⟩ := by simp [rExt,hx]
    have hrRange (x : K) (hx : x ∈ A) : a x ≤ rExt x ∧ rExt x ≤ b x := by
      rw [hrExt x hx]
      exact ⟨(hr ⟨x,hx⟩).1.le,(hr ⟨x,hx⟩).2.le⟩
    intro x hx
    obtain ⟨y,hy⟩ := mem_iUnion.mp ((hCover rExt hrRange).1 hx)
    obtain ⟨hyA,hy'⟩ := mem_iUnion.mp hy
    rw [hrExt y hyA] at hy'
    exact mem_iUnion.mpr ⟨⟨y,hyA⟩,hy'⟩
  · intro i k t ht hx
    have hxi : β k t ∈ S i := (show frontier (D i) = S i from (hPlane i).2) ▸ hx
    exact hcross i k t ht hxi
  · intro i j hij
    rcases hcross' i j hij with h | h
    · left
      intro t ht hx
      have hxi : γ (Sum.inr j) t ∈ S i :=
        (show frontier (D i) = S i from (hPlane i).2) ▸ hx
      exact h t ht hxi
    · right
      intro t ht hx
      have hxj : γ (Sum.inr i) t ∈ S j :=
        (show frontier (D j) = S j from (hPlane j).2) ▸ hx
      exact h t ht hxj
  · intro i
    exact (hBimage i).trans (hEdge i)
  · intro i x hx
    exact hMark i ⟨hx.1,hBimage i ▸ hx.2⟩

end LeanGeometry.Ilmanen1995
