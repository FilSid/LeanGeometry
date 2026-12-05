module

public import LeanGeometry.Ilmanen1995.TransverseCircleCuts
public import LeanGeometry.Ilmanen1995.PeriodicCurveGraph
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-! # Consecutive choice of transverse coordinate circles

The radius of each new circle is chosen by scalar Sard in its own chart.
The previously selected curves may leave that chart. Their mutual
intersections are finite and are avoided by the new circle. Thus the
whole family can be chosen without triple intersections.
-/

namespace LeanGeometry.Ilmanen1995

open Function Set
open scoped InnerProductSpace Topology Real

private noncomputable def coordinateCircle (c : ℂ) (r t : ℝ) : ℂ :=
  c + r • (Complex.exp ((t : ℂ) * Complex.I))

private theorem coordinateCircle_differentiable (c : ℂ) (r : ℝ) :
    Differentiable ℝ (coordinateCircle c r) := by
  unfold coordinateCircle
  fun_prop

private theorem coordinateCircle_mem_sphere (c : ℂ) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    coordinateCircle c r t ∈ Metric.sphere c r := by
  rw [Metric.mem_sphere, dist_eq_norm, coordinateCircle, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hr, ← Circle.coe_exp, Circle.norm_coe, mul_one]

private theorem coordinateCircle_image (c : ℂ) {r : ℝ} (hr : 0 < r) :
    coordinateCircle c r '' Ioc (-π) π = Metric.sphere c r := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨t,_,rfl⟩
    exact coordinateCircle_mem_sphere c hr.le t
  · intro z hz
    have hzN : ‖z-c‖ = r := by simpa only [Metric.mem_sphere, dist_eq_norm] using hz
    let w : ℂ := r⁻¹ • (z-c)
    have hw : ‖w‖ = 1 := by
      rw [show w = r⁻¹ • (z-c) from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr), hzN, inv_mul_cancel₀ hr.ne']
    obtain ⟨t, ht, heq⟩ := Complex.norm_eq_one_iff'.mp hw
    refine ⟨t,ht,?_⟩
    rw [coordinateCircle, heq]
    change c + r • (r⁻¹ • (z-c)) = z
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_comm c, sub_add_cancel]

/-- The once-around parametrization of a coordinate sphere as a material
curve, using the real argument interval `(-π, π]`. -/
@[expose] public noncomputable def materialCoordinateCircle {M : Type*} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M ℂ) (c : ℂ) (r : ℝ) : ℝ → M :=
  fun t ↦ e.symm (c + r • Complex.exp ((t : ℂ) * Complex.I))

/-- A positive coordinate sphere wholly inside its chart is a continuous
closed material curve with exactly one traversal over `(-π, π]`. -/
public theorem materialCoordinateCircle_period {M : Type*} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M ℂ) (c : ℂ) {r : ℝ}
    (hr : 0 < r) (htarget : Metric.sphere c r ⊆ e.target) :
    Continuous (materialCoordinateCircle e c r) ∧
      InjOn (materialCoordinateCircle e c r) (Ioc (-π) π) ∧
      materialCoordinateCircle e c r π = materialCoordinateCircle e c r (-π) ∧
      materialCoordinateCircle e c r '' Ioc (-π) π = e.symm '' Metric.sphere c r := by
  let f := coordinateCircle c r
  have hf (t : ℝ) : f t ∈ e.target := htarget (coordinateCircle_mem_sphere c hr.le t)
  refine ⟨continuousOn_univ.mp (e.continuousOn_symm.comp
    (coordinateCircle_differentiable c r).continuous.continuousOn (fun t _ ↦ hf t)), ?_, ?_, ?_⟩
  · intro s hs t ht heq
    have h := e.symm.injOn (hf s) (hf t) heq
    change c + r • Complex.exp ((s : ℂ) * Complex.I) =
      c + r • Complex.exp ((t : ℂ) * Complex.I) at h
    have hExp := smul_right_injective _ hr.ne' (add_left_cancel h)
    have hCircle : Circle.exp s = Circle.exp t := by
      apply Subtype.ext
      simpa only [Circle.coe_exp] using hExp
    rw [← Circle.arg_exp hs.1 hs.2, ← Circle.arg_exp ht.1 ht.2, hCircle]
  · have hCircle : Circle.exp π = Circle.exp (-π) := by
      rw [← Circle.exp_add_two_pi (-π)]
      congr 1
      ring
    change e.symm (c + r • Complex.exp ((π : ℂ) * Complex.I)) =
      e.symm (c + r • Complex.exp (((-π : ℝ) : ℂ) * Complex.I))
    simp_rw [← Circle.coe_exp, hCircle]
  · change (e.symm ∘ f) '' Ioc (-π) π = _
    rw [image_comp, coordinateCircle_image c hr]

/-- Choose an admissible radius for each chart circle from a finite
collection. Every crossing with a previously selected circle is
transverse in the chart of the new circle. The circles have finite
pairwise intersections, avoid the given finite set, and have no triple
intersection. The transition differentiation hypothesis is evaluated
only where the two charts actually overlap. -/
public theorem exists_finite_coordinate_circle_arrangement {ι M : Type*} [Finite ι]
    [TopologicalSpace M] [T2Space M]
    (e : ι → OpenPartialHomeomorph M ℂ) (c : ι → ℂ) (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i)
    (hchart : ∀ i, Metric.closedBall (c i) (b i) ⊆ (e i).target)
    (htrans : ∀ i j, i ≠ j → ∀ z ∈ (e j).target, (e j).symm z ∈ (e i).source →
      DifferentiableAt ℝ (e i ∘ (e j).symm) z)
    {P : Set M} (hP : P.Finite) :
    ∃ r : ι → ℝ, (∀ i, r i ∈ Ioo (a i) (b i)) ∧
      let S (i : ι) := (e i).symm '' Metric.sphere (c i) (r i)
      let γ (i : ι) := materialCoordinateCircle (e i) (c i) (r i)
      (∀ i j, i ≠ j → (S i ∩ S j).Finite) ∧
      (∀ i, Disjoint (S i) P) ∧
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k → Disjoint (S i) (S j ∩ S k)) ∧
      ∀ i j, i ≠ j →
        (∀ t ∈ Icc (-π) π, γ j t ∈ S i →
          ⟪e i (γ j t) - c i, deriv (e i ∘ γ j) t⟫_ℝ ≠ 0) ∨
        (∀ t ∈ Icc (-π) π, γ i t ∈ S j →
          ⟪e j (γ i t) - c j, deriv (e j ∘ γ i) t⟫_ℝ ≠ 0) := by
  classical
  let S (r : ι → ℝ) (i : ι) := (e i).symm '' Metric.sphere (c i) (r i)
  let γ (r : ι → ℝ) (i : ι) := materialCoordinateCircle (e i) (c i) (r i)
  let T (r : ι → ℝ) (i j : ι) :=
    ∀ t ∈ Icc (-π) π, γ r j t ∈ S r i →
      ⟪e i (γ r j t) - c i, deriv (e i ∘ γ r j) t⟫_ℝ ≠ 0
  have hsphere (r : ι → ℝ) (i : ι) (hi : r i ∈ Ioo (a i) (b i)) :
      Metric.sphere (c i) (r i) ⊆ (e i).target :=
    (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_closedBall hi.2.le))
      |>.trans (hchart i)
  let W (A : Finset ι) (r : ι → ℝ) :=
    (∀ i ∈ A, r i ∈ Ioo (a i) (b i)) ∧
    (∀ i ∈ A, ∀ j ∈ A, i ≠ j → (S r i ∩ S r j).Finite) ∧
    (∀ i ∈ A, Disjoint (S r i) P) ∧
    (∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A, i ≠ j → i ≠ k → j ≠ k →
      Disjoint (S r i) (S r j ∩ S r k)) ∧
    ∀ i ∈ A, ∀ j ∈ A, i ≠ j → T r i j ∨ T r j i
  have he : ∀ A : Finset ι, ∃ r, W A r := by
    intro A
    induction A using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ 0, by simp [W]⟩
    | @insert i A hi hA =>
      obtain ⟨r, hr, hfin, hp, h3, ht⟩ := hA
      let oldPoints := P ∪ ⋃ p : {p : A × A // p.1.val ≠ p.2.val},
        S r p.val.1.val ∩ S r p.val.2.val
      have hOldPoints : oldPoints.Finite :=
        hP.union (finite_iUnion fun p ↦ hfin _ p.val.1.property _ p.val.2.property p.property)
      obtain ⟨v,hv,_,_,hAvoid,hRadial,hNewFinite⟩ :=
        exists_material_coordinate_ball_with_transverse_boundary (e i) (c i) (ha i) (hab i)
          (hchart i) (fun _ : A ↦ Icc (-π) π) (fun _ ↦ isCompact_Icc) (fun j ↦ γ r j.val)
          (fun j ↦ (materialCoordinateCircle_period (e j.val) (c j.val)
            ((ha j.val).trans_lt (hr j.val j.property).1) (hsphere r j.val (hr j.val j.property))).1)
          (fun j t _ hjt ↦ by
            let f := coordinateCircle (c j.val) (r j.val)
            have hfj : f t ∈ (e j.val).target :=
              hsphere r j.val (hr j.val j.property)
                (coordinateCircle_mem_sphere _ ((ha j.val).trans (hr j.val j.property).1.le) _)
            exact (htrans i j.val (fun heq ↦ hi (heq.symm ▸ j.property)) _ hfj hjt).comp t
              ((coordinateCircle_differentiable (c j.val) (r j.val)) t)) hOldPoints
      let s := Function.update r i v
      have hSnew : S s i = (e i).symm '' Metric.sphere (c i) v := by simp [S,s]
      have hSother (j : ι) (hj : j ∈ A) : S s j = S r j := by
        simp [S,s, show j ≠ i from fun h ↦ hi (h ▸ hj)]
      have hγother (j : ι) (hj : j ∈ A) : γ s j = γ r j := by
        simp [γ,s, show j ≠ i from fun h ↦ hi (h ▸ hj)]
      have hnewpair (j : ι) (hj : j ∈ A) : (S s j ∩ S s i).Finite := by
        rw [hSother j hj,hSnew]
        refine hNewFinite.subset (inter_subset_inter_left _ ?_)
        have heq : γ r j '' Ioc (-π) π = S r j :=
          (materialCoordinateCircle_period (e j) (c j)
            ((ha j).trans_lt (hr j hj).1) (hsphere r j (hr j hj))).2.2.2
        rw [← heq]
        rintro x ⟨t,ht',rfl⟩
        exact mem_iUnion.mpr ⟨(⟨j,hj⟩ : A),t,Ioc_subset_Icc_self ht',rfl⟩
      have hNewThird (j k : ι) (hj : j ∈ A) (hk : k ∈ A) (hne : j ≠ k) :
          Disjoint (S s i) (S s j ∩ S s k) := by
        rw [hSnew,hSother j hj,hSother k hk]
        refine hAvoid.mono_right (fun x hx ↦ ?_)
        exact Or.inr (mem_iUnion.mpr ⟨⟨(⟨j,hj⟩,⟨k,hk⟩),hne⟩,hx⟩)
      refine ⟨s, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa [s] using hv
        · simpa [s, show j ≠ i from fun h ↦ hi (h ▸ hj)] using hr j hj
      · intro j hj k hk hjk
        by_cases hej : j = i
        · subst j
          rw [inter_comm]
          exact hnewpair k ((Finset.mem_insert.mp hk).resolve_left (Ne.symm hjk))
        · have hjA := (Finset.mem_insert.mp hj).resolve_left hej
          by_cases hek : k = i
          · subst k
            exact hnewpair j hjA
          · have hkA := (Finset.mem_insert.mp hk).resolve_left hek
            rw [hSother j hjA,hSother k hkA]
            exact hfin j hjA k hkA hjk
      · intro j hj
        by_cases hej : j = i
        · subst j
          rw [hSnew]
          exact hAvoid.mono_right subset_union_left
        · have hjA := (Finset.mem_insert.mp hj).resolve_left hej
          rw [hSother j hjA]
          exact hp j hjA
      · intro j hj k hk l hl hjk hjl hkl
        by_cases hej : j = i
        · subst j
          exact hNewThird k l
            ((Finset.mem_insert.mp hk).resolve_left (Ne.symm hjk))
            ((Finset.mem_insert.mp hl).resolve_left (Ne.symm hjl)) hkl
        · have hjA := (Finset.mem_insert.mp hj).resolve_left hej
          by_cases hek : k = i
          · subst k
            rw [disjoint_left]
            intro x hxj ⟨hxi,hxl⟩
            exact disjoint_left.mp
              (hNewThird j l hjA ((Finset.mem_insert.mp hl).resolve_left (Ne.symm hkl)) hjl)
              hxi ⟨hxj,hxl⟩
          · have hkA := (Finset.mem_insert.mp hk).resolve_left hek
            by_cases hel : l = i
            · subst l
              rw [disjoint_left]
              intro x hxj ⟨hxk,hxi⟩
              exact disjoint_left.mp (hNewThird j k hjA hkA hjk) hxi ⟨hxj,hxk⟩
            · have hlA := (Finset.mem_insert.mp hl).resolve_left hel
              rw [hSother j hjA,hSother k hkA,hSother l hlA]
              exact h3 j hjA k hkA l hlA hjk hjl hkl
      · intro j hj k hk hjk
        by_cases hej : j = i
        · subst j
          have hkA := (Finset.mem_insert.mp hk).resolve_left (Ne.symm hjk)
          left
          intro t ht' htS
          rw [hSnew,hγother k hkA] at htS
          rw [hγother k hkA]
          exact hRadial ⟨k,hkA⟩ t ht' htS
        · have hjA := (Finset.mem_insert.mp hj).resolve_left hej
          by_cases hek : k = i
          · subst k
            right
            intro t ht' htS
            rw [hSnew,hγother j hjA] at htS
            rw [hγother j hjA]
            exact hRadial ⟨j,hjA⟩ t ht' htS
          · have hkA := (Finset.mem_insert.mp hk).resolve_left hek
            simpa only [T,hSother j hjA,hSother k hkA,hγother j hjA,hγother k hkA] using
              ht j hjA k hkA hjk
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨r,hr,hfin,havoid,h3,hT⟩ := he (Finset.univ : Finset ι)
  exact ⟨r, (fun i ↦ hr i (Finset.mem_univ i)),
    (fun i j ↦ hfin i (Finset.mem_univ i) j (Finset.mem_univ j)),
    (fun i ↦ havoid i (Finset.mem_univ i)),
    (fun i j k ↦ h3 i (Finset.mem_univ i) j (Finset.mem_univ j) k (Finset.mem_univ k)),
    fun i j ↦ hT i (Finset.mem_univ i) j (Finset.mem_univ j)⟩

/-- Compatible differentiable charts around a compact set supply an
actual finite cover by material coordinate disks. Their topological
frontiers are a finite embedded edge graph, with only shared endpoints
as intersections of distinct edges. The open disks still cover after
the simultaneous radius selection. -/
public theorem exists_coordinate_ball_cover_with_embedded_edges {M : Type*}
    [TopologicalSpace M] [T2Space M] {K : Set M} (hK : IsCompact K)
    (e : K → OpenPartialHomeomorph M ℂ) (hsource : ∀ x : K, x.val ∈ (e x).source)
    (htrans : ∀ i j : K, i ≠ j → ∀ z ∈ (e j).target, (e j).symm z ∈ (e i).source →
      DifferentiableAt ℝ (e i ∘ (e j).symm) z)
    {P : Set M} (hP : P.Finite) :
    ∃ (A : Finset K) (r : A → ℝ) (n : A → ℕ) (p : ∀ i, Fin (n i + 1) → ℝ),
      let c (i : A) := e i.val i.val.val
      let D (i : A) := (e i.val).symm '' Metric.ball (c i) (r i)
      let γ (i : A) := materialCoordinateCircle (e i.val) (c i) (r i)
      let L (f : Σ i, Fin (n i)) := p f.1 f.2.castSucc
      let R (f : Σ i, Fin (n i)) := p f.1 f.2.succ
      let edge (f : Σ i, Fin (n i)) := γ f.1 '' Icc (L f) (R f)
      let endpoints (f : Σ i, Fin (n i)) : Set M := {γ f.1 (L f), γ f.1 (R f)}
      (∀ i, 0 < r i ∧ IsOpen (D i) ∧ IsCompact (closure (D i))) ∧
      K ⊆ (⋃ i, D i) ∧
      (∀ i, Disjoint (frontier (D i)) P ∧ frontier (D i) = ⋃ j : Fin (n i), edge ⟨i,j⟩) ∧
      (∀ i, 2 ≤ n i ∧ StrictMono (p i) ∧ p i 0 = -π ∧ p i (Fin.last (n i)) = π) ∧
      (∀ f, Topology.IsClosedEmbedding (fun t : Icc (L f) (R f) ↦ γ f.1 t.val)) ∧
      (∀ f g, f ≠ g → edge f ∩ edge g = endpoints f ∩ endpoints g) ∧
      ∀ i (j : Fin (n i)), γ i (R ⟨i,j⟩) = γ i (L ⟨i,finRotate (n i) j⟩) := by
  classical
  obtain ⟨A,a,b,hRad,hCover⟩ := exists_finite_coordinate_ball_cover_with_slack hK e hsource
  let c (i : A) := e i.val i.val.val
  let a' (i : A) := a i.val
  let b' (i : A) := b i.val
  let e' (i : A) := e i.val
  obtain ⟨r,hr,hfin,havoid,_,_⟩ := exists_finite_coordinate_circle_arrangement e' c a' b'
    (fun i ↦ (hRad i i.property).1.le) (fun i ↦ (hRad i i.property).2.1)
    (fun i ↦ (hRad i i.property).2.2)
    (fun i j hij ↦ htrans i.val j.val (fun hij' ↦ hij (Subtype.ext hij'))) hP
  let γ (i : A) := materialCoordinateCircle (e' i) (c i) (r i)
  have hrpos (i : A) : 0 < r i := (hRad i i.property).1.trans (hr i).1
  have hrsub (i : A) : Metric.closedBall (c i) (r i) ⊆ (e' i).target :=
    (Metric.closedBall_subset_closedBall (hr i).2.le).trans (hRad i i.property).2.2
  have hperiod (i : A) := materialCoordinateCircle_period (e' i) (c i) (hrpos i)
    (Metric.sphere_subset_closedBall.trans (hrsub i))
  obtain ⟨n,p,hn,hEdge,hMark,hEmb,hParts,hDist,hmeet,hcycle⟩ :=
    exists_finite_periodic_edge_subdivision γ (fun _ ↦ -π) (fun _ ↦ π)
      (fun _ ↦ neg_lt_self Real.pi_pos) (fun i ↦ (hperiod i).1)
      (fun i ↦ (hperiod i).2.1) (fun i ↦ (hperiod i).2.2.1)
      (fun i j hij ↦ by rw [(hperiod i).2.2.2, (hperiod j).2.2.2]; exact hfin i j hij)
      (Set.finite_empty : (∅ : Set M).Finite)
  refine ⟨A,r,n,p,?_,?_,?_,hn,hEmb,hmeet,hcycle⟩
  · intro i
    have hc := (closure_frontier_material_coordinate_ball (e' i) (c i) (hrpos i) (hrsub i)).1
    refine ⟨hrpos i, (e' i).isOpen_image_symm_of_subset_target Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans (hrsub i)), ?_⟩
    rw [hc]
    exact (isCompact_closedBall _ _).image_of_continuousOn ((e' i).continuousOn_symm.mono (hrsub i))
  · let rExt (x : K) : ℝ := if hx : x ∈ A then r ⟨x,hx⟩ else a x
    have hrExt (x : K) (hx : x ∈ A) : rExt x = r ⟨x,hx⟩ := by
      simp [rExt,hx]
    have hrRange (x : K) (hx : x ∈ A) : a x ≤ rExt x ∧ rExt x ≤ b x := by
      rw [hrExt x hx]
      exact ⟨(hr ⟨x,hx⟩).1.le,(hr ⟨x,hx⟩).2.le⟩
    intro x hx
    obtain ⟨y,hy⟩ := mem_iUnion.mp ((hCover rExt hrRange).1 hx)
    obtain ⟨hyA,hy'⟩ := mem_iUnion.mp hy
    rw [hrExt y hyA] at hy'
    exact mem_iUnion.mpr ⟨⟨y,hyA⟩,hy'⟩
  · intro i
    have hFrontier := (closure_frontier_material_coordinate_ball (e' i) (c i) (hrpos i) (hrsub i)).2
    rw [hFrontier, ← (hperiod i).2.2.2]
    exact ⟨(hperiod i).2.2.2.symm ▸ havoid i,hEdge i⟩

end LeanGeometry.Ilmanen1995
