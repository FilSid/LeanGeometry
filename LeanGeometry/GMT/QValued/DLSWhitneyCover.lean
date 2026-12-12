module

public import LeanGeometry.GMT.QValued.DLSWhitneyFaces
import Mathlib.Tactic.Linarith

/-! # Whitney weights with uniformly bounded overlap

DLS, Theorem 1.7, pp. 13–14. A maximal family separated at the scale of
the distance to the data set replaces the dyadic cubes. Rescaling a finite
cover of the unit ball bounds the overlap in every dimension. Points at
distance zero are vertices, so no limiting argument at the boundary is
needed when estimating the extended map.
-/

public section
noncomputable section
namespace LeanGeometry.QValued.Whitney
open Set Metric

variable {X : Type*} [MetricSpace X]

private theorem net (B : Set X) :
    ∃ S : Set X,
      S.Pairwise (fun i j => infDist i B + infDist j B ≤ 32 * dist i j) ∧
      ∀ x, ∃ i ∈ S, 8 * dist x i ≤ infDist i B := by
  let R (i j : X) := infDist i B + infDist j B ≤ 32 * dist i j
  obtain ⟨S,hS⟩ := zorn_subset {s : Set X | s.Pairwise R} (by
    intro c hc h
    exact ⟨⋃₀ c, (pairwise_sUnion h.directedOn).mpr hc, fun _ ht => subset_sUnion_of_mem ht⟩)
  have hpair : S.Pairwise R := hS.1
  refine ⟨S,hpair,fun x => ?_⟩
  by_contra! h
  have hx : x ∈ S := by
    have h' : (insert x S).Pairwise R := by
      apply hpair.insert
      intro i hi _
      have he : infDist x B + infDist i B ≤ 32 * dist x i := by
        linarith [h i hi,infDist_le_infDist_add_dist (x := x) (y := i) (s := B),
          dist_nonneg (x := x) (y := i)]
      exact ⟨he,by unfold R; rw [add_comm,dist_comm]; exact he⟩
    rw [hS.eq_of_le h' (subset_insert x S)]
    exact mem_insert x S
  have h' := h x hx
  rw [dist_self,mul_zero] at h'
  exact h'.not_ge infDist_nonneg

private def weight (B S : Set X) (x i : X) : ℝ := by
  classical
  exact if i ∈ S then
    if infDist i B = 0 then vertex i x
    else max (min (2 - 8 * dist x i / infDist i B) 1) 0
    else 0

private theorem weight_bound (B S : Set X) (x i : X) :
    weight B S x i ∈ Icc (0:ℝ) 1 := by
  classical
  unfold weight vertex
  split_ifs <;> simp

private theorem weight_peak {B S : Set X} {x i : X} (hi : i ∈ S)
    (h : 8 * dist x i ≤ infDist i B) : weight B S x i = 1 := by
  classical
  by_cases he : infDist i B = 0
  · have hx : x = i := dist_le_zero.mp (by linarith)
    simp [weight,hi,he,vertex,hx]
  have hp : 0 < infDist i B := lt_of_le_of_ne infDist_nonneg (Ne.symm he)
  have h₁ := (div_le_one hp).mpr h
  have h₂ : 1 ≤ 2 - 8 * dist x i / infDist i B := by linarith
  simp [weight,hi,he,min_eq_right h₂]

private theorem weight_active {B S : Set X} {x i : X} (h : weight B S x i ≠ 0) :
    i ∈ S ∧ 4 * dist x i ≤ infDist i B := by
  classical
  by_cases hi : i ∈ S
  · refine ⟨hi, ?_⟩
    by_cases he : infDist i B = 0
    · by_cases hx : x = i
      · simp [hx,he]
      · simp [weight,he,vertex,hx] at h
    have hp : 0 < infDist i B := lt_of_le_of_ne infDist_nonneg (Ne.symm he)
    by_contra! h'
    have h₁ : 2 ≤ 8 * dist x i / infDist i B := (le_div_iff₀ hp).mpr (by linarith)
    have h₂ : min (2 - 8 * dist x i / infDist i B) 1 ≤ 0 :=
      (min_le_left _ _).trans (by linarith)
    simp [weight,he,max_eq_right h₂] at h
  · simp [weight,hi] at h

private theorem weight_lipschitz (B S : Set X) (x y i : X) :
    infDist i B * |weight B S x i - weight B S y i| ≤ 8 * dist x y := by
  classical
  by_cases hi : i ∈ S
  swap
  · simp [weight,hi,dist_nonneg]
  by_cases he : infDist i B = 0
  · rw [he,zero_mul]
    positivity
  have hp : 0 < infDist i B := lt_of_le_of_ne infDist_nonneg (Ne.symm he)
  rw [mul_comm,← le_div_iff₀ hp]
  simp only [weight,hi,he,↓reduceIte]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  apply max_le
  · rw [sub_sub_sub_cancel_left,← sub_div,← mul_sub,abs_div,abs_of_pos hp,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 8),← Real.dist_eq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((dist_dist_dist_le_left y x i).trans_eq (dist_comm y x)) (by norm_num)) hp.le
  · rw [sub_self,abs_zero]
    positivity


private theorem weight_dist (B S : Set X) (x y i : X) :
    (infDist x B + infDist y B + dist x y) * |weight B S x i - weight B S y i| ≤
      26 * dist x y := by
  have h₁ := weight_bound B S x i
  have h₂ := weight_bound B S y i
  have hu : |weight B S x i - weight B S y i| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]
  by_cases h : weight B S x i = weight B S y i
  · rw [h,sub_self,abs_zero,mul_zero]
    positivity
  have hr (z : X) (hz : weight B S z i ≠ 0) : 4 * infDist z B ≤ 5 * infDist i B := by
    linarith [(weight_active hz).2, infDist_le_infDist_add_dist (x := z) (y := i) (s := B)]
  have hsum : infDist x B + infDist y B + dist x y ≤ 3 * infDist i B + 2 * dist x y := by
    by_cases hx : weight B S x i = 0
    · have hy : weight B S y i ≠ 0 := fun h' => h (hx.trans h'.symm)
      linarith [hr y hy, infDist_nonneg (x := i) (s := B),
        infDist_le_infDist_add_dist (x := x) (y := y) (s := B)]
    · linarith [hr x hx, infDist_nonneg (x := i) (s := B),
        infDist_le_infDist_add_dist (x := y) (y := x) (s := B),dist_comm x y]
  refine (mul_le_mul_of_nonneg_right hsum (abs_nonneg _)).trans ?_
  linarith only [weight_lipschitz B S x y i,
    mul_le_mul_of_nonneg_left hu (dist_nonneg (x := x) (y := y))]

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]

/-- A bound on the size of uniformly separated subsets after translation
and dilation. Only the normed space affects the constant. -/
private theorem packing :
    ∃ N : ℕ, ∀ (x : V) (r : ℝ) (s : Set V), 0 ≤ r →
      (∀ i ∈ s, dist i x ≤ r) → s.Pairwise (fun i j => r ≤ 32 * dist i j) →
      s.Finite ∧ s.ncard ≤ N+1 := by
  classical
  obtain ⟨t,_,ht,hcov⟩ := (isCompact_closedBall (0:V) 1).finite_cover_balls
    (by norm_num : (0:ℝ) < 1/100)
  refine ⟨t.ncard, fun x r s hr hs hsep => ?_⟩
  rcases hr.eq_or_lt with he | hp
  · have hsub : s ⊆ {x} := fun i hi => dist_le_zero.mp ((hs i hi).trans_eq he.symm)
    refine ⟨(finite_singleton _).subset hsub,?_⟩
    simpa using (ncard_le_ncard hsub).trans (by simp : ({x} : Set V).ncard ≤ t.ncard + 1)
  let z (i : V) := r⁻¹ • (i-x)
  have h (i : V) (hi : i ∈ s) : ∃ p ∈ t, dist (z i) p < 1/100 := by
    have hmem : z i ∈ closedBall (0:V) 1 := by
      unfold z
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hp),← dist_eq_norm,inv_mul_le_iff₀ hp,mul_one]
      exact hs i hi
    obtain ⟨p,hp,h⟩ := mem_iUnion₂.mp (hcov hmem)
    exact ⟨p,hp,mem_ball.mp h⟩
  choose! p hpt hp' using h
  have hinj : InjOn p s := by
    intro i hi j hj he
    by_contra hne
    have h₁ := hp' i hi
    rw [he] at h₁
    have h₂ := hp' j hj
    have h₃ := dist_triangle_right (z i) (z j) (p j)
    have h₄ : dist (z i) (z j) ≤ 1/40 := by linarith
    unfold z at h₄
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      dist_sub_right,inv_mul_le_iff₀ hp] at h₄
    linarith [hsep hi hj hne]
  exact ⟨Finite.of_injOn (show MapsTo p s t from hpt) hinj ht,
    (ncard_le_ncard_of_injOn p hpt hinj ht).trans (Nat.le_succ _)⟩


/-- Normalized Whitney weights. Their variation is small compared with
the distance to the data and their active centers satisfy the scale bound. -/
theorem exists_weights :
    ∃ N : ℕ, ∀ B : Set V, ∃ (w : V → V → ℝ) (s : V → Finset V),
      (∀ x, (s x).card ≤ N+1) ∧ (∀ x, Face (s x) (w x)) ∧
      (∀ x ∈ B, w x = vertex x) ∧
      (∀ x, ∀ i ∈ s x, dist x i + infDist i B ≤ 2 * infDist x B) ∧
      ∀ x y i, (infDist x B + infDist y B + dist x y) * |w x i - w y i| ≤ 26 * dist x y := by
  classical
  obtain ⟨N,hN⟩ := packing V
  refine ⟨N,fun B => ?_⟩
  obtain ⟨S,hsep,hcov⟩ := net B
  let A (x : V) := {i | weight B S x i ≠ 0}
  have hnear (x : V) (i : V) (hi : i ∈ A x) :
      dist x i + infDist i B ≤ 2 * infDist x B := by
    have h := (weight_active hi).2
    linarith [infDist_le_infDist_add_dist (x := i) (y := x) (s := B),
      dist_comm i x,dist_nonneg (x := i) (y := x)]
  have hA (x : V) : (A x).Finite ∧ (A x).ncard ≤ N+1 := by
    refine hN x _ _ (infDist_nonneg (x := x) (s := B)) ?_ ?_
    · intro i hi
      linarith [hnear x i hi, (weight_active hi).2,
        dist_nonneg (x := x) (y := i),dist_comm x i]
    · intro i hi j hj hne
      have hi' := weight_active hi
      have hj' := weight_active hj
      linarith [hsep hi'.1 hj'.1 hne,hi'.2,hj'.2,infDist_nonneg (x := i) (s := B),
        infDist_nonneg (x := j) (s := B),
        infDist_le_infDist_add_dist (x := x) (y := i) (s := B),
        infDist_le_infDist_add_dist (x := x) (y := j) (s := B)]
  let s (x : V) := (hA x).1.toFinset
  have hs (x i : V) : i ∈ s x ↔ i ∈ A x := (hA x).1.mem_toFinset
  have hf (x : V) : Face (s x) (weight B S x) := by
    obtain ⟨i,hi,h⟩ := hcov x
    exact ⟨weight_bound B S x,⟨i,weight_peak hi h⟩,
      fun j hj => not_ne_iff.mp (fun h' => hj ((hs x j).mpr h'))⟩
  refine ⟨weight B S,s,?_,hf,?_,fun x i hi => hnear x i ((hs x i).mp hi),weight_dist B S⟩
  · intro x
    unfold s
    rw [← ncard_eq_toFinset_card (A x) (hA x).1]
    exact (hA x).2
  intro x hx
  have hx' (i : V) (hi : i ∈ s x) : i = x := by
    have h := hnear x i ((hs x i).mp hi)
    rw [infDist_zero_of_mem hx] at h
    exact (dist_le_zero.mp (by linarith [infDist_nonneg (x := i) (s := B)] :
      dist x i ≤ 0)).symm
  obtain ⟨i,hi⟩ := (hf x).peak
  have he := hx' i ((hf x).peak_mem hi)
  subst i
  funext j
  by_cases hj : j = x
  · simp [hj,hi,vertex]
  · rw [(hf x).vanish j (fun h => hj (hx' j h))]
    simp [vertex,hj]

end LeanGeometry.QValued.Whitney
