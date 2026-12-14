module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Finite planar ball covers of compact projected seams -/

namespace LeanGeometry.Ilmanen1995

open Function Metric Set
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two balls whose center distance is at most the sum of their
nonnegative radii fit in one ball of exactly that radius. The
center lies on the segment, and the same center works for open
and closed balls. -/
public theorem exists_ball_merge_of_dist_le_add (x y : E) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hD : dist x y ≤ r+s) :
    ∃ z : E, r + dist x z ≤ r+s ∧ s + dist y z ≤ r+s := by
  by_cases hzero : r+s = 0
  · have hy : y = x := dist_eq_zero.mp
      (le_antisymm (by simpa only [dist_comm y x, hzero] using hD) dist_nonneg)
    subst y
    exact ⟨x, by simp [hs], by simp [hr]⟩
  have hTotal : 0 < r+s := lt_of_le_of_ne (add_nonneg hr hs) (fun h ↦ hzero h.symm)
  let t := s/(r+s)
  let z := x + t • (y-x)
  have ht₀ : 0 ≤ t := div_nonneg hs hTotal.le
  have ht₁ : t ≤ 1 := (div_le_one hTotal).mpr (by linarith)
  have hts : t * (r+s) = s := div_mul_cancel₀ s hzero
  have htr : (1-t) * (r+s) = r := by rw [sub_mul, one_mul, hts]; linarith
  have hzX : z-x = t • (y-x) := by
    dsimp only [z]
    abel
  have hzY : z-y = (1-t) • (x-y) := by
    dsimp only [z]
    rw [sub_smul, one_smul, ← neg_sub y x, smul_neg]
    abel
  have hxz : dist x z ≤ s := by
    rw [dist_comm x z, dist_eq_norm, hzX, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht₀,
      ← dist_eq_norm, dist_comm y x, ← hts]
    exact mul_le_mul_of_nonneg_left hD ht₀
  have hyz : dist y z ≤ r := by
    rw [dist_comm y z, dist_eq_norm, hzY, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht₁), ← dist_eq_norm, ← htr]
    exact mul_le_mul_of_nonneg_left hD (sub_nonneg.mpr ht₁)
  exact ⟨z,by linarith,by linarith⟩

/-- Intersecting closed balls can be replaced by a single closed ball of
radius equal to their sum. -/
public theorem exists_closedBall_merge_of_not_disjoint (x y : E) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h : ¬ Disjoint (closedBall x r) (closedBall y s)) :
    ∃ z : E, closedBall x r ∪ closedBall y s ⊆ closedBall z (r+s) := by
  obtain ⟨w,hwx,hwy⟩ := not_disjoint_iff_nonempty_inter.mp h
  have hD : dist x y ≤ r+s := (dist_triangle x w y).trans
    (add_le_add (by simpa only [dist_comm x w] using (mem_closedBall.mp hwx)) (mem_closedBall.mp hwy))
  obtain ⟨z,hxz,hyz⟩ := exists_ball_merge_of_dist_le_add x y hr hs hD
  exact ⟨z, union_subset (closedBall_subset_closedBall' hxz) (closedBall_subset_closedBall' hyz)⟩

variable {ι : Type*}

/-- A finite family of nonnegative-radius closed balls admits a covering
by pairwise disjoint closed balls. The number of indices cannot
increase and the sum of radii is unchanged. -/
public theorem exists_pairwise_disjoint_closedBall_cover_sum_radii
    (s : Finset ι) (c : ι → E) (r : ι → ℝ) (hR : ∀ i ∈ s, 0 ≤ r i) :
    ∃ (t : Finset ι) (c' : ι → E) (r' : ι → ℝ), t ⊆ s ∧
      (∀ i ∈ t, 0 ≤ r' i) ∧
      (∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (closedBall (c' i) (r' i)) (closedBall (c' j) (r' j))) ∧
      (⋃ i ∈ s, closedBall (c i) (r i)) ⊆ ⋃ j ∈ t, closedBall (c' j) (r' j) ∧
      (∑ j ∈ t, r' j) = ∑ i ∈ s, r i := by
  classical
  induction s using Finset.strongInductionOn generalizing c r with
  | _ s ih =>
    by_cases hD : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
        Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))
    · exact ⟨s,c,r,Subset.rfl,hR,hD,Subset.rfl,rfl⟩
    · push Not at hD
      obtain ⟨i,hi,j,hj,hij,hOverlap⟩ := hD
      obtain ⟨z,hz⟩ := exists_closedBall_merge_of_not_disjoint (c i) (c j)
        (hR i hi) (hR j hj) hOverlap
      let s₁ := s.erase j
      let c₁ := Function.update c i z
      let r₁ := Function.update r i (r i+r j)
      have hi₁ : i ∈ s₁ := Finset.mem_erase.mpr ⟨hij,hi⟩
      have hr₁ (k : ι) (hk : k ∈ s₁) : 0 ≤ r₁ k := by
        by_cases he : k = i
        · subst k
          simpa only [r₁, Function.update_self] using add_nonneg (hR i hi) (hR j hj)
        · simpa only [r₁, Function.update_of_ne he] using hR k (Finset.mem_of_mem_erase hk)
      have hCovers : (⋃ k ∈ s, closedBall (c k) (r k)) ⊆ ⋃ k ∈ s₁, closedBall (c₁ k) (r₁ k) := by
        intro w hw
        obtain ⟨k,hk,hwk⟩ := mem_iUnion₂.mp hw
        by_cases hki : k = i
        · subst k
          exact mem_iUnion₂.mpr ⟨i,hi₁,by
            simpa only [c₁,r₁, Function.update_self] using hz (Or.inl hwk)⟩
        · by_cases hkj : k = j
          · subst k
            exact mem_iUnion₂.mpr ⟨i,hi₁,by
              simpa only [c₁,r₁, Function.update_self] using hz (Or.inr hwk)⟩
          · exact mem_iUnion₂.mpr ⟨k,Finset.mem_erase.mpr ⟨hkj,hk⟩,by
              simpa only [c₁,r₁,Function.update_of_ne hki] using hwk⟩
      have hSum : (∑ k ∈ s₁, r₁ k) = ∑ k ∈ s, r k := by
        calc
          _ = (∑ k ∈ s₁.erase i, r₁ k) + r₁ i := (Finset.sum_erase_add s₁ r₁ hi₁).symm
          _ = (∑ k ∈ s₁.erase i, r k) + (r i + r j) := by
            rw [show r₁ i = r i + r j from Function.update_self i _ _]
            congr 1
            exact Finset.sum_congr rfl fun k hk ↦ Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _
          _ = ((∑ k ∈ s₁.erase i, r k) + r i) + r j := (add_assoc _ _ _).symm
          _ = _ := by rw [Finset.sum_erase_add s₁ r hi₁, Finset.sum_erase_add s r hj]
      obtain ⟨t,c₂,r₂,hSub,hR₂,hDisj,hC,hS⟩ := ih s₁ (Finset.erase_ssubset hj) c₁ r₁ hr₁
      exact ⟨t,c₂,r₂,hSub.trans (Finset.erase_subset _ _),hR₂,hDisj,hCovers.trans hC,hS.trans hSum⟩

variable {X : Type*} [MetricSpace X]

omit [NormedSpace ℝ E] in
/-- A compact projected piece is contained in a closed ball of radius
its projected diameter. There is no connectedness requirement and the
empty piece is allowed. -/
public theorem exists_closedBall_enclosing_compact_projection
    (p : X → E) (hp : Continuous p) {K : Set X} (hK : IsCompact K) :
    ∃ c : E, p '' K ⊆ closedBall c (Metric.diam (p '' K)) := by
  rcases (p '' K).eq_empty_or_nonempty with hEmpty | ⟨c,hc⟩
  · exact ⟨0,by simp [hEmpty]⟩
  · exact ⟨c,fun _ hx ↦ mem_closedBall.mpr
      (Metric.dist_le_diam_of_mem (hK.image hp).isBounded hx hc)⟩

/-- Finite compact projected pieces admit pairwise disjoint covering
balls with total radius exactly their sum of projected diameters. -/
public theorem exists_pairwise_disjoint_closedBall_cover_projected_pieces
    (p : X → E) (hp : Continuous p) (s : Finset ι) (K : ι → Set X)
    (hK : ∀ i, IsCompact (K i)) :
    ∃ (t : Finset ι) (c : ι → E) (r : ι → ℝ), t ⊆ s ∧ (∀ i ∈ t, 0 ≤ r i) ∧
      (∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))) ∧
      (⋃ i ∈ s, p '' K i) ⊆ ⋃ j ∈ t, closedBall (c j) (r j) ∧
      (∑ j ∈ t, r j) = ∑ i ∈ s, Metric.diam (p '' K i) := by
  choose c hC using fun i ↦ exists_closedBall_enclosing_compact_projection p hp (hK i)
  obtain ⟨t,c',r',ht,hr,hD,hCover,hSum⟩ := exists_pairwise_disjoint_closedBall_cover_sum_radii
    s c (fun i ↦ Metric.diam (p '' K i)) (fun _ _ ↦ Metric.diam_nonneg)
  refine ⟨t,c',r',ht,hr,hD,?_,hSum⟩
  exact (iUnion₂_mono fun i _ ↦ hC i).trans hCover

/-- For a contraction, the total radii of the covering balls are bounded
by the original ambient sum of seam diameters. -/
public theorem exists_pairwise_disjoint_closedBall_cover_projected_pieces_le_diam
    (p : X → E) (hp : LipschitzWith 1 p) (s : Finset ι) (K : ι → Set X)
    (hK : ∀ i, IsCompact (K i)) :
    ∃ (t : Finset ι) (c : ι → E) (r : ι → ℝ), t ⊆ s ∧ (∀ i ∈ t, 0 ≤ r i) ∧
      (∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))) ∧
      (⋃ i ∈ s, p '' K i) ⊆ ⋃ j ∈ t, closedBall (c j) (r j) ∧
      (∑ j ∈ t, r j) ≤ ∑ i ∈ s, Metric.diam (K i) := by
  obtain ⟨t,c,r,ht,hr,hD,hC,hSum⟩ :=
    exists_pairwise_disjoint_closedBall_cover_projected_pieces p hp.continuous s K hK
  refine ⟨t,c,r,ht,hr,hD,hC,?_⟩
  rw [hSum]
  exact Finset.sum_le_sum fun i _ ↦ by simpa using hp.diam_image_le (K i) (hK i).isBounded

/-- The actual orthogonal projections of finitely many compact seams are
covered by pairwise disjoint balls in the target plane. Their total radii
are bounded by the sum of ambient seam diameters. -/
public theorem exists_pairwise_disjoint_closedBall_cover_orthogonalProjection
    {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    (L : Submodule ℝ A) [L.HasOrthogonalProjection]
    (s : Finset ι) (K : ι → Set A) (hK : ∀ i, IsCompact (K i)) :
    ∃ (t : Finset ι) (c : ι → L) (r : ι → ℝ), t ⊆ s ∧ (∀ i ∈ t, 0 ≤ r i) ∧
      (∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))) ∧
      (⋃ i ∈ s, L.orthogonalProjectionOnto '' K i) ⊆ ⋃ j ∈ t, closedBall (c j) (r j) ∧
      (∑ j ∈ t, r j) ≤ ∑ i ∈ s, Metric.diam (K i) :=
  exists_pairwise_disjoint_closedBall_cover_projected_pieces_le_diam L.orthogonalProjectionOnto
    L.lipschitzWith_orthogonalProjectionOnto s K hK

open MeasureTheory in
/-- The diameter of a parametrized compact seam is bounded by its
actual integrated speed. -/
public theorem diam_image_Icc_le_intervalIntegral_norm_deriv
    (γ : ℝ → E) {a b : ℝ} (hab : a ≤ b)
    (hC : ContinuousOn γ (Icc a b)) (hD : DifferentiableOn ℝ γ (Ioo a b))
    (hI : IntervalIntegrable (fun t ↦ ‖deriv γ t‖) volume a b) :
    Metric.diam (γ '' Icc a b) ≤ ∫ t in a..b, ‖deriv γ t‖ := by
  have hDisp (u v : ℝ) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
      dist (γ v) (γ u) ≤ ∫ t in a..b, ‖deriv γ t‖ := by
    rw [dist_eq_norm]
    have hSub : uIcc u v ⊆ uIcc a b := by
      rw [uIcc_of_le huv, uIcc_of_le hab]
      exact Icc_subset_Icc hu.1 hv.2
    exact (norm_sub_le_integral_of_norm_deriv_le_of_le huv (hC.mono (Icc_subset_Icc hu.1 hv.2))
      (hD.mono (Ioo_subset_Ioo hu.1 hv.2)) (ae_of_all _ fun _ _ ↦ le_rfl)
      (hI.mono_set hSub)).trans
      (intervalIntegral.integral_mono_interval hu.1 huv hv.2 (ae_of_all _ fun _ ↦ norm_nonneg _) hI)
  refine Metric.diam_le_of_forall_dist_le (intervalIntegral.integral_nonneg_of_forall hab fun _ ↦ norm_nonneg _) ?_
  rintro x ⟨u,hu,rfl⟩ y ⟨v,hv,rfl⟩
  rcases le_total u v with huv | hvu
  · rw [dist_comm]
    exact hDisp u v hu hv huv
  · exact hDisp v u hv hu hvu

open MeasureTheory in
/-- For seams given by actual regular parametrizations, the enclosing
balls in an orthogonal projection obey the sum of the integrated
ambient speeds. -/
public theorem exists_pairwise_disjoint_closedBall_cover_orthogonalProjection_seams
    {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    (L : Submodule ℝ A) [L.HasOrthogonalProjection]
    (s : Finset ι) (γ : ι → ℝ → A) (a b : ι → ℝ)
    (hab : ∀ i, a i ≤ b i) (hC : ∀ i, ContinuousOn (γ i) (Icc (a i) (b i)))
    (hD : ∀ i, DifferentiableOn ℝ (γ i) (Ioo (a i) (b i)))
    (hI : ∀ i, IntervalIntegrable (fun t ↦ ‖deriv (γ i) t‖) volume (a i) (b i)) :
    ∃ (t : Finset ι) (c : ι → L) (r : ι → ℝ), t ⊆ s ∧ (∀ i ∈ t, 0 ≤ r i) ∧
      (∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))) ∧
      (⋃ i ∈ s, L.orthogonalProjectionOnto '' (γ i '' Icc (a i) (b i))) ⊆
        ⋃ j ∈ t, closedBall (c j) (r j) ∧
      (∑ j ∈ t, r j) ≤ ∑ i ∈ s, ∫ z in a i..b i, ‖deriv (γ i) z‖ := by
  obtain ⟨t,c,r,ht,hr,hDisj,hCover,hSum⟩ :=
    exists_pairwise_disjoint_closedBall_cover_orthogonalProjection L s (fun i ↦ γ i '' Icc (a i) (b i))
      (fun i ↦ isCompact_Icc.image_of_continuousOn (hC i))
  exact ⟨t,c,r,ht,hr,hDisj,hCover,hSum.trans
    (Finset.sum_le_sum fun i _ ↦ diam_image_Icc_le_intervalIntegral_norm_deriv
      (γ i) (hab i) (hC i) (hD i) (hI i))⟩

end LeanGeometry.Ilmanen1995
