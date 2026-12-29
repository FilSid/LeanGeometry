module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! # Total boundedness from finitely many localizations

Finitely many totally bounded coordinate images give a finite approximation
in any metric whose distance is controlled by the sum of the coordinate
distances. The coordinate spaces and the space being approximated may be
incomplete.
-/

public section

namespace LeanGeometry

open Set Metric

private theorem totallyBounded_image_pi
    {α ι : Type*} [Fintype ι] {F : ι → Type*} [∀ i, PseudoMetricSpace (F i)]
    {s : Set α} {f : ∀ i, α → F i} (hf : ∀ i, TotallyBounded (f i '' s)) :
    TotallyBounded ((fun a i ↦ f i a) '' s) := by
  classical
  refine Metric.totallyBounded_iff.2 fun ε hε ↦ ?_
  choose t hfin hcover using fun i ↦ Metric.totallyBounded_iff.1 (hf i) ε hε
  refine ⟨Set.pi univ t, Set.Finite.pi hfin, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  have hcenters (i : ι) : ∃ b ∈ t i, dist (f i a) b < ε := by
    obtain ⟨b, hb, hdist⟩ := Set.mem_iUnion₂.1 (hcover i ⟨a, ha, rfl⟩)
    exact ⟨b, hb, Metric.mem_ball.1 hdist⟩
  choose b hb hdist using hcenters
  exact Set.mem_iUnion₂.2 ⟨b, fun i _ ↦ hb i, (dist_pi_lt_iff hε).2 hdist⟩

/-- The image of a set is totally bounded if distances in that image are bounded by
a constant times the sum of distances in finitely many totally bounded images. -/
theorem totallyBounded_image_of_dist_le_sum
    {α ι H : Type*} [Fintype ι] [PseudoMetricSpace H]
    {F : ι → Type*} [∀ i, PseudoMetricSpace (F i)]
    {s : Set α} {g : α → H} {f : ∀ i, α → F i}
    (hf : ∀ i, TotallyBounded (f i '' s)) {C : ℝ}
    (hbound : ∀ a ∈ s, ∀ b ∈ s, dist (g a) (g b) ≤ C * ∑ i, dist (f i a) (f i b)) :
    TotallyBounded (g '' s) := by
  classical
  let u (a : α) (i : ι) : F i := f i a
  have hu : TotallyBounded (u '' s) := totallyBounded_image_pi hf
  refine Metric.totallyBounded_iff.2 fun ε hε ↦ ?_
  let L : ℝ := |C| * (Fintype.card ι : ℝ) + 1
  have hL : 0 < L := add_pos_of_nonneg_of_pos (by positivity) zero_lt_one
  obtain ⟨t, ht, hfin, hcover⟩ := Metric.finite_approx_of_totallyBounded hu (ε / L) (div_pos hε hL)
  let : Finite t := hfin.to_subtype
  let a (x : t) : α := (ht x.2).choose
  have ha (x : t) : a x ∈ s ∧ u (a x) = x := (ht x.2).choose_spec
  refine ⟨Set.range (g ∘ a), Set.finite_range _, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hcover ⟨x, hx, rfl⟩)
  let j : t := ⟨y, hy⟩
  refine Set.mem_iUnion₂.2 ⟨g (a j), ⟨j, rfl⟩, ?_⟩
  have hxy' : dist (u x) (u (a j)) < ε / L := by
    rw [(ha j).2]
    exact hxy
  show dist (g x) (g (a j)) < ε
  calc
    _ ≤ C * ∑ i, dist (f i x) (f i (a j)) := hbound x hx (a j) (ha j).1
    _ ≤ |C| * ∑ i, dist (f i x) (f i (a j)) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
    _ ≤ |C| * ∑ _ : ι, dist (u x) (u (a j)) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ dist_le_pi_dist (u x) (u (a j)) i) (abs_nonneg C)
    _ = (|C| * (Fintype.card ι : ℝ)) * dist (u x) (u (a j)) := by
      simp [nsmul_eq_mul, mul_assoc]
    _ ≤ L * dist (u x) (u (a j)) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hxy' hL
    _ = ε := by rw [mul_comm, div_mul_cancel₀ _ hL.ne']

/-- The same localization criterion with a bound on squared distances by the sum of
the squared coordinate distances. -/
theorem totallyBounded_image_of_sq_dist_le_sum
    {α ι H : Type*} [Fintype ι] [PseudoMetricSpace H]
    {F : ι → Type*} [∀ i, PseudoMetricSpace (F i)]
    {s : Set α} {g : α → H} {f : ∀ i, α → F i}
    (hf : ∀ i, TotallyBounded (f i '' s)) {C : ℝ}
    (hbound : ∀ a ∈ s, ∀ b ∈ s, dist (g a) (g b) ^ 2 ≤ C * ∑ i, dist (f i a) (f i b) ^ 2) :
    TotallyBounded (g '' s) := by
  refine totallyBounded_image_of_dist_le_sum hf (C := √|C|) fun a ha b hb ↦ ?_
  have hnonneg : 0 ≤ √|C| * ∑ i, dist (f i a) (f i b) :=
    mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
  apply (sq_le_sq₀ dist_nonneg hnonneg).1
  calc
    _ ≤ C * ∑ i, dist (f i a) (f i b) ^ 2 := hbound a ha b hb
    _ ≤ |C| * ∑ i, dist (f i a) (f i b) ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ ≤ |C| * (∑ i, dist (f i a) (f i b)) ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ dist_nonneg)
        (abs_nonneg C)
    _ = _ := by rw [mul_pow, Real.sq_sqrt (abs_nonneg C)]

end LeanGeometry
