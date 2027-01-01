module

import LeanGeometry.Ilmanen1995.AmbientSeamBudget
import LeanGeometry.Ilmanen1995.AtlasGenusKappaDiskGraphs
import Mathlib.Util.AssertNoSorry

/-! # One flattened seam list for chart excision and ambient sphere avoidance -/

open LeanGeometry.Ilmanen1995 Set Metric
open scoped ContDiff

local notation "E2" => EuclideanSpace ℝ (Fin 2)

open Classical in
example {Y E : Type*} [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (e : Fin m → OpenPartialHomeomorph Y E2) (K : Fin m → Set E2)
    (hK : ∀ j, IsCompact (K j) ∧ K j ⊆ (e j).target)
    (G : Y → E) (hG : ∀ j, ContDiffOn ℝ ∞ (G ∘ (e j).symm) (e j).target)
    {L D C r η : ℝ} (hL : 2 ≤ L) (hD : 1 ≤ D) (hC : 0 < C) (hr : 0 < r) (hη : 0 < η)
    (n : Fin m → ℕ) (a : ∀ j, Fin (n j) → E2)
    (hsep : ∀ j (α β : Fin (n j)), α ≠ β → r / 4 ≤ dist (a j α) (a j β))
    (hDist : ∀ j j' (w : E2), w ∈ K j → ∃ w' : E2, ∀ z ∈ K j',
      (e j').symm z ∈ (e j).symm '' closedBall w (4 * r) → dist z w' < 4 * D * r) :
    ∃ b : ℝ, 0 < b ∧ ∀ κ ∈ Ioc 0 (multiChartKappaBound m L D C), C * κ * r ≤ b →
      ∀ B : ∀ j, Fin (n j) → List (E2 × ℝ),
        (∀ j α, ∀ p ∈ B j α, 0 ≤ p.2 ∧ closedBall p.1 p.2 ⊆ K j ∧
          closedBall p.1 p.2 ⊆ ball (a j α) (12 * D * r)) →
        (∀ j α, ((B j α).map Prod.snd).sum ≤ C * κ * r) →
        ∃ balls : List (Fin m × E2 × ℝ),
          (∀ p, p ∈ balls ↔ ∃ j α, p.1 = j ∧ p.2 ∈ B j α) ∧
          (∀ j, ∀ w ∈ K j,
            (∑ i ∈ Finset.univ.filter (fun i : Fin balls.length ↦
              (((e balls[i].1).symm '' closedBall balls[i].2.1 balls[i].2.2) ∩
                ((e j).symm '' closedBall w (4 * r))).Nonempty),
              balls[i].2.2) < (4 * r) / (1000 * L ^ (m + 1))) ∧
          ∃ (t : Finset ℕ) (c : ℕ → E) (s : ℕ → ℝ),
            (∀ i ∈ t, 0 ≤ s i) ∧ (∑ i ∈ t, 2 * s i < η) ∧
            G '' (⋃ p ∈ balls, (e p.1).symm '' closedBall p.2.1 p.2.2) ⊆
              ⋃ i ∈ t, closedBall (c i) (s i) := by
  obtain ⟨b, hb, hbudget⟩ := exists_ambient_seam_budget e K hK G hG n hη
  refine ⟨b, hb, ?_⟩
  intro κ hκ hsmall B hB hsum
  obtain ⟨balls, hballs_mem, _, hwin⟩ := local_window_seam_budget_of_multiChart_patches
    e K hL hD hC hr hκ n a hsep B hB hsum hDist
  obtain ⟨t, c, s, hs, hdiam, hcover⟩ := hbudget B
    (fun j α p hp ↦ ⟨(hB j α p hp).1, (hB j α p hp).2.1⟩)
    (fun j α ↦ (hsum j α).trans hsmall)
  refine ⟨balls, hballs_mem, hwin, t, c, s, hs, hdiam, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.mp hy
  obtain ⟨j, α, rfl, hp'⟩ := (hballs_mem p).mp hp
  exact hcover _ α p.2 hp' ⟨y, hyp, rfl⟩

assert_no_sorry LeanGeometry.Ilmanen1995.exists_ambient_seam_budget
