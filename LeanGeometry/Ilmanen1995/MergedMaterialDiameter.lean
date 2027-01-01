module

public import LeanGeometry.Ilmanen1995.MergedProjection
import LeanGeometry.Ilmanen1995.MaterialPathDiameter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Material sizes of the merged disks

Ilmanen (1995), p. 24. Apply the speed estimate only outside the original
disks, charging the diameter of a material ball once to its assigned disk.
No count bound or separation of ambient sheets is needed. A buffer around
the chosen compact set suffices to use the entire disks meeting that set.
-/

namespace LeanGeometry.Ilmanen1995.HasMergedProjectionDisks

open Function Metric Set TopologicalSpace
open scoped Classical ContDiff Manifold

local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : EmbeddedShrinkerChartAtlas E} {ι α : Type} {V : Opens A.manifold}
    {F : A.manifold → E} {T : ι → Opens A.manifold} {s : ι → ℝ} {c : ι → E}
    {ρ η : ℝ} {H : unitInterval × V → A.manifold}
    [Fintype α] {P : α → Opens A.manifold} {d : α → ℝ} {τ : ι → α}

public theorem subset_of_meets (h : HasMergedProjectionDisks A V T H P d τ η)
    {K : Set E} (hV : A.immersion ⁻¹' thickening (2 * η) K ⊆ V)
    (hclose : ∀ x ∈ V, dist (F x) (A.immersion x) < η)
    (j : α) (hj : ∃ y ∈ P j, y ∈ V ∧ F y ∈ K) : P j ≤ V := by
  obtain ⟨_, _, hc, _⟩ := h.cover
  obtain ⟨y, hy, hyv, hk⟩ := hj
  have hd := (Finset.single_le_sum (f := d) (fun i _ ↦ (hc.pos i).le)
    (Finset.mem_univ j)).trans_lt hc.total
  intro z hz
  apply hV
  refine mem_thickening_iff.mpr ⟨F y, hk, ?_⟩
  linarith only [hd, hc.diameter j z hz y hy, hclose y hyv,
    dist_triangle (A.immersion z) (A.immersion y) (F y), dist_comm (F y) (A.immersion y)]

variable [Fintype ι] [DecidableEq α]

/-- The path within a new disk meets only the old disks assigned to it. -/
public theorem material_diameter (h : HasMergedProjectionDisks A V T H P d τ η)
    (hρ : ρ ∈ Ioc (0 : ℝ) (1 / 2)) (hF : ContMDiffOn IP 𝓘(ℝ, E) ∞ F V)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, ∀ y ∈ T i, F y ∈ ball (c i) (s i))
    (hv : ∀ γ : ℝ → A.manifold, ∀ u, ContMDiffAt IR IP ∞ γ u → γ u ∈ V →
      (∀ i, γ u ∉ T i) → ‖deriv (F ∘ γ) u - deriv (A.immersion ∘ γ) u‖ ≤
        2 * ρ * ‖deriv (A.immersion ∘ γ) u‖)
    (j : α) (hj : P j ≤ V) (x) (hx : x ∈ P j) (y) (hy : y ∈ P j) :
    dist (F x) (F y) ≤ 2 * d j + ∑ i with τ i = j, 2 * s i := by
  obtain ⟨_, _, hc, _⟩ := h.cover
  obtain ⟨γ, h0, h1, hγ⟩ := hc.path j x hx y hy
  have hsub : MapsTo γ (Icc 0 1) V := fun u hu ↦ hj (hγ u hu).1
  have hcont : ContinuousOn (F ∘ γ) (Icc 0 1) :=
    hF.continuousOn.comp (fun u hu ↦ (hγ u hu).2.1.continuousAt.continuousWithinAt) hsub
  rw [← h0, ← h1]
  refine dist_le_of_material_path_velocity (c := c) hρ.2 (hc.pos j).le hcont
    (fun i _ ↦ (hs i).le) (fun u hu ↦ (hγ u (Ioo_subset_Icc_self hu)).2.2) ?_
  intro u hu hout
  have hu' := Ioo_subset_Icc_self hu
  have hgu := (hγ u hu').2.1
  have hf := (hF.contMDiffAt (V.isOpen.mem_nhds (hsub hu'))).comp u hgu
  refine ⟨(contMDiffAt_iff_contDiffAt.mp hf).differentiableAt (by decide), ?_⟩
  refine (hv γ u hgu (hsub hu') ?_).trans
    (mul_le_mul_of_nonneg_left (hγ u hu').2.2 (mul_nonneg zero_le_two hρ.1.le))
  intro i hi
  have he : τ i = j := by
    by_contra hne
    exact Set.disjoint_left.mp (hc.disjoint hne) (h.sub i hi) (hγ u hu').1
  exact hout i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩) (ball_subset_closedBall (ht i _ hi))

/-- The total diameter is controlled even if a disk meets the same exceptional
ball on arbitrarily many intervals. Only complete disks need an image bound. -/
public theorem material_balls (h : HasMergedProjectionDisks A V T H P d τ η)
    (hρ : ρ ∈ Ioc (0 : ℝ) (1 / 2)) (hF : ContMDiffOn IP 𝓘(ℝ, E) ∞ F V)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, ∀ y ∈ T i, F y ∈ ball (c i) (s i))
    (hv : ∀ γ : ℝ → A.manifold, ∀ u, ContMDiffAt IR IP ∞ γ u → γ u ∈ V →
      (∀ i, γ u ∉ T i) → ‖deriv (F ∘ γ) u - deriv (A.immersion ∘ γ) u‖ ≤
        2 * ρ * ‖deriv (A.immersion ∘ γ) u‖) :
    ∃ (w : α → E) (r : α → ℝ), (∀ j, 0 < r j) ∧
      (∑ j, 2 * r j) < 6 * η + 2 * (∑ i, 2 * s i) ∧
      ∀ j, P j ≤ V → ∀ x ∈ P j, F x ∈ ball (w j) (r j) := by
  obtain ⟨_, a, hc, _⟩ := h.cover
  let y (j : α) := (a j).symm 0
  have hy (j) : y j ∈ P j := by
    change y j ∈ (P j : Set A.manifold)
    rw [← hc.source j]
    apply (a j).map_target
    rw [hc.target]
    exact mem_ball_self (by norm_num)
  refine ⟨fun j ↦ F (y j), fun j ↦ 3 * d j + ∑ i with τ i = j, 2 * s i, ?_, ?_, ?_⟩
  · intro j
    exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (hc.pos j))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg zero_le_two (hs i).le)
  · rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_fiberwise Finset.univ τ (fun i ↦ 2 * s i)]
    linarith only [hc.total]
  · intro j hj x hx
    exact mem_ball.mpr ((h.material_diameter hρ hF hs ht hv j hj x hx _ (hy j)).trans_lt
      (add_lt_add_left (by linarith only [hc.pos j]) _))

end LeanGeometry.Ilmanen1995.HasMergedProjectionDisks
