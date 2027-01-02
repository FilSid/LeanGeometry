module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Positivity

/-! # From patch seam lists to a small ambient ball cover

Ilmanen (1995), §4, pp. 24–25. For fixed compact chart regions and patch
counts we choose a single per-patch radius budget before seeing the lists.
Each list entry has its own index, including repeated balls.
-/

namespace LeanGeometry.Ilmanen1995

open Set Metric
open scoped ContDiff

local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {Y E : Type*} [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem exists_chart_ball_bound {U K : Set E2} (hU : IsOpen U)
    (hK : IsCompact K) (hsub : K ⊆ U) {f : E2 → E} (hf : ContDiffOn ℝ ∞ f U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z r, 0 ≤ r → closedBall z r ⊆ K →
      MapsTo f (closedBall z r) (closedBall (f z) (C * r)) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen hU (by simp)).mono hsub)
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro z r hr hB w hw
  have hdiff (x) (hx : x ∈ closedBall z r) : DifferentiableAt ℝ f x :=
    (hf.contDiffAt (hU.mem_nhds (hsub (hB hx)))).differentiableAt (by simp)
  have h := (convex_closedBall z r).norm_image_sub_le_of_norm_fderiv_le hdiff
    (fun x hx ↦ (hC x (hB hx)).trans (le_max_left C 0)) (mem_closedBall_self hr) hw
  rw [mem_closedBall, dist_eq_norm] at hw ⊢
  exact h.trans (mul_le_mul_of_nonneg_left hw (le_max_right _ _))

private theorem sum_snd_get (l : List (E2 × ℝ)) :
    ∑ i : Fin l.length, (l.get i).2 = (l.map Prod.snd).sum := by
  have h := List.map_ofFn (f := l.get) (g := Prod.snd)
  rw [List.ofFn_get] at h
  rw [h, List.sum_ofFn]
  rfl

/-- The chart images of all closed seam balls admit an ambient cover with
total diameter less than `η`. Only the number of patches, compact chart
regions, and map are needed to fix the per-patch budget. -/
public theorem exists_ambient_seam_budget {m : ℕ}
    (e : Fin m → OpenPartialHomeomorph Y E2) (K : Fin m → Set E2)
    (hK : ∀ j, IsCompact (K j) ∧ K j ⊆ (e j).target)
    (G : Y → E) (hG : ∀ j, ContDiffOn ℝ ∞ (G ∘ (e j).symm) (e j).target)
    (n : Fin m → ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ b : ℝ, 0 < b ∧ ∀ B : ∀ j, Fin (n j) → List (E2 × ℝ),
      (∀ j α, ∀ p ∈ B j α, 0 ≤ p.2 ∧ closedBall p.1 p.2 ⊆ K j) →
      (∀ j α, ((B j α).map Prod.snd).sum ≤ b) →
      ∃ (t : Finset ℕ) (c : ℕ → E) (s : ℕ → ℝ),
        (∀ i ∈ t, 0 ≤ s i) ∧ (∑ i ∈ t, 2 * s i < η) ∧
        ∀ j α, ∀ p ∈ B j α, G '' ((e j).symm '' closedBall p.1 p.2) ⊆
          ⋃ i ∈ t, closedBall (c i) (s i) := by
  choose C hC hball using fun j ↦ exists_chart_ball_bound (e j).open_target
    (hK j).1 (hK j).2 (hG j)
  let Patch := Σ j, Fin (n j)
  let D := ∑ p : Patch, 2 * C p.1
  have hD : 0 ≤ D := Finset.sum_nonneg fun p _ ↦ mul_nonneg (by norm_num) (hC p.1)
  let b := η / (D + 1)
  have hb : 0 < b := div_pos hη (by positivity)
  refine ⟨b, hb, ?_⟩
  intro B hB hsum
  let l (p : Patch) := B p.1 p.2
  let I := Σ p : Patch, Fin (l p).length
  let u : I ↪ ℕ := (Fintype.equivFin I).toEmbedding.trans Fin.valEmbedding
  let entry (i : I) := (l i.1).get i.2
  let center (i : I) := G ((e i.1.1).symm (entry i).1)
  let rad (i : I) := C i.1.1 * (entry i).2
  let c := Function.extend u center (fun _ ↦ 0)
  let s := Function.extend u rad (fun _ ↦ 0)
  have hc (i : I) : c (u i) = center i := u.injective.extend_apply _ _ _
  have hs (i : I) : s (u i) = rad i := u.injective.extend_apply _ _ _
  refine ⟨Finset.univ.map u, c, s, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hk
    rw [hs]
    exact mul_nonneg (hC _) (hB i.1.1 i.1.2 _ ((l i.1).get_mem i.2)).1
  · rw [Finset.sum_map]
    simp only [hs]
    rw [Fintype.sum_sigma]
    calc
      _ ≤ D * b := by
        unfold D
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun p _ ↦ ?_
        change ∑ i : Fin (l p).length, 2 * (C p.1 * ((l p).get i).2) ≤ 2 * C p.1 * b
        simp only [← mul_assoc, ← Finset.mul_sum, sum_snd_get]
        exact mul_le_mul_of_nonneg_left (hsum p.1 p.2) (mul_nonneg (by norm_num) (hC _))
      _ < (D + 1) * b := mul_lt_mul_of_pos_right (lt_add_one D) hb
      _ = η := mul_div_cancel₀ η (by positivity : D + 1 ≠ 0)
  · intro j α p hp
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hp
    let i : I := ⟨⟨j, α⟩, k⟩
    obtain ⟨hp₁, hp₂⟩ := hB j α _ ((B j α).get_mem k)
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine mem_iUnion₂.mpr ⟨u i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
    rw [hc, hs]
    exact hball j _ _ hp₁ hp₂ hx

end LeanGeometry.Ilmanen1995
