module

public import LeanGeometry.Ilmanen1995.ActiveChartDisks
public import LeanGeometry.Ilmanen1995.CompactChartSpeed
import LeanGeometry.Ilmanen1995.GlobalChartSeamBudget
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Disjoint collared disks around a family of short tracks

Ilmanen (1995), p. 24. First merge the entire family in the parameter
manifold. Use the enlarged collars to keep its union inside the model
cores. Retain paths of small speed for the later comparison with the
material map. Each disk is counted once, including repeated input balls.
-/

namespace LeanGeometry.Ilmanen1995.CollaredRegion

open Function Metric Set TopologicalSpace
open scoped Classical ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓘(ℝ, E2)

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace Plane Y]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The same bound applies to the diameter and the speed of connecting paths. -/
public structure HasShortDiskCover {ι : Type} [Fintype ι] (G : Y → E) (W : Set Y)
    (T : ι → Opens Y) (a : ι → OpenPartialHomeomorph Y ℂ) (d : ι → ℝ) (η : ℝ) : Prop where
  pos : ∀ i, 0 < d i
  total : ∑ i, d i < η
  disjoint : Pairwise (Disjoint on fun i ↦ (T i : Set Y))
  disk : ∀ i, Nonempty (Diffeomorph IP IP (T i) modelDisk ∞)
  source : ∀ i, (a i).source = T i
  target : ∀ i, (a i).target = ball 0 (9 / 4)
  cover : W ⊆ ⋃ i, (T i : Set Y)
  core : ∀ i, ∀ y ∈ T i, y ∈ W → ‖a i y‖ ≤ 1
  diameter : ∀ i, ∀ y ∈ T i, ∀ z ∈ T i, dist (G y) (G z) ≤ d i
  path : ∀ i, ∀ y ∈ T i, ∀ z ∈ T i, ∃ γ : ℝ → Y, γ 0 = y ∧ γ 1 = z ∧
    ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ T i ∧ ContMDiffAt IR IP ∞ γ u ∧ ‖deriv (G ∘ γ) u‖ ≤ d i

omit [T2Space Y] in
private theorem short_chart_path {G : Y → E} {e : OpenPartialHomeomorph Y E2}
    {c : E2} {R b H r : ℝ} (hH : 0 ≤ H) (hb : b ≤ 2 * r) (hbR : b ≤ R)
    (hv : ∀ γ : ℝ → E2, ContDiff ℝ ∞ γ → ∀ t, γ t ∈ closedBall c R →
      ContMDiffAt IR IP ∞ (e.symm ∘ γ) t ∧ ‖deriv (G ∘ (e.symm ∘ γ)) t‖ ≤ H * ‖deriv γ t‖) :
    ∀ y ∈ e.symm '' ball c b, ∀ z ∈ e.symm '' ball c b, ∃ γ : ℝ → Y, γ 0 = y ∧ γ 1 = z ∧
      ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ e.symm '' ball c b ∧ ContMDiffAt IR IP ∞ γ u ∧
        ‖deriv (G ∘ γ) u‖ ≤ 4 * H * r := by
  rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
  let l := (AffineMap.lineMap y z : ℝ → E2)
  refine ⟨e.symm ∘ l, by simp [l], by simp [l], ?_⟩
  intro u hu
  have hl : l u ∈ ball c b := (convex_ball c b).lineMap_mem hy hz hu
  obtain ⟨hs, hd⟩ := hv l (AffineMap.contDiff_lineMap y z) u
    (ball_subset_closedBall (ball_subset_ball hbR hl))
  refine ⟨mem_image_of_mem _ hl, hs, hd.trans ?_⟩
  have hu' : HasDerivAt l (z - y) u := AffineMap.hasDerivAt_lineMap
  have hdist : dist z y ≤ 4 * r := by
    linarith [dist_triangle z c y, mem_ball.mp hz, mem_ball.mp hy, dist_comm y c]
  rw [hu'.deriv, ← dist_eq_norm]
  linarith [mul_le_mul_of_nonneg_left hdist hH]

variable [IsManifold IP ∞ Y]

/-- The budget is chosen before the number of input disks. They need only
be contained in the compact chart cores. The output cover may have new
centres and use different charts. -/
public theorem exists_short_disk_cover {m : ℕ} (e : Fin m → OpenPartialHomeomorph Y E2)
    (he : ∀ j, ContMDiffOn IP I2 ∞ (e j) (e j).source)
    (he' : ∀ j, ContMDiffOn I2 IP ∞ (e j).symm (e j).target)
    (Z : Fin m → Set E2) (hZ : ∀ j, IsCompact (Z j)) (ht : ∀ j, Z j ⊆ (e j).target)
    (G : Y → E) (hG : ContMDiff IP 𝓘(ℝ, E) ∞ G) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (ι : Type) [Fintype ι] (j : ι → Fin m) (c : ι → E2) (r : ι → ℝ),
      (∀ i, 0 ≤ r i ∧ closedBall (c i) (r i) ⊆ Z (j i)) → (∑ i, r i) < δ →
      ∀ W ⊆ ⋃ i, (e (j i)).symm '' closedBall (c i) (r i),
        ∃ (α : Type) (_ : Fintype α) (T : α → Opens Y) (a : α → OpenPartialHomeomorph Y ℂ)
          (d : α → ℝ), HasShortDiskCover G W T a d η := by
  obtain ⟨R, _, hp, hmerge⟩ :=
    exists_pairwise_disjoint_globally_tiny_multiChart_closedBalls_cover e he he' Z hZ ht
  obtain ⟨H, hH, hs⟩ := exists_compact_chart_speed e he' Z hZ hp G hG
  have hH' : 0 < H := zero_lt_one.trans_le hH
  let ε := η / (4 * H)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨δ, hδ, hδ'⟩ := hmerge ε hε
  refine ⟨δ, hδ, ?_⟩
  intro ι _ j c r hvalid hr W hW
  let q := (Fintype.equivFin ι).symm
  let f (i : Fin (Fintype.card ι)) := (j (q i), c (q i), r (q i))
  let l := List.ofFn f
  have hsum : (l.map (fun x ↦ x.2.2)).sum < δ := by
    unfold l
    rw [List.map_ofFn, List.sum_ofFn]
    exact (q.sum_comp r).trans_lt hr
  have hv : ∀ b ∈ l, 0 ≤ b.2.2 ∧ closedBall b.2.1 b.2.2 ⊆ Z b.1 := by
    intro b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    exact hvalid (q i)
  obtain ⟨l', ha, hb, hc, hd⟩ := hδ' l hv hsum
  obtain ⟨hi, hpair, hcov, htotal⟩ :=
    indexed_multiChart_closedBalls_cover (e := e) l l' ha hb hc hd
  let D (i : Fin l'.length) := (e l'[i].1).symm '' closedBall l'[i].2.1 l'[i].2.2
  have hWD : W ⊆ ⋃ i, D i := by
    intro x hx
    apply hcov
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hW hx)
    obtain ⟨k, rfl⟩ := q.surjective i
    exact mem_iUnion₂.mpr ⟨f k, List.mem_ofFn.mpr ⟨k, rfl⟩, hi⟩
  have hspeed (i : Fin l'.length) := hs _ _ _ (hi i).1 (hi i).2.1 (hi i).2.2.1
  let I := {i : Fin l'.length // (D i ∩ univ).Nonempty}
  obtain ⟨b, T, k, a, hbr, hsum', _, hpw, hDT, _, _, hTe, has, hat, _, _, hcore,
    _, _, _, hdiam, _⟩ := exists_active_chart_disks (V := univ)
    (K := univ) (K₀ := univ) (W := univ) (μ := 4 * H * ε + 1) hG.continuous
    (fun i : Fin l'.length ↦ e l'[i].1) (fun i ↦ l'[i].2.1) (fun i ↦ l'[i].2.2)
    (fun i ↦ he _) (fun i ↦ he' _) (fun i ↦ ⟨(hi i).1, (hi i).2.1⟩) htotal
    (fun i j hij ↦ hpair i j hij) (subset_univ _) (fun i ↦ (hspeed i).1)
    (fun i ↦ (hspeed i).2.1) hH (fun _ _ ↦ mem_univ _) (by simp) (by linarith)
  let d (i : I) := 4 * H * l'[i.val].2.2
  refine ⟨I, inferInstance, T, a, d, fun i ↦ mul_pos (by positivity) (hi i.val).1,
    ?_, hpw, fun i ↦ ⟨k i⟩, has, hat, ?_, ?_, hdiam, ?_⟩
  · unfold d
    rw [← Finset.mul_sum]
    exact (lt_div_iff₀' (by positivity : 0 < 4 * H)).mp hsum'
  · intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hWD hx)
    exact mem_iUnion.mpr ⟨⟨j, x, hj, mem_univ _⟩, hDT _ hj⟩
  · intro i x hx hx'
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hWD hx')
    let i' : I := ⟨j, x, hj, mem_univ _⟩
    have heq : i = i' := by
      by_contra hne
      exact disjoint_left.mp (hpw hne) hx (hDT i' hj)
    subst i
    simpa using hcore i' hj
  · intro i
    change ∀ y ∈ (T i : Set Y), ∀ z ∈ (T i : Set Y), ∃ γ : ℝ → Y, γ 0 = y ∧ γ 1 = z ∧
      ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ (T i : Set Y) ∧ ContMDiffAt IR IP ∞ γ u ∧
        ‖deriv (G ∘ γ) u‖ ≤ d i
    rw [hTe]
    exact short_chart_path hH'.le ((hbr i).2.trans_le (min_le_right _ _)).le
      ((hbr i).2.trans_le (min_le_left _ _)).le (hspeed i.val).2.2

end LeanGeometry.Ilmanen1995.CollaredRegion
