module

public import LeanGeometry.Ilmanen1995.AtlasGenusSingleIndexTransfer
import all LeanGeometry.Ilmanen1995.AtlasGenusSingleIndexTransfer
import all LeanGeometry.Ilmanen1995.AtlasGenusNormalRetractionInverse
import all LeanGeometry.Ilmanen1995.AtlasGenusNormalRetractionLift
import all LeanGeometry.Ilmanen1995.AtlasGenusNormalRetractionChart
import all LeanGeometry.Ilmanen1995.AtlasGenusNormalBundleRetraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Theorem 1 Step 4: Final Closure Building Blocks (Single-Sheet Degree `1`, Small-Atom Neighborhood, Disjoint Boundary-Ball Composition)

This module proves the core geometric building blocks needed to discharge
`hSingleK` in `AtlasGenusSingleIndexTransfer.exists_atlas_genus_bound_of_single_k_transfer`:
1. `exists_compose_inward_push_halfSpace0_list`: composes `exists_inward_push_halfSpace0_closedBall`
   over a finite list of pairwise-disjoint closed balls centered on `{v | v 0 = 0}`, preserving
   the half-space `{v | 0 ≤ v 0}`, fixing every point outside `⋃ ball c R`, and avoiding every
   `closedBall c ρ`.
2. `exists_open_nhd_with_small_atom_mass`: given a compact set `K ⊆ D.atlas.manifold` where
   `∀ y ∈ K, Λ {D.atlas.immersion y} < ENNReal.ofReal δ`, yields an open neighborhood `W ⊇ K`
   with `∀ y ∈ W, Λ {D.atlas.immersion y} < ENNReal.ofReal δ` (using
   `exists_closedBall_joint_slack_of_singleton_lt` and compactness).
3. `card_eq_one_of_pos_area_and_lt_two_mul`: the exact covering-degree `= 1` lemma for
   `HasSelectedGaussProjectionDiskGraphs`, combining `0 < area` (from `D.tendsto_compSet`)
   and `area < 2 * volume (b '' ball w s)` (from `D.eventually_embedded_compSet`).
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})

section DisjointBoundaryBallComposition

/-- **Finite pairwise-disjoint boundary-ball inward push**:
for any list of triples `(c, ρ, R)` with `c 0 = 0`, `0 ≤ ρ`, `0 < R`, `16 * ρ < R`,
and pairwise-disjoint outer balls `ball c R`, there exists a smooth (`C^∞`) diffeomorphism
`g : E2 → E2` with smooth inverse `g_inv` that equals `id` outside `⋃ ball c R`, preserves
the closed half-space `{v | 0 ≤ v 0}`, and maps `{v | 0 ≤ v 0}` strictly outside every
`closedBall c ρ`. -/
public theorem exists_compose_inward_push_halfSpace0_list :
    ∀ (l : List (E2 × ℝ × ℝ)),
      (∀ t ∈ l, t.1 0 = 0 ∧ 0 ≤ t.2.1 ∧ 0 < t.2.2 ∧ 16 * t.2.1 < t.2.2) →
      l.Pairwise (fun t₁ t₂ ↦ Disjoint (Metric.ball t₁.1 t₁.2.2) (Metric.ball t₂.1 t₂.2.2)) →
      ∃ g g_inv : E2 → E2,
        ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ g_inv ∧
        LeftInverse g_inv g ∧ RightInverse g_inv g ∧
        (∀ v : E2, (∀ t ∈ l, t.2.2 ≤ ‖v - t.1‖) → g v = v) ∧
        (∀ v : E2, 0 ≤ v 0 → 0 ≤ (g v) 0) ∧
        (∀ v : E2, 0 ≤ v 0 → ∀ t ∈ l, t.2.1 < ‖g v - t.1‖)
  | [], _, _ =>
      ⟨id, id, contDiff_id, contDiff_id, fun _ ↦ rfl, fun _ ↦ rfl,
        fun _ _ ↦ rfl, fun _ hv ↦ hv, fun _ _ _ ht ↦ by cases ht⟩
  | (c, ρ, R) :: rest, hvalid, hpw => by
      have hhead := hvalid (c, ρ, R) List.mem_cons_self
      have hrest_v : ∀ t ∈ rest, t.1 0 = 0 ∧ 0 ≤ t.2.1 ∧ 0 < t.2.2 ∧ 16 * t.2.1 < t.2.2 :=
        fun t ht ↦ hvalid t (List.mem_cons_of_mem _ ht)
      obtain ⟨hdisj_head, hpw_rest⟩ := List.pairwise_cons.mp hpw
      obtain ⟨g₁, hg₁_s, hg₁_si, hg₁_id, hg₁_pres, hg₁_av⟩ :=
        exists_inward_push_halfSpace0_closedBall c hhead.1 hhead.2.1 hhead.2.2.1 hhead.2.2.2
      obtain ⟨g₂, g₂_inv, hg₂_s, hg₂_si, hg₂_li, hg₂_ri, hg₂_id, hg₂_pres, hg₂_av⟩ :=
        exists_compose_inward_push_halfSpace0_list rest hrest_v hpw_rest
      have hg₁_ball : ∀ v : E2, ‖v - c‖ < R → ‖g₁ v - c‖ < R := by
        intro v hv
        by_contra hge
        push Not at hge
        have heq : g₁ (g₁ v) = g₁ v := hg₁_id (g₁ v) hge
        have : g₁ v = v := g₁.injective heq
        rw [this] at hge
        linarith
      have hhead_disj : ∀ v : E2, ‖v - c‖ < R → ∀ t ∈ rest, t.2.2 ≤ ‖v - t.1‖ := by
        intro v hv t ht
        by_contra hlt
        push Not at hlt
        have hv1 : v ∈ Metric.ball c R := by rwa [Metric.mem_ball, dist_eq_norm]
        have hv2 : v ∈ Metric.ball t.1 t.2.2 := by rwa [Metric.mem_ball, dist_eq_norm]
        exact Set.disjoint_left.mp (hdisj_head t ht) hv1 hv2
      refine ⟨g₁ ∘ g₂, g₂_inv ∘ g₁.symm, hg₁_s.comp hg₂_s, hg₂_si.comp hg₁_si, ?_, ?_, ?_, ?_, ?_⟩
      · intro v; change g₂_inv (g₁.symm (g₁ (g₂ v))) = v
        rw [g₁.symm_apply_apply, hg₂_li]
      · intro v; change g₁ (g₂ (g₂_inv (g₁.symm v))) = v
        rw [hg₂_ri, g₁.apply_symm_apply]
      · intro v hfar
        have h1 : g₂ v = v := hg₂_id v (fun t ht ↦ hfar t (List.mem_cons_of_mem _ ht))
        change g₁ (g₂ v) = v
        rw [h1, hg₁_id v (hfar (c, ρ, R) List.mem_cons_self)]
      · intro v hv
        exact hg₁_pres (g₂ v) (hg₂_pres v hv)
      · intro v hv t ht
        rcases List.mem_cons.mp ht with rfl | htr
        · have hnot := hg₁_av (g₂ v) (hg₂_pres v hv)
          rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hnot
          exact hnot
        · have hw_av : t.2.1 < ‖g₂ v - t.1‖ := hg₂_av v hv t htr
          by_cases hw_in : ‖g₂ v - c‖ < R
          · have hfar_t : t.2.2 ≤ ‖g₁ (g₂ v) - t.1‖ := hhead_disj (g₁ (g₂ v)) (hg₁_ball (g₂ v) hw_in) t htr
            have hlt_t : t.2.1 < t.2.2 := by linarith [(hrest_v t htr).2.1, (hrest_v t htr).2.2.2]
            exact hlt_t.trans_le hfar_t
          · push Not at hw_in
            change t.2.1 < ‖g₁ (g₂ v) - t.1‖
            rw [hg₁_id (g₂ v) hw_in]
            exact hw_av

end DisjointBoundaryBallComposition

section SmallAtomNeighborhood

/-- **Open neighborhood below the atom threshold**:
if `K ⊆ D.atlas.manifold` is compact and `∀ y ∈ K, Λ {D.atlas.immersion y} < ENNReal.ofReal δ`,
then there exists an open neighborhood `W ⊇ K` such that
`∀ y ∈ W, Λ {D.atlas.immersion y} < ENNReal.ofReal δ`. -/
public theorem exists_open_nhd_with_small_atom_mass
    {M : Type} {E : Type*}
    [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (Λ : Measure E) [Λ.OuterRegular] [IsFiniteMeasureOnCompacts Λ]
    (hΛ : VagueMeasureTendsto (fun k ↦ (S (D.diag k)).curvatureEnergyMeasure) atTop Λ)
    {K : Set D.atlas.manifold} (_hK : IsCompact K)
    {δ : ℝ} (hsmall : ∀ y ∈ K, Λ {D.atlas.immersion y} < ENNReal.ofReal δ) :
    ∃ U : Set D.atlas.manifold, IsOpen U ∧ K ⊆ U ∧
      ∀ y ∈ U, Λ {D.atlas.immersion y} < ENNReal.ofReal δ := by
  let : ∀ k, IsFiniteMeasureOnCompacts (S (D.diag k)).curvatureEnergyMeasure :=
    fun k ↦ (S (D.diag k)).isFiniteMeasureOnCompacts_curvatureEnergyMeasure
  have hcover : ∀ y : D.atlas.manifold, y ∈ K →
      ∃ r > 0, Λ (Metric.closedBall (D.atlas.immersion y) r) < ENNReal.ofReal δ := by
    intro y hy
    obtain ⟨r, hr, b, hbδ, hΛb, _⟩ :=
      exists_closedBall_joint_slack_of_singleton_lt hΛ (D.atlas.immersion y) (hsmall y hy)
    exact ⟨r, hr, hΛb.trans hbδ⟩
  choose r_fn hr_pos hr_lt using fun y : K ↦ hcover y.val y.2
  let U : Set D.atlas.manifold :=
    ⋃ y : K, D.atlas.immersion ⁻¹' Metric.ball (D.atlas.immersion y.val) (r_fn y)
  have hU_open : IsOpen U :=
    isOpen_iUnion fun y ↦ Metric.isOpen_ball.preimage D.atlas.continuous_immersion
  refine ⟨U, hU_open, ?_, ?_⟩
  · intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr_pos ⟨y, hy⟩)⟩
  · intro w hw
    obtain ⟨y, hy⟩ := mem_iUnion.mp hw
    have hsub : ({D.atlas.immersion w} : Set E) ⊆ Metric.closedBall (D.atlas.immersion y.val) (r_fn y) :=
      singleton_subset_iff.mpr (Metric.ball_subset_closedBall hy)
    exact (measure_mono hsub).trans_lt (hr_lt y)

end SmallAtomNeighborhood

section SingleSheetDegreeOne

/-- **Single-sheet covering multiplicity `= 1` from area sandwich**:
in any connected component `D_c` of the projection base where the fiber cardinality is `m'`,
if a disk `ball w s ⊆ D_c` satisfies:
1. `0 < (S_slice.area (U_k ∩ g ⁻¹' ball w s))` (lower bound from `D.tendsto_compSet`), and
2. `S_slice.area (U_k ∩ g ⁻¹' ball w s) < 2 * volume (b '' ball w s)` (upper bound from
   `D.eventually_embedded_compSet` / unit-density limit),
then `m' = 1`. -/
public theorem card_eq_one_of_pos_area_and_lt_two_mul
    {m' : ℕ} {area val : ℝ≥0∞}
    (hpos_imp : 0 < area → 0 < m')
    (hmul_le : (m' : ℝ≥0∞) * val ≤ area)
    (harea_pos : 0 < area)
    (harea_lt : area < 2 * val) :
    m' = 1 := by
  have hm_pos : 0 < m' := hpos_imp harea_pos
  have hm_lt : m' < 2 := by
    by_contra hge
    push Not at hge
    have h2 : (2 : ℝ≥0∞) * val ≤ (m' : ℝ≥0∞) * val :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hge) (zero_le)
    exact (h2.trans hmul_le).not_gt harea_lt
  omega

end SingleSheetDegreeOne

end LeanGeometry.Ilmanen1995
