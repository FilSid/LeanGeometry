module

public import LeanGeometry.Ilmanen1995.RegularBranchedLocus
public import LeanGeometry.Ilmanen1995.ClosedDiscreteConcentration
public import Mathlib.Topology.DiscreteSubset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Step 3: Compact band exhaustion, locally finite atlas, and regular self-shrinker locus

This module develops the topological and measure-theoretic scaffolding for Step 3 of
Ilmanen (1995), Theorem 1 (pp. 20–25):

1. Compact-band exhaustion `compactBand N Q n` and open-stage exhaustion `openStage Q n`
   of `N \ Q` when `N` is closed and `Q` has finite intersection with every closed ball.
2. Uniform separation between the new band `compactBand N Q n \ openStage Q (n - 1)` and
   `compactBand N Q (n - 2)`, guaranteeing local finiteness of the chart cover on `E \ Q`.
3. Properness of `A.immersion` over compact subsets of `E \ Q` from finite window overlap.
4. Fiber finiteness and exact multiplicity transfer through `EmbeddedShrinkerChartAtlas.fiberEquiv`.
5. Packaged summary of the regular self-shrinker 2-manifold `A.manifold` and its `C^∞`
   immersion `A.immersion` solving (5).
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

section ExhaustionBands

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]

/-- Open stage `U_n = ball 0 (n + 1) \ ⋃_{q ∈ Q ∩ closedBall 0 (n + 2)} closedBall q (1 / (n + 2))`.
Each stage is open in `E`, lies in `E \ Q`, and exhausts `E \ Q`. -/
@[expose] public noncomputable def openStage (Q : Set E) (n : ℕ) : Set E :=
  Metric.ball (0 : E) ((n : ℝ) + 1) \
    ⋃ q ∈ Q ∩ Metric.closedBall (0 : E) ((n : ℝ) + 2),
      Metric.closedBall q (1 / ((n : ℝ) + 2))

/-- Compact band `K_n = (N ∩ closedBall 0 (n + 1)) \ ⋃_{q ∈ Q ∩ closedBall 0 (n + 2)} ball q (1 / (n + 1))`.
Each band is compact, lies in `N \ Q`, and exhausts `N \ Q`. -/
@[expose] public noncomputable def compactBand (N Q : Set E) (n : ℕ) : Set E :=
  (N ∩ Metric.closedBall (0 : E) ((n : ℝ) + 1)) \
    ⋃ q ∈ Q ∩ Metric.closedBall (0 : E) ((n : ℝ) + 2),
      Metric.ball q (1 / ((n : ℝ) + 1))

omit [ProperSpace E] in
/-- `openStage Q n` is open when `Q ∩ closedBall 0 (n + 2)` is finite. -/
public theorem isOpen_openStage {Q : Set E} {n : ℕ}
    (hfin : (Q ∩ Metric.closedBall (0 : E) ((n : ℝ) + 2)).Finite) :
    IsOpen (openStage Q n) := by
  refine Metric.isOpen_ball.sdiff ?_
  exact hfin.isClosed_biUnion fun q _ ↦ Metric.isClosed_closedBall

/-- `compactBand N Q n` is compact when `N` is closed. -/
public theorem isCompact_compactBand {N Q : Set E} (hN : IsClosed N) (n : ℕ) :
    IsCompact (compactBand N Q n) := by
  refine (isCompact_closedBall (0 : E) ((n : ℝ) + 1)).of_isClosed_subset ?_ ?_
  · refine (hN.inter Metric.isClosed_closedBall).sdiff ?_
    exact isOpen_biUnion fun q _ ↦ Metric.isOpen_ball
  · exact sdiff_subset.trans inter_subset_right

omit [ProperSpace E] in
/-- Every point of `compactBand N Q n` lies in `N \ Q`. -/
public theorem compactBand_subset_diff (N Q : Set E) (n : ℕ) :
    compactBand N Q n ⊆ N \ Q := by
  intro x hx
  refine ⟨hx.1.1, fun hxQ ↦ hx.2 ?_⟩
  refine mem_iUnion₂.mpr ⟨x, ⟨hxQ, ?_⟩, Metric.mem_ball_self (by positivity)⟩
  have hx1 : dist x 0 ≤ (n : ℝ) + 1 := Metric.mem_closedBall.mp hx.1.2
  exact Metric.mem_closedBall.mpr (by linarith)

omit [ProperSpace E] in
/-- Every point of `openStage Q n` lies outside `Q`. -/
public theorem openStage_subset_compl (Q : Set E) (n : ℕ) :
    openStage Q n ⊆ Qᶜ := by
  intro x hx hxQ
  apply hx.2
  refine mem_iUnion₂.mpr ⟨x, ⟨hxQ, ?_⟩, Metric.mem_closedBall_self (by positivity)⟩
  have hx1 : dist x 0 < (n : ℝ) + 1 := Metric.mem_ball.mp hx.1
  exact Metric.mem_closedBall.mpr (by linarith)

omit [ProperSpace E] in
/-- `compactBand N Q n ⊆ openStage Q (n + 1)`. -/
public theorem compactBand_subset_openStage_succ (N Q : Set E) (n : ℕ) :
    compactBand N Q n ⊆ openStage Q (n + 1) := by
  intro x hx
  refine ⟨?_, ?_⟩
  · have hx1 : dist x 0 ≤ (n : ℝ) + 1 := Metric.mem_closedBall.mp hx.1.2
    exact Metric.mem_ball.mpr (by push_cast; linarith)
  · intro hxU
    obtain ⟨q, ⟨hqQ, _⟩, hxB⟩ := mem_iUnion₂.mp hxU
    have hx1 : dist x 0 ≤ (n : ℝ) + 1 := Metric.mem_closedBall.mp hx.1.2
    have hdxq : dist x q ≤ 1 / (((n + 1 : ℕ) : ℝ) + 2) := Metric.mem_closedBall.mp hxB
    have hq_in : dist q 0 ≤ (n : ℝ) + 2 := by
      calc dist q 0 ≤ dist q x + dist x 0 := dist_triangle q x 0
        _ = dist x q + dist x 0 := by rw [dist_comm q x]
        _ ≤ 1 / (((n + 1 : ℕ) : ℝ) + 2) + ((n : ℝ) + 1) := by linarith
        _ ≤ 1 + ((n : ℝ) + 1) := by
            have : 1 / (((n + 1 : ℕ) : ℝ) + 2) ≤ 1 := by
              rw [div_le_one (by positivity)]; push_cast; linarith
            linarith
        _ = (n : ℝ) + 2 := by ring
    have hlt : 1 / (((n + 1 : ℕ) : ℝ) + 2) < 1 / ((n : ℝ) + 1) := by
      apply one_div_lt_one_div_of_lt (by positivity)
      push_cast; linarith
    exact hx.2 (mem_iUnion₂.mpr ⟨q, ⟨hqQ, Metric.mem_closedBall.mpr hq_in⟩,
      Metric.mem_ball.mpr (hdxq.trans_lt hlt)⟩)

omit [ProperSpace E] in
/-- The compact bands are monotone in `n`. -/
public theorem compactBand_mono (N Q : Set E) : Monotone (compactBand N Q) := by
  intro m n hmn x hx
  have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  refine ⟨⟨hx.1.1, Metric.closedBall_subset_closedBall (by linarith) hx.1.2⟩, ?_⟩
  intro hxU
  obtain ⟨q, ⟨hqQ, _⟩, hxB⟩ := mem_iUnion₂.mp hxU
  have hx1 : dist x 0 ≤ (m : ℝ) + 1 := Metric.mem_closedBall.mp hx.1.2
  have hdxq : dist x q < 1 / ((n : ℝ) + 1) := Metric.mem_ball.mp hxB
  have hle_div : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hq_in : dist q 0 ≤ (m : ℝ) + 2 := by
    calc dist q 0 ≤ dist q x + dist x 0 := dist_triangle q x 0
      _ = dist x q + dist x 0 := by rw [dist_comm q x]
      _ ≤ 1 + ((m : ℝ) + 1) := by linarith
      _ = (m : ℝ) + 2 := by ring
  exact hx.2 (mem_iUnion₂.mpr ⟨q, ⟨hqQ, Metric.mem_closedBall.mpr hq_in⟩,
    Metric.mem_ball.mpr (hdxq.trans_le hle_div)⟩)

omit [ProperSpace E] in
/-- Every compact set `K ⊆ N \ Q` is contained in `openStage Q n` for some `n`,
provided `Q` is closed. -/
public theorem exists_openStage_superset {Q K : Set E} (hQ : IsClosed Q)
    (hK : IsCompact K) (hsub : K ⊆ Qᶜ) :
    ∃ n : ℕ, K ⊆ openStage Q n := by
  by_cases hne : K.Nonempty
  · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
    obtain ⟨δ, hδ_pos, hδ⟩ := hK.exists_cthickening_subset_open hQ.isOpen_compl hsub
    obtain ⟨n₁, hn₁⟩ := exists_nat_gt (max 0 R)
    obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt hδ_pos
    let n := max n₁ n₂
    refine ⟨n, fun x hx ↦ ?_⟩
    have hn1_le : (n₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
    have hn2_le : (n₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    refine ⟨?_, ?_⟩
    · have hdx : dist x 0 ≤ R := Metric.mem_closedBall.mp (hR hx)
      exact Metric.mem_ball.mpr (by linarith [le_max_right 0 R])
    · intro hxU
      obtain ⟨q, ⟨hqQ, _⟩, hxB⟩ := mem_iUnion₂.mp hxU
      have hdxq : dist x q ≤ 1 / ((n : ℝ) + 2) := Metric.mem_closedBall.mp hxB
      have hlt_δ : 1 / ((n : ℝ) + 2) < δ :=
        lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hn₂
      have hq_mem : q ∈ Metric.cthickening δ K :=
        Metric.mem_cthickening_of_dist_le q x δ K hx (by rw [dist_comm]; linarith)
      exact hδ hq_mem hqQ
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨0, hne ▸ empty_subset _⟩

omit [ProperSpace E] in
/-- Every compact set `K ⊆ N \ Q` is contained in `compactBand N Q n` for some `n`,
provided `Q` is closed. -/
public theorem exists_compactBand_superset {N Q K : Set E} (hQ : IsClosed Q)
    (hK : IsCompact K) (hsub : K ⊆ N \ Q) :
    ∃ n : ℕ, K ⊆ compactBand N Q n := by
  obtain ⟨n, hn⟩ := exists_openStage_superset hQ hK (hsub.trans (sdiff_subset_compl N Q))
  refine ⟨n + 1, fun x hx ↦ ?_⟩
  have hxo := hn hx
  refine ⟨⟨(hsub hx).1, ?_⟩, ?_⟩
  · have hdx : dist x 0 < (n : ℝ) + 1 := Metric.mem_ball.mp hxo.1
    exact Metric.mem_closedBall.mpr (by push_cast; linarith)
  · intro hxU
    obtain ⟨q, ⟨hqQ, _⟩, hxB⟩ := mem_iUnion₂.mp hxU
    have hdxq : dist x q < 1 / (((n + 1 : ℕ) : ℝ) + 1) := Metric.mem_ball.mp hxB
    have hdx : dist x 0 < (n : ℝ) + 1 := Metric.mem_ball.mp hxo.1
    have hle1 : 1 / (((n + 1 : ℕ) : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; push_cast; linarith
    have hq_in : dist q 0 ≤ (n : ℝ) + 2 := by
      calc dist q 0 ≤ dist q x + dist x 0 := dist_triangle q x 0
        _ = dist x q + dist x 0 := by rw [dist_comm q x]
        _ ≤ 1 + ((n : ℝ) + 1) := by linarith
        _ = (n : ℝ) + 2 := by ring
    have heq : 1 / (((n + 1 : ℕ) : ℝ) + 1) = 1 / ((n : ℝ) + 2) := by push_cast; ring
    exact hxo.2 (mem_iUnion₂.mpr ⟨q, ⟨hqQ, Metric.mem_closedBall.mpr hq_in⟩,
      Metric.mem_closedBall.mpr (by rw [← heq]; exact hdxq.le)⟩)

omit [ProperSpace E] in
/-- The union of all compact bands `compactBand N Q n` equals `N \ Q` when `Q` is closed. -/
public theorem iUnion_compactBand_eq {N Q : Set E} (hQ : IsClosed Q) :
    (⋃ n : ℕ, compactBand N Q n) = N \ Q := by
  ext x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact compactBand_subset_diff N Q n hn
  · intro hx
    obtain ⟨n, hn⟩ := exists_compactBand_superset (N := N) hQ isCompact_singleton
      (singleton_subset_iff.mpr hx)
    exact mem_iUnion.mpr ⟨n, hn rfl⟩

omit [ProperSpace E] in
/-- Uniform distance separation between `compactBand N Q (n + 2) \ openStage Q (n + 1)`
and `compactBand N Q n`. Any ball of radius `δ < 1 / ((n + 2) * (n + 3))` centered in the
new band is disjoint from `compactBand N Q n`. -/
public theorem dist_ge_of_mem_sdiff_openStage {N Q : Set E} {n : ℕ} {x z : E}
    (hx : x ∈ compactBand N Q (n + 2) \ openStage Q (n + 1))
    (hz : z ∈ compactBand N Q n) :
    1 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) ≤ dist x z := by
  have hden_pos : (0 : ℝ) < ((n : ℝ) + 1) * ((n : ℝ) + 3) := by positivity
  by_cases hball : x ∈ Metric.ball (0 : E) (((n + 1 : ℕ) : ℝ) + 1)
  · have hxU : x ∈ ⋃ q ∈ Q ∩ Metric.closedBall (0 : E) (((n + 1 : ℕ) : ℝ) + 2),
        Metric.closedBall q (1 / (((n + 1 : ℕ) : ℝ) + 2)) := by
      by_contra hnot
      exact hx.2 ⟨hball, hnot⟩
    obtain ⟨q, ⟨hqQ, hqB⟩, hxq⟩ := mem_iUnion₂.mp hxU
    have hz_dist : 1 / ((n : ℝ) + 1) ≤ dist z q := by
      by_contra hlt
      push Not at hlt
      have hz1 : dist z 0 ≤ (n : ℝ) + 1 := Metric.mem_closedBall.mp hz.1.2
      have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have hq_in : dist q 0 ≤ (n : ℝ) + 2 := by
        calc dist q 0 ≤ dist q z + dist z 0 := dist_triangle q z 0
          _ = dist z q + dist z 0 := by rw [dist_comm q z]
          _ ≤ 1 + ((n : ℝ) + 1) := by linarith
          _ = (n : ℝ) + 2 := by ring
      exact hz.2 (mem_iUnion₂.mpr ⟨q, ⟨hqQ, Metric.mem_closedBall.mpr hq_in⟩,
        Metric.mem_ball.mpr hlt⟩)
    have hxq' : dist x q ≤ 1 / ((n : ℝ) + 3) := by
      have := Metric.mem_closedBall.mp hxq
      convert this using 2; push_cast; ring
    have htri : dist z q ≤ dist z x + dist x q := dist_triangle z x q
    have hdiff : 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 3) =
        2 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) := by
      field_simp; ring
    have hge : 1 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) ≤
        2 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) := by
      gcongr; norm_num
    rw [dist_comm x z]
    linarith
  · have hgx : ((n : ℝ) + 2) ≤ dist x 0 := by
      have : ¬dist x 0 < (((n + 1 : ℕ) : ℝ) + 1) := by simpa [Metric.mem_ball] using hball
      push_cast at this; linarith
    have hlz : dist z 0 ≤ (n : ℝ) + 1 := Metric.mem_closedBall.mp hz.1.2
    have htri : dist x 0 ≤ dist x z + dist z 0 := dist_triangle x z 0
    have h1 : 1 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) ≤ 1 := by
      rw [div_le_one hden_pos]; nlinarith
    linarith

end ExhaustionBands

section AtlasPropernessAndFiber

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Properness of `θ_Y` on `E \ Q`** from a locally finite chart cover: if every compact
`K ⊆ E \ Q` is covered by a finite set of chart indices `F` whose sheets `D i ∩ K` are closed
and lie inside `U i`, then `θ_Y ⁻¹' K` is compact. -/
public theorem EmbeddedShrinkerChartAtlas.isCompact_preimage_of_locally_finite
    (A : EmbeddedShrinkerChartAtlas E) {Q K : Set E} (hK : IsCompact K) (hKQ : K ⊆ Qᶜ)
    (hfin : ∀ K' : Set E, IsCompact K' → K' ⊆ Qᶜ →
      ∃ F : Finset A.ι,
        (∀ i ∈ F, IsClosed (A.D i ∩ K')) ∧
        (∀ q : A.manifold, A.immersion q ∈ K' → ∃ i ∈ F, ∃ a : ↥(A.V i), A.ιMap i a = q) ∧
        (∀ i ∈ F, A.D i ∩ K' ⊆ A.U i)) :
    IsCompact (A.immersion ⁻¹' K) := by
  obtain ⟨F, hclosed, hcover, hsubU⟩ := hfin K hK hKQ
  exact A.isCompact_preimage_of_finite_cover hK F hclosed hcover hsubU

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Exact fiber finiteness and multiplicity** for `θ_Y` at `z ∈ E`: if only finitely many
chart indices contain `z` in `D i ∩ U i`, then `θ_Y ⁻¹' {z}` is finite and its cardinality
equals the number of `O`-equivalence classes covering `z`. -/
public theorem EmbeddedShrinkerChartAtlas.fiber_finite_and_card_eq
    (A : EmbeddedShrinkerChartAtlas E) (z : E)
    (hfin : {i : A.ι | z ∈ A.D i ∩ A.U i}.Finite) :
    (A.immersion ⁻¹' {z}).Finite ∧
    Nat.card ↥(A.immersion ⁻¹' {z}) = Nat.card (Quotient (A.fiberSetoid z)) := by
  have hcard : Nat.card ↥(A.immersion ⁻¹' {z}) = Nat.card (Quotient (A.fiberSetoid z)) :=
    Nat.card_congr (A.fiberEquiv z)
  let : Finite {i : A.ι // z ∈ A.D i ∩ A.U i} := hfin.to_subtype
  let : Finite (Quotient (A.fiberSetoid z)) := Finite.of_surjective _ Quotient.mk_surjective
  have : Finite ↥(A.immersion ⁻¹' {z}) := Finite.of_equiv _ (A.fiberEquiv z).symm
  exact ⟨Set.toFinite _, hcard⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- If `θ_Y` hits `z ∈ E` with `Nat.card (Quotient (A.fiberSetoid z))` equal to a real density
`θ z` and only finitely many chart indices cover `z`, then `(Nat.card (θ_Y ⁻¹' {z}) : ℝ) = θ z`. -/
public theorem EmbeddedShrinkerChartAtlas.fiber_multiplicity_eq_density
    (A : EmbeddedShrinkerChartAtlas E) {z : E} {θz : ℝ}
    (hfin : {i : A.ι | z ∈ A.D i ∩ A.U i}.Finite)
    (hθ : (Nat.card (Quotient (A.fiberSetoid z)) : ℝ) = θz) :
    (A.immersion ⁻¹' {z}).Finite ∧ (Nat.card ↥(A.immersion ⁻¹' {z}) : ℝ) = θz := by
  obtain ⟨hf, hc⟩ := A.fiber_finite_and_card_eq z hfin
  exact ⟨hf, by rw [hc]; exact hθ⟩

end AtlasPropernessAndFiber

section OverlapUniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **Sheet-overlap uniqueness via `unique_component_of_area_upper_and_lower`**:
If two unit-density component sheets `S₁, S₂` in a ball `ball z r` each carry area at least
`(3 / 4) * π * r ^ 2` inside a single parent sheet `S_parent` of area at most `(9 / 8) * π * r ^ 2`,
they must intersect on `ball z r`. -/
public theorem sheets_inter_of_area_bounds
    {μ₁ μ₂ μ_parent : Measure E} {z : E} {r : ℝ} (hr : 0 < r)
    (hdisj_add : Disjoint μ₁.support μ₂.support →
      μ₁ (Metric.ball z r) + μ₂ (Metric.ball z r) ≤ μ_parent (Metric.ball z r))
    (h₁ : ENNReal.ofReal ((3 / 4 : ℝ) * Real.pi * r ^ 2) ≤ μ₁ (Metric.ball z r))
    (h₂ : ENNReal.ofReal ((3 / 4 : ℝ) * Real.pi * r ^ 2) ≤ μ₂ (Metric.ball z r))
    (hup : μ_parent (Metric.ball z r) ≤ ENNReal.ofReal ((9 / 8 : ℝ) * Real.pi * r ^ 2)) :
    ¬ Disjoint μ₁.support μ₂.support := by
  intro hd
  have hsum : ENNReal.ofReal ((3 / 4 : ℝ) * Real.pi * r ^ 2) +
      ENNReal.ofReal ((3 / 4 : ℝ) * Real.pi * r ^ 2) ≤
      ENNReal.ofReal ((9 / 8 : ℝ) * Real.pi * r ^ 2) :=
    (add_le_add h₁ h₂).trans ((hdisj_add hd).trans hup)
  have hpi : 0 < Real.pi * r ^ 2 := by positivity
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hsum
  have hreal : (3 / 4 : ℝ) * Real.pi * r ^ 2 + (3 / 4 : ℝ) * Real.pi * r ^ 2 ≤
      (9 / 8 : ℝ) * Real.pi * r ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsum
  linarith

end OverlapUniqueness

end LeanGeometry.Ilmanen1995
