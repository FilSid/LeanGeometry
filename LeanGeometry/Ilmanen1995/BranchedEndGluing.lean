module

public import LeanGeometry.Ilmanen1995.BranchedEndConstruction
public import LeanGeometry.Ilmanen1995.ExhaustionGenusTransfer
public import LeanGeometry.Ilmanen1995.RegularBranchedLocus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # End isolation, pairwise-disjoint neighborhoods, and puncture-filling assembly
(Ilmanen 1995, Theorem 1, Step 4)

This module provides the unconditional Step 4 helper theorems built on top of
`BranchedEndConstruction.lean`, `ExhaustionGenusTransfer.lean`, and
`RegularBranchedLocus.lean`:

1. `countable_of_finite_inter_closedBall`: any subset `Q ⊆ E` whose intersection with
   every closed ball `Metric.closedBall 0 R` is finite is countable.
2. `exists_pairwise_disjoint_isolating_radii`: given a discrete set `Q ⊆ E`, a locally
   finite Borel measure `Λ`, and `ε₄ > 0`, assigns to each `q ∈ Q` an isolating radius
   `r_q > 0` such that:
   - `Metric.ball q (2 * r_q) ∩ Q = {q}`,
   - `(‖q‖ + 2 * r_q) * (2 * r_q) < 1`,
   - `Λ (Metric.ball q (2 * r_q) \ {q}) < ENNReal.ofReal (ε₄ ^ 2)`, and
   - the open balls `Metric.ball q r_q` are **pairwise disjoint** across `Q`.
3. `nonempty_ends_at_of_isolating`: combines `exists_pairwise_disjoint_isolating_radii`
   with `nonempty_ends_of_mem_support` to show that every `q ∈ Q` admits at least one
   approaching annular end (`1 ≤ s`) in any Lemma 12 decomposition on `ball q r_q \ {q}`.
4. `punctureFilling_isManifold_and_genus`: derives both the smooth `ℂ`-manifold and
   transported smooth `ℝ × ℝ`-manifold structures on `X := TauCeti.PunctureFilling φ`,
   together with `materialTwiceCappedGenus ∞ (univ : Set X) ≤ (G : ℕ∞)`, from an
   `EmbeddedShrinkerChartAtlas E`, compatible open-embedding punctured-disc ends `φ`,
   and the exhaustion + puncture-removal subsurface data.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})

section PairwiseDisjointIsolation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Any subset `Q ⊆ E` having finite intersection with every closed ball around `0`
is countable. -/
public theorem countable_of_finite_inter_closedBall {Q : Set E}
    (hQ_fin : ∀ R : ℝ, 0 ≤ R → (Q ∩ Metric.closedBall (0 : E) R).Finite) :
    Q.Countable := by
  have hunion : Q = ⋃ n : ℕ, Q ∩ Metric.closedBall (0 : E) (n : ℝ) := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_ge (dist x 0)
      exact mem_iUnion.mpr ⟨n, hx, Metric.mem_closedBall.mpr hn⟩
    · intro hx
      obtain ⟨_, hxQ, _⟩ := mem_iUnion.mp hx
      exact hxQ
  rw [hunion]
  exact countable_iUnion fun n ↦ (hQ_fin (n : ℝ) (Nat.cast_nonneg n)).countable

/-- **Pairwise-disjoint isolating balls at every point `q ∈ Q`**:
Given a discrete set `Q ⊆ E`, a locally finite Borel measure `Λ`, and `ε₄ > 0`,
there exists a radius function `r : E → ℝ` such that for every `q ∈ Q`:
- `0 < r q`,
- `Metric.ball q (2 * r q) ∩ Q = {q}`,
- `(‖q‖ + 2 * r q) * (2 * r q) < 1`,
- `Λ (Metric.ball q (2 * r q) \ {q}) < ENNReal.ofReal (ε₄ ^ 2)`, and
- for any distinct `q₁, q₂ ∈ Q`, `Disjoint (Metric.ball q₁ (r q₁)) (Metric.ball q₂ (r q₂))`. -/
public theorem exists_pairwise_disjoint_isolating_radii
    {Q : Set E} (hQ_disc : IsDiscrete Q)
    (Λ : Measure E) [IsFiniteMeasureOnCompacts Λ]
    {ε₄ : ℝ} (hε₄ : 0 < ε₄) :
    ∃ r : E → ℝ,
      (∀ q ∈ Q, 0 < r q ∧
        Metric.ball q (2 * r q) ∩ Q = {q} ∧
        (‖q‖ + 2 * r q) * (2 * r q) < 1 ∧
        Λ (Metric.ball q (2 * r q) \ {q}) < ENNReal.ofReal (ε₄ ^ 2)) ∧
      (∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ →
        Disjoint (Metric.ball q₁ (r q₁)) (Metric.ball q₂ (r q₂))) := by
  classical
  have hpick : ∀ q : E, ∃ rq : ℝ, q ∈ Q →
      0 < rq ∧
      Metric.ball q (2 * rq) ∩ Q = {q} ∧
      (‖q‖ + 2 * rq) * (2 * rq) < 1 ∧
      Λ (Metric.ball q (2 * rq) \ {q}) < ENNReal.ofReal (ε₄ ^ 2) := by
    intro q
    by_cases hq : q ∈ Q
    · obtain ⟨rq, h1, h2, h3, h4⟩ := exists_isolating_radius_at hQ_disc Λ hq hε₄
      exact ⟨rq, fun _ ↦ ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨1, fun h ↦ (hq h).elim⟩
  choose r hr using hpick
  refine ⟨r, hr, ?_⟩
  intro q₁ hq₁ q₂ hq₂ hne
  have hdisj_dist : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → 2 * r a ≤ dist a b := by
    intro a ha b hb hab
    by_contra hlt
    push Not at hlt
    have hb_in : b ∈ Metric.ball a (2 * r a) ∩ Q := by
      refine ⟨Metric.mem_ball.mpr ?_, hb⟩
      rwa [dist_comm]
    rw [(hr a ha).2.1] at hb_in
    exact hab hb_in.symm
  have h1 : 2 * r q₁ ≤ dist q₁ q₂ := hdisj_dist q₁ hq₁ q₂ hq₂ hne
  have h2 : 2 * r q₂ ≤ dist q₁ q₂ := by
    have := hdisj_dist q₂ hq₂ q₁ hq₁ hne.symm
    rwa [dist_comm] at this
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have d1 : dist x q₁ < r q₁ := Metric.mem_ball.mp hx₁
  have d2 : dist x q₂ < r q₂ := Metric.mem_ball.mp hx₂
  have htri : dist q₁ q₂ ≤ dist q₁ x + dist x q₂ := dist_triangle q₁ x q₂
  rw [dist_comm q₁ x] at htri
  linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Wrapper combining `ball q (2 * r_q) ∩ Q = {q}` with `nonempty_ends_of_mem_support`
on the smaller ball `ball q r_q`. -/
public theorem nonempty_ends_of_double_isolating [HereditarilyLindelofSpace E]
    {Y : Type*} [TopologicalSpace Y] {ν : Measure E} {θ_Y : Y → E} {Q : Set E}
    {q : E} {r_q : ℝ}
    (hq_mem : q ∈ Q) (hq_supp : q ∈ ν.support) (hq_null : ν {q} = 0)
    (hrange : range θ_Y = ν.support \ Q)
    (hQ_iso2 : Metric.ball q (2 * r_q) ∩ Q = {q})
    {s : ℕ} {A_set : Fin s → Set Y}
    (hr_pos : 0 < r_q)
    (hcover : θ_Y ⁻¹' (Metric.ball q r_q \ {q}) = ⋃ h : Fin s, A_set h) :
    1 ≤ s := by
  have hQ_iso : Metric.ball q r_q ∩ Q = {q} := by
    ext x
    constructor
    · intro hx
      have : x ∈ Metric.ball q (2 * r_q) ∩ Q :=
        ⟨Metric.ball_subset_ball (by linarith) hx.1, hx.2⟩
      rwa [hQ_iso2] at this
    · rintro rfl
      exact ⟨Metric.mem_ball_self hr_pos, hq_mem⟩
  exact nonempty_ends_of_mem_support hq_mem hq_supp hq_null hrange hQ_iso hr_pos hcover

end PairwiseDisjointIsolation

section PunctureFillingAssembly

variable {M : Type} {E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Smooth manifold structures and genus bound on `X := PunctureFilling φ`**:
given an `EmbeddedShrinkerChartAtlas E`, compatible open-embedding punctured-disc ends
`φ : ι → 𝔻* → A.manifold`, and the exhaustion/puncture-removal subsurface data,
derives:
1. `IsManifold 𝓘(ℝ, ℂ) ∞ X` (for `PunctureFilling.chartedSpace hφ_emb`),
2. `IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ X` (for `chartedSpacePlaneOfComplex X`),
3. `materialTwiceCappedGenus ∞ (univ : Set X) ≤ (G : ℕ∞)`. -/
public theorem punctureFilling_isManifold_and_genus
    {G : ℕ}
    (A : EmbeddedShrinkerChartAtlas E)
    {ι : Type*} (φ : ι → 𝔻* → A.manifold)
    [ChartedSpace ℂ A.manifold] [IsManifold IC ∞ A.manifold]
    (hφ_emb : ∀ i, IsOpenEmbedding (φ i))
    (hφ_atlas : ∀ i, PunctureFilling.puncturedDiscChart (hφ_emb i) ∈
      IsManifold.maximalAtlas IC ∞ A.manifold)
    (U_ex : ℕ → Set A.manifold) (hU_mono : Monotone U_ex) (hU_open : ∀ i, IsOpen (U_ex i))
    (hU_cover : (⋃ i, U_ex i) = univ)
    (hM_genus : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    (hTransfer : ∀ i, ∀ S : CompactSmoothSubsurface A.manifold ∞, S.carrier ⊆ U_ex i →
      ∃ (S_M : CompactSmoothSubsurface M ∞) (e : S.carrier ≃ₜ S_M.carrier),
        ∀ p : S.carrier, e p ∈ S_M.boundary ↔ p ∈ S.boundary)
    (hPuncture :
      letI : ChartedSpace Plane (PunctureFilling φ) :=
        @chartedSpacePlaneOfComplex (PunctureFilling φ) _ (PunctureFilling.chartedSpace hφ_emb)
      ∀ S : CompactSmoothSubsurface (PunctureFilling φ) ∞,
        ∃ (S' : CompactSmoothSubsurface A.manifold ∞) (k : ℕ),
          Nat.card (ConnectedComponents S'.carrier) = Nat.card (ConnectedComponents S.carrier) ∧
          Nat.card (ConnectedComponents S'.boundary) = Nat.card (ConnectedComponents S.boundary) + k ∧
          materialEulerCharacteristic S'.carrier = materialEulerCharacteristic S.carrier - (k : ℤ)) :
    let X := PunctureFilling φ
    let cX : ChartedSpace ℂ X := PunctureFilling.chartedSpace hφ_emb
    let pX : ChartedSpace Plane X := @chartedSpacePlaneOfComplex X _ cX
    @IsManifold ℝ _ ℂ _ _ ℂ _ IC ∞ X _ cX ∧
      @IsManifold ℝ _ Plane _ _ Plane _ IP ∞ X _ pX ∧
      @materialTwiceCappedGenus X _ pX ∞ (univ : Set X) ≤ (G : ℕ∞) := by
  intro X cX pX
  let _ : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
  let _ : IsManifold IP ∞ X := isManifold_punctureFilling_plane hφ_emb hφ_atlas
  exact ⟨PunctureFilling.isManifold hφ_emb hφ_atlas,
    isManifold_punctureFilling_plane hφ_emb hφ_atlas,
    A.materialTwiceCappedGenus_puncture_le U_ex hU_mono hU_open hU_cover hM_genus
      hTransfer hPuncture⟩

end PunctureFillingAssembly

end LeanGeometry.Ilmanen1995
