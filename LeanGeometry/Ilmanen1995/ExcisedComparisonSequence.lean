module

public import LeanGeometry.Ilmanen1995.Theorem1LimitCuts
import LeanGeometry.Ilmanen1995.ExcisedSliceExhaustion
import Mathlib.Tactic.Linarith

/-! # A common subsequence of excised material comparisons

Ilmanen (1995), §4, Theorem 1(iii), pp. 20–21 and 24–25. Extract the
indices together with the radii and comparison witnesses. Regularity at those
same radii gives the compact subsurfaces on the original material manifold,
including when the auxiliary seam index type varies from slice to slice.

The comparison predicate may retain data on the closed excised domain as
well as its open part. It is evaluated at the original slice index and the
actual selected radii, before any restriction to the open parts or stretching
of the punctured ends.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Metric Set
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M N E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [TopologicalSpace N] [ChartedSpace Plane N] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [IsManifold IP ∞ M] [ProperSpace E] {Q : Set E} {cap : E → ℝ}

private theorem exists_subsurface_at_comparison_radii {X : M → E} {Y : N → E}
    {Z : Set E} {a b δ R : ℝ} {r : E → ℝ}
    (h : ExcisedSliceBuffer Q cap Z a b δ)
    (hX : ContMDiff IP 𝓘(ℝ, E) ∞ X) (hproper : IsProperMap X)
    (hR : R ∈ Ioo a b) (hr : ∀ q ∈ Q, r q ∈ Ioo (δ / 2) δ)
    {ι : Type} {t : Finset ι} {c : ι → E} {s : ι → ℝ}
    (ho : IsRegularSeamFreeSphere X Y t c s 0 R)
    (hi : ∀ q ∈ Z, IsRegularSeamFreeSphere X Y t c s q (r q)) :
    ∃ P : CompactSmoothSubsurface M ∞,
      P.carrier = X ⁻¹' (closedBall 0 R \ ⋃ q ∈ Q, ball q (r q)) ∧
      P.carrier \ P.ambientBoundary = X ⁻¹' (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)) := by
  have hsmall (q : E) (hq : q ∈ Q) : closedBall q (r q) ⊆ closedBall q (4 * δ) :=
    closedBall_subset_closedBall (by linarith only [h.width_pos, (hr q hq).2])
  have hout : closedBall (0 : E) R ⊆ closedBall 0 b := closedBall_subset_closedBall hR.2.le
  rw [h.sdiff_biUnion hout (U := fun q ↦ ball q (r q))
        (fun q hq ↦ ball_subset_closedBall.trans (hsmall q hq)),
      h.sdiff_biUnion (ball_subset_closedBall.trans hout) hsmall]
  have hdis : Z.PairwiseDisjoint fun q ↦ closedBall q (r q) :=
    h.disjoint.mono_on fun q hq ↦ hsmall q (h.subset hq)
  have hinside (q : E) (hq : q ∈ Z) : closedBall q (r q) ⊆ ball 0 R :=
    (hsmall q (h.subset hq)).trans ((h.inside q hq).trans (ball_subset_ball hR.1.le))
  have hpos (q : E) (hq : q ∈ Z) : 0 < r q :=
    (half_pos h.width_pos).trans (hr q (h.subset hq)).1
  rw [← h.finite.coe_toFinset] at hpos hinside hdis hi ⊢
  exact exists_compactSmoothSubsurface_of_regular_excisedSlice hX hproper h.finite.toFinset
    (h.a_pos.trans hR.1) hpos hinside hdis ho.material (fun q hq ↦ (hi q hq).material)

/-- Select one strictly increasing subsequence, retaining an arbitrary
comparison predicate at the original slice index and the selected outer and
inner radii. In particular, the predicate can concern both the closed excised
domain and its open part simultaneously. -/
public theorem exists_excisedComparisonSequence_with_predicate
    {X : ℕ → M → E} {Y : N → E}
    (P : ℕ → ℝ → (E → ℝ) → Prop)
    (hfin : ∀ L : ℝ, 0 ≤ L → (Q ∩ closedBall 0 L).Finite)
    (hclosed : IsClosed Q) (hcap : ∀ q ∈ Q, 0 < cap q)
    (hX : ∀ j, ContMDiff IP 𝓘(ℝ, E) ∞ (X j)) (hproper : ∀ j, IsProperMap (X j))
    (hcomp : ∀ Z a b δ, ExcisedSliceBuffer Q cap Z a b δ →
      ∃ᶠ j in atTop, ∃ R ∈ Ioo a b, ∃ r : E → ℝ, (∀ q ∈ Q, r q ∈ Ioo (δ / 2) δ) ∧
        (∃ (ι : Type) (t : Finset ι) (c : ι → E) (s : ι → ℝ),
          IsRegularSeamFreeSphere (X j) Y t c s 0 R ∧
          ∀ q ∈ Z, IsRegularSeamFreeSphere (X j) Y t c s q (r q)) ∧
        P j R r) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ R r K,
      IsExcisedMaterialSequence Q cap (X ∘ j) Y R r K ∧
      ∀ n, P (j n) (R n) (r n) := by
  obtain ⟨a, b, δ, Z, hbuf, hsep, hstep, ha, hδ⟩ :=
    exists_excisedSliceBuffer_sequence hfin hcap
  obtain ⟨j, hj, hdata⟩ := extraction_forall_of_frequently fun n ↦
    hcomp (Z n) (a n) (b n) (δ n) (hbuf n)
  choose R hR r hr hreg hP using hdata
  have hsub (n : ℕ) : ∃ K : CompactSmoothSubsurface M ∞,
      K.carrier = X (j n) ⁻¹' (closedBall 0 (R n) \ ⋃ q ∈ Q, ball q (r n q)) ∧
      K.carrier \ K.ambientBoundary =
        X (j n) ⁻¹' (ball 0 (R n) \ ⋃ q ∈ Q, closedBall q (r n q)) := by
    obtain ⟨_, _, _, _, ho, hi⟩ := hreg n
    exact exists_subsurface_at_comparison_radii (hbuf n) (hX (j n)) (hproper (j n))
      (hR n) (hr n) ho hi
  choose K hK hU using hsub
  obtain ⟨hm, ht, hi, he⟩ := excisedSlice_exhaustion hclosed hsep hstep ha hδ hR hr
  refine ⟨j, hj, R, r, K, ⟨hm, ht, fun n ↦ (hbuf n).a_pos.trans (hR n).1,
    fun q hq ↦ ⟨fun n ↦ (half_pos (hbuf n).width_pos).trans (hr n q hq).1, hi q hq⟩,
    he, hK, hU, ?_⟩, hP⟩
  intro n
  obtain ⟨_, _, _, _, ho, hin⟩ := hreg n
  refine ⟨a n, b n, δ n, Z n, hbuf n, hR n, hr n, ?_⟩
  rintro y ρ (⟨rfl, rfl⟩ | ⟨hy, rfl⟩)
  · exact ⟨ho.material, ho.limit⟩
  · exact ⟨(hin y hy).material, (hin y hy).limit⟩

/-- Extract the actual transverse levels while retaining a comparison target that
may depend on *both* the outer and inner radii. This allows the positive holes
on p. 25 to be kept before the punctured ends are stretched. -/
public theorem exists_excisedComparisonSequence_with_target {X : ℕ → M → E} {Y : N → E}
    {L : Type*} [TopologicalSpace L] [ChartedSpace Plane L] (V : ℝ → (E → ℝ) → Set L)
    (hfin : ∀ L : ℝ, 0 ≤ L → (Q ∩ closedBall 0 L).Finite)
    (hclosed : IsClosed Q) (hcap : ∀ q ∈ Q, 0 < cap q)
    (hX : ∀ j, ContMDiff IP 𝓘(ℝ, E) ∞ (X j)) (hproper : ∀ j, IsProperMap (X j))
    (hcomp : ∀ Z a b δ, ExcisedSliceBuffer Q cap Z a b δ →
      ∃ᶠ j in atTop, ∃ R ∈ Ioo a b, ∃ r : E → ℝ, (∀ q ∈ Q, r q ∈ Ioo (δ / 2) δ) ∧
        (∃ (ι : Type) (t : Finset ι) (c : ι → E) (s : ι → ℝ),
          IsRegularSeamFreeSphere (X j) Y t c s 0 R ∧
          ∀ q ∈ Z, IsRegularSeamFreeSphere (X j) Y t c s q (r q)) ∧
        OpenPartsDiffeomorphic (X j ⁻¹' (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)))
          (V R r)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ R r P, IsExcisedMaterialSequence Q cap (X ∘ j) Y R r P ∧
      ∀ n, OpenPartsDiffeomorphic ((P n).carrier \ (P n).ambientBoundary)
        (V (R n) (r n)) := by
  obtain ⟨j, hj, R, r, K, hseq, hd⟩ :=
    exists_excisedComparisonSequence_with_predicate (X := X) (Y := Y)
      (fun i R r ↦
        OpenPartsDiffeomorphic (X i ⁻¹' (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)))
          (V R r))
      hfin hclosed hcap hX hproper hcomp
  refine ⟨j, hj, R, r, K, hseq, ?_⟩
  intro n
  rw [hseq.open_part n]
  exact hd n

/-- Arbitrarily late comparisons for each buffer suffice to select one
strictly increasing subsequence. The comparisons on the open parts retain
the full material preimages and the original limit map. -/
public theorem exists_excisedComparisonSequence {X : ℕ → M → E} {Y : N → E}
    (hfin : ∀ L : ℝ, 0 ≤ L → (Q ∩ closedBall 0 L).Finite)
    (hclosed : IsClosed Q) (hcap : ∀ q ∈ Q, 0 < cap q)
    (hX : ∀ j, ContMDiff IP 𝓘(ℝ, E) ∞ (X j)) (hproper : ∀ j, IsProperMap (X j))
    (hcomp : ∀ Z a b δ, ExcisedSliceBuffer Q cap Z a b δ →
      ∃ᶠ j in atTop, ∃ R ∈ Ioo a b, ∃ r : E → ℝ, (∀ q ∈ Q, r q ∈ Ioo (δ / 2) δ) ∧
        (∃ (ι : Type) (t : Finset ι) (c : ι → E) (s : ι → ℝ),
          IsRegularSeamFreeSphere (X j) Y t c s 0 R ∧
          ∀ q ∈ Z, IsRegularSeamFreeSphere (X j) Y t c s q (r q)) ∧
        OpenPartsDiffeomorphic (X j ⁻¹' (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)))
          (Y ⁻¹' (ball 0 R \ Q))) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ R r P, IsExcisedMaterialSequence Q cap (X ∘ j) Y R r P ∧
      ∀ n, OpenPartsDiffeomorphic ((P n).carrier \ (P n).ambientBoundary)
        (Y ⁻¹' (ball 0 (R n) \ Q)) :=
  exists_excisedComparisonSequence_with_target (fun R _ ↦ Y ⁻¹' (ball 0 R \ Q))
    hfin hclosed hcap hX hproper hcomp

end LeanGeometry.Ilmanen1995
