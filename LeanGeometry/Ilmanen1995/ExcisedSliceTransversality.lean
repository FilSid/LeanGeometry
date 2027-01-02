module

public import LeanGeometry.Ilmanen1995.ExcisedSliceBuffers
public import LeanGeometry.Ilmanen1995.ExcisedSliceRadii
public import LeanGeometry.Ilmanen1995.ExcisedSliceSublevel

/-! # Transverse excised material slices

In the choice on p. 24 of Ilmanen (1995), a single diameter budget permits
each boundary sphere to miss all the seam balls. The buffer leaves the
active set of punctures unchanged as every sphere moves independently.
-/

namespace LeanGeometry.Ilmanen1995

open Set Metric
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M N E ι : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [TopologicalSpace N] [ChartedSpace Plane N] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The sphere avoids the closed seam balls and is a regular cut for
the material and limiting surfaces at the very same radius. -/
public structure IsRegularSeamFreeSphere (F : M → E) (G : N → E)
    (t : Finset ι) (c : ι → E) (s : ι → ℝ) (y : E) (r : ℝ) : Prop where
  disjoint : ∀ j ∈ t, Disjoint (sphere y r) (closedBall (c j) (s j))
  material : ∀ x, dist (F x) y ^ 2 = r ^ 2 → mvfderiv IP (fun z ↦ dist (F z) y ^ 2) x ≠ 0
  limit : ∀ x, dist (G x) y ^ 2 = r ^ 2 → mvfderiv IP (fun z ↦ dist (G z) y ^ 2) x ≠ 0

variable [LindelofSpace M] [LindelofSpace N] [IsManifold IP ∞ M] [IsManifold IP ∞ N]
    {F : M → E} {G : N → E} {Q A : Set E} {cap : E → ℝ} {a b δ : ℝ}

private theorem exists_isRegularSeamFreeSphere
    (hF : ContMDiff IP 𝓘(ℝ, E) ∞ F) (hG : ContMDiff IP 𝓘(ℝ, E) ∞ G)
    (t : Finset ι) (c : ι → E) (s : ι → ℝ) (hs : ∀ j ∈ t, 0 ≤ s j)
    (ha : 0 ≤ a) (hsum : ∑ j ∈ t, 2 * s j < b - a) (y : E) :
    ∃ r ∈ Ioo a b, IsRegularSeamFreeSphere F G t c s y r := by
  obtain ⟨r, hr, hdis, hmat, hlim⟩ := exists_regular_radius_avoiding_closedBalls
    (hF.of_le (by simp)) (hG.of_le (by simp)) y t c s ha hs hsum
  exact ⟨r, hr, hdis, hmat, hlim⟩

/-- Select the outer and inner radii simultaneously and identify both the compact
surface and its open part using all centers of the concentration set. -/
public theorem ExcisedSliceBuffer.exists_transverse_excisedSlice [ProperSpace E]
    (h : ExcisedSliceBuffer Q cap A a b δ)
    (hF : ContMDiff IP 𝓘(ℝ, E) ∞ F) (hproper : IsProperMap F)
    (hG : ContMDiff IP 𝓘(ℝ, E) ∞ G)
    (t : Finset ι) (c : ι → E) (s : ι → ℝ) (hs : ∀ j ∈ t, 0 ≤ s j)
    (hsum : ∑ j ∈ t, 2 * s j < min (b - a) (δ / 2)) :
    ∃ R ∈ Ioo a b, ∃ r : E → ℝ, (∀ q ∈ Q, r q ∈ Ioo (δ / 2) δ) ∧
      IsRegularSeamFreeSphere F G t c s 0 R ∧
      (∀ q ∈ A, IsRegularSeamFreeSphere F G t c s q (r q)) ∧
      ∃ P : CompactSmoothSubsurface M ∞,
        P.carrier = F ⁻¹' (closedBall 0 R \ ⋃ q ∈ Q, ball q (r q)) ∧
        P.carrier \ P.ambientBoundary = F ⁻¹' (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)) := by
  obtain ⟨hOut, hIn⟩ := lt_min_iff.mp hsum
  obtain ⟨R, hR, hcut⟩ := exists_isRegularSeamFreeSphere hF hG t c s hs h.a_pos.le hOut 0
  have hδ := half_pos h.width_pos
  have hwidth : ∑ j ∈ t, 2 * s j < δ - δ / 2 := by rwa [sub_half]
  choose r hr hreg using exists_isRegularSeamFreeSphere hF hG t c s hs hδ.le hwidth
  refine ⟨R, hR, r, fun q _ ↦ hr q, hcut, fun q _ ↦ hreg q, ?_⟩
  have hsmall (q : E) : closedBall q (r q) ⊆ closedBall q (4 * δ) :=
    closedBall_subset_closedBall (by linarith only [h.width_pos, (hr q).2])
  have hout : closedBall (0 : E) R ⊆ closedBall 0 b := closedBall_subset_closedBall hR.2.le
  rw [h.sdiff_biUnion hout (U := fun q ↦ ball q (r q))
        (fun q _ ↦ ball_subset_closedBall.trans (hsmall q)),
      h.sdiff_biUnion (ball_subset_closedBall.trans hout) (U := fun q ↦ closedBall q (r q))
        (fun q _ ↦ hsmall q)]
  let u := h.finite.toFinset
  have hu : (u : Set E) = A := h.finite.coe_toFinset
  have hdis : A.PairwiseDisjoint (fun q ↦ closedBall q (r q)) :=
    h.disjoint.mono_on fun q _ ↦ hsmall q
  have hinside (q : E) (hq : q ∈ A) : closedBall q (r q) ⊆ ball 0 R :=
    (hsmall q).trans ((h.inside q hq).trans (ball_subset_ball hR.1.le))
  rw [← hu] at hdis hinside ⊢
  exact exists_compactSmoothSubsurface_of_regular_excisedSlice hF hproper u (h.a_pos.trans hR.1)
    (fun q _ ↦ hδ.trans (hr q).1) hinside hdis hcut.material (fun q _ ↦ (hreg q).material)

end LeanGeometry.Ilmanen1995
