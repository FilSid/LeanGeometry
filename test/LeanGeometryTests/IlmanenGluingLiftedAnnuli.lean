module

import LeanGeometry.Ilmanen1995.GluingLiftedAnnuli
import Mathlib.Tactic.Linarith
import Mathlib.Util.AssertNoSorry

/-! # Gluing an open-image lift with small disks in a common ambient space -/

namespace LeanGeometryTests.IlmanenGluingLiftedAnnuli

open LeanGeometry.Ilmanen1995 LeanGeometry.Ilmanen1995.CollaredRegion
open Function Metric Set TopologicalSpace TauCeti
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M N E H P ι : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [T2Space N] [ChartedSpace H N]
    [MetricSpace P] [Finite ι]

-- Compare points before and after extending the lift. No connectedness of the
-- exterior or separation of the material images is assumed.
example (V : Opens N)
    (F : ι → CollaredRegion M) [∀ i, FiniteCWType ↥(F i).SigmaBar]
    (hχ : ∀ i, eulerChar ↥(F i).SigmaBar = 1)
    (T : ι → Opens N) (k : ∀ i, Diffeomorph J IP (T i) modelDisk ∞)
    (e : ι → OpenPartialHomeomorph N ℂ)
    (hs : ∀ i, (e i).source = T i) (ht : ∀ i, (e i).target = ball 0 (9 / 4))
    (he : ∀ i (x : T i), e i x.val = Complex.equivRealProdCLM.symm (k i x).val)
    (hT : Pairwise (Disjoint on fun i ↦ (T i : Set N))) (hTV : ∀ i, T i ≤ V)
    {W : Set N} (hW : IsOpen W) (Φ : N → M) (hI : IsOpen (Φ '' W))
    (d : Diffeomorph J IP (⟨W, hW⟩ : Opens N) (⟨Φ '' W, hI⟩ : Opens M) ∞)
    (hd : ∀ y, (d y).val = Φ y.val)
    (hBW : (V : Set N) \ ⋃ i, (e i).symm '' closedBall 0 2 ⊆ W)
    (hann : ∀ i, (e i).symm '' collarAnnulus ⊆ W)
    (hψ : ∀ i, EqOn (F i).ψ (Φ ∘ (e i).symm) collarAnnulus)
    (f : M → P) (u : N → P) (hu : Continuous u) (p : ι → P) {ε : ℝ} (hε : 0 < ε)
    (hdist : ∀ y ∈ W, dist (f (Φ y)) (u y) < ε)
    (hsub : ∀ i, (F i).U ⊆ f ⁻¹' ball (p i) ε)
    (hTsub : ∀ i, (T i : Set N) ⊆ u ⁻¹' ball (p i) ε)
    (hsize : ∀ y ∈ V, ∃ z ∈ connectedComponentIn (V : Set N) y, 6 * ε ≤ dist (u z) (u y)) :
    let B := (V : Set N) \ ⋃ i, (e i).symm '' closedBall 0 2
    Pairwise (Disjoint on fun i ↦ (F i).U) ∧
    ∃ U : Opens M, (U : Set M) = Φ '' B ∪ ⋃ i, (F i).U ∧
      ∃ G : Diffeomorph J IP V U ∞,
        (∀ y : V, y.val ∈ B → (G y).val = Φ y.val) ∧
        ∀ y : V, dist (f (G y).val) (u y.val) < 2 * ε := by
  intro B
  have hloc := isLocalDiffeomorphOn_of_diffeomorph_opens d hd
  have hinj : InjOn Φ W := by
    intro y hy z hz hyz
    have heq : d ⟨y, hy⟩ = d ⟨z, hz⟩ := Subtype.ext (by rw [hd, hd]; exact hyz)
    exact congrArg Subtype.val (d.injective heq)
  let K := fun i ↦ u ⁻¹' ball (p i) (2 * ε)
  let K' := fun i ↦ u ⁻¹' ball (p i) (4 * ε)
  have hKK' (i) : K i ⊆ K' i := preimage_mono (ball_subset_ball (by linarith))
  have hmap (i) (y) (hy : y ∈ W) (hx : Φ y ∈ f ⁻¹' ball (p i) ε) : y ∈ K i := by
    have h₁ := hdist y hy
    rw [dist_comm] at h₁
    apply mem_ball.mpr
    linarith [dist_triangle (u y) (f (Φ y)) (p i), mem_ball.mp hx]
  have hsmall (i j) (h : (closure (K i) ∩ T j).Nonempty) : (T j : Set N) ⊆ K' i := by
    obtain ⟨x, hx, hxT⟩ := h
    have hcl : closure (K i) ⊆ u ⁻¹' closedBall (p i) (2 * ε) :=
      closure_minimal (preimage_mono ball_subset_closedBall) (isClosed_closedBall.preimage hu)
    intro y hy
    have h₁ := mem_ball.mp (hTsub j hxT)
    rw [dist_comm] at h₁
    apply mem_ball.mpr
    linarith [dist_triangle (u y) (p j) (u x), dist_triangle (u y) (u x) (p i),
      mem_ball.mp (hTsub j hy), mem_closedBall.mp (hcl hx)]
  have hlarge (i) (y) (hy : y ∈ V) (hyk : y ∈ K i) :
      ¬ connectedComponentIn (V : Set N) y ⊆ K' i := by
    intro h
    obtain ⟨z, hz, hd⟩ := hsize y hy
    have h₁ := mem_ball.mp hyk
    rw [dist_comm] at h₁
    linarith [dist_triangle (u z) (p i) (u y), mem_ball.mp (h hz)]
  obtain ⟨hsep, U, hU, G, hG, _, _, hcontrol⟩ :=
    exists_diffeomorph_of_lifted_annuli V F hχ T k e hs ht he hT hTV Φ hloc hinj hBW
      hann hψ hsub hKK' hmap hsmall hlarge
  refine ⟨hsep, U, hU, G, hG, ?_⟩
  intro y
  by_cases h : y.val ∈ ⋃ i, (e i).symm '' closedBall 0 2
  · obtain ⟨i, hi⟩ := mem_iUnion.mp h
    have hy : y.val ∈ T i := ((thinDiskCollar_overlap T k e hs ht he hT).2.2.1 i).2 hi
    have h₁ := mem_ball.mp (hTsub i hy)
    rw [dist_comm] at h₁
    linarith [dist_triangle (f (G y).val) (p i) (u y.val), mem_ball.mp (hcontrol i y hy)]
  · have hy : y.val ∈ B := ⟨y.property, h⟩
    rw [hG y hy]
    linarith [hdist y.val (hBW hy)]

assert_no_sorry isLocalDiffeomorphOn_of_diffeomorph_opens
assert_no_sorry exists_diffeomorph_of_lifted_annuli

end LeanGeometryTests.IlmanenGluingLiftedAnnuli
