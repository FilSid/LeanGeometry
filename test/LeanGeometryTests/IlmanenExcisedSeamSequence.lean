module

import LeanGeometry.Ilmanen1995.ExcisedSeamSequence
import Mathlib.Util.AssertNoSorry

/-! # Avoiding a moving seam set on a sufficiently late diagonal -/

open LeanGeometry.Ilmanen1995 Filter Metric Set
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

example {M N E ι : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [TopologicalSpace N] [ChartedSpace Plane N] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SecondCountableTopology M] [SecondCountableTopology N]
    [IsManifold IP ∞ M] [IsManifold IP ∞ N] [ProperSpace E]
    {Q : Set E} {cap : E → ℝ} {F : ℕ → M → E} {G : N → E}
    (hfin : ∀ L : ℝ, 0 ≤ L → (Q ∩ closedBall 0 L).Finite)
    (hclosed : IsClosed Q) (hcap : ∀ q ∈ Q, 0 < cap q)
    (hF : ∀ j, ContMDiff IP 𝓘(ℝ, E) ∞ (F j)) (hproper : ∀ j, IsProperMap (F j))
    (hG : ContMDiff IP 𝓘(ℝ, E) ∞ G)
    (L : ℕ → ℕ) (Z : ℕ → Set E)
    (hcover : ∀ A a b δ, ExcisedSliceBuffer Q cap A a b δ →
      ∀ᶠ i in atTop, ∃ (t : Finset ι) (c : ι → E) (s : ι → ℝ),
        Z i ⊆ (⋃ k ∈ t, closedBall (c k) (s k)) ∧
        (∀ k ∈ t, 0 ≤ s k) ∧ ∑ k ∈ t, 2 * s k < min (b - a) (δ / 2)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ R r P, IsExcisedMaterialSequence Q cap (F ∘ j) G R r P ∧
      ∀ n, L n < j n ∧ ∀ x ∈ Z (j n), dist x 0 ≠ R n ∧
        ∀ q ∈ Q ∩ closedBall 0 (R n), dist x q ≠ r n q := by
  let H (n i : ℕ) (_ : Set E) (_ _ _ : ℝ) (t : Finset ι) (c : ι → E) (s : ι → ℝ) :=
    L n < i ∧ Z i ⊆ ⋃ k ∈ t, closedBall (c k) (s k)
  obtain ⟨j, hj, R, r, P, hseq, hcuts⟩ :=
    exists_excisedSeamSequence hfin hclosed hcap hF hproper hG H (by
      intro n A a b δ hbuf
      apply Eventually.frequently
      filter_upwards [eventually_gt_atTop (L n), hcover A a b δ hbuf] with i hi hc
      obtain ⟨t, c, s, hz, hs, hsum⟩ := hc
      exact ⟨t, c, s, ⟨hi, hz⟩, hs, hsum⟩)
  refine ⟨j, hj, R, r, P, hseq, ?_⟩
  intro n
  obtain ⟨A, a, b, δ, t, c, s, hbuf, hR, _, ⟨hL, hZ⟩, _, _, hout, hin⟩ := hcuts n
  refine ⟨hL, ?_⟩
  intro x hx
  obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp (hZ hx)
  refine ⟨fun he ↦ disjoint_left.mp (hout.disjoint k hk) (mem_sphere.mpr he) hxk, ?_⟩
  rw [hbuf.inter_closedBall_eq (Ioo_subset_Icc_self hR)]
  exact fun q hq he ↦ disjoint_left.mp ((hin q hq).disjoint k hk) (mem_sphere.mpr he) hxk

assert_no_sorry LeanGeometry.Ilmanen1995.exists_excisedSeamSequence
