module

import LeanGeometry.Ilmanen1995.ExcisedSliceTransversality
import Mathlib.Util.AssertNoSorry

/-! # Testing the excised slice on the full concentration set -/

open LeanGeometry.Ilmanen1995 Metric Set
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M N E ι : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [TopologicalSpace N] [ChartedSpace Plane N] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : M → E} {G : N → E}

example {t : Finset ι} {c : ι → E} {s : ι → ℝ} {y : E} {r : ℝ}
    (h : IsRegularSeamFreeSphere F G t c s y r) :
    (∀ j ∈ t, Disjoint (sphere y r) (closedBall (c j) (s j))) ∧
    (∀ x, dist (F x) y ^ 2 = r ^ 2 → mvfderiv IP (fun z ↦ dist (F z) y ^ 2) x ≠ 0) ∧
    (∀ x, dist (G x) y ^ 2 = r ^ 2 → mvfderiv IP (fun z ↦ dist (G z) y ^ 2) x ≠ 0) :=
  ⟨h.disjoint, h.material, h.limit⟩

example [SecondCountableTopology M] [SecondCountableTopology N]
    [IsManifold IP ∞ M] [IsManifold IP ∞ N] [ProperSpace E]
    {Q A : Set E} {cap : E → ℝ} {a b δ : ℝ} (h : ExcisedSliceBuffer Q cap A a b δ)
    (hF : ContMDiff IP 𝓘(ℝ, E) ∞ F) (hproper : IsProperMap F)
    (hG : ContMDiff IP 𝓘(ℝ, E) ∞ G)
    (t : Finset ι) (c : ι → E) (s : ι → ℝ) (hs : ∀ j ∈ t, 0 ≤ s j)
    (hsum : ∑ j ∈ t, 2 * s j < min (b - a) (δ / 2)) :
    ∃ R ∈ Ioo a b, ∃ r : E → ℝ, (∀ q ∈ Q, r q ∈ Ioo (δ / 2) δ) ∧
      IsRegularSeamFreeSphere F G t c s 0 R ∧
      (∀ q ∈ A, IsRegularSeamFreeSphere F G t c s q (r q)) ∧
      ∃ P : CompactSmoothSubsurface M ∞,
        P.carrier = F ⁻¹' (closedBall 0 R \ ⋃ q ∈ Q, ball q (r q)) ∧
        P.carrier \ P.ambientBoundary = F ⁻¹' (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)) :=
  h.exists_transverse_excisedSlice hF hproper hG t c s hs hsum

assert_no_sorry LeanGeometry.Ilmanen1995.IsRegularSeamFreeSphere
assert_no_sorry LeanGeometry.Ilmanen1995.ExcisedSliceBuffer.exists_transverse_excisedSlice
