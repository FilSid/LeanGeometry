module

import LeanGeometry.Ilmanen1995.BufferedNormalLifts
import LeanGeometry.Ilmanen1995.AtlasMaterialCuts
import Mathlib.Util.AssertNoSorry

/-! # Lift every active limit sphere on the selected physical slices -/

namespace LeanGeometryTests.IlmanenBufferedNormalLifts

open LeanGeometry.Ilmanen1995
open Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M : Type} {E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y : E} {T : ℝ}
    {m : ℝ → Measure E} {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d C L : ℝ} {B : ℝ → ℝ}

example (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hd : d ≤ L) {ζ η : ℕ → ℝ} (hζ : ∀ n, 0 < ζ n) (hη : ∀ n, 0 < η n) :
    ∃ (Q : Set E) (D : UnconditionalShrinkerAtlasData M E S W ν θ Q) (l : ℕ → ℕ)
      (cap : E → ℝ) (R : ℕ → ℝ) (r : ℕ → E → ℝ) (P : ℕ → CompactSmoothSubsurface M ∞),
      StrictMono l ∧ Tendsto (t ∘ l) atTop (𝓝 (-1)) ∧
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q (branchedConcentrationThreshold L) B ∧
      IsExcisedMaterialSequence Q cap (fun n ↦ (S (l n)).position) D.atlas.immersion R r P ∧
      ∀ n, ∃ (V : Opens D.atlas.manifold) (U : Opens M) (e : Diffeomorph IP IP V U ∞),
        D.atlas.immersion ⁻¹'
          (sphere 0 (R n) ∪ ⋃ q ∈ Q ∩ closedBall 0 (R n), sphere q (r n q)) ⊆ V ∧
        (∀ z : V, dist (parabolicMaterialPosition y T (k (l n)) F (t (l n), (e z).val))
          (D.atlas.immersion z.val) < ζ n) ∧
        ∀ x : U, (S (l n)).position x.val - D.atlas.immersion (e.symm x).val ∈
          TauCeti.normalSubspace IP D.atlas.immersion (e.symm x).val := by
  obtain ⟨Q, hQ, D, hdiag, _⟩ := h.exists_atlas_with_nested_cuts hsel hd
  obtain ⟨j, cap, R, r, P, hj, hseq, hl⟩ :=
    D.exists_normal_lifts_and_excisions h hsel hQ
      (L := L) ⟨branchedConcentrationThreshold_pos _, le_rfl⟩ hζ hη
  refine ⟨Q, D, D.diag ∘ j, cap, R, r, P, D.strictMono_diag.comp hj,
    hdiag.1.2.2.1.comp hj.tendsto_atTop, hQ, hseq, fun n ↦ ?_⟩
  obtain ⟨Z, a, b, δ, u, c, s, I, H, hR, hr, _, _, ⟨V, U, e, hV, hc, hn⟩, ho, hi, _⟩ := hl n
  refine ⟨V, U, e, ?_, fun z ↦ ?_, hn⟩
  · rw [H.inter_closedBall_eq (Ioo_subset_Icc_self hR)]
    exact (preimage_mono (H.spheres_subset_of_seamFree hR hr ho hi)).trans hV
  · have hdist := (hc z).1
    rw [(hsel.1.2.2.2.1 (D.diag (j n))).2.2.1] at hdist
    exact hdist

assert_no_sorry ExcisedSliceBuffer.spheres_subset_of_seamFree
assert_no_sorry UnconditionalShrinkerAtlasData.eventually_exists_subsurface_lift
assert_no_sorry UnconditionalShrinkerAtlasData.HasNormalLift
assert_no_sorry UnconditionalShrinkerAtlasData.eventually_hasNormalLift
assert_no_sorry UnconditionalShrinkerAtlasData.exists_normal_lifts_and_excisions

end LeanGeometryTests.IlmanenBufferedNormalLifts
