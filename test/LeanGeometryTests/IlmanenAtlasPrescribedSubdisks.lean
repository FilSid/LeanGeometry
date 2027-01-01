module

import LeanGeometry.Ilmanen1995.AtlasPrescribedSubdisks
import LeanGeometry.Ilmanen1995.BufferedNormalLifts
import Mathlib.Tactic.Linarith
import Mathlib.Util.AssertNoSorry

/-! # Filling a collar carried by the actual open normal lift -/

namespace LeanGeometryTests.IlmanenAtlasPrescribedSubdisks

open LeanGeometry.Ilmanen1995
open Filter Set MeasureTheory Metric TopologicalSpace
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)

variable {M : Type} {E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y : E} {T : ℝ}
    {m : ℝ → Measure E} {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d C L : ℝ} {B : ℝ → ℝ} {Q : Set E} {ε : ℝ}

-- First choose a scale and a budget for the excluded balls. On every late
-- slice, the very same lift carries all eligible annuli and escape paths.
example (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hd : d ≤ L) (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    {K : Set E} (hK : IsCompact K) (hKQ : K ⊆ Qᶜ) :
    ∃ δ > 0, ∀ a > 0, 2 * a ≤ δ → ∀ η > 0, ∃ I : Finset D.atlas.ι, ∀ᶠ j in atTop,
      let X := S (D.diag j)
      ∃ (u : Finset ℕ) (c : ℕ → E) (s : ℕ → ℝ)
        (V : Opens D.atlas.manifold) (U : Opens M) (e : Diffeomorph IP IP V U ∞),
        (∀ i ∈ u, 0 ≤ s i) ∧ (∑ i ∈ u, 2 * s i < η) ∧
        D.atlas.immersion ⁻¹' (K \ ⋃ i ∈ u, closedBall (c i) (s i)) ⊆ V ∧
        (∀ v : V, dist (X.position (e v).val) (D.atlas.immersion v.val) < a / 8 ∧
          ∃ i ∈ I, v.val ∈ range (D.atlas.ιMap i) ∧ (e v).val ∈ D.compSet i j) ∧
        (∀ v : U, X.position v.val - D.atlas.immersion (e.symm v).val ∈
          TauCeti.normalSubspace IP D.atlas.immersion (e.symm v).val) ∧
        ∀ x : V, let p := D.atlas.immersion x.val
          ball p (a / 8) ⊆ K → ∀ φ : ℂ → V,
          IsLocalDiffeomorphOn IC IP ∞ φ collarAnnulus → InjOn φ collarAnnulus →
          (∀ w ∈ collarAnnulus, dist (D.atlas.immersion (φ w).val) p ≤ 3 * a / 4) →
          x ∈ φ '' collarAnnulus →
          ∀ z : ℂ, (3 / 2 < ‖z‖ ∧ ‖z‖ < 9 / 4) → ∀ q : V,
          9 * a / 4 ≤ dist (D.atlas.immersion q.val) p → ∀ γ : Path (φ z) q,
          Disjoint (range γ) (φ '' sphere 0 (3 / 2)) →
          ∃ R : CollaredRegion M, R.ψ = (fun w ↦ (e (φ w)).val) ∧
            R.U ⊆ X.position ⁻¹' ball (X.position (e x).val) (2 * a) ∧
            ∃ _hcw : TauCeti.FiniteCWType ↥R.SigmaBar, TauCeti.eulerChar ↥R.SigmaBar = 1 ∧
            ∃ Φ : Diffeomorph IP IP R.uOpen CollaredRegion.modelDisk ∞,
              ∀ (w : ℂ) (hw : 2 ≤ ‖w‖ ∧ ‖w‖ < 9 / 4),
                (Φ ⟨R.ψ w, R.hψ_maps ⟨one_lt_two.trans_le hw.1, hw.2⟩⟩).val =
                  Complex.equivRealProdCLM w := by
  obtain ⟨δ, hδ, hfill⟩ := D.exists_prescribed_subdisks_of_lift h hsel hQ hd hε hK hKQ
  refine ⟨δ, hδ, fun a ha haδ η hη ↦ ?_⟩
  obtain ⟨I, hlift⟩ := D.eventually_hasNormalLift hsel hQ hε hK hKQ
    (by linarith : 0 < a / 8) hη
  refine ⟨I, ?_⟩
  filter_upwards [hfill, hlift] with j hfj hlj
  obtain ⟨u, c, s, hs, hsum, V, U, e, hV, he, hn⟩ := hlj
  refine ⟨u, c, s, V, U, e, hs, hsum, hV, he, hn, ?_⟩
  intro x p hx φ hφ hi hnear hxφ z hz q hfar γ hγ
  obtain ⟨R, heq, hU, _, hR⟩ := hfj V U e (a / 8) (fun v ↦ (he v).1) x
    (hx (mem_ball.mpr (he x).1)) a ha haδ φ hφ hi
    (fun w hw ↦ by linarith only [hnear w hw]) hxφ
    ⟨z, hz, range γ, isPreconnected_range γ.continuous, γ.source_mem_range, hγ,
      q, γ.target_mem_range, by linarith only [hfar]⟩
  exact ⟨R, heq, hU, hR⟩

assert_no_sorry UnconditionalShrinkerAtlasData.exists_prescribed_subdisks
assert_no_sorry UnconditionalShrinkerAtlasData.exists_prescribed_subdisks_of_lift

end LeanGeometryTests.IlmanenAtlasPrescribedSubdisks
