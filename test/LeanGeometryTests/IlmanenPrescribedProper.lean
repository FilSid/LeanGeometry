module

import LeanGeometry.Ilmanen1995.PrescribedProper
import LeanGeometry.Ilmanen1995.PrescribedDichotomy
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.PrescribedProper

open LeanGeometry.Ilmanen1995
open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "basis" => Module.Basis.finTwoProd ℝ

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ν : ℝ → Measure E} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} {θ : E → ℝ} {Q : Set E}
    {B : ℝ → ℝ} {ε₀ ε R r η : ℝ} {q : E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)

example
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε₀ B)
    (hε : ε ∈ Ioc 0 ε₀) (hR : 0 < R) (hr : r ∈ Ioc 0 (ε / R))
    (hball : ball q r ⊆ ball 0 R)
    (hsmall : Λ (ball q r \ {q}) < ENNReal.ofReal (ε ^ 2))
    (hη : η < 1 / 2)
    (hlocal : ∀ y : D.atlas.manifold, ∀ s > 0, s * R ≤ ε →
      closedBall (D.atlas.immersion y) s ⊆ ball 0 R \ Q →
      Λ (closedBall (D.atlas.immersion y) s) < ENNReal.ofReal (ε ^ 2) →
      let i := D.atlas.chosenIdx y
      Real.sqrt (chartSecondFundamentalSq (D.atlas.G i) basis (D.atlas.sheetChart i y)) * s ≤ η)
    (x : D.atlas.manifold)
    (hx : x ∈ D.atlas.immersion ⁻¹' (ball q (r / 2) \ {q}))
    (U : TopologicalSpace.Opens D.atlas.manifold)
    (hU : (U : Set D.atlas.manifold) =
      connectedComponentIn (D.atlas.immersion ⁻¹' (ball q (r / 2) \ {q})) x) :
    Nonempty (U ≃ₜ ↥(ball (0 : ℂ) 1)) ∨
      (Nonempty (U ≃ₜ ↥(ball (0 : ℂ) 1 \ {0})) ∧
      ∃ g : U → ↥(ball q (r / 2) \ {q}), (∀ z, (g z : E) = D.atlas.immersion z.val) ∧
        IsProperMap g ∧ ContMDiff IP 𝓘(ℝ, E) ∞ (Subtype.val ∘ g) ∧
        ∀ z, Injective (mfderiv IP 𝓘(ℝ, E) (Subtype.val ∘ g) z)) := by
  rcases D.prescribed_disk_or_annulus hQ hε hR hr hball hsmall hη hlocal x hx U hU with
    ⟨_, _, e, _⟩ | ⟨_, ha⟩
  · exact Or.inl ⟨e⟩
  have haway : ball q r \ {q} ⊆ Qᶜ := by
    intro z hz hzQ
    rw [hQ.1] at hzQ
    exact hsmall.not_ge ((ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.1.le hε.2 2)).trans
      (le_trans hzQ (measure_mono (singleton_subset_iff.mpr hz))))
  have hhalf := (sdiff_subset_sdiff_left (ball_subset_ball (half_le_self hr.1.le))).trans haway
  exact Or.inr ⟨ha, D.component_proper_immersion hhalf hx U hU⟩

assert_no_sorry UnconditionalShrinkerAtlasData.component_proper_immersion

end LeanGeometryTests.PrescribedProper
