module

public import LeanGeometry.Ilmanen1995.GraphDiskSelection
public import LeanGeometry.Ilmanen1995.UniformHalfBall
import Mathlib.Tactic.Positivity

/-! # The punctured half-ball and (23) on the same atlas

The gluing data are kept on the final sequence, pulled back by one fixed
diffeomorphism. This lets both estimates use exactly the same measures.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E X : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [BorelSpace M] [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {F : ℝ × M → E} {μ : ℝ → Measure M}
    {y : E} {T D : ℝ} {G : ℕ} {k t : ℕ → ℝ} {ν : ℝ → Measure E}
    {Q : Set E} {θ : E → ℝ} {f : X → E} {A : EmbeddedShrinkerChartAtlas E}

/-- The selections realizing the graph disks also give the alternatives
of Lemma 12 for the actual components at half the prescribed radius. -/
public theorem HasGraphDiskSelection.half_balls
    (h : HasGraphDiskSelection F μ y T D G k t ν Q θ f A) :
    ∃ (S : ℕ → ProperImmersedSurfaceSlice M E) (Λ : Measure E)
        (W : Measure (SurfaceVarifoldPoint E)),
      (∀ n, (S n).position = fun x ↦ (k n)⁻¹ • (F (T + k n ^ 2 * t n,x) - y)) ∧
      VagueMeasureTendsto (fun n ↦ (S n).curvatureEnergyMeasure) atTop Λ ∧
      VagueMeasureTendsto (fun n ↦ (S n).varifold) atTop W ∧
      Q = {p | ENNReal.ofReal (branchedConcentrationThreshold D ^ 2) ≤ Λ {p}} ∧
      HasSelectedAtlas S W ν θ Q A ∧
      ∃ σ ∈ Ioo (0 : ℝ) 1, ∃ K > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
        HasSelectedGraphWindows S W Λ (ν (-1)) Q θ f A D σ K ε₀ ∧
        ∀ ε ∈ Ioc 0 ε₀, ∀ (q : E) (r R : ℝ), 0 < R → r ∈ Ioc 0 (ε/R) →
          ball q r ⊆ ball 0 R → Λ (ball q r \ {q}) < ENNReal.ofReal (ε ^ 2) →
          ∀ x ∈ A.immersion ⁻¹' (ball q (r / 2) \ {q}),
            ∀ U : Opens A.manifold, (U : Set A.manifold) =
              connectedComponentIn (A.immersion ⁻¹' (ball q (r / 2) \ {q})) x →
            A.HasHalfBallComponent q r (sliceLengthFactor D) C₁ ε U := by
  obtain ⟨W, Z, τ, P, d, Λ, S, hd, hi, hreg, hsel, hQ, hA, σ,hσ,K,hK,e,he,hu⟩ := h
  obtain ⟨_, _, _, hpos, hv, _, hΛ, _⟩ := hsel.1
  obtain ⟨C₁,hC₁,a,ha,hball⟩ := exists_uniform_half_ball D
  refine ⟨S,Λ,W,fun n ↦ (hpos n).2.2.1,hΛ,hv,hQ.1,hA,σ,hσ,K,hK,C₁,hC₁,
    min e (min a (branchedConcentrationThreshold D)),
    lt_min he (lt_min ha (branchedConcentrationThreshold_pos D)),?_,?_⟩
  · exact fun {_} hε ↦ hu ⟨hε.1, hε.2.trans (min_le_left ..)⟩
  obtain ⟨M₀, t₀, hT₂, hSC, c₀, hM₀, m₀, hB₀, hn₀, b, L, rfl, _⟩ := hA
  let _ : W.Regular := hi.2.1
  let _ : Λ.Regular := hreg
  have hD := hd.1.trans hd.2
  have hC : 0 ≤ gaussianBallGrowthConstant * D := by
    unfold gaussianBallGrowthConstant
    positivity
  have hs := HasGaussianBlowupSelection.pullback b hsel hi.2.2.2.1 hC
  have hq := HasCurvatureConcentrationSet.pullback b hQ
  intro ε hε q r R hR hr hb hm
  have hε' := le_min_iff.mp (hε.2.trans (min_le_right ..))
  exact hball L hi hs hd.2 hq ⟨hε.1,hε'.2⟩ hε'.1 hR hr hb hm

end LeanGeometry.Ilmanen1995
