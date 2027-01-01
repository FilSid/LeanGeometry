module

import LeanGeometry.Ilmanen1995.Theorem1Exhaustion
import LeanGeometry.Ilmanen1995.SelectedHalfBall
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenSelectedHalfBall

open LeanGeometry.Ilmanen1995
open Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

universe uE

variable {M : Type*} {E : Type uE} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s, w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s, x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u, x))
      (materialImmersionMeanCurvature (fun w ↦ F (s, w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hSix : ∀ z : E, ∀ q > 0,
      (∫⁻ w in ball z q, (Nat.card ↥((fun x ↦ F (0, x)) ⁻¹' {w}) : ℝ≥0∞) ∂μHE[2]) ≤
        ENNReal.ofReal (D * Real.pi * q ^ 2))
    (hfin : materialTwiceCappedGenus ∞ (univ : Set M) ≠ ⊤) (hT : 0 < T)
    (k : ℕ → ℝ) (hp : ∀ n, 0 < k n) (hz : Tendsto k atTop (𝓝 0))
    {ν : ℝ → Measure E}
    (hν : ∀ s < 0, (ν s).Regular ∧
      VagueMeasureTendsto (fun n ↦ parabolicAreaFlowRescale y T (k n)
        (fun u ↦ (smoothFlowArea F hF u).map (fun x ↦ F (u, x))) s) atTop (ν s))

include hImm hProper hFlow hD hSix hfin hT hp hz hν

/-- The selected material positions agree pointwise with the projected
maps. The inclusion, gluing, and graph estimates refer to the same atlas. -/
private theorem common_half_ball_and_graphs :
    let G := (materialTwiceCappedGenus ∞ (univ : Set M)).toNat
    ∃ (j : ℕ → ℕ) (t : ℕ → ℝ) (Q : Set E) (θ : E → ℝ)
        (X : Type uE) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (f : X → E),
      letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
      let H := fun n x ↦ (k (j n))⁻¹ • (F (T + k (j n) ^ 2 * t n, x) - y)
      StrictMono j ∧ Tendsto t atTop (𝓝 (-1)) ∧ HasBranchedShrinkerCuts ν Q θ G H f ∧
      ∃ cap R r K, IsExcisedMaterialSequence Q cap H f R r K ∧
        ∃ (A : EmbeddedShrinkerChartAtlas E) (U : Opens X)
          (b : Diffeomorph IP IP A.manifold U ∞),
          (U : Set X) = f ⁻¹' Qᶜ ∧ (∀ z, f (b z).val = A.immersion z) ∧
          (∀ n, let C := closedBall (0 : E) (R n) \ ⋃ q ∈ Q, ball q (r n q)
            let O := ball (0 : E) (R n) \ ⋃ q ∈ Q, closedBall q (r n q)
            HasSmallProjectedCut A (H n) C O (1 / R n)) ∧
          ∃ (S : ℕ → ProperImmersedSurfaceSlice M E) (Λ : Measure E)
              (W : Measure (SurfaceVarifoldPoint E)),
            (∀ n, (S n).position = H n) ∧ HasSelectedAtlas S W ν θ Q A ∧
            VagueMeasureTendsto (fun n ↦ (S n).curvatureEnergyMeasure) atTop Λ ∧
            Q = {p | ENNReal.ofReal (branchedConcentrationThreshold D ^ 2) ≤ Λ {p}} ∧
            ∃ σ ∈ Ioo (0 : ℝ) 1, ∃ K > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
              HasSelectedGraphWindows S W Λ (ν (-1)) Q θ f A D σ K ε₀ ∧
              ∀ ε ∈ Ioc 0 ε₀, ∀ (q : E) (r R : ℝ), 0 < R → r ∈ Ioc 0 (ε/R) →
                ball q r ⊆ ball 0 R → Λ (ball q r \ {q}) < ENNReal.ofReal (ε ^ 2) →
                ∀ x ∈ A.immersion ⁻¹' (ball q (r / 2) \ {q}),
                  ∀ V : Opens A.manifold, (V : Set A.manifold) =
                    connectedComponentIn (A.immersion ⁻¹' (ball q (r / 2) \ {q})) x →
                  A.HasHalfBallComponent q r (sliceLengthFactor D) C₁ ε V := by
  intro G
  obtain ⟨j, t, Q, θ, X, tX, cX, f, hj, hflow, _, _, _, _, hf, _, _,
      cap, R, r, K, _, hseq, _, _, _, _, _, _, ⟨A, U, b, hw, hb, hg, hp'⟩, _⟩ :=
    theorem1_material_immersion_exhaustion_with_graph_disks F hF hImm hProper hFlow y
      hD hSix hfin hT k hp hz hν
  obtain ⟨S, Λ, W, hpos, hv, _, hQ, hA, hu⟩ := hg.half_balls
  exact ⟨j,t,Q,θ,X,tX,cX,f,hj,hflow.time_tendsto,hf,cap,R,r,K,hseq,A,U,b,hw,hb,
    fun n ↦ (hp' n).1,S,Λ,W,hpos,hA,hv,hQ,hu⟩

assert_no_sorry HasGraphDiskSelection.half_balls
assert_no_sorry common_half_ball_and_graphs

end LeanGeometryTests.IlmanenSelectedHalfBall
