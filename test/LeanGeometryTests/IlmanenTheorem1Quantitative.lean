module

import LeanGeometry.MeanCurvatureFlow.TangentFlow.BranchedShrinker
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenTheorem1Quantitative

open LeanGeometry.Ilmanen1995
open Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

universe uE uM

variable {M : Type uM} {E : Type uE} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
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


set_option maxHeartbeats 1200000 in
example :
    ∃ (j : ℕ → ℕ) (t : ℕ → ℝ) (Q : Set E) (θ : E → ℝ)
      (X : Type uE) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (f : X → E),
      letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
      let H := fun n x ↦ (k (j n))⁻¹ • (F (T + k (j n) ^ 2 * t n, x) - y)
      StrictMono j ∧
      (∀ q ∈ Q, ∃ δ > 0, ∀ r ∈ Ioc 0 δ, HasAnnularDegreesAt (ν (-1)) f q r) ∧
      ∃ (S : ℕ → ProperImmersedSurfaceSlice M E) (W : Measure (SurfaceVarifoldPoint E))
        (Λ : Measure E) (A : EmbeddedShrinkerChartAtlas E) (U : Opens X)
        (b : Diffeomorph IP IP A.manifold U ∞),
        (∀ n, (S n).position = H n) ∧
        VagueMeasureTendsto (fun n ↦ (S n).curvatureEnergyMeasure) atTop Λ ∧
        VagueMeasureTendsto (fun n ↦ (S n).varifold) atTop W ∧
        (∀ z, f (b z).val = A.immersion z) ∧
        ∃ e ∈ Ioc 0 (windowTolerance D), ∃ C₁ > (0:ℝ), ∃ C₂ > (0:ℝ),
          Q = {p | ENNReal.ofReal (e^2) ≤ Λ {p}} ∧
          (∀ p ∈ (ν (-1)).support \ Q,
            ∀ᶠ r in 𝓝[>] (0:ℝ), HasMarkedGraphDisks S W (ν (-1)) Q θ f A D p r e) ∧
          HasPuncturedBallEstimates A Λ D C₁ e ∧
          HasExceptionalBallEstimates A Λ Q f (fun z ↦ (b z).val) D C₂ e ∧
          ∃ D' ≥ D, ∃ σ ∈ Ioo (0:ℝ) 1, ∃ K > (0:ℝ), ∃ ε₀ > (0:ℝ),
            HasSelectedGraphWindows S W Λ (ν (-1)) Q θ f A D' σ K ε₀ := by
  obtain ⟨C₁,hC₁,C₂,hC₂,D',hDD,he,h⟩ := theorem1_quantitative_exhaustion.{uE,uM} hD
  obtain ⟨j,t,Q,θ,X,top,ch,f,hj,_,_,_,_,_,hc,_,_,_,cap,R,r,K,_,hseq,hdeg,
    Y,V,e,i,_,⟨A,U,b,hw,hb,_,hquant,_⟩,_⟩ :=
    h F hF hImm hProper hFlow y hSix hfin hT k hp hz hν
  let _ : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
  obtain ⟨W,Z,τ,P,d,Λ,S,hd,hi,hreg,hsel,hQ,_,hregular,hball,hfilled⟩ := hquant
  let _ : Λ.Regular := hreg
  obtain ⟨_,_,_,hpos,hv,_,hΛ,_⟩ := hsel.1
  refine ⟨j,t,Q,θ,X,top,ch,f,hj,?_,S,W,Λ,A,U,b,fun n ↦ (hpos n).2.2.1,hΛ,hv,hb,_,
    he,C₁,hC₁,C₂,hC₂,hQ.1,fun _ hp ↦ hregular.eventually_at he.1 hQ.1 hp,
    hball,hfilled,D',hDD,?_⟩
  · intro q hq
    obtain ⟨n,hn⟩ := (hseq.outer_tendsto.eventually (eventually_ge_atTop (dist q 0))).exists
    have hr := (hseq.inner q hq).1 n
    exact ⟨_,hr,hdeg n q hq ⟨q,mem_closedBall_self hr.le,mem_closedBall.mpr hn⟩⟩
  · obtain ⟨σ,hσ,K',hK',ε,hε,hwindows⟩ := exists_selected_graph_windows D'
    exact ⟨σ,hσ,K',hK',ε,hε,hwindows b.toEquiv hi hsel (hd.2.trans hDD) hQ
      hc.parametrization.range_eq hc.multiplicity hw hb⟩

assert_no_sorry branchedConcentrationThreshold_le_tolerance
assert_no_sorry counted_area_at_threshold_parameter
assert_no_sorry HasIntegralGaussianBlowup.density_le_of_counted_area
assert_no_sorry HasRegularBallEstimates.eventually_at
assert_no_sorry exists_quantitative_threshold
assert_no_sorry theorem1_quantitative_exhaustion

end LeanGeometryTests.IlmanenTheorem1Quantitative
