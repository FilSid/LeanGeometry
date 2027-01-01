module

import LeanGeometry.MeanCurvatureFlow.TangentFlow.BranchedShrinker
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenTheorem1Degrees

open LeanGeometry.Ilmanen1995
open Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

universe uE

variable {M : Type*} {E : Type uE} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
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

/-- Ordinary fibre count detects exactly the unbranched support points
of this particular weak limit. -/
example :
    ∃ (Q : Set E) (X : Type uE) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (f : X → E),
      letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
      IsBranchedShrinkerParametrization ν Q f ∧
      materialTwiceCappedGenus ∞ (univ : Set X) ≤ materialTwiceCappedGenus ∞ (univ : Set M) ∧
      (∀ s < 0, ν s = (μHE[2] : Measure E).withDensity
        (fun z ↦ (Nat.card ((fun x ↦ Real.sqrt (-s) • f x) ⁻¹' {z}) : ℝ≥0∞))) ∧
      ∀ q ∈ (ν (-1)).support,
        (Tendsto (fun s ↦ (ν (-1)).real (ball q s) / (Real.pi * s^2)) (𝓝[>] 0)
          (𝓝 (Nat.card (f ⁻¹' {q}) : ℝ)) ↔ q ∉ f '' branchLocus f) := by
  obtain ⟨j,t,Q,θ,X,top,ch,f,_,_,_,_,_,_,_,_,_,_,hc,hg,hmeasure,_,cap,R,r,K,_,hseq,hd,_⟩ :=
    theorem1_material_cuts_with_degrees F hF hImm hProper hFlow y hD hSix hfin hT k hp hz hν
  let _ : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
  refine ⟨Q,X,top,ch,f,hc.parametrization,hg,hmeasure,?_⟩
  intro q hq
  by_cases h : q ∈ Q
  · obtain ⟨n,hn⟩ := (hseq.outer_tendsto.eventually (eventually_ge_atTop (dist q 0))).exists
    have hr := (hseq.inner q h).1 n
    exact (hd n q h ⟨q,mem_closedBall_self hr.le,mem_closedBall.mpr hn⟩ _
      ⟨hr,le_rfl⟩).density_eq_card_iff
  · exact iff_of_true (hc.parametrization.regular_fiber q ⟨hq,h⟩).2
      (fun hb ↦ h (hc.parametrization.branch_image_subset hb))

assert_no_sorry theorem1_material_cuts_with_degrees

end LeanGeometryTests.IlmanenTheorem1Degrees
