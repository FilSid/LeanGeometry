module

import LeanGeometry.Ilmanen1995.Theorem1FlowLimitCuts
import Mathlib.Util.AssertNoSorry

/-! # The original flow, a single strict subsequence and the filled surface -/

namespace LeanGeometryTests.IlmanenTheorem1FlowLimitCuts

open LeanGeometry.Ilmanen1995 Filter Function MeasureTheory Metric Set
open scoped ContDiff Manifold Topology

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
    (hInitial : ∀ z : E, ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0, x)) ⁻¹' ball z q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    {G : ℕ} (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞)) (hT : 0 < T)

include hImm hProper hFlow hD hInitial hG hT

example {ν : ℝ → Measure E}
    (hWeak : IsWeakAreaBlowupAt (Ico 0 T)
      (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s, x))) y T ν) :
    ∃ k t, HasBranchedFlowLimitCuts F (smoothFlowArea F hF) y T D G k t ν :=
  hWeak.exists_branched_limit_cuts_of_slicewise_proper_flow F hF hImm hProper hFlow y hD
    hInitial hG hT

variable (k : ℕ → ℝ) (hp : ∀ j, 0 < k j) (hz : Tendsto k atTop (𝓝 0))

include hp hz

example :
    ∃ (j : ℕ → ℕ) (ν : ℝ → Measure E) (t : ℕ → ℝ), StrictMono j ∧
      HasBranchedFlowLimitCuts F (smoothFlowArea F hF) y T D G (k ∘ j) t ν :=
  exists_branched_limit_cuts_of_slicewise_proper_flow F hF hImm hProper hFlow y hD hInitial
    hG hT k hp hz

variable {ν : ℝ → Measure E}
    (hν : ∀ s < 0, (ν s).Regular ∧
      VagueMeasureTendsto (fun n ↦ parabolicAreaFlowRescale y T (k n)
        (fun u ↦ (smoothFlowArea F hF u).map (fun x ↦ F (u, x))) s) atTop (ν s))

include hν

example :
    ∃ (j : ℕ → ℕ) (t : ℕ → ℝ), StrictMono j ∧
      HasBranchedFlowLimitCuts F (smoothFlowArea F hF) y T D G (k ∘ j) t ν :=
  exists_branched_limit_cuts_of_slicewise_convergent_zoom F hF hImm hProper hFlow y hD hInitial
    hG hT k hp hz hν

-- The same original time and position enter the material cuts. Both open sets
-- in the diffeomorphism are on the surface that realizes the normalized density.
example :
    let m := fun u ↦ (smoothFlowArea F hF u).map (fun x ↦ F (u, x))
    ∃ (j : ℕ → ℕ) (t : ℕ → ℝ) (Q : Set E)
        (X : Type uE) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (f : X → E),
      letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
      StrictMono j ∧ (∀ n, 0 < k (j n)) ∧ Tendsto (k ∘ j) atTop (𝓝 0) ∧
      Tendsto t atTop (𝓝 (-1)) ∧ (∀ n, t n ≤ -1 ∧ T + k (j n) ^ 2 * t n ∈ Ioo 0 T) ∧
      (∀ s < 0, (ν s).Regular ∧
        VagueMeasureTendsto (fun n ↦ parabolicAreaFlowRescale y T (k (j n)) m s) atTop (ν s)) ∧
      IsClosed Q ∧ IsDiscrete Q ∧ Q ⊆ (ν (-1)).support ∧
      (∀ R > 0, ((Q ∩ ball 0 R).ncard : ℝ) ≤
        branchedConcentrationCountConstant D * (R ^ 2 + 1 + 16 * Real.pi * ((G : ℝ) / 2))) ∧
      materialTwiceCappedGenus ∞ (univ : Set X) ≤ (G : ℕ∞) ∧
      (∀ z ∈ (ν (-1)).support \ Q, (f ⁻¹' {z}).Finite ∧
        Tendsto (fun r ↦ (ν (-1)).real (ball z r) / (Real.pi * r ^ 2))
          (𝓝[>] 0) (𝓝 (Nat.card (f ⁻¹' {z}) : ℝ))) ∧
      ∃ (R : ℕ → ℝ) (r : ℕ → E → ℝ) (K : ℕ → CompactSmoothSubsurface M ∞),
        Tendsto R atTop atTop ∧ (∀ q ∈ Q, Tendsto (fun n ↦ r n q) atTop (𝓝 0)) ∧
        ∀ n, (K n).carrier \ (K n).ambientBoundary =
          (fun x ↦ (k (j n))⁻¹ • (F (T + k (j n) ^ 2 * t n, x) - y)) ⁻¹'
            (ball 0 (R n) \ ⋃ q ∈ Q, closedBall q (r n q)) ∧
          OpenPartsDiffeomorphic (f ⁻¹' (ball 0 (R n) \ ⋃ q ∈ Q, closedBall q (r n q)))
            (f ⁻¹' (ball 0 (R n) \ Q)) := by
  intro m
  obtain ⟨j, t, hj, h⟩ := exists_branched_limit_cuts_of_slicewise_convergent_zoom
    F hF hImm hProper hFlow y hD hInitial hG hT k hp hz hν
  obtain ⟨Q, θ, X, tX, cX, f, hc, hd, hsub, hcount, hf, _⟩ := h.cuts
  let _ : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
  refine ⟨j, t, Q, X, tX, cX, f, hj, h.scale_pos, h.scale_tendsto, h.time_tendsto, h.time_mem,
    h.limit, hc, hd, hsub, hcount, hf.genus, hf.parametrization.regular_fiber, ?_⟩
  obtain ⟨cap, R, r, K, _, hseq, hcomp⟩ := hf.cuts
  refine ⟨R, r, K, hseq.outer_tendsto, fun q hq ↦ (hseq.inner q hq).2.2, fun n ↦ ?_⟩
  obtain ⟨a, b, δ, Z, H, hR, hr, _⟩ := hseq.cuts n
  exact ⟨hseq.open_part n, hcomp H hR hr⟩

assert_no_sorry HasBranchedFlowLimitCuts
assert_no_sorry exists_branched_limit_cuts_of_slicewise_convergent_zoom
assert_no_sorry IsWeakAreaBlowupAt.exists_branched_limit_cuts_of_slicewise_proper_flow
assert_no_sorry exists_branched_limit_cuts_of_slicewise_proper_flow

end LeanGeometryTests.IlmanenTheorem1FlowLimitCuts
