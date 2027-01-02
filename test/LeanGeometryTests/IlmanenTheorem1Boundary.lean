module

import LeanGeometry.MeanCurvatureFlow.TangentFlow.BranchedShrinker
import Mathlib.Util.AssertNoSorry

/-! # The sharp genus comparison and the material frontier for a prescribed weak blowup -/

namespace LeanGeometryTests.IlmanenTheorem1Boundary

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
    (hfin : materialTwiceCappedGenus ∞ (univ : Set M) ≠ ⊤) (hT : 0 < T)

include hImm hProper hFlow hD hInitial hfin hT

example {ν : ℝ → Measure E}
    (hWeak : IsWeakAreaBlowupAt (Ico 0 T)
      (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s, x))) y T ν) :
    ∃ (k t : ℕ → ℝ) (Q : Set E) (X : Type uE) (_ : TopologicalSpace X)
        (_ : ChartedSpace ℂ X) (f : X → E),
      letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
      IsBranchedShrinkerParametrization ν Q f ∧
      materialTwiceCappedGenus ∞ (univ : Set X) ≤ materialTwiceCappedGenus ∞ (univ : Set M) ∧
      Tendsto k atTop (𝓝 0) ∧ Tendsto t atTop (𝓝 (-1)) ∧
      ∃ (R : ℕ → ℝ) (r : ℕ → E → ℝ) (K : ℕ → CompactSmoothSubsurface M ∞),
        Tendsto R atTop atTop ∧ (∀ q ∈ Q, Tendsto (fun n ↦ r n q) atTop (𝓝 0)) ∧
        ∀ n, let H := fun x ↦ (k n)⁻¹ • (F (T + k n ^ 2 * t n, x) - y)
             let Y := H ⁻¹' (ball 0 (R n) \ ⋃ q ∈ Q, closedBall q (r n q))
             IsOpen Y ∧ closure Y = (K n).carrier ∧
             closure Y = H ⁻¹' (closedBall 0 (R n) \ ⋃ q ∈ Q, ball q (r n q)) ∧
             frontier Y = (K n).ambientBoundary ∧
             OpenPartsDiffeomorphic (f ⁻¹' (ball 0 (R n) \ Q)) Y := by
  have he := ENat.natCast_toNat hfin
  obtain ⟨k, t, h⟩ := theorem1_prescribed_weak_blowup_branched_shrinker
    F hF hImm hProper hFlow y hD hInitial he.ge hT hWeak
  obtain ⟨Q, _, X, tX, cX, f, _, _, _, _, hf, _⟩ := h.cuts
  let _ : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
  refine ⟨k, t, Q, X, tX, cX, f, hf.parametrization, hf.genus.trans he.le,
    h.scale_tendsto, h.time_tendsto, ?_⟩
  obtain ⟨_, R, r, K, _, hseq, hcuts⟩ := hf.exists_cuts_with_frontier
  refine ⟨R, r, K, hseq.outer_tendsto, fun q hq ↦ (hseq.inner q hq).2.2, fun n ↦ ?_⟩
  obtain ⟨ho, hcl, hb, hd⟩ := hcuts n
  exact ⟨ho, hcl, hcl.trans (hseq.carrier n), hb, hd⟩

assert_no_sorry CompactSmoothSubsurface.closure_sdiff_ambientBoundary
assert_no_sorry CompactSmoothSubsurface.frontier_sdiff_ambientBoundary
assert_no_sorry HasBranchedShrinkerCuts.exists_cuts_with_frontier

end LeanGeometryTests.IlmanenTheorem1Boundary
