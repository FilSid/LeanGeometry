module

import LeanGeometry.MeanCurvatureFlow.TangentFlow.BranchedShrinker
import Mathlib.Util.AssertNoSorry

/-! # The original flow, a single strict subsequence and the filled surface -/

namespace LeanGeometryTests.IlmanenTheorem1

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
    ∃ k t, HasBranchedShrinkerFlow F (smoothFlowArea F hF) y T D G k t ν :=
  theorem1_prescribed_weak_blowup_branched_shrinker F hF hImm hProper hFlow y hD
    hInitial hG hT hWeak

variable (k : ℕ → ℝ) (hp : ∀ j, 0 < k j) (hz : Tendsto k atTop (𝓝 0))

include hp hz

example :
    ∃ (j : ℕ → ℕ) (ν : ℝ → Measure E) (t : ℕ → ℝ), StrictMono j ∧
      HasBranchedShrinkerFlow F (smoothFlowArea F hF) y T D G (k ∘ j) t ν :=
  theorem1_slicewise_proper_flow_branched_shrinker F hF hImm hProper hFlow y hD hInitial
    hG hT k hp hz

variable {ν : ℝ → Measure E}
    (hν : ∀ s < 0, (ν s).Regular ∧
      VagueMeasureTendsto (fun n ↦ parabolicAreaFlowRescale y T (k n)
        (fun u ↦ (smoothFlowArea F hF u).map (fun x ↦ F (u, x))) s) atTop (ν s))

include hν

example :
    ∃ (j : ℕ → ℕ) (t : ℕ → ℝ), StrictMono j ∧
      HasBranchedShrinkerFlow F (smoothFlowArea F hF) y T D G (k ∘ j) t ν :=
  theorem1_convergent_zoom_branched_shrinker F hF hImm hProper hFlow y hD hInitial
    hG hT k hp hz hν

-- Unpack the source statement through the topic import. Keep the same
-- immersion for the shrinker equation, normalized count, genus and cuts.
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
      IsBranchedShrinkerParametrization ν Q f ∧
      (∀ R > 0, (Q ∩ ball 0 R).Finite) ∧
      materialTwiceCappedGenus ∞ (univ : Set X) ≤ (G : ℕ∞) ∧
      (∀ z ∈ (ν (-1)).support \ Q, (f ⁻¹' {z}).Finite ∧
        Tendsto (fun r ↦ (ν (-1)).real (ball z r) / (Real.pi * r ^ 2))
          (𝓝[>] 0) (𝓝 (Nat.card (f ⁻¹' {z}) : ℝ))) ∧
      ∃ (R : ℕ → ℝ) (r : ℕ → E → ℝ) (K : ℕ → CompactSmoothSubsurface M ∞),
        StrictMono R ∧ Tendsto R atTop atTop ∧ (∀ n, 0 < R n) ∧
        (∀ q ∈ Q, (∀ n, 0 < r n q) ∧ StrictAnti (fun n ↦ r n q) ∧
          Tendsto (fun n ↦ r n q) atTop (𝓝 0)) ∧
        ∀ n, (K n).carrier \ (K n).ambientBoundary =
          (fun x ↦ (k (j n))⁻¹ • (F (T + k (j n) ^ 2 * t n, x) - y)) ⁻¹'
            (ball 0 (R n) \ ⋃ q ∈ Q, closedBall q (r n q)) ∧
          OpenPartsDiffeomorphic (f ⁻¹' (ball 0 (R n) \ Q))
            ((fun x ↦ (k (j n))⁻¹ • (F (T + k (j n) ^ 2 * t n, x) - y)) ⁻¹'
              (ball 0 (R n) \ ⋃ q ∈ Q, closedBall q (r n q))) := by
  intro m
  obtain ⟨j, t, hj, h⟩ := theorem1_convergent_zoom_branched_shrinker
    F hF hImm hProper hFlow y hD hInitial hG hT k hp hz hν
  obtain ⟨Q, θ, X, tX, cX, f, hc, hd, hsub, hcount, hf, _, _, _, _, _, _, _, _, _, _, _, hQ⟩ :=
    h.cuts
  let _ : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
  refine ⟨j, t, Q, X, tX, cX, f, hj, h.scale_pos, h.scale_tendsto, h.time_tendsto, h.time_mem,
    h.limit, hc, hd, hsub, hcount, hf.parametrization,
    fun R hR ↦ ((hQ.2.2.2.2.2.1 R hR.le).1).subset (inter_subset_inter_right _ ball_subset_closedBall),
    hf.genus, hf.parametrization.regular_fiber, ?_⟩
  obtain ⟨cap, R, r, K, _, hseq, hcomp⟩ := hf.cuts
  refine ⟨R, r, K, hseq.outer_mono, hseq.outer_tendsto, hseq.outer_pos, hseq.inner, fun n ↦ ?_⟩
  have hdif := hcomp n
  rw [hseq.open_part] at hdif
  exact ⟨hseq.open_part n, hdif⟩

-- The same physical slices admit a comparison before stretching the ends.
example :
    ∃ (j : ℕ → ℕ) (t : ℕ → ℝ), StrictMono j ∧
      HasBranchedShrinkerFlow F (smoothFlowArea F hF) y T D G (k ∘ j) t ν ∧
      HasMatchedFlowCuts F (smoothFlowArea F hF) y T D G (k ∘ j) t ν :=
  theorem1_convergent_zoom_matched_cuts F hF hImm hProper hFlow y hD hInitial
    hG hT k hp hz hν

example :
    ∃ (j : ℕ → ℕ) (t : ℕ → ℝ), StrictMono j ∧
      HasBranchedShrinkerFlow F (smoothFlowArea F hF) y T D G (k ∘ j) t ν ∧
      HasSmallProjectedFlowCuts F (smoothFlowArea F hF) y T D G (k ∘ j) t ν :=
  theorem1_convergent_zoom_small_projected_cuts F hF hImm hProper hFlow y hD hInitial
    hG hT k hp hz hν

example :
    ∃ (j : ℕ → ℕ) (t : ℕ → ℝ), StrictMono j ∧
      HasBranchedShrinkerFlow F (smoothFlowArea F hF) y T D G (k ∘ j) t ν ∧
      HasProjectedFlowCuts F (smoothFlowArea F hF) y T D G (k ∘ j) t ν :=
  theorem1_convergent_zoom_projected_cuts F hF hImm hProper hFlow y hD hInitial
    hG hT k hp hz hν

example :
    ∃ (j : ℕ → ℕ) (t : ℕ → ℝ), StrictMono j ∧
      HasBranchedShrinkerFlow F (smoothFlowArea F hF) y T D G (k ∘ j) t ν ∧
      HasAnnularFlowCuts F (smoothFlowArea F hF) y T D G (k ∘ j) t ν :=
  theorem1_convergent_zoom_annular_cuts F hF hImm hProper hFlow y hD hInitial
    hG hT k hp hz hν

assert_no_sorry HasProjectedMaterialCutsWith
assert_no_sorry HasProjectedFlowCutsWith
assert_no_sorry HasSmallProjectedMaterialCuts
assert_no_sorry HasSmallProjectedMaterialCuts.projected
assert_no_sorry HasSmallProjectedFlowCuts
assert_no_sorry HasSmallProjectedFlowCuts.projected
assert_no_sorry theorem1_convergent_zoom_small_projected_cuts
assert_no_sorry HasProjectedMaterialCuts
assert_no_sorry HasProjectedFlowCuts
assert_no_sorry theorem1_convergent_zoom_projected_cuts
assert_no_sorry HasAnnularMaterialCuts
assert_no_sorry HasAnnularFlowCuts
assert_no_sorry theorem1_convergent_zoom_annular_cuts
assert_no_sorry HasMatchedFlowCuts
assert_no_sorry HasMatchedMaterialCuts
assert_no_sorry theorem1_convergent_zoom_matched_cuts
assert_no_sorry HasBranchedShrinkerFlow
assert_no_sorry HasBranchedShrinkerCuts
assert_no_sorry theorem1_blowup_branched_shrinker
assert_no_sorry theorem1_convergent_zoom_branched_shrinker
assert_no_sorry theorem1_prescribed_weak_blowup_branched_shrinker
assert_no_sorry theorem1_slicewise_proper_flow_branched_shrinker

end LeanGeometryTests.IlmanenTheorem1
