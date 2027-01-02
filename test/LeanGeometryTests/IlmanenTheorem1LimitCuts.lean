module

import LeanGeometry.Ilmanen1995.Theorem1LimitCuts
import Mathlib.Util.AssertNoSorry

/-! # Same scales, weak limit, multiplicity, genus and open subsets -/

open LeanGeometry.Ilmanen1995 Function Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

universe uE

variable {M : Type*} {E : Type uE} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

example
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s,x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ z : E, ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0,x)) ⁻¹' Metric.ball z q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    {G : ℕ} (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    (hT : 0 < T) (k : ℕ → ℝ) (hp : ∀ j, 0 < k j) (hz : Tendsto k atTop (𝓝 0))
    {ν : ℝ → Measure E}
    (hν : ∀ t < 0, (ν t).Regular ∧
      VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y T (k j)
        (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s,x))) t) atTop (ν t)) :
    let m := (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s,x)))
    ∃ (j : ℕ → ℕ) (t : ℕ → ℝ) (Q : Set E)
        (X : Type uE) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (f : X → E),
      letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
      StrictMono j ∧ Tendsto t atTop (𝓝 (-1)) ∧
      (∀ s < 0, VagueMeasureTendsto (fun n ↦ parabolicAreaFlowRescale y T (k (j n)) m s)
        atTop (ν s)) ∧
      (∀ R > 0, ((Q ∩ ball 0 R).ncard : ℝ) ≤
        branchedConcentrationCountConstant D * (R ^ 2 + 1 + 16 * Real.pi * ((G : ℝ) / 2))) ∧
      IsBranchedShrinkerParametrization ν Q f ∧
      materialTwiceCappedGenus ∞ (univ : Set X) ≤ (G : ℕ∞) ∧
      ∃ (R : ℕ → ℝ) (r : ℕ → E → ℝ) (K : ℕ → CompactSmoothSubsurface M ∞),
        Tendsto R atTop atTop ∧ (∀ q ∈ Q, Tendsto (fun n ↦ r n q) atTop (𝓝 0)) ∧
        ∀ n, (K n).carrier \ (K n).ambientBoundary =
          (fun x ↦ parabolicMaterialPosition y T (k (j n)) F (t n,x)) ⁻¹'
            (ball 0 (R n) \ ⋃ q ∈ Q, closedBall q (r n q)) ∧
          OpenPartsDiffeomorphic (f ⁻¹' (ball 0 (R n) \ ⋃ q ∈ Q, closedBall q (r n q)))
            (f ⁻¹' (ball 0 (R n) \ Q)) := by
  intro m
  obtain ⟨W, A, θ, τ, P, d, hd, h, Λ, σ, t, S, hΛ, hσ, hsel⟩ :=
    exists_integral_slices_of_slicewise_convergent_zoom F hF hImm hProper hFlow y hD hInitial
      hG hT k hp hz hν
  obtain ⟨j, Q, hj, _, hcount, X, tX, cX, f, hf⟩ := h.exists_branched_limit_cuts hsel hd hG
  let _ : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
  refine ⟨σ ∘ j, t ∘ j, Q, X, tX, cX, f, hσ.comp hj,
    hsel.1.2.2.1.comp hj.tendsto_atTop, fun s hs ↦ (hν s hs).2.comp (hσ.comp hj).tendsto_atTop,
    hcount, hf.parametrization, hf.genus, ?_⟩
  obtain ⟨cap, R, r, K, _, hseq, hcomp⟩ := hf.cuts
  refine ⟨R, r, K, hseq.outer_tendsto, fun q hq ↦ (hseq.inner q hq).2.2, fun n ↦ ?_⟩
  obtain ⟨a, b, δ, Z, H, hR, hr, _⟩ := hseq.cuts n
  refine ⟨?_, hcomp H hR hr⟩
  rw [hseq.open_part, (hsel.1.2.2.2.1 (j n)).2.2.1]
  rfl

example {U V : Set M} (h : OpenPartsDiffeomorphic U V) : OpenPartsDiffeomorphic U U :=
  h.trans h.symm

assert_no_sorry OpenPartsDiffeomorphic
assert_no_sorry OpenPartsDiffeomorphic.trans
assert_no_sorry OpenPartsDiffeomorphic.symm
assert_no_sorry HasBranchedLimitCuts
assert_no_sorry HasIntegralGaussianBlowup.exists_branched_limit_cuts
