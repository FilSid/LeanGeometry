module

public import LeanGeometry.Ilmanen1995.Theorem1LimitCuts
public import LeanGeometry.Ilmanen1995.SlicewiseIntegralBlowup
import LeanGeometry.Ilmanen1995.BlowupAtlasDiagonalization

/-! # Branched limit cuts from slicewise proper mean curvature flow

Ilmanen (1995), §4, Theorem 1, pp. 20–21 and 24–27. One subsequence gives
the negative-time limits, the selected material positions, the concentration
bound and the filled parametrization with its genus bound. The comparison of
open sets in `HasBranchedLimitCuts` takes place on the filled surface.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

universe uE

variable {M : Type*} {E : Type uE}
    [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- The common sequence of scales and times for the blowup of the flow `F` with
material area `μ`. The cuts use the original parabolic positions at those times.
The integral blowup and curvature selection use the same density and exceptional set. -/
public structure HasBranchedFlowLimitCuts (F : ℝ × M → E) (μ : ℝ → Measure M)
    (y : E) (T D : ℝ) (G : ℕ) (k t : ℕ → ℝ) (ν : ℝ → Measure E) : Prop where
  scale_pos : ∀ n, 0 < k n
  scale_tendsto : Tendsto k atTop (𝓝 0)
  time_tendsto : Tendsto t atTop (𝓝 (-1))
  time_mem : ∀ n, t n ≤ -1 ∧ T + k n ^ 2 * t n ∈ Ioo 0 T
  limit : ∀ s < 0, (ν s).Regular ∧
    VagueMeasureTendsto (fun n ↦ parabolicAreaFlowRescale y T (k n)
      (fun u ↦ (μ u).map (fun x ↦ F (u, x))) s) atTop (ν s)
  cuts :
    let m := fun s ↦ (μ s).map (fun x ↦ F (s, x))
    let C := gaussianBallGrowthConstant * D
    let B := fun R ↦ (4 * Real.pi * (G : ℝ) + 96 * C) + (18 * C) * R ^ 2
    ∃ (Q : Set E) (θ : E → ℝ) (X : Type uE) (_ : TopologicalSpace X)
        (_ : ChartedSpace ℂ X) (f : X → E),
      IsClosed Q ∧ IsDiscrete Q ∧ Q ⊆ (ν (-1)).support ∧
      (∀ R > 0, ((Q ∩ ball 0 R).ncard : ℝ) ≤
        branchedConcentrationCountConstant D * (R ^ 2 + 1 + 16 * Real.pi * ((G : ℝ) / 2))) ∧
      HasBranchedLimitCuts ν Q θ G
        (fun n x ↦ parabolicMaterialPosition y T (k n) F (t n, x)) f ∧
      ∃ (W : Measure (SurfaceVarifoldPoint E)) (A : Set E) (τ : A → SurfacePlane E)
          (P : ℝ → E → SurfacePlane E) (d : ℝ) (Λ : Measure E)
          (S : ℕ → ProperImmersedSurfaceSlice M E),
        d ∈ Icc 0 D ∧ HasIntegralGaussianBlowup m y T ν W A θ τ P d ∧ Λ.Regular ∧
        HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B ∧
        HasCurvatureConcentrationSet S Λ (ν (-1)).support Q (branchedConcentrationThreshold D) B

variable [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [BorelSpace M] [Nonempty M]

private theorem exists_branchedFlowLimitCuts_of_selection
    {F : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y : E} {T D : ℝ}
    {G : ℕ} {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E} {d : ℝ}
    (h : HasIntegralGaussianBlowup (fun s ↦ (μ s).map (fun x ↦ F (s, x))) y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ
      (gaussianBallGrowthConstant * D)
      (fun R ↦ (4 * Real.pi * (G : ℝ) + 96 * (gaussianBallGrowthConstant * D)) +
        (18 * (gaussianBallGrowthConstant * D)) * R ^ 2))
    (hd : d ∈ Icc 0 D) (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    (hν : ∀ s < 0, VagueMeasureTendsto (fun n ↦ parabolicAreaFlowRescale y T (k n)
      (fun u ↦ (μ u).map (fun x ↦ F (u, x))) s) atTop (ν s)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ HasBranchedFlowLimitCuts F μ y T D G (k ∘ j) (t ∘ j) ν := by
  obtain ⟨j, Q, hj, hQ, hcount, X, tX, cX, f, hf⟩ := h.exists_branched_limit_cuts hsel hd hG
  have hs := hsel.comp_strictMono hj
  obtain ⟨_, _, _, hreg⟩ := h.1
  refine ⟨j, hj, hs.1.1, hs.1.2.1, hs.1.2.2.1,
    fun n ↦ ⟨(hs.2.2.1 n).1.2, (hs.1.2.2.2.1 n).2.1⟩,
    fun s hneg ↦ ⟨(hreg s hneg).1, (hν s hneg).comp hj.tendsto_atTop⟩, ?_⟩
  refine ⟨Q, θ, X, tX, cX, f, hQ.2.2.2.1, hQ.2.2.2.2.1, hQ.2.2.1, hcount, ?_,
    W, A, τ, P, d, Λ, S ∘ j, hd, h, inferInstance, hs, hQ⟩
  have hpos : (fun n ↦ (S (j n)).position) =
      (fun n x ↦ parabolicMaterialPosition y T ((k ∘ j) n) F ((t ∘ j) n, x)) :=
    funext fun n ↦ (hs.1.2.2.2.1 n).2.2.1
  exact hpos ▸ hf

variable (F : ℝ × M → E) {T : ℝ}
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

/-- Preserve the prescribed limits at all negative times and take a strict
subsequence of the supplied scales for the material and limit cuts. -/
public theorem exists_branched_limit_cuts_of_slicewise_convergent_zoom
    (k : ℕ → ℝ) (hp : ∀ j, 0 < k j) (hz : Tendsto k atTop (𝓝 0))
    {ν : ℝ → Measure E}
    (hν : ∀ s < 0, (ν s).Regular ∧
      VagueMeasureTendsto (fun n ↦ parabolicAreaFlowRescale y T (k n)
        (fun u ↦ (smoothFlowArea F hF u).map (fun x ↦ F (u, x))) s) atTop (ν s)) :
    ∃ (j : ℕ → ℕ) (t : ℕ → ℝ), StrictMono j ∧
      HasBranchedFlowLimitCuts F (smoothFlowArea F hF) y T D G (k ∘ j) t ν := by
  obtain ⟨W, A, θ, τ, P, d, hd, h, Λ, σ, t, S, hΛ, hσ, hsel⟩ :=
    exists_integral_slices_of_slicewise_convergent_zoom F hF hImm hProper hFlow y hD hInitial
      hG hT k hp hz hν
  obtain ⟨j, hj, hcuts⟩ := exists_branchedFlowLimitCuts_of_selection h hsel hd hG
    (fun s hs ↦ (hν s hs).2.comp hσ.tendsto_atTop)
  exact ⟨σ ∘ j, t ∘ j, hσ.comp hj, hcuts⟩

/-- Realize a given weak blowup by scales carrying the branched limit cuts. -/
public theorem IsWeakAreaBlowupAt.exists_branched_limit_cuts_of_slicewise_proper_flow
    {ν : ℝ → Measure E}
    (hWeak : IsWeakAreaBlowupAt (Ico 0 T)
      (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s, x))) y T ν) :
    ∃ k t, HasBranchedFlowLimitCuts F (smoothFlowArea F hF) y T D G k t ν := by
  obtain ⟨k, W, A, θ, τ, P, d, Λ, t, S, hd, h, hΛ, hν, hsel⟩ :=
    hWeak.exists_integral_slices_of_slicewise_proper_flow F hF hImm hProper hFlow y hD hInitial
      hG hT
  obtain ⟨j, _, hcuts⟩ := exists_branchedFlowLimitCuts_of_selection h hsel hd hG hν
  exact ⟨k ∘ j, t ∘ j, hcuts⟩

/-- Every sequence of positive scales tending to zero admits a strict subsequence
with one negative-time limit and a common choice of material and limit cuts. -/
public theorem exists_branched_limit_cuts_of_slicewise_proper_flow
    (k : ℕ → ℝ) (hp : ∀ j, 0 < k j) (hz : Tendsto k atTop (𝓝 0)) :
    ∃ (j : ℕ → ℕ) (ν : ℝ → Measure E) (t : ℕ → ℝ), StrictMono j ∧
      HasBranchedFlowLimitCuts F (smoothFlowArea F hF) y T D G (k ∘ j) t ν := by
  obtain ⟨σ, ν, W, A, θ, τ, P, d, Λ, t, S, hσ, hd, h, hΛ, hν, hsel⟩ :=
    exists_integral_blowup_of_slicewise_proper_flow F hF hImm hProper hFlow y hD hInitial
      hG hT k hp hz
  obtain ⟨j, hj, hcuts⟩ := exists_branchedFlowLimitCuts_of_selection h hsel hd hG hν
  exact ⟨σ ∘ j, ν, t ∘ j, hσ.comp hj, hcuts⟩

end LeanGeometry.Ilmanen1995
