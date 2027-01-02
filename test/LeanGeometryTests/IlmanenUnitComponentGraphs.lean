module

import LeanGeometry.MeanCurvatureFlow.TangentFlow.UnitComponents
import LeanGeometry.Ilmanen1995.QuantitativeComponentGraphs
import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smooth self-shrinker graphs and negative-time evolution on individual component limits -/
namespace LeanGeometry.Ilmanen1995

open Topology Filter Function MeasureTheory Set Huisken1990
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold Topology
open ProperImmersedSurfaceSlice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

-- Outside the curvature concentration set, every unit-density component limit
-- carries smooth self-shrinker graphs at the center and every interior support
-- point, decomposes the support and fiber counts on the ball, and sums to the
-- negatively dilated blow-up flow ν(τ) for every τ < 0.
set_option maxHeartbeats 950000 in
example [Nonempty M]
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
    (hT : 0 < T) (k : ℕ → ℝ) (hp : ∀ j, 0 < k j) (hz : Tendsto k atTop (𝓝 0)) :
    let μ := (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s,x)))
    let C := gaussianBallGrowthConstant * D
    let B (R : ℝ) := (4 * Real.pi * (G : ℝ) + 96 * C) + (18 * C) * R ^ 2
    ∃ (σ : ℕ → ℕ) (ν : ℝ → Measure E) (W : Measure (SurfaceVarifoldPoint E))
        (A : Set E) (θ : E → ℝ) (τ : A → SurfacePlane E) (P : ℝ → E → SurfacePlane E)
        (d : ℝ) (Λ : Measure E) (u : ℕ → ℝ) (S : ℕ → ProperImmersedSurfaceSlice M E),
      StrictMono σ ∧ Λ.Regular ∧ d ∈ Icc 0 D ∧ HasIntegralGaussianBlowup μ y T ν W A θ τ P d ∧
      (∀ t < 0, VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y T (k (σ j)) μ t)
        atTop (ν t)) ∧
      HasGaussianBlowupSelection F (smoothFlowArea F hF) y T (k ∘ σ) u S W (ν (-1)) Λ C B ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ Q,
        HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B ∧
        ∀ p ∈ (ν (-1)).support \ Q, ∃ m : ℕ, 0 < m ∧ θ p = m ∧
          ∀ η > 0, ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ s ∈ Icc a (a * 2),
            ∃ V : Fin m → Measure (SurfaceVarifoldPoint E),
              HasEmbeddedComponentSequence S p a s η V ∧ HasLocalUnitComponents W θ p s V ∧
              (ν (-1)).support ∩ Metric.ball p s =
                ⋃ j, (surfaceVarifoldMass (V j)).support ∩ Metric.ball p s ∧
              (∀ z ∈ Metric.ball p s, θ z =
                (Nat.card {j // z ∈ (surfaceVarifoldMass (V j)).support} : ℝ)) ∧
              (∀ τ_time < 0,
                let b := Real.sqrt (-τ_time)
                let D_time := (fun z : E ↦ b⁻¹ • z) ⁻¹' Metric.ball p s
                (ν τ_time).restrict D_time =
                  ∑ j, (dilateAreaMeasure b (surfaceVarifoldMass (V j))).restrict D_time) ∧
              ∀ j, (surfaceVarifoldMass (V j)).restrict (Metric.ball p s) =
                (μHE[2] : Measure E).restrict ((surfaceVarifoldMass (V j)).support ∩ Metric.ball p s) ∧
                (∀ z ∈ Metric.ball p s, ∀ r ∈ Ioc (0 : ℝ) s,
                  (surfaceVarifoldMass (V j)).real (Metric.ball z r) ≤ Real.pi * (1 + η) * r ^ 2) ∧
                HasUnitSmoothShrinkerGraphAt (V j) (Metric.ball p s) p ∧
                ∀ z ∈ (surfaceVarifoldMass (V j)).support ∩ Metric.ball p s,
                  HasUnitSmoothShrinkerGraphAt (V j) (Metric.ball p s) z := by
  intro μ C B
  obtain ⟨σ, ν, W, A, θ, τ, P, d, Λ, u, S, hσ, hd, h, hΛ, hV, hS⟩ :=
    exists_integral_blowup_of_slicewise_proper_flow F hF hImm hProper hFlow y hD hInitial hG hT k hp hz
  exact ⟨σ, ν, W, A, θ, τ, P, d, Λ, u, S, hσ, hΛ, hd, h, hV, hS, h.unit_component_smooth_graphs hS⟩

-- Each unit smooth component graph patch determines a unique strong tangent
-- plane at its center, satisfies the strong shrinker PDE (5), and admits
-- uniform small-scale orthogonal height estimates.
example {Z : Measure (SurfaceVarifoldPoint E)} {U₀ : Set E} {x : E}
    (hx : HasUnitSmoothShrinkerGraphAt Z U₀ x) (η : ℝ) (hη : 0 < η) :
    ∃ (U : Set E) (p : E →L[ℝ] Plane) (V : Set Plane) (g : Plane → E)
        (Q₀ : SurfacePlane E),
      let L := LinearMap.range (fderiv ℝ g (p x)).toLinearMap
      x ∈ U ∧ U ⊆ U₀ ∧ g '' V = (surfaceVarifoldMass Z).support ∩ U ∧
      ContDiffOn ℝ ∞ g V ∧ (∀ z ∈ V, chartShrinkerResidual 1 g frame 0 z = 0) ∧
      (∀ Q : SurfacePlane E,
        HasStrongSurfaceTangent (surfaceVarifoldMass Z).support x Q ↔ Q = Q₀) ∧
      Module.finrank ℝ L = 2 ∧ ∃ H : L → E, H 0 = 0 ∧ fderiv ℝ H 0 = 0 ∧
        ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ Ω : Set L, IsOpen Ω ∧ Metric.ball (0 : L) (r / 4) ⊆ Ω ∧
          (fun a : L ↦ x + (a : E) + H a) '' Ω =
            (surfaceVarifoldMass Z).support ∩ Metric.ball x (r / 2) ∧
          ContDiffOn ℝ ∞ H Ω ∧ ∀ a ∈ Ω, H a ∈ Lᗮ ∧
            ‖H a‖ / r + ‖fderiv ℝ H a‖ + r * ‖fderiv ℝ H a‖ ^ 2 ≤ η ∧
            ∀ v w : L, r * ‖fderiv ℝ (fderiv ℝ H) a v w‖ ≤ η * ‖v‖ * ‖w‖ := by
  obtain ⟨U, p, V, g, h, hpx, hxU, hUU₀, _, hc, hs, htan, H, hd, h0, hD, hb⟩ := hx.tangent_graph
  refine ⟨U, p, V, g, chartSurfacePlane g (p x) (h.regular.2.2 (p x) hpx).2.2.2,
    hxU, hUU₀, h.2.2.1, hc, hs, htan, hd, H, h0, hD, ?_⟩
  filter_upwards [hb η hη, self_mem_nhdsWithin] with r hr hr'
  have hpos : 0 < r := hr'
  obtain ⟨Ω, ho, hi, _, he, _, hc', hn, hH⟩ := hr (r / 2) ⟨by linarith, le_rfl⟩
  rw [show r / 2 / 2 = r / 4 by ring] at hi
  exact ⟨Ω, ho, hi, he, hc', fun a ha ↦ ⟨hn a ha, hH a ha a ha a ha⟩⟩

-- Negative-time self-similar classical mean curvature flow evolution of an
-- individual unit-density smooth component patch.
example {Z : Measure (SurfaceVarifoldPoint E)} {U₀ : Set E} {x : E}
    (hx : HasUnitSmoothShrinkerGraphAt Z U₀ x) :
    ∃ (U : Set E) (p : E →L[ℝ] Plane) (V : Set Plane) (g : Plane → E),
      x ∈ U ∧ U ⊆ U₀ ∧ p x ∈ V ∧ g (p x) = x ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × Plane ↦ Real.sqrt (-z.1) • g z.2) (Iio 0 ×ˢ V) ∧
      ∀ t < 0,
        let a := Real.sqrt (-t)
        let B := (fun z ↦ a⁻¹ • z) ⁻¹' U
        let B₀ := (fun z ↦ a⁻¹ • z) ⁻¹' U₀
        let gₜ := a • g
        let μₜ := dilateAreaMeasure a (surfaceVarifoldMass Z)
        a • x ∈ μₜ.support ∩ B ∧ B ⊆ B₀ ∧ IsOpen B ∧ IsOpen V ∧
        gₜ '' V = μₜ.support ∩ B ∧
        μₜ.restrict B = dilateAreaMeasure a
          (((volume.withDensity (coareaAreaDensity g V)).restrict V).map g) ∧
        ∀ z ∈ V, Injective (fderiv ℝ gₜ z) ∧
          chartShrinkerResidual (-t) gₜ frame 0 z = 0 ∧
          (Submodule.span ℝ (range (fun i ↦ fderiv ℝ gₜ z (frame i))))ᗮ.starProjection
            (deriv (fun s ↦ Real.sqrt (-s) • g z) t) = chartMeanCurvatureVector gₜ frame z := by
  obtain ⟨U, p, V, g, hxU, hUU₀, hpx, hgx, hsm, hev⟩ := hx.smooth_evolution
  refine ⟨U, p, V, g, hxU, hUU₀, hpx, hgx, hsm, ?_⟩
  intro t ht
  obtain ⟨hmem, hBB₀, hchart, hμ, hflow⟩ := hev t ht
  exact ⟨hmem, hBB₀, hchart.1, hchart.2.1, hchart.2.2.1, hμ,
    fun z hz ↦ ⟨(hchart.regular.2.2 z hz).2.2.1, hflow z hz⟩⟩

-- A prescribed weak area blowup limit `ν` is preserved through
-- `unit_component_smooth_graphs`, yielding smooth unit-multiplicity shrinker
-- graphs and negative-time evolution on every component limit outside `Q`.
set_option maxHeartbeats 950000 in
example [Nonempty M]
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s, w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s, x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u, x))
      (materialImmersionMeanCurvature (fun w ↦ F (s, w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ z : E, ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0, x)) ⁻¹' Metric.ball z q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    {G : ℕ} (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    (hT : 0 < T)
    {ν : ℝ → Measure E}
    (hWeak : IsWeakAreaBlowupAt (Ico 0 T)
      (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s, x))) y T ν) :
    let μ := (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s, x)))
    let C := gaussianBallGrowthConstant * D
    let B (R : ℝ) := (4 * Real.pi * (G : ℝ) + 96 * C) + (18 * C) * R ^ 2
    ∃ (k : ℕ → ℝ) (W : Measure (SurfaceVarifoldPoint E)) (A : Set E) (θ : E → ℝ)
        (τ : A → SurfacePlane E) (P : ℝ → E → SurfacePlane E) (d : ℝ)
        (Λ : Measure E) (u : ℕ → ℝ) (S : ℕ → ProperImmersedSurfaceSlice M E),
      d ∈ Icc 0 D ∧ HasIntegralGaussianBlowup μ y T ν W A θ τ P d ∧
      Λ.Regular ∧
      (∀ t < 0, VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y T (k j) μ t)
        atTop (ν t)) ∧
      HasGaussianBlowupSelection F (smoothFlowArea F hF) y T k u S W (ν (-1)) Λ C B ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ Q,
        HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B ∧
        ∀ p ∈ (ν (-1)).support \ Q, ∃ m : ℕ, 0 < m ∧ θ p = m ∧
          ∀ η > 0, ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ s ∈ Icc a (a * 2),
            ∃ V : Fin m → Measure (SurfaceVarifoldPoint E),
              HasEmbeddedComponentSequence S p a s η V ∧ HasLocalUnitComponents W θ p s V ∧
              (∀ j, HasUnitSmoothShrinkerGraphAt (V j) (Metric.ball p s) p ∧
                ∀ z ∈ (surfaceVarifoldMass (V j)).support ∩ Metric.ball p s,
                  HasUnitSmoothShrinkerGraphAt (V j) (Metric.ball p s) z) := by
  intro μ C B
  obtain ⟨k, W, A, θ, τ, P, d, Λ, u, S, hd, h, hΛ, hV, hS⟩ :=
    hWeak.exists_integral_slices_of_slicewise_proper_flow F hF hImm hProper hFlow y hD hInitial hG hT
  refine ⟨k, W, A, θ, τ, P, d, Λ, u, S, hd, h, hΛ, hV, hS, ?_⟩
  filter_upwards [h.unit_component_smooth_graphs hS] with ε hε
  obtain ⟨Q, hQ, hq⟩ := hε
  refine ⟨Q, hQ, fun p hp ↦ ?_⟩
  obtain ⟨m, hm, he, hn⟩ := hq p hp
  refine ⟨m, hm, he, fun η hη ↦ ?_⟩
  filter_upwards [hn η hη] with a ha
  obtain ⟨s, hs, V, hX, hL, _, _, _, hj⟩ := ha
  exact ⟨s, hs, V, hX, hL, fun j ↦ ⟨(hj j).2.2.1, (hj j).2.2.2⟩⟩

-- Client check for the sharp `C_hess / (2 * s)` quadratic height bound of
-- `HasLocalUnitComponents.quantitative_center_graph`.
example {W : Measure (SurfaceVarifoldPoint E)} {A : Set E} {θ : E → ℝ}
    {τ : A → SurfacePlane E} {p : E} {s : ℝ} {m : ℕ}
    {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    (hc : HasLocalUnitComponents W θ p s V)
    (hg : HasSurfaceTangentGraph W A θ τ) (j : Fin m)
    (e : OrthonormalBasis (Fin 3) ℝ E)
    (hTan : ∀ Q : SurfacePlane E,
      HasStrongSurfaceTangent (surfaceVarifoldMass (V j)).support p Q →
        ∀ v : E, ⟪Q.val v, e 2⟫_ℝ = 0) :
    ∃ (ρ C_hess : ℝ) (g : Plane → ℝ),
      let y₀ := frameCoord e p
      let Ω := Metric.ball y₀ ρ
      0 < ρ ∧ ρ < s ∧ 0 < C_hess ∧
      ContDiffOn ℝ ∞ g Ω ∧
      frameGraphParam e g y₀ = p ∧
      fderiv ℝ g y₀ = 0 ∧
      IsClassicalShrinkerGraphOn g Ω ∧
      (∀ y ∈ Ω, ‖fderiv ℝ g y‖ ≤ quantitativeCGrad) ∧
      (∀ y ∈ Ω, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ C_hess / s) ∧
      (∀ y ∈ Ω, |g y - g y₀| ≤ (C_hess / (2 * s)) * ‖y - y₀‖ ^ 2) ∧
      (∀ y ∈ Ω, frameGraphParam e g y ∈ (surfaceVarifoldMass (V j)).support ∩ Metric.ball p s) :=
  hc.quantitative_center_graph hg j e hTan

assert_no_sorry HasUnitSmoothShrinkerGraphAt
assert_no_sorry HasUnitSmoothShrinkerGraphAt.tangent_graph
assert_no_sorry HasUnitSmoothShrinkerGraphAt.smooth_evolution
assert_no_sorry HasLocalUnitComponents.smooth_graph
assert_no_sorry HasLocalUnitComponents.smooth_center_graph
assert_no_sorry HasIntegralGaussianBlowup.unit_component_smooth_graphs
assert_no_sorry quantitativeGraph_gradient_and_height_bounds
assert_no_sorry quantitativeGraph_of_unitSmoothShrinkerGraphAt
assert_no_sorry HasLocalUnitComponents.quantitative_center_graph

end LeanGeometry.Ilmanen1995
