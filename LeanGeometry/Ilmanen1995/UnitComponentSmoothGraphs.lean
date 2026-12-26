module

public import LeanGeometry.Ilmanen1995.GaussianUnitComponents
public import LeanGeometry.Ilmanen1995.LocalSmoothShrinkerGraphs
public import LeanGeometry.Ilmanen1995.SmoothShrinkerEvolution
import all LeanGeometry.Ilmanen1995.SmoothShrinkerEvolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smooth self-shrinker graphs and negative-time evolution on unit-density component limits -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold NNReal Topology
open ProperImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- A smooth, unit-multiplicity projected self-shrinker graph patch of a single
component limit `Z` inside an open ambient window `U₀` around `x`. Both the
weak chart equation and the pointwise full-trace equation (5), the unique
strong tangent plane of `Z`'s support, and the unweighted spatial and marked
area identities hold on the same chart. -/
@[expose] public def HasUnitSmoothShrinkerGraphAt
    (Z : Measure (SurfaceVarifoldPoint E)) (U₀ : Set E) (x : E) : Prop :=
  ∃ (U : Set E) (p : E →L[ℝ] Plane) (V : Set Plane) (G : Plane → E) (K : ℝ)
    (h : IsProjectedSurfaceChart (surfaceVarifoldMass Z).support U p V G),
    x ∈ (surfaceVarifoldMass Z).support ∩ U ∧ U ⊆ U₀ ∧ 0 ≤ K ∧
    (∀ a ∈ V, ∀ b ∈ V, ‖fderiv ℝ G b - fderiv ℝ G a‖ ≤ K * Real.sqrt ‖b - a‖) ∧
    IsWeakShrinkerChartOn V G ∧ ContDiffOn ℝ ∞ G V ∧
    (∀ a ∈ V, chartShrinkerResidual 1 G frame 0 a = 0) ∧
    (∀ a (ha : a ∈ V), ∀ Q : SurfacePlane E,
      HasStrongSurfaceTangent (surfaceVarifoldMass Z).support (G a) Q ↔
        Q = chartSurfacePlane G a (h.regular.2.2 a ha).2.2.2) ∧
    (surfaceVarifoldMass Z).restrict U =
      ((volume.withDensity (coareaAreaDensity G V)).restrict V).map G ∧
    Z.restrict (Prod.fst ⁻¹' U) =
      ((volume.withDensity (coareaAreaDensity G V)).comap (Subtype.val : V → Plane)).map
        h.marked

omit [BorelSpace E] in
/-- Extract centered small-scale tangent height bounds and unique strong
tangent plane characterization at `x` from `HasUnitSmoothShrinkerGraphAt`. -/
public theorem HasUnitSmoothShrinkerGraphAt.tangent_graph
    {Z : Measure (SurfaceVarifoldPoint E)} {U₀ : Set E} {x : E}
    (hx : HasUnitSmoothShrinkerGraphAt Z U₀ x) :
    ∃ (U : Set E) (p : E →L[ℝ] Plane) (V : Set Plane) (G : Plane → E)
      (h : IsProjectedSurfaceChart (surfaceVarifoldMass Z).support U p V G)
      (hpx : p x ∈ V),
      x ∈ U ∧ U ⊆ U₀ ∧ G (p x) = x ∧ ContDiffOn ℝ ∞ G V ∧
      (∀ z ∈ V, chartShrinkerResidual 1 G frame 0 z = 0) ∧
      (∀ Q : SurfacePlane E,
        HasStrongSurfaceTangent (surfaceVarifoldMass Z).support x Q ↔
          Q = chartSurfacePlane G (p x) (h.regular.2.2 (p x) hpx).2.2.2) ∧
      ∃ H, HasTangentGraphBounds (surfaceVarifoldMass Z).support U x
        (LinearMap.range (fderiv ℝ G (p x)).toLinearMap) H := by
  obtain ⟨U, p, V, G, _, h, hx', hUU₀, _, _, _, hc, hs, htan, _, _⟩ := hx
  obtain ⟨hpx, hGx⟩ := h.regular.1 x hx'
  refine ⟨U, p, V, G, h, hpx, hx'.2, hUU₀, hGx, hc, hs, ?_, h.tangent_graph hc hx'⟩
  intro Q
  have hQ := htan (p x) hpx Q
  simpa only [hGx] using hQ

open ShrinkerPatches in
/-- Negative-time self-similar classical mean curvature flow evolution of a
unit-multiplicity smooth component shrinker graph patch. -/
public theorem HasUnitSmoothShrinkerGraphAt.smooth_evolution
    {Z : Measure (SurfaceVarifoldPoint E)} {U₀ : Set E} {x : E}
    (hx : HasUnitSmoothShrinkerGraphAt Z U₀ x) :
    ∃ (U : Set E) (p : E →L[ℝ] Plane) (V : Set Plane) (G : Plane → E),
      x ∈ U ∧ U ⊆ U₀ ∧ p x ∈ V ∧ G (p x) = x ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × Plane ↦ Real.sqrt (-z.1) • G z.2) (Iio 0 ×ˢ V) ∧
      ∀ t < 0,
        let a := Real.sqrt (-t)
        let B := (fun z ↦ a⁻¹ • z) ⁻¹' U
        let B₀ := (fun z ↦ a⁻¹ • z) ⁻¹' U₀
        let F := a • G
        let μₜ := dilateAreaMeasure a (surfaceVarifoldMass Z)
        a • x ∈ μₜ.support ∩ B ∧ B ⊆ B₀ ∧
        IsProjectedSurfaceChart μₜ.support B (a⁻¹ • p) V F ∧
        μₜ.restrict B = dilateAreaMeasure a
          (((volume.withDensity (coareaAreaDensity G V)).restrict V).map G) ∧
        ∀ z ∈ V, chartShrinkerResidual (-t) F frame 0 z = 0 ∧
          (Submodule.span ℝ (range (fun i ↦ fderiv ℝ F z (frame i))))ᗮ.starProjection
            (deriv (fun s ↦ Real.sqrt (-s) • G z) t) = chartMeanCurvatureVector F frame z := by
  obtain ⟨U, p, V, G, _, hg, hx', hUU₀, _, _, _, hc, hs, _, hμ, _⟩ := hx
  obtain ⟨hp, he⟩ := hg.regular.1 x hx'
  refine ⟨U, p, V, G, hx'.2, hUU₀, hp, he, spacetime_smooth hc, ?_⟩
  intro t ht a B B₀ F μₜ
  have ha : 0 < a := Real.sqrt_pos.mpr (neg_pos.mpr ht)
  refine ⟨?_, preimage_mono hUU₀, dilated_chart hg ha,
    (dilated_restrict ha _ hg.1).trans (congrArg _ hμ), ?_⟩
  · rw [mem_inter_iff, dilated_mem ha]
    simpa only [B, mem_preimage, inv_smul_smul₀ ha.ne', mem_inter_iff] using hx'
  · intro z hz
    exact dilation_motion ht (hg.regular.2.2 _ hz).2.2.2 (hs z hz)

omit [BorelSpace E] in
/-- Inside `B_s(p)`, the support of the total reference measure `W` is the
union of the supports of the `m` unit-density component limits `V j`. -/
public theorem HasLocalUnitComponents.support_inter_ball
    {W : Measure (SurfaceVarifoldPoint E)} {θ : E → ℝ} {p : E} {s : ℝ} {m : ℕ}
    {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    (hc : HasLocalUnitComponents W θ p s V) :
    (surfaceVarifoldMass W).support ∩ Metric.ball p s =
      ⋃ j, (surfaceVarifoldMass (V j)).support ∩ Metric.ball p s := by
  ext z
  simp only [mem_inter_iff, mem_iUnion]
  constructor
  · rintro ⟨hzW, hzb⟩
    obtain ⟨j, hj⟩ := (hc.2.2.2 z hzb).1.mp hzW
    exact ⟨j, hj, hzb⟩
  · rintro ⟨j, hj, hzb⟩
    exact ⟨(hc.2.2.2 z hzb).1.mpr ⟨j, hj⟩, hzb⟩

/-- Every interior support point `z ∈ N_j ∩ B_s(p)` of each individual
unit-density component limit `V j` admits a smooth `C^∞` embedded projected
self-shrinker graph patch inside `B_s(p)`, even at transverse crossings of `W`. -/
public theorem HasLocalUnitComponents.smooth_graph
    {W : Measure (SurfaceVarifoldPoint E)} {A : Set E} {θ : E → ℝ}
    {τ : A → SurfacePlane E} {p : E} {s : ℝ} {m : ℕ}
    {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    (hc : HasLocalUnitComponents W θ p s V)
    (hg : HasSurfaceTangentGraph W A θ τ) (j : Fin m)
    {z : E} (hz : z ∈ (surfaceVarifoldMass (V j)).support ∩ Metric.ball p s) :
    HasUnitSmoothShrinkerGraphAt (V j) (Metric.ball p s) z := by
  have hZ : IsWeakStaticSurfaceShrinkerOn (V j) (Metric.ball p s) := (hc.2.2.1 j).2.1
  have hl : (V j).restrict (Prod.fst ⁻¹' Metric.ball p s) ≤ W :=
    Measure.restrict_le_self.trans (hc.2.1.le j)
  have harea : (surfaceVarifoldMass (V j)).restrict (Metric.ball p s) =
      ENNReal.ofReal 1 •
        (μHE[2] : Measure E).restrict ((surfaceVarifoldMass (V j)).support ∩ Metric.ball p s) := by
    rw [ENNReal.ofReal_one, one_smul]
    exact hc.area hg j
  obtain ⟨U, p', V', G, K, hj, hzU, hUU₀, hK, hjK, hw, hsm, hs, htan, hMass, hMark, _⟩ :=
    hZ.exists_smooth_chart_of_submeasure Metric.isOpen_ball hg hl hz zero_lt_one
      (hc.2.2.1 j).2.2 harea
  rw [ENNReal.ofReal_one, one_smul] at hMass hMark
  exact ⟨U, p', V', G, K, hj, hzU, hUU₀, hK, hjK, hw, hsm, hs, htan, hMass, hMark⟩

/-- At the center `p` of the ball `B_s(p)`, every component limit `V j` passes
through `p` and admits a smooth `C^∞` embedded projected self-shrinker graph
patch inside `B_s(p)`. -/
public theorem HasLocalUnitComponents.smooth_center_graph
    {W : Measure (SurfaceVarifoldPoint E)} {A : Set E} {θ : E → ℝ}
    {τ : A → SurfacePlane E} {p : E} {s : ℝ} {m : ℕ}
    {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    (hc : HasLocalUnitComponents W θ p s V)
    (hg : HasSurfaceTangentGraph W A θ τ) (j : Fin m) :
    HasUnitSmoothShrinkerGraphAt (V j) (Metric.ball p s) p :=
  hc.smooth_graph hg j ⟨(hc.2.2.1 j).1, Metric.mem_ball_self hc.1⟩

open ShrinkerPatches in
/-- On the negatively dilated ball `√(-t) • B_s(p)` at every time `t < 0`, the
spatial mass dilated from `W` decomposes as the sum of the dilated unit-density
component masses `V j`. -/
public theorem HasLocalUnitComponents.dilated_mass_sum
    {W : Measure (SurfaceVarifoldPoint E)} {θ : E → ℝ} {p : E} {s : ℝ} {m : ℕ}
    {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    (hc : HasLocalUnitComponents W θ p s V) {a : ℝ} (ha : 0 < a) :
    let D := (fun z : E ↦ a⁻¹ • z) ⁻¹' Metric.ball p s
    (dilateAreaMeasure a (surfaceVarifoldMass W)).restrict D =
      ∑ j, (dilateAreaMeasure a (surfaceVarifoldMass (V j))).restrict D := by
  intro D
  have hMassRestr : (surfaceVarifoldMass W).restrict (Metric.ball p s) =
      ∑ j, (surfaceVarifoldMass (V j)).restrict (Metric.ball p s) := by
    ext B hB
    rw [Measure.restrict_apply hB,
      hc.2.1.mass (hB.inter Metric.isOpen_ball.measurableSet) inter_subset_right, sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ (Measure.restrict_apply hB).symm
  rw [dilated_restrict ha (surfaceVarifoldMass W) Metric.isOpen_ball, hMassRestr]
  have hSumDil : dilateAreaMeasure a (∑ j, (surfaceVarifoldMass (V j)).restrict (Metric.ball p s)) =
      ∑ j, dilateAreaMeasure a ((surfaceVarifoldMass (V j)).restrict (Metric.ball p s)) := by
    have hm : Measurable (fun y : E ↦ a • y) := measurable_const.smul measurable_id
    ext B hB
    simp only [dilateAreaMeasure, smul_apply, sum_apply, Measure.map_apply hm hB, Finset.smul_sum]
  rw [hSumDil]
  exact Finset.sum_congr rfl fun j _ ↦
    (dilated_restrict ha (surfaceVarifoldMass (V j)) Metric.isOpen_ball).symm

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    {F : ℝ × M → E} {μ ν : ℝ → Measure E} {σ : ℝ → Measure M} {y : E} {T : ℝ}
    {W : Measure (SurfaceVarifoldPoint E)} {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d : ℝ} {k t : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E} [Λ.Regular]
    {C : ℝ} {B : ℝ → ℝ}

/-- Smooth unit-multiplicity self-shrinker graphs, sheet-union decomposition,
fiber multiplicity counts, and negative-time self-similar sheet evolution for
every individual component limit `V j` near every point `p` outside the
curvature concentration set `Q` (Ilmanen 1995, Theorem 1, Step 2, p. 23). -/
public theorem HasIntegralGaussianBlowup.unit_component_smooth_graphs
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F σ y T k t S W (ν (-1)) Λ C B) :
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
              let D := (fun z : E ↦ b⁻¹ • z) ⁻¹' Metric.ball p s
              (ν τ_time).restrict D =
                ∑ j, (dilateAreaMeasure b (surfaceVarifoldMass (V j))).restrict D) ∧
            ∀ j, (surfaceVarifoldMass (V j)).restrict (Metric.ball p s) =
              (μHE[2] : Measure E).restrict ((surfaceVarifoldMass (V j)).support ∩ Metric.ball p s) ∧
              (∀ z ∈ Metric.ball p s, ∀ r ∈ Ioc (0 : ℝ) s,
                (surfaceVarifoldMass (V j)).real (Metric.ball z r) ≤ Real.pi * (1 + η) * r ^ 2) ∧
              HasUnitSmoothShrinkerGraphAt (V j) (Metric.ball p s) p ∧
              ∀ z ∈ (surfaceVarifoldMass (V j)).support ∩ Metric.ball p s,
                HasUnitSmoothShrinkerGraphAt (V j) (Metric.ball p s) z := by
  filter_upwards [h.unit_component_limits hsel] with ε hε
  obtain ⟨Q, hQ, hq⟩ := hε
  refine ⟨Q, hQ, fun p hp ↦ ?_⟩
  obtain ⟨m, hm, he, hn⟩ := hq p hp
  obtain ⟨_, _, _, hW, hg, _, _, _, _, _, hνt⟩ := h
  refine ⟨m, hm, he, fun η hη ↦ ?_⟩
  filter_upwards [hn η hη] with a ha
  obtain ⟨s, hs, V, hX, hL, hcount, hj⟩ := ha
  refine ⟨s, hs, V, hX, hL, ?_, hcount, ?_, fun j ↦ ?_⟩
  · rw [← hW]
    exact hL.support_inter_ball
  · intro τ_time hτ_time b D
    have hb : 0 < b := Real.sqrt_pos.mpr (neg_pos.mpr hτ_time)
    have hv : ν τ_time = dilateAreaMeasure b (surfaceVarifoldMass W) := by
      rw [hW]
      exact (hνt τ_time hτ_time).1
    rw [hv]
    exact hL.dilated_mass_sum hb
  · obtain ⟨harea_j, hmass_j⟩ := hj j
    exact ⟨harea_j, hmass_j, hL.smooth_center_graph hg j,
      fun _ hz ↦ hL.smooth_graph hg j hz⟩

end LeanGeometry.Ilmanen1995
