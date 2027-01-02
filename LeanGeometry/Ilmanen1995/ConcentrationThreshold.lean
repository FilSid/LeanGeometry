module

public import LeanGeometry.Ilmanen1995.ClosedDiscreteConcentration
public import LeanGeometry.Ilmanen1995.GaussianBlowupNestedCuts
public import LeanGeometry.Ilmanen1995.SlicewiseIntegralBlowup
public import LeanGeometry.Ilmanen1995.UniformCurvature
public import LeanGeometry.Ilmanen1995.UnitComponentSmoothGraphs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Deterministic concentration threshold and Theorem 1(i) uniform counting bound

For a uniform initial area-ratio bound `D : ℝ`, this module defines an explicit
concentration threshold `branchedConcentrationThreshold D > 0` depending only on
`D`, together with the explicit counting prefactor
`branchedConcentrationCountConstant D > 0`.

It specializes:
- `HasIntegralGaussianBlowup.nested_material_cuts`
- `HasIntegralGaussianBlowup.unit_component_limits`
- `HasIntegralGaussianBlowup.unit_component_smooth_graphs`

to every `ε ∈ Ioc 0 (branchedConcentrationThreshold D)` (and directly at
`ε = branchedConcentrationThreshold D`), and proves the uniform Theorem 1(i)
concentration counting bound on open and closed balls.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold NNReal Topology
open ProperImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

/-! ### Explicit constants depending only on `D` -/

/-- Explicit positive concentration threshold determined solely by the initial
area-ratio bound `D`. -/
@[expose] public noncomputable def branchedConcentrationThreshold (D : ℝ) : ℝ :=
  Real.sqrt (min (1 / 32) (Real.pi / (32 * (16 * (max D 0 + 1)) ^ 3)))

/-- Explicit positive prefactor for the Theorem 1(i) concentration-point count
bound at `branchedConcentrationThreshold D`. -/
@[expose] public noncomputable def branchedConcentrationCountConstant (D : ℝ) : ℝ :=
  (96 * gaussianBallGrowthConstant * max D 0 + 1) / (branchedConcentrationThreshold D) ^ 2

/-- `branchedConcentrationThreshold D` is strictly positive for every `D : ℝ`. -/
public theorem branchedConcentrationThreshold_pos (D : ℝ) :
    0 < branchedConcentrationThreshold D := by
  unfold branchedConcentrationThreshold
  have hmax : 0 < max D 0 + 1 := by linarith [le_max_right D (0 : ℝ)]
  have hL : 0 < 16 * (max D 0 + 1) := by positivity
  exact Real.sqrt_pos.mpr (lt_min (by norm_num) (by positivity))

/-- `branchedConcentrationCountConstant D` is strictly positive for every `D : ℝ`. -/
public theorem branchedConcentrationCountConstant_pos (D : ℝ) :
    0 < branchedConcentrationCountConstant D := by
  unfold branchedConcentrationCountConstant
  have hG : 0 < gaussianBallGrowthConstant := by
    unfold gaussianBallGrowthConstant
    positivity
  have hmax : 0 ≤ max D 0 := le_max_right D (0 : ℝ)
  have hnum : 0 < 96 * gaussianBallGrowthConstant * max D 0 + 1 := by positivity
  exact div_pos hnum (sq_pos_of_pos (branchedConcentrationThreshold_pos D))

/-- For every `d ≤ D`, the squared threshold lies strictly below the small-atom
tolerance required by `ProperImmersedSurfaceSlice.nested_cuts_of_vague_density`. -/
public theorem branchedConcentrationThreshold_sq_lt (d D : ℝ) (hd : d ≤ D) :
    (branchedConcentrationThreshold D) ^ 2 < Real.pi / 16 / (16 * (max d 0 + 1)) ^ 3 := by
  let LD : ℝ := 16 * (max D 0 + 1)
  let Ld : ℝ := 16 * (max d 0 + 1)
  have hLD_pos : 0 < LD := by dsimp [LD]; linarith [le_max_right D (0 : ℝ)]
  have hLd_pos : 0 < Ld := by dsimp [Ld]; linarith [le_max_right d (0 : ℝ)]
  have hle_L : Ld ≤ LD := by
    dsimp [Ld, LD]
    linarith [max_le_max_right (0 : ℝ) hd]
  have hmin_nn : 0 ≤ min (1 / 32 : ℝ) (Real.pi / (32 * LD ^ 3)) :=
    le_min (by norm_num) (by positivity)
  rw [branchedConcentrationThreshold, Real.sq_sqrt hmin_nn]
  calc min (1 / 32 : ℝ) (Real.pi / (32 * LD ^ 3))
      ≤ Real.pi / (32 * LD ^ 3) := min_le_right _ _
    _ < Real.pi / (16 * LD ^ 3) := by
        have hlt : 16 * LD ^ 3 < 32 * LD ^ 3 := by linarith [pow_pos hLD_pos 3]
        exact div_lt_div_of_pos_left Real.pi_pos (by positivity) hlt
    _ = Real.pi / 16 / LD ^ 3 := by rw [div_div]
    _ ≤ Real.pi / 16 / Ld ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hLd_pos 3)
          (pow_le_pow_left₀ hLd_pos.le hle_L 3)

/-! ### Blowup results at or below `branchedConcentrationThreshold D` -/

section BlowupAtThreshold

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ ν : ℝ → Measure E} {σ : ℝ → Measure M} {y : E} {T : ℝ}
    {W : Measure (SurfaceVarifoldPoint E)} {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d : ℝ} {k t : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E} [Λ.Regular]
    {C : ℝ} {B : ℝ → ℝ}

/-- Explicit-threshold version of `HasIntegralGaussianBlowup.nested_material_cuts`
valid for every `ε ∈ Ioc 0 (branchedConcentrationThreshold D)` when `d ≤ D`. -/
public theorem HasIntegralGaussianBlowup.nested_material_cuts_at_threshold
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F σ y T k t S W (ν (-1)) Λ C B)
    {D : ℝ} (hd : d ≤ D)
    {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ branchedConcentrationThreshold D) :
    ∃ Q,
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B ∧
      ∀ p ∈ (ν (-1)).support \ Q, ∃ m : ℕ, 0 < m ∧ θ p = m ∧ HasNestedMaterialCuts S p m := by
  let L : ℝ := 16 * (max d 0 + 1)
  have hsmall : ε ^ 2 < Real.pi / 16 / L ^ 3 :=
    (pow_le_pow_left₀ hε.le hε_le 2).trans_lt (branchedConcentrationThreshold_sq_lt d D hd)
  obtain ⟨_, hw, _, hW, _, _, hθ, _, _, _, ht⟩ := h
  obtain ⟨hc, _, _, _, hQ⟩ := hsel
  obtain ⟨_, _, _, ha, hV, _, hΛ, _⟩ := hc
  obtain ⟨Q, hset, _⟩ := hQ ε hε
  refine ⟨Q, hset, ?_⟩
  rintro p ⟨hp, hp'⟩
  obtain ⟨⟨m, hm, he⟩, hd_p, _⟩ := hθ p (hW.symm ▸ hp)
  have hm' : (m : ℝ) ≤ d := by
    simpa [he] using ((ht (-1) (by norm_num)).2.2.2.2.2 p hp).2
  have hat : Λ {p} < ENNReal.ofReal (ε ^ 2) := by
    rw [hset.1] at hp'
    exact lt_of_not_ge hp'
  rw [he] at hd_p
  refine ⟨m, hm, he, ProperImmersedSurfaceSlice.nested_cuts_of_vague_density
    (fun i ↦ (ha i).2.2.2.2.1) hV hΛ hm hd_p (L := L) ?_ ?_⟩
  · dsimp [L]
    linarith only [hm', le_max_left d (0 : ℝ)]
  · exact hat.trans_le (ENNReal.ofReal_le_ofReal hsmall.le)

/-- Explicit-threshold version of `HasIntegralGaussianBlowup.unit_component_limits`
valid for every `ε ∈ Ioc 0 (branchedConcentrationThreshold D)` when `d ≤ D`. -/
public theorem HasIntegralGaussianBlowup.unit_component_limits_at_threshold
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F σ y T k t S W (ν (-1)) Λ C B)
    {D : ℝ} (hd : d ≤ D)
    {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ branchedConcentrationThreshold D) :
    ∃ Q,
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B ∧
      ∀ p ∈ (ν (-1)).support \ Q, ∃ m : ℕ, 0 < m ∧ θ p = m ∧
        ∀ η > 0, ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ s ∈ Icc a (a * 2),
          ∃ V : Fin m → Measure (SurfaceVarifoldPoint E),
            HasEmbeddedComponentSequence S p a s η V ∧ HasLocalUnitComponents W θ p s V ∧
            (∀ z ∈ Metric.ball p s, θ z =
              (Nat.card {j // z ∈ (surfaceVarifoldMass (V j)).support} : ℝ)) ∧
            ∀ j, (surfaceVarifoldMass (V j)).restrict (Metric.ball p s) =
              (μHE[2] : Measure E).restrict ((surfaceVarifoldMass (V j)).support ∩ Metric.ball p s) ∧
              ∀ z ∈ Metric.ball p s, ∀ r ∈ Ioc (0 : ℝ) s,
                (surfaceVarifoldMass (V j)).real (Metric.ball z r) ≤ Real.pi * (1 + η) * r ^ 2 := by
  obtain ⟨Q, hQ, hq⟩ := h.nested_material_cuts_at_threshold hsel hd hε hε_le
  refine ⟨Q, hQ, ?_⟩
  intro p hp
  obtain ⟨m, hm, he, hn⟩ := hq p hp
  obtain ⟨_, hw, _, hW, hg, _, hθ, _⟩ := h
  refine ⟨m, hm, he, ?_⟩
  intro η hη
  filter_upwards [hn.exists_unit_limits hsel.1.2.2.2.2.1 hsel.1.unit_defect hθ
    (hW.symm ▸ hp.1) he hη] with a ha
  obtain ⟨s, hs, V, hX, hL⟩ := ha
  exact ⟨s, hs, V, hX, hL, fun _ hz ↦ hL.count hg hz,
    fun j ↦ ⟨hL.area hg j, fun _ hz _ hr ↦ hX.mass_le hη j hz hr⟩⟩

/-- Explicit-threshold version of `HasIntegralGaussianBlowup.unit_component_smooth_graphs`
valid for every `ε ∈ Ioc 0 (branchedConcentrationThreshold D)` when `d ≤ D`. -/
public theorem HasIntegralGaussianBlowup.unit_component_smooth_graphs_at_threshold
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F σ y T k t S W (ν (-1)) Λ C B)
    {D : ℝ} (hd : d ≤ D)
    {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ branchedConcentrationThreshold D) :
    ∃ Q,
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
              let D_set := (fun z : E ↦ b⁻¹ • z) ⁻¹' Metric.ball p s
              (ν τ_time).restrict D_set =
                ∑ j, (dilateAreaMeasure b (surfaceVarifoldMass (V j))).restrict D_set) ∧
            ∀ j, (surfaceVarifoldMass (V j)).restrict (Metric.ball p s) =
              (μHE[2] : Measure E).restrict ((surfaceVarifoldMass (V j)).support ∩ Metric.ball p s) ∧
              (∀ z ∈ Metric.ball p s, ∀ r ∈ Ioc (0 : ℝ) s,
                (surfaceVarifoldMass (V j)).real (Metric.ball z r) ≤ Real.pi * (1 + η) * r ^ 2) ∧
              HasUnitSmoothShrinkerGraphAt (V j) (Metric.ball p s) p ∧
              ∀ z ∈ (surfaceVarifoldMass (V j)).support ∩ Metric.ball p s,
                HasUnitSmoothShrinkerGraphAt (V j) (Metric.ball p s) z := by
  obtain ⟨Q, hQ, hq⟩ := h.unit_component_limits_at_threshold hsel hd hε hε_le
  refine ⟨Q, hQ, fun p hp ↦ ?_⟩
  obtain ⟨m, hm, he, hn⟩ := hq p hp
  obtain ⟨_, _, _, hW, hg, _, _, _, _, _, hνt⟩ := h
  refine ⟨m, hm, he, fun η hη ↦ ?_⟩
  filter_upwards [hn η hη] with a ha
  obtain ⟨s, hs, V, hX, hL, hcount, hj⟩ := ha
  refine ⟨s, hs, V, hX, hL, ?_, hcount, ?_, fun j ↦ ?_⟩
  · rw [← hW]
    exact hL.support_inter_ball
  · intro τ_time hτ_time b D_set
    have hb : 0 < b := Real.sqrt_pos.mpr (neg_pos.mpr hτ_time)
    have hv : ν τ_time = dilateAreaMeasure b (surfaceVarifoldMass W) := by
      rw [hW]
      exact (hνt τ_time hτ_time).1
    rw [hv]
    exact hL.dilated_mass_sum hb
  · obtain ⟨harea_j, hmass_j⟩ := hj j
    exact ⟨harea_j, hmass_j, hL.smooth_center_graph hg j,
      fun _ hz ↦ hL.smooth_graph hg j hz⟩

/-- Direct specialization of `unit_component_smooth_graphs_at_threshold` at
`ε = branchedConcentrationThreshold D`. -/
public theorem HasIntegralGaussianBlowup.unit_component_smooth_graphs_at_branchedConcentrationThreshold
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F σ y T k t S W (ν (-1)) Λ C B)
    {D : ℝ} (hd : d ≤ D) :
    ∃ Q,
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q (branchedConcentrationThreshold D) B ∧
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
              let D_set := (fun z : E ↦ b⁻¹ • z) ⁻¹' Metric.ball p s
              (ν τ_time).restrict D_set =
                ∑ j, (dilateAreaMeasure b (surfaceVarifoldMass (V j))).restrict D_set) ∧
            ∀ j, (surfaceVarifoldMass (V j)).restrict (Metric.ball p s) =
              (μHE[2] : Measure E).restrict ((surfaceVarifoldMass (V j)).support ∩ Metric.ball p s) ∧
              (∀ z ∈ Metric.ball p s, ∀ r ∈ Ioc (0 : ℝ) s,
                (surfaceVarifoldMass (V j)).real (Metric.ball z r) ≤ Real.pi * (1 + η) * r ^ 2) ∧
              HasUnitSmoothShrinkerGraphAt (V j) (Metric.ball p s) p ∧
              ∀ z ∈ (surfaceVarifoldMass (V j)).support ∩ Metric.ball p s,
                HasUnitSmoothShrinkerGraphAt (V j) (Metric.ball p s) z :=
  h.unit_component_smooth_graphs_at_threshold hsel hd (branchedConcentrationThreshold_pos D) le_rfl

end BlowupAtThreshold

/-! ### Theorem 1(i) uniform counting bounds at `branchedConcentrationThreshold D` -/

section CountingBounds

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]

/-- Direct closed-ball counting bound obtained from `HasCurvatureConcentrationSet`
at `ε = branchedConcentrationThreshold D`. -/
public theorem HasCurvatureConcentrationSet.ncard_closedBall_le_at_threshold
    {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E} {N Q : Set E}
    {D : ℝ} {B : ℝ → ℝ}
    (hQ : HasCurvatureConcentrationSet S Λ N Q (branchedConcentrationThreshold D) B)
    {R : ℝ} (hR : 0 ≤ R) :
    ((Q ∩ Metric.closedBall 0 R).ncard : ℝ) ≤
      (branchedConcentrationThreshold D)⁻¹ ^ 2 * B R := by
  have hε : 0 < branchedConcentrationThreshold D := branchedConcentrationThreshold_pos D
  have hmul : ((Q ∩ Metric.closedBall 0 R).ncard : ℝ) *
      (branchedConcentrationThreshold D) ^ 2 ≤ B R :=
    (hQ.2.2.2.2.2.1 R hR).2
  have hcancel : (branchedConcentrationThreshold D)⁻¹ ^ 2 *
      (branchedConcentrationThreshold D) ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hε.ne', one_pow]
  calc ((Q ∩ Metric.closedBall 0 R).ncard : ℝ)
      = (branchedConcentrationThreshold D)⁻¹ ^ 2 * (branchedConcentrationThreshold D) ^ 2 *
          ((Q ∩ Metric.closedBall 0 R).ncard : ℝ) := by rw [hcancel, one_mul]
    _ = (branchedConcentrationThreshold D)⁻¹ ^ 2 *
          (((Q ∩ Metric.closedBall 0 R).ncard : ℝ) *
            (branchedConcentrationThreshold D) ^ 2) := by ring
    _ ≤ (branchedConcentrationThreshold D)⁻¹ ^ 2 * B R :=
        mul_le_mul_of_nonneg_left hmul (by positivity)

/-- Uniform Theorem 1(i) concentration-point counting bound on open balls `Metric.ball 0 R`
with explicit prefactor `branchedConcentrationCountConstant D` depending only on `D`. -/
public theorem HasCurvatureConcentrationSet.ncard_ball_le_branchedConcentrationCountConstant
    {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E} {N Q : Set E}
    {G : ℕ} {C D : ℝ}
    (hQ : HasCurvatureConcentrationSet S Λ N Q (branchedConcentrationThreshold D)
      (fun r ↦ (4 * Real.pi * (G : ℝ) + 96 * C) + (18 * C) * r ^ 2))
    (hC0 : 0 ≤ C) (hCD : C ≤ gaussianBallGrowthConstant * max D 0)
    {R : ℝ} (hR : 0 < R) :
    ((Q ∩ Metric.ball 0 R).ncard : ℝ) ≤
      branchedConcentrationCountConstant D * (R ^ 2 + 1 + 16 * Real.pi * ((G : ℝ) / 2)) := by
  have hε : 0 < branchedConcentrationThreshold D := branchedConcentrationThreshold_pos D
  have hball := hQ.ncard_ball hC0 hε hR
  dsimp only at hball
  have hcoef : (96 * C + 1) / (branchedConcentrationThreshold D) ^ 2 ≤
      branchedConcentrationCountConstant D := by
    unfold branchedConcentrationCountConstant
    exact div_le_div_of_nonneg_right (by linarith) (sq_pos_of_pos hε).le
  have hfac_nn : 0 ≤ R ^ 2 + 1 + 16 * Real.pi * ((G : ℝ) / 2) := by positivity
  exact hball.trans (mul_le_mul_of_nonneg_right hcoef hfac_nn)

end CountingBounds

end LeanGeometry.Ilmanen1995
