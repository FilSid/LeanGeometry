module

public import LeanGeometry.Ilmanen1995.IntegralPlaneTangents
public import LeanGeometry.Ilmanen1995.DilatedTangentGraph
public import LeanGeometry.Ilmanen1995.IntegralTangentGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Integer densities and all marked tangents at every negative time -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- At every spatial support point, positive integral density and the
classification of *all* sequential marked tangents. Subsequence compactness
is included for every sequence of positive spatial radii tending to zero.
No single direction or fixed set of directions is prescribed. -/
@[expose] public def HasIntegralPlaneTangents
    (W : Measure (SurfaceVarifoldPoint E)) (θ : E → ℝ) : Prop :=
  let μ := surfaceVarifoldMass W
  ∀ x ∈ μ.support, (∃ n : ℕ, 0 < n ∧ θ x = n) ∧
    Tendsto (fun r ↦ μ.real (Metric.ball x r) / (Real.pi*r^2)) (𝓝[>] 0) (𝓝 (θ x)) ∧
    ∀ r : ℕ → ℝ, (∀ i, 0 < r i) → Tendsto r atTop (𝓝 0) →
      (∃ (φ : ℕ → ℕ) (V : Measure (SurfaceVarifoldPoint E)),
        StrictMono φ ∧ V.Regular ∧
        VagueMeasureTendsto (fun i ↦ parabolicSurfaceVarifoldRescale x (r (φ i)) W) atTop V ∧
        IsIntegralPlaneSum V (θ x)) ∧
      (∀ V : Measure (SurfaceVarifoldPoint E), V.Regular →
        VagueMeasureTendsto (fun i ↦ parabolicSurfaceVarifoldRescale x (r i) W) atTop V →
        IsIntegralPlaneSum V (θ x))

local notation "Plane" => ℝ × ℝ

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]

/-- Upgrade the tangent graph using actual curvature convergence. This applies
also at points of the support outside its full-measure tangent carrier. -/
public theorem HasSurfaceTangentGraph.hasIntegralPlaneTangents
    {W : Measure (SurfaceVarifoldPoint E)} {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    (hg : HasSurfaceTangentGraph W A θ τ)
    (S : ℕ → ProperImmersedSurfaceSlice M E)
    (h3 : ∀ i j, ContDiffOn ℝ 3 ((S i).position ∘ (S i).inverse j) ((S i).charts j).target)
    {Λ : Measure E} [Λ.Regular]
    (hV : VagueMeasureTendsto (fun i ↦ (S i).varifold) atTop W)
    (hΛ : VagueMeasureTendsto (fun i ↦ (S i).curvatureEnergyMeasure) atTop Λ)
    (hW : IsWeakStaticSurfaceShrinker W) :
    HasIntegralPlaneTangents W θ := by
  obtain ⟨hreg,_,_,_,_,_,_,_,_,_,hd,_⟩ := hg
  intro x hx
  have hp := (hd x).2.1.mpr hx
  have hθ := (hd x).2.2
  have hall (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (hz : Tendsto r atTop (𝓝 0))
      (V : Measure (SurfaceVarifoldPoint E)) (hVr : V.Regular)
      (ht : VagueMeasureTendsto (fun i ↦ parabolicSurfaceVarifoldRescale x (r i) W) atTop V) :=
    isIntegralPlaneSum_of_vague_spatial_tangent S h3 hV hΛ hW x hp.le hθ r hr hz ht
  have hex (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (hz : Tendsto r atTop (𝓝 0)) :
      ∃ (φ : ℕ → ℕ) (V : Measure (SurfaceVarifoldPoint E)),
        StrictMono φ ∧ V.Regular ∧
        VagueMeasureTendsto (fun i ↦ parabolicSurfaceVarifoldRescale x (r (φ i)) W) atTop V ∧
        IsIntegralPlaneSum V (θ x) := by
    obtain ⟨φ,V,hφ,hVr,_,ht,_⟩ :=
      exists_radon_spatial_tangent_of_positive_density W x r hr hz hp hθ
    exact ⟨φ,V,hφ,hVr,ht,hall (r ∘ φ) (fun i ↦ hr _) (hz.comp hφ.tendsto_atTop) V hVr ht⟩
  refine ⟨?_,hθ,fun r hr hz ↦ ⟨hex r hr hz,fun V h ht ↦ hall r hr hz V h ht⟩⟩
  obtain ⟨r,_,hr,hz⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  obtain ⟨_,_,_,_,_,F,n,_,_,hn⟩ := hex r hr hz
  exact ⟨_,Nat.cast_pos.mp (hp.trans_eq hn),hn⟩

/-- Every negative-time rescaling preserves the same integer coefficients
and the complete collection of possible marked tangent cones. -/
public theorem HasIntegralPlaneTangents.dilated
    {W : Measure (SurfaceVarifoldPoint E)} {θ : E → ℝ}
    (h : HasIntegralPlaneTangents W θ) {t : ℝ} (ht : t < 0) :
    HasIntegralPlaneTangents (weakShrinkerDilatedVarifold W t)
      (fun x ↦ θ ((Real.sqrt (-t))⁻¹ • x)) := by
  let a := Real.sqrt (-t)
  have ha : 0 < a := Real.sqrt_pos.mpr (neg_pos.mpr ht)
  let U := weakShrinkerDilatedVarifold W t
  intro x hx
  let y := a⁻¹ • x
  have hball (r : ℝ) : surfaceVarifoldMass U (Metric.ball x r) =
      ENNReal.ofReal (a^2) * surfaceVarifoldMass W (Metric.ball y (r/a)) := by
    change surfaceVarifoldMass (parabolicSurfaceVarifoldRescale 0 a⁻¹ W) _ = _
    rw [surfaceVarifoldMass_parabolicSurfaceVarifoldRescale_ball 0 x (inv_pos.mpr ha),inv_inv,
      zero_add,div_eq_inv_mul]
  have hy : y ∈ (surfaceVarifoldMass W).support := by
    rw [Metric.nhds_basis_ball.mem_measureSupport]
    intro r hr
    have hpos := (Metric.nhds_basis_ball.mem_measureSupport.mp hx) (r*a) (mul_pos hr ha)
    rw [hball,mul_div_cancel_right₀ _ ha.ne'] at hpos
    exact pos_of_ne_zero fun hn ↦ by
      rw [hn,mul_zero] at hpos
      exact hpos.false
  obtain ⟨hi,hθ,hall⟩ := h y hy
  refine ⟨hi,?_,?_⟩
  · have hscale : Tendsto (fun r : ℝ ↦ r/a) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id (x := (0:ℝ)))).div_const a
      filter_upwards [self_mem_nhdsWithin] with r hr using div_pos hr ha
    refine (hθ.comp hscale).congr' (Eventually.of_forall fun r ↦ ?_)
    change (surfaceVarifoldMass W).real (Metric.ball y (r/a)) / (Real.pi*(r/a)^2) =
      (surfaceVarifoldMass U).real (Metric.ball x r) / (Real.pi*r^2)
    rw [measureReal_def,measureReal_def,hball,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sq_nonneg _),div_pow,← mul_div_assoc,div_div_eq_mul_div]
    ring
  · have he (r : ℝ) : parabolicSurfaceVarifoldRescale x r U =
        parabolicSurfaceVarifoldRescale y (r/a) W := by
      have he := parabolicSurfaceVarifoldRescale_dilated W y r t
      change parabolicSurfaceVarifoldRescale (a • y) r U =
        parabolicSurfaceVarifoldRescale y (r/a) W at he
      rw [show a • y = x from smul_inv_smul₀ ha.ne' x] at he
      exact he
    intro r hr hz
    have h' := hall (fun i ↦ r i / a) (fun i ↦ div_pos (hr i) ha)
      (by simpa using hz.div_const a)
    simpa only [show weakShrinkerDilatedVarifold W t = U from rfl,he] using h'

end LeanGeometry.Ilmanen1995
