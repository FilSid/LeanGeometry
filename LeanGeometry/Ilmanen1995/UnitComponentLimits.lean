module

public import LeanGeometry.Ilmanen1995.LocalComponentSum
import all LeanGeometry.Ilmanen1995.ComponentMassLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Unit-density limits on the entire inner ball with exact support counts -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p z : E} {a r b s u δ : ℝ} {m : ℕ}
    {W : Measure (SurfaceVarifoldPoint E)} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {U : Set E}
    {θ : E → ℝ}
open ProperImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ
open scoped Manifold ContDiff
local notation "IP" => 𝓘(ℝ, Plane)

/-- Unit-density marked weak shrinkers over a ball. Each support passes
through the center. The cardinality counts indices, including coincident images. -/
@[expose] public def HasLocalUnitComponents (Z : Measure (SurfaceVarifoldPoint E))
    (ϑ : E → ℝ) (y : E) (c : ℝ) {n : ℕ} (L : Fin n → Measure (SurfaceVarifoldPoint E)) : Prop :=
  0 < c ∧ IsLocalComponentSum Z L (Metric.ball y c) ∧
  (∀ j, y ∈ (surfaceVarifoldMass (L j)).support ∧
    IsWeakStaticSurfaceShrinkerOn (L j) (Metric.ball y c) ∧
    ∀ z ∈ Metric.ball y c, z ∈ (surfaceVarifoldMass (L j)).support →
      Tendsto (fun r ↦ (surfaceVarifoldMass (L j)).real (Metric.ball z r) / (Real.pi*r^2))
        (𝓝[>] 0) (𝓝 1)) ∧
  ∀ z ∈ Metric.ball y c,
    (z ∈ (surfaceVarifoldMass Z).support ↔ ∃ j, z ∈ (surfaceVarifoldMass (L j)).support) ∧
    (z ∈ (surfaceVarifoldMass Z).support →
      ϑ z = (Nat.card {j // z ∈ (surfaceVarifoldMass (L j)).support} : ℝ))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [BorelSpace M] {X : ℕ → ProperImmersedSurfaceSlice M E}
    {A : ℕ → Fin m → Set M} {t : ℕ → ℝ}

/-- Strict subsequence of actual closed cuts. Every index tracks one
whole embedded material component of that cut and its marked limit. -/
@[expose] public def HasEmbeddedComponentSequence (S : ℕ → ProperImmersedSurfaceSlice M E)
    (y : E) (c s η : ℝ) {n : ℕ} (L : Fin n → Measure (SurfaceVarifoldPoint E)) : Prop :=
  (∀ j, (L j).Regular) ∧
  ∃ (φ : ℕ → ℕ) (t : ℕ → ℝ) (A : ℕ → Fin n → Set M), StrictMono φ ∧
    Tendsto t atTop (𝓝 s) ∧ (∀ i, (S (φ i)).IsComponentLabeling y c (t i) n (A i)) ∧
    (∀ i j, IsClosedEmbedding ((A i j).domRestrict (S (φ i)).position) ∧
      ∀ z ∈ Metric.closedBall y (t i), ∀ s ∈ Ioc (0:ℝ) (t i),
        (S (φ i)).area.real (A i j ∩ (S (φ i)).position ⁻¹' Metric.ball z s) <
          Real.pi*(1+η)*s^2) ∧
    ∀ j, VagueMeasureTendsto (fun i ↦ (S (φ i)).partVarifold (A i j)) atTop (L j)

variable [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]

private theorem count_limits [W.Regular]
    (hl : ∀ i, (X i).IsComponentLabeling p a (t i) m (A i))
    (hts : Tendsto t atTop (𝓝 s))
    (hv : VagueMeasureTendsto (fun i ↦ (X i).varifold) atTop W)
    (he : ∀ R, 0 < R → Tendsto (fun i ↦ (X i).defectEnergy 1 R) atTop (𝓝 0))
    (hc : ∀ j, VagueMeasureTendsto (fun i ↦ (X i).partVarifold (A i j)) atTop (V j))
    (hs : IsLocalComponentSum W V (Metric.ball p s))
    (hθ : HasIntegralPlaneTangents W θ)
    (hd : 0 < δ) (hδ : (m:ℝ)*δ < 1)
    (hu : ∀ i j, ∀ z ∈ Metric.closedBall p (t i), ∀ s ∈ Ioc (0:ℝ) (t i),
      (X i).area.real (A i j ∩ (X i).position ⁻¹' Metric.ball z s) < Real.pi*(1+δ)*s^2)
    (hz : z ∈ Metric.ball p s) (hz' : z ∈ (surfaceVarifoldMass W).support) :
    (∃ j, z ∈ (surfaceVarifoldMass (V j)).support) ∧
    θ z = (Nat.card {j // z ∈ (surfaceVarifoldMass (V j)).support} : ℝ) ∧
    ∀ j, z ∈ (surfaceVarifoldMass (V j)).support →
      Tendsto (fun r ↦ (surfaceVarifoldMass (V j)).real (Metric.ball z r) / (Real.pi*r^2))
        (𝓝[>] 0) (𝓝 1) := by
  let := hs.1
  obtain ⟨⟨n,hn,hn'⟩,ht,_⟩ := hθ z hz'
  rw [hn'] at ht
  have ha := (dist_nonneg (x := z) (y := p)).trans_lt (Metric.mem_ball.mp hz)
  obtain ⟨hnum,htend⟩ := hs.count_of_integer_density (Metric.isOpen_ball.mem_nhds hz) ht
    (fun j hj ↦ IsComponentLabeling.lower_density hl hts hv he j (hc j) hz hj ht) hd.le hδ
    (fun j ↦ by
      filter_upwards [Ioo_mem_nhdsGT ha] with r hr
      apply upper_part j (hc j) (by positivity)
      filter_upwards [hts.eventually (Ioi_mem_nhds (Metric.mem_ball.mp hz)),
        hts.eventually (Ioi_mem_nhds hr.2)] with i hzi hri
      exact hu i j _ (Metric.mem_closedBall.mpr (le_of_lt hzi)) r ⟨hr.1,le_of_lt hri⟩)
  obtain ⟨j,hj⟩ := (Nat.card_pos_iff.mp (hnum ▸ hn)).1.some
  exact ⟨⟨j,hj⟩,hn'.trans (congrArg Nat.cast hnum),htend⟩

private theorem unit_components_of_counts [W.Regular]
    (hl : ∀ i, (X i).IsComponentLabeling p a (t i) m (A i))
    (hts : Tendsto t atTop (𝓝 s))
    (hv : VagueMeasureTendsto (fun i ↦ (X i).varifold) atTop W)
    (he : ∀ R, 0 < R → Tendsto (fun i ↦ (X i).defectEnergy 1 R) atTop (𝓝 0))
    (hc : ∀ j, VagueMeasureTendsto (fun i ↦ (X i).partVarifold (A i j)) atTop (V j))
    (hs : IsLocalComponentSum W V (Metric.ball p s))
    (hθ : HasIntegralPlaneTangents W θ)
    (hd : 0 < δ) (hδ : (m:ℝ)*δ < 1)
    (hu : ∀ i j, ∀ z ∈ Metric.closedBall p (t i), ∀ s ∈ Ioc (0:ℝ) (t i),
      (X i).area.real (A i j ∩ (X i).position ⁻¹' Metric.ball z s) < Real.pi*(1+δ)*s^2)
    (ha : 0 < s)
    (hp : ∀ j, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ i in atTop,
      (Real.pi/2)*r^2 ≤ (X i).area.real (A i j ∩ (X i).position ⁻¹' Metric.ball p r)) :
    HasLocalUnitComponents W θ p s V := by
  let := hs.1
  have H := fun {z : E} ↦ count_limits (z := z) hl hts hv he hc hs hθ hd hδ hu
  refine ⟨ha,hs,fun j ↦ ⟨center_mem j (hc j) (hp j),
    IsComponentLabeling.weak_limit hl hts hv he j (hc j),?_⟩,?_⟩
  · intro z hz hz'
    exact (H hz (hs.support_subset j hz')).2.2 j hz'
  intro z hz
  exact ⟨⟨fun hz' ↦ (H hz hz').1,fun ⟨j,hj⟩ ↦ hs.support_subset j hj⟩,
    fun hz' ↦ (H hz hz').2.1⟩

end LeanGeometry.Ilmanen1995
