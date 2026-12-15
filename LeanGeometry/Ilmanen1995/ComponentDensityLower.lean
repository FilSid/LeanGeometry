module

public import LeanGeometry.Ilmanen1995.ComponentMassLimit
import all LeanGeometry.Ilmanen1995.ComponentMassLimit
import all LeanGeometry.Ilmanen1995.ComponentAreaLower
import all LeanGeometry.Ilmanen1995.ComponentAreaBalance
import all LeanGeometry.Ilmanen1995.ApproximationInteriorMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Pointwise unit lower density for each limit component -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology
open scoped ContDiff InnerProductSpace Manifold ENNReal NNReal

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

namespace ProperImmersedSurfaceSlice

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {S : ProperImmersedSurfaceSlice M E} {p : E}
    {a r b s : ℝ} {m : ℕ} {D : Set M}

variable {X : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {A : ℕ → Fin m → Set M} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {t : ℕ → ℝ}
variable [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
variable [W.Regular] {Z : Measure (SurfaceVarifoldPoint E)} [Z.Regular] {z : E} {d : ℝ}

private theorem lower_density_of_hits
    (hl : ∀ i, (X i).IsComponentLabeling p a (t i) m (A i))
    (hts : Tendsto t atTop (𝓝 s))
    (hv : VagueMeasureTendsto (fun i ↦ (X i).varifold) atTop W)
    (he : ∀ R, 0 < R → Tendsto (fun i ↦ (X i).defectEnergy 1 R) atTop (𝓝 0))
    (j : Fin m)
    (hc : VagueMeasureTendsto (fun i ↦ (X i).partVarifold (A i j)) atTop Z)
    (hz : z ∈ Metric.ball p s) (hhit : ∀ r > 0, ∀ᶠ i in atTop,
      (A i j ∩ (X i).position ⁻¹' Metric.ball z r).Nonempty)
    (hd : Tendsto (fun r ↦ (surfaceVarifoldMass W).real (Metric.ball z r) / (Real.pi*r^2))
      (𝓝[>] 0) (𝓝 d)) :
    ∀ u < 1, ∀ᶠ r : ℝ in 𝓝[>] 0,
      u < (surfaceVarifoldMass Z).real (Metric.ball z r) / (Real.pi*r^2) := by
  intro u hu
  obtain ⟨δ,hδ,hlo,_⟩ := split_slack m
    (show u*Real.pi < Real.pi by simpa using mul_lt_mul_of_pos_right hu Real.pi_pos)
    (lt_add_one Real.pi)
  obtain ⟨q,hq,hq'⟩ := exists_between (Metric.mem_ball.mp hz)
  obtain ⟨b,hb,hsb⟩ := Metric.mem_nhds_iff.mp
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hq))
  let : ∀ i, IsFiniteMeasureOnCompacts (X i).varifold :=
    fun i ↦ (X i).isFiniteMeasureOnCompacts_varifold
  have hE := small_outer_energy hv.surfaceVarifoldMass hd he (lt_add_one _)
    (sq_pos_of_pos hδ.1)
  have hh : ∀ᶠ R : ℝ in 𝓝[>] 0, ∀ᶠ i in atTop,
      lowerCoeff δ*R^2 ≤ (X i).area.real (A i j ∩ (X i).position ⁻¹' Metric.ball z R) := by
    filter_upwards [Ioo_mem_nhdsGT hb,hE] with R hR hRE
    filter_upwards [hRE,hhit _ (mul_pos hR.1 hδ.1),hts.eventually (Ioi_mem_nhds hq')]
      with i hi hh hqi
    obtain ⟨hr,e,heq⟩ := hl i
    let := hr.2.2.1.2.1
    rw [heq] at hh ⊢
    exact component_lower_of_hit hR.1
      (((Metric.ball_subset_ball hR.2.le).trans hsb).trans (Metric.ball_subset_ball (le_of_lt hqi)))
      hδ.1 hδ.2 hi.2.le (e j) hh
  filter_upwards [self_mem_nhdsWithin,lower_part j hc hh] with r hr hR
  have hp : 0 < r^2 := sq_pos_of_pos hr
  rw [lt_div_iff₀ (mul_pos Real.pi_pos hp),← mul_assoc]
  exact (mul_lt_mul_of_pos_right hlo hp).trans_le hR

/-- At every interior support point of a component with finite limiting
total density, the lower density of that component is at least one. -/
public theorem IsComponentLabeling.lower_density
    (hl : ∀ i, (X i).IsComponentLabeling p a (t i) m (A i))
    (hts : Tendsto t atTop (𝓝 s))
    (hv : VagueMeasureTendsto (fun i ↦ (X i).varifold) atTop W)
    (he : ∀ R, 0 < R → Tendsto (fun i ↦ (X i).defectEnergy 1 R) atTop (𝓝 0))
    (j : Fin m)
    (hc : VagueMeasureTendsto (fun i ↦ (X i).partVarifold (A i j)) atTop Z)
    (hz : z ∈ Metric.ball p s) (hs : z ∈ (surfaceVarifoldMass Z).support)
    (hd : Tendsto (fun r ↦ (surfaceVarifoldMass W).real (Metric.ball z r) / (Real.pi*r^2))
      (𝓝[>] 0) (𝓝 d)) :
    ∀ u < 1, ∀ᶠ r : ℝ in 𝓝[>] 0,
      u < (surfaceVarifoldMass Z).real (Metric.ball z r) / (Real.pi*r^2) :=
  lower_density_of_hits hl hts hv he j hc hz (fun _ ↦ part_hit j hc hs) hd

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
