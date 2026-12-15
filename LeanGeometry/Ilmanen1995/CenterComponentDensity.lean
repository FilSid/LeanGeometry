module

public import LeanGeometry.Ilmanen1995.ComponentAreaBalance
public import LeanGeometry.Ilmanen1995.GaussianBlowupNestedCuts
import all LeanGeometry.Ilmanen1995.ComponentAreaBalance
import all LeanGeometry.Ilmanen1995.ApproximationInteriorMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Interior density of each approximating material component -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology
open scoped ContDiff InnerProductSpace Manifold ENNReal

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

namespace ProperImmersedSurfaceSlice

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [BorelSpace M] [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} [W.Regular] {p : E} {m : ℕ}
    {a b r s R d u v δ : ℝ}

variable (hv : VagueMeasureTendsto (fun i ↦ (S i).varifold) atTop W)
    (hd : Tendsto (fun r ↦ (surfaceVarifoldMass W).real (Metric.ball p r) / (Real.pi*r^2))
      (𝓝[>] 0) (𝓝 (m:ℝ)))
    (he : ∀ R, 0 < R → Tendsto (fun i ↦ (S i).defectEnergy 1 R) atTop (𝓝 0))

include hv hd he in
omit [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] in
private theorem energy_eventually (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in 𝓝[>] 0, ∀ᶠ i in atTop,
      (surfaceVarifoldMass (S i).varifold).real (Metric.ball p R) < (Real.pi*(m:ℝ)+δ)*R^2 ∧
      (∫ x in (S i).position ⁻¹' Metric.ball p R, ‖(S i).meanCurvature x‖^2 ∂(S i).area) < δ^2 := by
  let : ∀ i, IsFiniteMeasureOnCompacts (S i).varifold :=
    fun i ↦ (S i).isFiniteMeasureOnCompacts_varifold
  exact small_outer_energy hv.surfaceVarifoldMass hd he (lt_add_of_pos_right _ hδ) (sq_pos_of_pos hδ)

include hv hd he in
private theorem eventual_component_bounds (ha : 0 < a)
    (hc : ∀ s ∈ Ioc (0:ℝ) a, ∀ᶠ i in atTop, ∀ r, (S i).IsCoveringMaterialCut p a r m →
      CoversMaterialComponents ((S i).position ⁻¹' Metric.ball p s)
        ((S i).position ⁻¹' Metric.closedBall p r)) (hu : u < Real.pi) (hw : Real.pi < v) :
    ∀ᶠ R : ℝ in 𝓝[>] 0, ∀ᶠ i in atTop, ∀ r, (S i).IsCoveringMaterialCut p a r m →
      ∀ c : ConnectedComponents ↥((S i).position ⁻¹' Metric.closedBall p r),
        (S i).area.real (materialComponent c ∩ (S i).position ⁻¹' Metric.ball p R) ∈
          Ioo (u*R^2) (v*R^2) := by
  obtain ⟨δ,hδ,h₁,h₂⟩ := split_slack m hu hw
  filter_upwards [Ioo_mem_nhdsGT ha,energy_eventually hv hd he hδ.1] with R hR hA
  have h₃ : R*δ ∈ Ioc (0:ℝ) a := ⟨mul_pos hR.1 hδ.1,
    ((mul_lt_of_lt_one_right hR.1 hδ.2).trans hR.2).le⟩
  filter_upwards [hA,hc (R*δ) h₃] with i hi hC
  intro r hr c
  let := hr.2.2.1.2.1
  exact component_mass_bounds hr.2.2.1.2.2.2.1 hR.1 (hR.2.trans hr.1.1)
    hδ h₁ h₂ hi.1 hi.2.le (hC r hr) c

include hv hd he in
/-- The mass ratio at the center of each fixed family of covering cuts
approaches pi, uniformly in every eligible radius and component. The
approximation index may depend on the smaller observation scale. -/
public theorem HasNestedMaterialCuts.component_mass (h : HasNestedMaterialCuts S p m) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, (∀ᶠ i in atTop, ∃ r, (S i).IsCoveringMaterialCut p a r m) ∧
      ∀ u < Real.pi, ∀ v > Real.pi,
        ∀ᶠ R : ℝ in 𝓝[>] 0, ∀ᶠ i in atTop, ∀ r, (S i).IsCoveringMaterialCut p a r m →
          ∀ c : ConnectedComponents ↥((S i).position ⁻¹' Metric.closedBall p r),
            (S i).area.real (materialComponent c ∩ (S i).position ⁻¹' Metric.ball p R) ∈
              Ioo (u*R^2) (v*R^2) := by
  filter_upwards [self_mem_nhdsWithin,h] with a ha hA
  exact ⟨hA.1,fun _ hu _ hw ↦ eventual_component_bounds hv hd he ha hA.2.1 hu hw⟩

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
