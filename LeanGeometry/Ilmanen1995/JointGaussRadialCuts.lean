module

public import LeanGeometry.Ilmanen1995.GaussLevelCurvatureBudget
public import LeanGeometry.Ilmanen1995.RadialBoundaryEnergySelection
public import LeanGeometry.Ilmanen1995.ScalarLevelTransversality
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Choose one physical sphere transverse to prescribed material levels -/

namespace LeanGeometry.Ilmanen1995

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [SecondCountableTopology M]
  [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable {S : ProperImmersedSurfaceSlice M E}

/-- The radial differential is nonzero along the level's true tangent in
each product chart at every intersection with the given sphere. -/
@[expose] public def RegularMaterialScalarLevel.TransverseToSphere
    {f : M → ℝ} (L : RegularMaterialScalarLevel S f) (y : E) (r : ℝ) : Prop :=
  ∀ i t, (L.value, t) ∈ (L.charts i).target →
    ‖S.position (L.inverse i (L.value, t)) - y‖ = r →
    fderiv ℝ (fun z ↦ ‖S.position (L.inverse i z) - y‖ ^ 2) (L.value, t) (0, 1) ≠ 0

omit [SecondCountableTopology M] [BorelSpace M] [Nonempty M] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
/-- The exceptional squared radii from all material curves are null.
On the physical annulus, their preimage in normalized radius is also null. -/
public theorem ae_transverseToSphere_normalized {ι : Type*} [Countable ι]
    {f : ι → M → ℝ} (L : ∀ i, RegularMaterialScalarLevel S (f i)) (y : E)
    {R : ℝ} (hR : 0 < R) :
    ∀ᵐ u ∂(volume.restrict (Ioo (1 : ℝ) 2)), ∀ i, (L i).TransverseToSphere y (R*u) := by
  have hScale : QuasiMeasurePreserving (fun u : ℝ ↦ R*u) volume volume := by
    simpa only [smul_eq_mul] using Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hR.ne'
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae (hScale.ae (ae_vertical_fderiv_at_pos_radius_ne_zero_family L y))]
    with u hu hQuat
  have hu' : 0 < R*u := mul_pos hR (zero_lt_one.trans hu.1)
  intro j i t ht hDist
  exact hQuat hu' j i t ht (congrArg (fun v : ℝ ↦ v^2) hDist)

namespace ProperImmersedSurfaceSlice

/-- The same genuine radial coarea selection, with its physical boundary
energy bound, can impose transversality to all prescribed material levels. -/
public theorem exists_regular_radial_boundary_curvature_lt_transverse_to_levels
    (S : ProperImmersedSurfaceSlice M E) {ι : Type*} [Countable ι] {f : ι → M → ℝ}
    (L : ∀ i, RegularMaterialScalarLevel S (f i)) (y : E) {R : ℝ} (hR : 0 < R)
    {C : ℝ≥0∞}
    (hEnergy : S.curvatureEnergyMeasure (Metric.ball y (2*R) \ Metric.closedBall y R) < C) :
    let ρ (x : M) := ‖S.position x - y‖ / R
    ∃ u ∈ Ioo (1 : ℝ) 2, (∀ i, (L i).TransverseToSphere y (R*u)) ∧
      ∃ (e : ℕ → OpenPartialHomeomorph M Plane) (q : ℕ → Plane → M) (arc : Measure M),
        IsCompact (S.position ⁻¹' Metric.sphere y (R*u)) ∧
        (∀ x ∈ S.position ⁻¹' Metric.sphere y (R*u),
          ∃ i, x ∈ (S.charts i).source ∧
            fderiv ℝ (ρ ∘ S.inverse i) (S.charts i x) ≠ 0) ∧
        (S.position ⁻¹' Metric.sphere y (R*u) ⊆ ⋃ i, (e i).source) ∧
        (∀ i, Measurable (q i) ∧ EqOn (q i) (e i).symm (e i).target ∧
          ContDiffOn ℝ 1 (S.position ∘ q i) (e i).target ∧
          ∀ x ∈ (e i).source, ρ x ∈ Ioo 1 2 → (e i x).1 = ρ x) ∧
        (∀ i, arc.restrict (e i).source =
          (volume.withDensity (fun s ↦ coareaSliceDensity (S.position ∘ q i) (e i).target (u,s))).map
            (fun s ↦ q i (u,s))) ∧
        arc.restrict (S.position ⁻¹' Metric.sphere y (R*u)) = arc ∧
        (∫⁻ x, ENNReal.ofReal (S.secondFundamentalSq x) ∂arc) < ENNReal.ofReal R⁻¹ * C :=
  S.exists_regular_radial_boundary_curvature_lt_of_ae y hR
    (ae_transverseToSphere_normalized L y hR) hEnergy

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
