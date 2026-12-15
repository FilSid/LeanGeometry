module

public import LeanGeometry.Ilmanen1995.MaterialPartVariation
import all LeanGeometry.Ilmanen1995.MaterialPartVariation
import all LeanGeometry.Ilmanen1995.LabeledMaterialCuts
import Mathlib.Tactic.NormNum

/-! # Local weak shrinker equation for a labeled component limit -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology
open scoped ContDiff InnerProductSpace Manifold ENNReal NNReal

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p : E}
    {a r b s : ℝ} {m : ℕ} {D : Set M}

/-- Weak equation (5) on an ambient open region. The compact support
is required to stay inside the region, excluding artificial cut boundaries. -/
@[expose] public def IsWeakStaticSurfaceShrinkerOn (V : Measure (SurfaceVarifoldPoint E))
    (U : Set E) : Prop :=
  IsFiniteMeasureOnCompacts V ∧
  ∀ (Y : E → E), ContDiff ℝ 1 Y → HasCompactSupport Y → tsupport Y ⊆ U →
    surfaceVarifoldFirstVariation V Y = (1 / 2 : ℝ) * ∫ q, surfaceVarifoldDriftTest Y q ∂V

/-- The local weak equation pairs finite integrals for all compactly
supported tests. The support condition is needed only for the equality. -/
public theorem IsWeakStaticSurfaceShrinkerOn.integrable {V : Measure (SurfaceVarifoldPoint E)}
    {U : Set E} (h : IsWeakStaticSurfaceShrinkerOn V U) {Y : E → E} (hY : ContDiff ℝ 1 Y)
    (hc : HasCompactSupport Y) :
    Integrable (surfaceVarifoldDivergence Y) V ∧ Integrable (surfaceVarifoldDriftTest Y) V := by
  let := h.1
  exact ⟨(continuous_surfaceVarifoldDivergence hY).integrable_of_hasCompactSupport
    (hasCompactSupport_surfaceVarifoldDivergence hc),
    (continuous_surfaceVarifoldDriftTest hY.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_surfaceVarifoldDriftTest hc)⟩

namespace ProperImmersedSurfaceSlice

variable {X : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {A : ℕ → Fin m → Set M} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {t : ℕ → ℝ}
variable [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]

/-- Every marked limit of a labeled component satisfies the local weak
shrinker equation when the fixed-time residual of the full slices tends to zero. -/
public theorem IsComponentLabeling.weak_limit {Z : Measure (SurfaceVarifoldPoint E)}
    [IsFiniteMeasureOnCompacts Z]
    (hl : ∀ i, (X i).IsComponentLabeling p a (t i) m (A i))
    (hts : Tendsto t atTop (𝓝 s))
    (hv : VagueMeasureTendsto (fun i ↦ (X i).varifold) atTop W)
    (he : ∀ R, 0 < R → Tendsto (fun i ↦ (X i).defectEnergy 1 R) atTop (𝓝 0))
    (j : Fin m)
    (hz : VagueMeasureTendsto (fun i ↦ (X i).partVarifold (A i j)) atTop Z) :
    IsWeakStaticSurfaceShrinkerOn Z (Metric.ball p s) := by
  refine ⟨inferInstance,?_⟩
  intro Y hY hYc hs
  obtain ⟨R,hR,hYS⟩ := hYc.isBounded.subset_ball_lt 0 (0:E)
  have hYsq : HasCompactSupport (fun y ↦ ‖Y y‖^2) := by
    refine hYc.mono' ?_
    intro y hy
    by_contra hn
    exact hy (by simp [image_eq_zero_of_notMem_tsupport hn])
  have ha := hv.surfaceVarifoldMass (fun y ↦ ‖Y y‖^2) (hY.continuous.norm.pow 2) hYsq
  have hd := hz _ (continuous_surfaceVarifoldDriftTest hY.continuous)
    (hasCompactSupport_surfaceVarifoldDriftTest hYc)
  have ht := (hz.firstVariation hY hYc).sub (hd.const_mul (1/2:ℝ))
  have hu := ((Real.continuous_sqrt.tendsto _).comp (he R hR)).mul
    ((Real.continuous_sqrt.tendsto _).comp ha)
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  refine tendsto_nhds_unique ht.abs
    (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (h := fun i ↦ Real.sqrt ((X i).defectEnergy 1 R) *
        Real.sqrt (∫ y, ‖Y y‖ ^ 2 ∂surfaceVarifoldMass (X i).varifold)) tendsto_const_nhds ?_
      (.of_forall fun _ ↦ abs_nonneg _) ?_)
  · simpa only [Function.comp_def,Real.sqrt_zero,zero_mul] using hu
  obtain ⟨u,hu,hsub⟩ := compact_in_limit_ball hYc hs
  filter_upwards [hts.eventually (Ioi_mem_nhds hu)] with i hi
  simpa only [mul_one,one_div] using
    abs_part_variation ((hl i).closed_part j) ((hl i).open_part j) hY
      (hsub.trans (Metric.ball_subset_ball (le_of_lt hi))) hYS 1

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
