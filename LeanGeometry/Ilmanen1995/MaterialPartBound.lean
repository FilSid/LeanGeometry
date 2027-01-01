module

public import LeanGeometry.Ilmanen1995.MaterialVariationBound

/-! # Material first variation restricted to a whole piece over an open set -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
open Filter Function MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Manifold
local notation "P" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, P)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → P)
variable {M : Type*} [TopologicalSpace M] [T2Space M]

private theorem eventually_indicator {X : Type*} [Zero X] {Z : M → X}
    {A U K : Set M} (ho : IsOpen (A ∩ U)) (hk : IsCompact K) (hs : K ⊆ U)
    (hZ : ∀ x ∉ K, Z x = 0) {x : M} (hx : x ∈ A) :
    A.indicator Z =ᶠ[𝓝 x] Z := by
  by_cases hu : x ∈ U
  · filter_upwards [ho.mem_nhds ⟨hx,hu⟩] with y hy
    exact indicator_of_mem hy.1 _
  filter_upwards [hk.isClosed.isOpen_compl.mem_nhds (fun h ↦ hu (hs h))] with y hy
  by_cases ha : y ∈ A
  · exact indicator_of_mem ha _
  exact (indicator_of_notMem ha _).trans (hZ y hy).symm

private theorem indicator_local {X : Type*} [Zero X] [TopologicalSpace X] {Z : M → X}
    {A U K : Set M} (ha : IsClosed A) (ho : IsOpen (A ∩ U)) (hk : IsCompact K)
    (hs : K ⊆ U) (hz : Continuous Z) (hZ : ∀ x ∉ K, Z x = 0) :
    Continuous (A.indicator Z) ∧ HasCompactSupport (A.indicator Z) := by
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ A
    · exact hz.continuousAt.congr_of_eventuallyEq (eventually_indicator ho hk hs hZ hx)
    refine (continuousAt_const (y := (0:X))).congr_of_eventuallyEq ?_
    filter_upwards [ha.isOpen_compl.mem_nhds hx] with y hy
    exact indicator_of_notMem hy _
  apply HasCompactSupport.of_support_subset_isCompact hk
  intro x hx
  by_contra hn
  by_cases ht : x ∈ A
  · exact hx ((indicator_of_mem ht _).trans (hZ x hn))
  exact hx (indicator_of_notMem ht _)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [ChartedSpace P M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [IsManifold IP ∞ M]

/-- Localize a chartwise material variation to a closed set that is open
over the region containing both supports. -/
public theorem setIntegral_le_zero_of_material_variation (S : ProperImmersedSurfaceSlice M E)
    {A U K : Set M} (ha : IsClosed A) (ho : IsOpen (A ∩ U)) (hk : IsCompact K)
    (hs : K ⊆ U) {Z : M → E} {w : M → ℝ}
    (hZ : Continuous Z) (hkZ : ∀ x ∉ K, Z x = 0)
    (hw : Continuous w) (hkw : ∀ x ∉ K, w x = 0)
    (hdZ : ∀ i, ContDiffOn ℝ 1 (Z ∘ S.inverse i) (S.charts i).target)
    (hle : ∀ i z, z ∈ (S.charts i).target →
      w (S.inverse i z) ≤ chartTangentDivergence (S.position ∘ S.inverse i) frame
        (Z ∘ S.inverse i) z +
        ⟪chartMeanCurvatureVector (S.position ∘ S.inverse i) frame z, Z (S.inverse i z)⟫_ℝ) :
    (∫ x in A, w x ∂S.area) ≤ 0 := by
  obtain ⟨hz,hkz⟩ := indicator_local ha ho hk hs hZ hkZ
  obtain ⟨hv,hkv⟩ := indicator_local ha ho hk hs hw hkw
  have hc (i z) (hz : z ∈ (S.charts i).target) : ContinuousAt (S.inverse i) z :=
    ((S.charts i).continuousOn_symm.congr (S.inverse_eq i)).continuousAt
      ((S.charts i).open_target.mem_nhds hz)
  have he (i z) (hz : z ∈ (S.charts i).target) (hx : S.inverse i z ∉ A) :
      A.indicator Z ∘ S.inverse i =ᶠ[𝓝 z] fun _ ↦ (0 : E) := by
    filter_upwards [(hc i z hz).preimage_mem_nhds (ha.isOpen_compl.mem_nhds hx)] with y hy
    exact indicator_of_notMem hy _
  rw [← integral_indicator ha.measurableSet]
  apply S.integral_le_zero_of_material_variation hz hkz hv hkv
  · intro i z hz
    by_cases hx : S.inverse i z ∈ A
    · exact (((hdZ i).contDiffAt ((S.charts i).open_target.mem_nhds hz)).congr_of_eventuallyEq
        ((eventually_indicator ho hk hs hkZ hx).comp_tendsto (hc i z hz))).contDiffWithinAt
    exact (contDiffAt_const.congr_of_eventuallyEq (he i z hz hx)).contDiffWithinAt
  intro i z hz
  by_cases hx : S.inverse i z ∈ A
  · have heq := (eventually_indicator ho hk hs hkZ hx).comp_tendsto (hc i z hz)
    unfold chartTangentDivergence
    rw [heq.fderiv_eq (𝕜 := ℝ), indicator_of_mem hx, indicator_of_mem hx]
    exact hle i z hz
  simp [chartTangentDivergence, (he i z hz hx).fderiv_eq (𝕜 := ℝ), hx]

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
