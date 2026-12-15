module

public import LeanGeometry.Ilmanen1995.IntegralFlatLimit
import LeanGeometry.Ilmanen1995.CurvatureAtomConcentration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Absolute curvature vanishes at a non-atomic area limit with energy concentrated at the origin -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Plane" => ℝ × ℝ

variable [MeasurableSpace E] [BorelSpace E]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]

variable {ι : Type*} {l : Filter ι}

omit [T2Space M] in
private theorem real_mass_bound_of_curvature
    (S : ProperImmersedSurfaceSlice M E) {K U : Set E} (hK : IsCompact K)
    (hU : MeasurableSet U) {A : Set M}
    (hA : A ⊆ S.position ⁻¹' K) (hAU : A ⊆ S.position ⁻¹' U)
    {b c : ℝ} (hb : surfaceVarifoldMass S.varifold U ≤ ENNReal.ofReal b)
    (hb0 : 0 ≤ b) (hc : S.curvatureEnergyMeasure.real K ≤ c) :
    (∫ x in A, Real.sqrt (S.secondFundamentalSq x) ∂S.area) ≤ Real.sqrt (b*c) := by
  rw [S.surfaceVarifoldMass_eq,Measure.map_apply S.proper.continuous.measurable hU] at hb
  have hb' : S.area.real A ≤ b := by
    simpa only [Measure.real,ENNReal.toReal_ofReal hb0] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hAU).trans hb)
  exact (S.integral_curvature_on_piece_le hK hA).2.trans
    (Real.sqrt_le_sqrt (mul_le_mul hb' hc measureReal_nonneg hb0))

omit [T2Space M] in
/-- Curvature energy may concentrate at the origin. On a small neighborhood
of it use the small area, and on the complement use the small energy. -/
public theorem tendsto_integral_curvature_of_concentration
    (S : ι → ProperImmersedSurfaceSlice M E)
    {V : Measure (SurfaceVarifoldPoint E)} [V.Regular]
    (hV : VagueMeasureTendsto (fun i ↦ (S i).varifold) l V)
    (h0 : surfaceVarifoldMass V {0} = 0)
    {D : ℝ} (hD : ∀ᶠ i in l, (S i).curvatureEnergyMeasure.real (Metric.closedBall (0:E) 5) ≤ D)
    (hE : ∀ K : Set E, IsCompact K → 0 ∉ K →
      Tendsto (fun i ↦ (S i).curvatureEnergyMeasure K) l (𝓝 0))
    (A : ι → Set M) (hm : ∀ i, MeasurableSet (A i))
    (hA : ∀ i, A i ⊆ (S i).position ⁻¹' Metric.closedBall (0:E) 5) :
    Tendsto (fun i ↦ ∫ m in A i, Real.sqrt ((S i).secondFundamentalSq m) ∂(S i).area)
      l (𝓝 0) := by
  let μ := surfaceVarifoldMass V
  let B := Metric.closedBall (0:E) 5
  let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_surfaceVarifoldMass V
  let : μ.Regular := inferInstance
  let (i : ι) : IsFiniteMeasureOnCompacts (surfaceVarifoldMass (S i).varifold) := by
    let := (S i).isFiniteMeasureOnCompacts_varifold
    exact isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  have hB : IsCompact B := isCompact_closedBall _ _
  let b := μ.real B + 1
  have hb : μ B < ENNReal.ofReal b := (ENNReal.lt_ofReal_iff_toReal_lt
    hB.measure_lt_top.ne).mpr (lt_add_one _)
  have hb0 : 0 ≤ b := by unfold b; positivity
  have hmass := hV.surfaceVarifoldMass.eventually_measure_compact_lt hB hb
  apply tendsto_order.mpr
  refine ⟨fun _ h ↦ .of_forall fun _ ↦ h.trans_le (integral_nonneg fun _ ↦ Real.sqrt_nonneg _),?_⟩
  intro ε hε
  have ht : Tendsto (fun c : ℝ ↦ Real.sqrt (c*D)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).mul_const D).sqrt
  obtain ⟨c,hc,hc'⟩ := ((eventually_mem_set.mpr (self_mem_nhdsWithin :
    Ioi (0:ℝ) ∈ 𝓝[>] 0)).and (ht.eventually_lt_const (half_pos hε))).exists
  obtain ⟨U,hU,hu,hμ⟩ := exists_open_eventually_measure_lt_of_singleton_lt
    hV.surfaceVarifoldMass 0 (h0.trans_lt (ENNReal.ofReal_pos.mpr hc))
  let K := B \ U
  have hK : IsCompact K := hB.diff hU
  let k (i : ι) := (S i).curvatureEnergyMeasure.real K
  have hk : Tendsto (fun i ↦ Real.sqrt (b * k i)) l (𝓝 0) := by
    have ht' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hE K hK (fun h ↦ h.2 hu))
    simpa only [k,Measure.real,comp_def,ENNReal.toReal_zero,mul_zero,Real.sqrt_zero]
      using (ht'.const_mul b).sqrt
  filter_upwards [hD,hmass,hμ,hk.eventually_lt_const (half_pos hε)] with i hi h1 h2 hk'
  let R := (S i).position ⁻¹' U
  have hR : MeasurableSet R := (S i).proper.continuous.measurable hU.measurableSet
  have hZ := ((S i).integral_curvature_on_piece_le hB (hA i)).1
  rw [← sdiff_union_inter (A i) R,setIntegral_union (disjoint_sdiff_left.mono_right inter_subset_right)
    ((hm i).inter hR)
    (hZ.mono_set sdiff_subset) (hZ.mono_set inter_subset_left)]
  have hout := real_mass_bound_of_curvature (S i) hK hB.measurableSet
    (A := A i \ R) (fun _ h ↦ ⟨hA i h.1,h.2⟩) (sdiff_subset.trans (hA i)) h1.le hb0 le_rfl
  have hin := real_mass_bound_of_curvature (S i) hB hU.measurableSet
    (A := A i ∩ R) (inter_subset_left.trans (hA i)) inter_subset_right h2.le
    (show (0:ℝ) < c from hc).le hi
  exact (add_le_add hout hin).trans_lt ((add_lt_add hk' hc').trans_eq (add_halves ε))

end LeanGeometry.Ilmanen1995
