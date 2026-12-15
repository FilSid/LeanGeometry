module

public import LeanGeometry.Ilmanen1995.WeightedProjectionVariation
public import LeanGeometry.Ilmanen1995.ProjectedDiskMeasure
public import LeanGeometry.Ilmanen1995.VagueCurvatureBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Integer multiplicity of a flat limit with bounded curvature energy

The projected mean is squeezed between the mass on a compact cylinder
and the mass on an open core, with the latter Jacobian bound tending to one.
On the flat limit there is no mass in the transition region controlling both
variation and the exceptional set for integer counting.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Plane" => ℝ × ℝ

variable [MeasurableSpace E] [BorelSpace E]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]

variable {ι : Type*} {l : Filter ι}

/-- Strict open mass lower bounds survive eventual approximation in a
vaguely convergent family. -/
public theorem VagueMeasureTendsto.eventually_lt_measure_open
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : ι → Measure X} {ν : Measure X}
    [ν.Regular] (h : VagueMeasureTendsto μ l ν)
    {U : Set X} (hu : IsOpen U) {c : ℝ≥0∞} (hc : c < ν U) :
    ∀ᶠ i in l, c < μ i U := by
  by_contra hn
  have hf := (not_eventually.mp hn).mono fun i hi ↦ le_of_not_gt hi
  let l' := l ⊓ 𝓟 {i | μ i U ≤ c}
  have : l'.NeBot := frequently_iff_neBot.mp hf
  have h' : VagueMeasureTendsto μ l' ν :=
    fun f hd hk ↦ (h f hd hk).mono_left inf_le_left
  exact hc.not_ge (measure_open_le_of_vague_tendsto h' hu
    (eventually_inf_principal.mpr (Eventually.of_forall fun _ h ↦ h)))

private theorem flat_mark_regular (Q : SurfacePlane E) (b : ℝ) :
    ((ENNReal.ofReal b • Q.area).map (fun z ↦ (z,Q))).Regular := by
  let μ := ENNReal.ofReal b • Q.area
  let f (z : E) := (z,Q)
  have hf : Continuous f := continuous_id.prodMk continuous_const
  let : IsFiniteMeasureOnCompacts Q.area := Q.isFiniteMeasureOnCompacts_area
  let : IsFiniteMeasureOnCompacts (μ.map f) := by
    constructor
    intro K hK
    rw [Measure.map_apply hf.measurable hK.measurableSet]
    have hi : f ⁻¹' K ⊆ Prod.fst '' K := fun z hz ↦ ⟨f z,hz,rfl⟩
    rw [show μ = ENNReal.ofReal b • Q.area from rfl,smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((measure_mono hi).trans_lt (hK.image continuous_fst).measure_lt_top)
  change (μ.map f).Regular
  infer_instance

private theorem projected_mean_tendsto
    {W : Measure (SurfaceVarifoldPoint E)} [W.Regular]
    {μ : ι → Measure (SurfaceVarifoldPoint E)} [∀ i, IsFiniteMeasureOnCompacts (μ i)]
    {P : Submodule ℝ E} (hconv : VagueMeasureTendsto μ l W)
    {ρ δ : ℝ} (hd : 0 < δ) {c : ℝ≥0∞} (hcy : W (projectionUnitCylinder P ρ) = c)
    (hcore : ∀ ε > 0, ε ≤ δ → W (projectionUnitCore P ε) = c)
    (J : ι → ℝ≥0∞) (hu : ∀ i, J i ≤ μ i (projectionUnitCylinder P ρ))
    (hl : ∀ i ε, 0 < ε → ε ≤ δ →
      ENNReal.ofReal ((1 - ε) ^ 2) * μ i (projectionUnitCore P ε) ≤ J i) :
    Tendsto J l (𝓝 c) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨d,had,hdc⟩ := exists_between ha
    have h1 : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal ((1 - ε) ^ 2)) (𝓝[>] 0) (𝓝 1) := by
      simpa using (ENNReal.tendsto_ofReal
        ((tendsto_const_nhds (x := (1 : ℝ)) |>.sub
          (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))).pow 2))
    have h : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal ((1 - ε) ^ 2) * d) (𝓝[>] 0) (𝓝 d) := by
      simpa using ENNReal.Tendsto.mul_const h1 (b := d) (.inl one_ne_zero)
    obtain ⟨ε,he,hgt⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hd)).and
      (h.eventually_const_lt had)).exists
    filter_upwards [hconv.eventually_lt_measure_open (isOpen_projectionUnitCore P ε)
      (hdc.trans_eq (hcore ε he.1 he.2.le).symm)] with i hi
    exact hgt.trans_le ((mul_le_mul_right hi.le _).trans (hl i ε he.1 he.2.le))
  · intro a ha
    filter_upwards [hconv.eventually_measure_compact_lt (isCompact_projectionUnitCylinder P ρ)
      (hcy.trans_lt ha)] with i hi using (hu i).trans_lt hi

/-- In a marked angular neighborhood whose projected comparison masses
agree and whose transition region has zero limiting mass, the common
area divided by π is integral. Finite curvature energy suffices. -/
public theorem exists_nat_of_calibrated_projection [l.NeBot]
    (S : ι → ProperImmersedSurfaceSlice M E)
    (h3 : ∀ i j, ContDiffOn ℝ 3 ((S i).position ∘ (S i).inverse j) ((S i).charts j).target)
    {W : Measure (SurfaceVarifoldPoint E)} [W.Regular]
    (hV : VagueMeasureTendsto (fun i ↦ (S i).varifold) l W)
    {K : ℝ} (hK : ∀ᶠ i in l, (S i).curvatureEnergyMeasure.real (Metric.closedBall (0:E) 5) ≤ K)
    (P : Submodule ℝ E) (e : P ≃ₗᵢ[ℝ] ℂ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1/8)
    {b : ℝ} (hb : 0 ≤ b)
    (hcy : W (projectionUnitCylinder P ρ) = ENNReal.ofReal (Real.pi*b))
    (hcore : ∀ ε > 0, ε ≤ ρ → W (projectionUnitCore P ε) = ENNReal.ofReal (Real.pi*b))
    (hz : ∀ δ > 0, W (projectionTransition P ρ δ) = 0) :
    (∃ n : ℕ, b = n) ∧
    (W.restrict (projectionUnitCylinder P ρ)).map
      (fun q ↦ e (P.orthogonalProjectionOnto q.1)) =
        ENNReal.ofReal b • volume.restrict (Metric.closedBall (0:ℂ) 1) := by
  obtain ⟨δ,C,χ,hc⟩ := exists_projection_cutoff (E := E) P.starProjection hρ hρ'
  let : ∀ i, IsFiniteMeasureOnCompacts (S i).varifold :=
    fun i ↦ (S i).isFiniteMeasureOnCompacts_varifold
  have ha0 : Tendsto (fun i ↦ (S i).varifold (projectionTransition P ρ δ)) l (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.mpr fun a ha ↦ ?_
    filter_upwards [hV.eventually_measure_compact_lt (isCompact_projectionTransition P ρ δ)
      ((hz δ hc.1).trans_lt ha)] with i hi using hi.le
  let f (i : ι) := (S i).weightedProjectionCount P ρ e χ
  have hd (i : ι) := (S i).weightedProjectionCount_area_bounds (h3 i) e hc
  have hf (i : ι) : ContDiff ℝ 1 (f i) :=
    ((S i).weightedProjectionCount_gradient (h3 i) e hc).2.1
  have hmean : Tendsto (fun i ↦ ∫ y in Metric.closedBall (0:ℂ) 1, f i y)
      l (𝓝 (Real.pi*b)) := by
    have hj := projected_mean_tendsto hV hc.1 hcy
      (fun ε hε h ↦ hcore ε hε (h.trans hc.2.1))
      (fun i ↦ ENNReal.ofReal (∫ y in Metric.closedBall (0:ℂ) 1, f i y))
      (fun i ↦ (hd i).2.1) (fun i ↦ (hd i).2.2)
    have ht := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hj
    rw [ENNReal.toReal_ofReal (mul_nonneg Real.pi_pos.le hb)] at ht
    exact ht.congr' (Eventually.of_forall fun i ↦ ENNReal.toReal_ofReal
      (integral_nonneg (hd i).1))
  have hgrad : Tendsto (fun i ↦ ∫ y in Metric.closedBall (0:ℂ) 3, ‖fderiv ℝ (f i) y‖)
      l (𝓝 0) := by
    let a (i : ι) := (S i).varifold.real (projectionTransition P ρ δ)
    have ha : Tendsto a l (𝓝 0) := by
      simpa [a,Measure.real,Function.comp_def] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ha0
    have ht : Tendsto (fun i ↦ C * (a i * 2 + 16 * Real.sqrt (a i * K))) l (𝓝 0) := by
      simpa using ((ha.mul_const 2).add ((ha.mul_const K).sqrt.const_mul 16)).const_mul C
    refine tendsto_const_nhds.squeeze' ht
      (.of_forall fun i ↦ integral_nonneg fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hK] with i hi
    apply ((S i).integral_gradient_weightedProjectionCount_le (h3 i) e hc).trans
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_left hi measureReal_nonneg)) (by norm_num))) hc.2.2.1
  refine ⟨exists_nat_of_disk_oscillation f hf hmean hgrad ?_,?_⟩
  · exact tendsto_const_nhds.squeeze' ha0 (.of_forall fun _ ↦ bot_le)
      (.of_forall fun i ↦ (S i).volume_noninteger_weightedProjectionCount_le (h3 i) e hc)
  · exact map_restrict_eq_of_disk_oscillation hV
      (e.continuous.comp (P.orthogonalProjectionOnto.continuous.comp continuous_fst))
      (isCompact_projectionUnitCylinder P ρ) hb hcy f hf hmean hgrad
      (fun i _ hK hsub ↦ (S i).weightedProjectionCount_setIntegral_le (h3 i) e hc hK.measurableSet hsub)

/-- A flat marked limit of proper immersed surfaces has integral weight when
the curvature energies stay bounded in the fixed observation ball. No decay
of the curvature energy or smallness of an atom is needed. -/
public theorem exists_nat_of_vague_flat_limit_of_bounded_curvature [l.NeBot]
    (S : ι → ProperImmersedSurfaceSlice M E)
    (h3 : ∀ i j, ContDiffOn ℝ 3 ((S i).position ∘ (S i).inverse j) ((S i).charts j).target)
    (Q : SurfacePlane E) {b : ℝ} (hb : 0 ≤ b)
    (hV : VagueMeasureTendsto (fun i ↦ (S i).varifold) l
      ((ENNReal.ofReal b • Q.area).map (fun z ↦ (z,Q))))
    {K : ℝ} (hK : ∀ᶠ i in l, (S i).curvatureEnergyMeasure.real (Metric.closedBall (0:E) 5) ≤ K) :
    ∃ n : ℕ, b = n := by
  obtain ⟨P,hD,hP⟩ := Q.property
  let W := (ENNReal.ofReal b • Q.area).map (fun z ↦ (z,Q))
  let : W.Regular := flat_mark_regular Q b
  have hρ : (0:ℝ) < 1/8 := by norm_num
  let basis : OrthonormalBasis (Fin 2) ℝ P := (stdOrthonormalBasis ℝ P).reindex (finCongr hD)
  let e : P ≃ₗᵢ[ℝ] ℂ := basis.repr.trans Complex.orthonormalBasisOneI.repr.symm
  exact (exists_nat_of_calibrated_projection S h3 hV hK P e hρ le_rfl hb
    (Q.projection_calibration hP hρ hρ hρ b).2.1
    (fun _ hε _ ↦ (Q.projection_calibration hP hρ hε hρ b).1)
    (fun _ hδ ↦ (Q.projection_calibration hP hρ hρ hδ b).2.2)).1

end LeanGeometry.Ilmanen1995
