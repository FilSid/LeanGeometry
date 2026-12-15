module

public import LeanGeometry.Ilmanen1995.LocalMultiplicityCriterion
public import LeanGeometry.Ilmanen1995.FixedResidualComparison
public import LeanGeometry.Ilmanen1995.MaterialCutMass
import all LeanGeometry.Ilmanen1995.MaterialCutMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Order.Filter.Curry

/-! # Uniform interior mass and fiber bounds for the actual material approximations -/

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
    [MeasurableSpace E] [BorelSpace E] {S : ProperImmersedSurfaceSlice M E}

variable {Z : ℕ → ProperImmersedSurfaceSlice M E} {p : E} {m b c δ a : ℝ}

local notation "mv" => fun i ↦ surfaceVarifoldMass (varifold (Z i))
local notation "W" => SurfaceVarifoldPoint E

private theorem choose_inner_fraction (hb : c < b) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧ c / (1-δ)^2 + δ/16 < (1-δ)*b := by
  have h : ContinuousAt (fun z : ℝ ↦ c / (1-z)^2 + z/16 - (1-z)*b) 0 := by
    fun_prop (disch := norm_num)
  have he := h.eventually (Iio_mem_nhds (a := (0:ℝ)) (by simpa using sub_neg.mpr hb))
  obtain ⟨δ,hδ,hh⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioo 0 (1/2:ℝ) from
    Ioo_mem_nhdsGT (by norm_num)).and (he.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨δ,hδ.1,hδ.2,sub_neg.mp hh⟩

omit [T2Space M] [IsManifold IP ∞ M] [SecondCountableTopology M] in
private theorem small_outer_energy {V : Measure (W)} [V.Regular]
    (hv : VagueMeasureTendsto (mv) atTop (surfaceVarifoldMass V))
    (hd : Tendsto (fun r ↦ (surfaceVarifoldMass V).real (Metric.ball p r) / (Real.pi*r^2))
      (𝓝[>] 0) (𝓝 m))
    (he : ∀ R, 0 < R → Tendsto (fun i ↦ (Z i).defectEnergy 1 R) atTop (𝓝 0))
    (hc : Real.pi*m < c) (hδ : 0 < δ) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ i in atTop,
      ((mv) i).real (Metric.ball p a) < c*a^2 ∧
      (∫ x in (Z i).position ⁻¹' Metric.ball p a, ‖(Z i).meanCurvature x‖^2 ∂(Z i).area) < δ := by
  let := isFiniteMeasureOnCompacts_surfaceVarifoldMass V
  let : ∀ i, IsFiniteMeasureOnCompacts ((mv) i) := fun i ↦ by
    let := (Z i).isFiniteMeasureOnCompacts_varifold
    exact isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  have hu := eventually_curry_iff.mp (MaterialCutMass.scaled_upper hv hd
    (s := 1) zero_lt_one (c := c) (by simpa))
  let K := ‖p‖ + 1
  have hk : 0 < K := by unfold K; positivity
  have ht : Continuous (fun a : ℝ ↦ K^2/2 * (c*a^2)) := by fun_prop
  have hh := (ht.continuousAt (x := 0)).eventually (Iio_mem_nhds (a := δ/2)
    (by simpa using half_pos hδ))
  filter_upwards [hu,hh.filter_mono nhdsWithin_le_nhds,Ioo_mem_nhdsGT zero_lt_one] with a ha hca h
  have hsub : Metric.ball p a ⊆ Metric.ball 0 K := by
    intro x hx
    apply Metric.mem_ball.mpr
    have hl := dist_triangle x p 0
    rw [dist_zero_right p] at hl
    unfold K
    linarith only [hl,(Metric.mem_ball.mp hx),h.2]
  filter_upwards [ha,(he K hk).eventually (Iio_mem_nhds (by positivity : (0:ℝ) < δ/4))] with i hi hi'
  simp only [mul_one] at hi
  have hmass := (measureReal_mono Metric.ball_subset_closedBall
    (isCompact_closedBall p a).measure_lt_top.ne).trans_lt hi
  refine ⟨hmass,((Z i).meanCurvatureBallEnergy_le_unit_defect p a K hsub).trans_lt ?_⟩
  have hl := (mul_le_mul_of_nonneg_left hmass.le (show 0 ≤ K^2/2 by positivity)).trans_lt
    (show K^2/2 * (c*a^2) < δ/2 from hca)
  linarith only [hl,show (Z i).defectEnergy 1 K < δ/4 from hi']

variable {U : Set M}

local notation "ballU" => fun z r ↦ U ⊓ (position S ⁻¹' Metric.ball z r)

private theorem interior_criterion
    (hU : IsOpen U) (hK : IsCompact (U ∩ S.position ⁻¹' Metric.closedBall p a)) (ha : 0 < a)
    (hd : 0 < δ) (hd' : δ < 1/2) (hb : c / (1-δ)^2 + δ/16 < (1-δ)*b)
    (hu : S.area.real ((ballU) p a) ≤ c*a^2)
    (he : (∫ x in (ballU) p a, ‖S.meanCurvature x‖^2 ∂S.area) ≤ δ^2)
    {z : E} (hz : z ∈ Metric.closedBall p (a*δ)) :
    Real.pi * (Nat.card ↥(U ∩ S.position ⁻¹' {z}) : ℝ) < b ∧
    ∀ s ∈ Ioc (0:ℝ) (a*δ), S.area.real ((ballU) z s) < b*s^2 := by
  let R := a*(1-δ)
  have hδ : 0 < 1-δ := by linarith
  have hR : 0 < R := mul_pos ha hδ
  have hr : a*δ ≤ R := mul_le_mul_of_nonneg_left (by linarith) ha.le
  have hd1 : δ ≤ 1 := by linarith
  have hz' := Metric.mem_closedBall.mp hz
  have hsub : Metric.ball z R ⊆ Metric.ball p a := by
    intro x hx
    have h := (dist_triangle x z p).trans_lt (add_lt_add_of_lt_of_le (Metric.mem_ball.mp hx) hz')
    exact Metric.mem_ball.mpr (by unfold R at h; linarith)
  have hc : Metric.closedBall z R ⊆ Metric.closedBall p a := by
    intro x hx
    have h := (dist_triangle x z p).trans (add_le_add (Metric.mem_closedBall.mp hx) hz')
    exact Metric.mem_closedBall.mpr (by unfold R at h; linarith)
  have hK' : IsCompact (U ∩ S.position ⁻¹' Metric.closedBall z R) := by
    rw [show U ∩ S.position ⁻¹' Metric.closedBall z R =
        (U ∩ S.position ⁻¹' Metric.closedBall p a) ∩ S.position ⁻¹' Metric.closedBall z R by
      rw [inter_assoc,inter_eq_self_of_subset_right (preimage_mono hc)]]
    exact hK.inter_right (Metric.isClosed_closedBall.preimage S.proper.continuous)
  let := S.area_compact_finite
  have hi : (ballU) z R ⊆ (ballU) p a := inter_subset_inter_right _ (preimage_mono hsub)
  have hj : (ballU) p a ⊆ U ∩ S.position ⁻¹' Metric.closedBall p a :=
    inter_subset_inter_right _ (preimage_mono Metric.ball_subset_closedBall)
  have hm := (measureReal_mono hi (ne_top_of_le_ne_top hK.measure_lt_top.ne
    (measure_mono hj))).trans hu
  have hE := (setIntegral_mono_set (((S.continuous_meanCurvature.norm.pow 2).continuousOn
    |>.integrableOn_compact hK).mono_set hj) (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall hi)).trans he
  have hh : S.area.real ((ballU) z R) / R^2 +
      (∫ x in (ballU) z R, ‖S.meanCurvature x‖^2 ∂S.area)/(16*δ) < (1-δ)*b := by
    refine lt_of_le_of_lt (add_le_add ?_ ?_) hb
    · unfold R
      field_simp
      rw [mul_comm _ c]
      exact hm
    · field_simp
      exact hE
  refine ⟨lt_of_mul_lt_mul_left ((local_multiplicity_bound hU hK' hR hd hd1).trans_lt hh)
    hδ.le,?_⟩
  intro s hs
  exact (div_lt_iff₀ (sq_pos_of_pos hs.1)).mp (lt_of_mul_lt_mul_left
    ((mass_ratio_on_open hU hK' hs.1 (hs.2.trans hr) hd hd1).trans_lt hh) hδ.le)

/-- Interior bounds at any point of finite limiting density. For all
sufficiently small scales and all sufficiently late approximations at
that scale, the bounds hold at every center of the closed ball and
simultaneously down to arbitrarily small positive radii. -/
public theorem uniform_interior_mass_of_defect {V : Measure (W)} [V.Regular]
    (hv : VagueMeasureTendsto (fun i ↦ (Z i).varifold) atTop V)
    (hd : Tendsto (fun r ↦ (surfaceVarifoldMass V).real (Metric.ball p r) / (Real.pi*r^2))
      (𝓝[>] 0) (𝓝 m))
    (he : ∀ R, 0 < R → Tendsto (fun i ↦ (Z i).defectEnergy 1 R) atTop (𝓝 0))
    (hb : Real.pi*m < b) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ i in atTop, ∀ z ∈ Metric.closedBall p a,
      Real.pi * (Nat.card ↥((Z i).position ⁻¹' {z}) : ℝ) < b ∧
      ∀ s ∈ Ioc (0:ℝ) a, (surfaceVarifoldMass (Z i).varifold).real (Metric.ball z s) < b*s^2 := by
  obtain ⟨c,hc,hc'⟩ := exists_between hb
  obtain ⟨δ,hδ,hδ',h⟩ := choose_inner_fraction hc'
  let : ∀ i, IsFiniteMeasureOnCompacts (Z i).varifold :=
    fun i ↦ (Z i).isFiniteMeasureOnCompacts_varifold
  have he' := small_outer_energy hv.surfaceVarifoldMass hd he hc (sq_pos_of_pos hδ)
  have ht : Tendsto (fun a : ℝ ↦ a / δ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((show Tendsto (fun a : ℝ ↦ a) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).div_const δ)
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact div_pos ha hδ
  filter_upwards [self_mem_nhdsWithin,ht.eventually he'] with a ha hA
  filter_upwards [hA] with i hi
  have hK := (Z i).proper.isCompact_preimage (isCompact_closedBall p (a/δ))
  have heq (z : E) (s : ℝ) : (surfaceVarifoldMass (Z i).varifold).real (Metric.ball z s) =
      (Z i).area.real ((Z i).position ⁻¹' Metric.ball z s) := by
    rw [(Z i).surfaceVarifoldMass_eq,Measure.real,Measure.map_apply (Z i).proper.continuous.measurable
      Metric.isOpen_ball.measurableSet]
    rfl
  have h₀ := hi.1
  rw [heq] at h₀
  intro z hz
  have hb' := interior_criterion (z := z) (S := Z i) (p := p) (a := a/δ)
    isOpen_univ (by rwa [univ_inter]) (div_pos ha hδ) hδ hδ' h
    (by simpa only [univ_inter] using h₀.le) (by simpa only [univ_inter] using hi.2.le)
  have hh := hb' (by rwa [div_mul_cancel₀ _ hδ.ne'])
  simpa only [univ_inter,div_mul_cancel₀ _ hδ.ne',heq] using hh

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
