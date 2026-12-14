module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import LeanGeometry.Ilmanen1995.WeakAreaBlowup
public import LeanGeometry.Ilmanen1995.VagueLocalMassBounds
import Mathlib.Topology.UrysohnsLemma

/-! # Exact centered masses for spatial tangent limits -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ENNReal Topology

section CenteredBalls

variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]

/-- If the masses of all centered open balls of a vague sequence converge
to the continuous quadratic model, the limit has those exact open-ball masses.
The upper estimate tests all compact parts of the open ball; the lower
estimate tests a smaller closed ball lying inside it. -/
public theorem VagueMeasureTendsto.ball_eq_of_real_ball_tendsto
    {μ : ℕ → Measure X} {ν : Measure X} [∀ j, IsFiniteMeasureOnCompacts (μ j)] [ν.Regular]
    (hV : VagueMeasureTendsto μ atTop ν) (x : X) (c : ℝ)
    (hMass : ∀ r > 0, Tendsto (fun j ↦ (μ j).real (Metric.ball x r)) atTop (𝓝 (c*r^2)))
    {R : ℝ} (hR : 0 < R) : ν (Metric.ball x R) = ENNReal.ofReal (c*R^2) := by
  let U := Metric.ball x R
  have hU : IsOpen U := Metric.isOpen_ball
  have hFinite (j : ℕ) (r : ℝ) : μ j (Metric.ball x r) ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_closedBall x r).measure_lt_top.ne (measure_mono Metric.ball_subset_closedBall)
  have hActual (r : ℝ) (hr : 0 < r) :
      Tendsto (fun j ↦ μ j (Metric.ball x r)) atTop (𝓝 (ENNReal.ofReal (c*r^2))) := by
    have hh := (ENNReal.continuous_ofReal.continuousAt (x := c*r^2)).tendsto.comp (hMass r hr)
    exact hh.congr' (.of_forall fun j ↦ ofReal_measureReal (hFinite j r))
  apply le_antisymm
  · rw [hU.measure_eq_iSup_isCompact]
    refine iSup_le fun K ↦ iSup_le fun hKU ↦ iSup_le fun hK ↦ ?_
    obtain ⟨f,hfK,hf0,hfC,hf01⟩ := exists_continuous_one_zero_of_isCompact hK hU.isClosed_compl
      (disjoint_compl_right_iff_subset.mpr hKU)
    have hVf : Tendsto (fun j ↦ ENNReal.ofReal (∫ z, f z ∂μ j)) atTop
        (𝓝 (ENNReal.ofReal (∫ z, f z ∂ν))) :=
      (ENNReal.continuous_ofReal.continuousAt.tendsto).comp (hV f f.continuous hfC)
    calc
      ν K ≤ ENNReal.ofReal (∫ z, f z ∂ν) :=
        (f.continuous.integrable_of_hasCompactSupport hfC).measure_le_integral
          (.of_forall fun z ↦ (hf01 z).1) (fun z hz ↦ (hfK hz).ge)
      _ ≤ ENNReal.ofReal (c*R^2) := by
        apply le_of_tendsto_of_tendsto hVf (hActual R hR)
        exact .of_forall fun j ↦ integral_le_measure (fun z _ ↦ (hf01 z).2) (fun z hz ↦ (hf0 hz).le)
  · have hAux (r : ℝ) (hr : 0 < r) (hrR : r < R) : ENNReal.ofReal (c*r^2) ≤ ν U := by
      let K := Metric.closedBall x r
      have hK : IsCompact K := isCompact_closedBall _ _
      have hKU : K ⊆ U := Metric.closedBall_subset_ball hrR
      obtain ⟨f,hfK,hf0,hfC,hf01⟩ := exists_continuous_one_zero_of_isCompact hK hU.isClosed_compl
        (disjoint_compl_right_iff_subset.mpr hKU)
      have hVf : Tendsto (fun j ↦ ENNReal.ofReal (∫ z, f z ∂μ j)) atTop
          (𝓝 (ENNReal.ofReal (∫ z, f z ∂ν))) :=
        (ENNReal.continuous_ofReal.continuousAt.tendsto).comp (hV f f.continuous hfC)
      calc
        ENNReal.ofReal (c*r^2) ≤ ENNReal.ofReal (∫ z, f z ∂ν) := by
          apply le_of_tendsto_of_tendsto (hActual r hr) hVf
          exact .of_forall fun j ↦ (measure_mono Metric.ball_subset_closedBall).trans
            ((f.continuous.integrable_of_hasCompactSupport hfC).measure_le_integral
              (.of_forall fun z ↦ (hf01 z).1) (fun z hz ↦ (hfK hz).ge))
        _ ≤ ν U := integral_le_measure (fun z _ ↦ (hf01 z).2) (fun z hz ↦ (hf0 hz).le)
    have hcont : Continuous (fun r : ℝ ↦ ENNReal.ofReal (c*r^2)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_id.pow 2))
    have hIoo : ∀ᶠ r : ℝ in 𝓝[<] R, r ∈ Ioo 0 R := Ioo_mem_nhdsLT hR
    exact le_of_tendsto ((hcont.continuousAt (x := R)).tendsto.mono_left nhdsWithin_le_nhds)
      (hIoo.mono fun r hr ↦ hAux r hr.1 hr.2)

omit [ProperSpace X] [BorelSpace X] in
/-- With continuous quadratic centered open-ball masses, closed balls have
the same mass. -/
public theorem closedBall_eq_of_quadratic_ball_mass (ν : Measure X) (x : X) (c : ℝ)
    (hMass : ∀ r > 0, ν (Metric.ball x r) = ENNReal.ofReal (c*r^2))
    {R : ℝ} (hR : 0 < R) : ν (Metric.closedBall x R) = ENNReal.ofReal (c*R^2) := by
  apply le_antisymm
  · have hcont : Continuous (fun r : ℝ ↦ ENNReal.ofReal (c*r^2)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_id.pow 2))
    apply ge_of_tendsto ((hcont.continuousAt (x := R)).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] R ≤ 𝓝 R))
    filter_upwards [self_mem_nhdsWithin (s := Ioi R)] with r hr
    have hr' : R < r := hr
    rw [← hMass r (hR.trans hr')]
    exact measure_mono (Metric.closedBall_subset_ball hr')
  · rw [← hMass R hR]
    exact measure_mono Metric.ball_subset_closedBall

omit [ProperSpace X] in
/-- All positive centered radii of an exact quadratic ball model are
continuity radii. -/
public theorem sphere_eq_zero_of_quadratic_ball_mass (ν : Measure X) (x : X) (c : ℝ)
    (hMass : ∀ r > 0, ν (Metric.ball x r) = ENNReal.ofReal (c*r^2))
    {R : ℝ} (hR : 0 < R) : ν (Metric.sphere x R) = 0 := by
  have hSet : Metric.sphere x R = Metric.closedBall x R \ Metric.ball x R := by
    ext z
    simp only [Metric.mem_sphere,Set.mem_sdiff,Metric.mem_closedBall,Metric.mem_ball,not_lt]
    exact ⟨fun h ↦ ⟨h.le,h.ge⟩,fun h ↦ le_antisymm h.1 h.2⟩
  rw [hSet, measure_sdiff Metric.ball_subset_closedBall Metric.isOpen_ball.measurableSet.nullMeasurableSet,
    closedBall_eq_of_quadratic_ball_mass ν x c hMass hR, hMass R hR, tsub_self]
  rw [hMass R hR]
  exact ENNReal.ofReal_ne_top

end CenteredBalls

section Rescale

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
/-- Full area density at a given center gives convergence of all open-ball
masses after centered spatial rescaling, with the two-dimensional factor. -/
public theorem tendsto_real_ball_parabolicAreaRescale_of_density (μ : Measure E) (y : E)
    (r : ℕ → ℝ) (hr : ∀ j, 0 < r j) (hzero : Tendsto r atTop (𝓝 0))
    {θ : ℝ} (hθ : Tendsto (fun s : ℝ ↦ μ.real (Metric.ball y s)/(Real.pi*s^2))
      (𝓝[>] 0) (𝓝 θ)) (R : ℝ) (hR : 0 < R) :
    Tendsto (fun j ↦ (parabolicAreaRescale y (r j) μ).real (Metric.ball 0 R)) atTop
      (𝓝 ((Real.pi*θ)*R^2)) := by
  have hRadii : Tendsto (fun j ↦ r j * R) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa only [zero_mul] using hzero.mul_const R
    · exact .of_forall fun j ↦ mul_pos (hr j) hR
  have hlim := (hθ.comp hRadii).const_mul (Real.pi*R^2)
  have hlim' : Tendsto (fun j ↦ (Real.pi*R^2) *
      (μ.real (Metric.ball y (r j*R))/(Real.pi*(r j*R)^2))) atTop (𝓝 ((Real.pi*θ)*R^2)) :=
    (show (Real.pi*R^2)*θ = (Real.pi*θ)*R^2 by ring) ▸ hlim
  refine hlim'.congr' (.of_forall fun j ↦ ?_)
  have hReal : (parabolicAreaRescale y (r j) μ).real (Metric.ball 0 R) =
      (r j)⁻¹^2 * μ.real (Metric.ball y (r j*R)) := by
    rw [measureReal_def, parabolicAreaRescale_ball y 0 (hr j), smul_zero, add_zero,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
    rfl
  change (Real.pi * R^2) * (μ.real (Metric.ball y (r j*R))/(Real.pi*(r j*R)^2)) =
    (parabolicAreaRescale y (r j) μ).real (Metric.ball 0 R)
  rw [hReal]
  field_simp [Real.pi_ne_zero,(hr j).ne',hR.ne']

end Rescale

end LeanGeometry.Ilmanen1995
