module

public import LeanGeometry.Ilmanen1995.LocalDefectCurvatureBounds
public import LeanGeometry.Ilmanen1995.WeakShrinkerAreaDensity
import LeanGeometry.Ilmanen1995.MaterialLipschitzImageCover
public import LeanGeometry.Ilmanen1995.CriticalSurfaceDensityEstimate

/-! # Positive density from a convergent sequence of genuine material slices -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Manifold Topology

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [T2Space M] [SecondCountableTopology M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

omit [T2Space M] [SecondCountableTopology M] in
set_option maxHeartbeats 1000000 in
private theorem quadratic_lower_of_local_critical_bound
    (S : ℕ → ProperImmersedSurfaceSlice M E) (W : Measure (SurfaceVarifoldPoint E))
    [IsFiniteMeasureOnCompacts W]
    (hV : VagueMeasureTendsto (fun j ↦ (S j).varifold) atTop W)
    (hDef : ∀ R : ℝ, 0 < R →
      Tendsto (fun j ↦ (S j).defectLIntegral 1 R) atTop (𝓝 0))
    (hCritical : ∀ j (y : E), y ∈ range (S j).position → ∀ R : ℝ, 0 < R →
      Real.pi ≤ 32 * (surfaceVarifoldMass (S j).varifold).real (Metric.ball y R) / R^2 +
        ∫ x in (S j).position ⁻¹' Metric.ball y R, ‖(S j).meanCurvature x‖^2 ∂(S j).area)
    {x : E} (hx : x ∈ (surfaceVarifoldMass W).support) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    Real.pi / (128 + (‖x‖+1)^2/2) * r^2 ≤
      (surfaceVarifoldMass W).real (Metric.ball x r) := by
  let μ (j : ℕ) := surfaceVarifoldMass (S j).varifold
  let ν := surfaceVarifoldMass W
  let (j : ℕ) : IsFiniteMeasureOnCompacts (S j).varifold :=
    (S j).isFiniteMeasureOnCompacts_varifold
  let (j : ℕ) : IsFiniteMeasureOnCompacts (μ j) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  let : IsFiniteMeasureOnCompacts ν := isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  have hv : VagueMeasureTendsto μ atTop ν := hV.surfaceVarifoldMass
  let K : ℝ := ‖x‖+1
  let C : ℝ := 128+K^2/2
  let U : Set E := Metric.ball x r
  let A : Set E := Metric.closedBall x (3*r/4)
  have hK : 0 < K := by dsimp [K]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hr2 : 0 < r^2 := sq_pos_of_pos hr
  have hr2_le : r^2 ≤ 1 := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1)]
  have hAr : A ⊆ U := Metric.closedBall_subset_ball (by linarith)
  have hAK : A ⊆ Metric.ball 0 K := by
    intro z hz
    have hz' : dist z x ≤ 3*r/4 := hz
    change dist z 0 < K
    have hz0 := dist_triangle z x (0:E)
    rw [dist_zero_right x] at hz0
    dsimp [K]
    linarith
  have hAKcomp : IsCompact A := isCompact_closedBall _ _
  let e (j : ℕ) := 2*(S j).defectEnergy 1 K
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_defectEnergy_of_lintegral S 1 K (hDef K hK)).const_mul 2
  have hvU : ν U ≠ ⊤ := ne_of_lt ((measure_mono Metric.ball_subset_closedBall).trans_lt
    (isCompact_closedBall x r).measure_lt_top)
  have hEvent : ∀ᶠ j in atTop, Real.pi ≤ (C/r^2)*(μ j).real A + e j := by
    filter_upwards [hv.eventually_support_meets_ball hx (show 0 < r/4 by positivity)] with j hj
    obtain ⟨y,hy,hys⟩ := hj
    have hy' : y ∈ range (S j).position := by
      simpa only [μ, ProperImmersedSurfaceSlice.support_surfaceVarifoldMass_eq_range] using hys
    let B := Metric.ball y (r/2)
    have hBA : B ⊆ A := by
      intro z hz
      have hz' : dist z y < r/2 := hz
      have hy'' : dist y x < r/4 := hy
      have hb := dist_triangle z y x
      exact Metric.mem_closedBall.2 (by linarith)
    have hB := hCritical j y hy' (r/2) (half_pos hr)
    have hBound := (S j).meanCurvatureBallEnergy_le_unit_defect y (r/2) K (hBA.trans hAK)
    have hm : (μ j).real B ≤ (μ j).real A :=
      measureReal_mono hBA hAKcomp.measure_lt_top.ne
    have hCoeff : 128/r^2 + K^2/2 ≤ C/r^2 := by
      dsimp [C]
      rw [add_div]
      have hAux : K^2/2 ≤ (K^2/2)/r^2 := (le_div_iff₀ hr2).2
        (by nlinarith [mul_nonneg (sq_nonneg K) (sub_nonneg.mpr hr2_le)])
      linarith
    calc
      Real.pi ≤ 32*(μ j).real B/(r/2)^2 +
        ∫ x in (S j).position ⁻¹' B, ‖(S j).meanCurvature x‖^2 ∂(S j).area := hB
      _ ≤ 32*(μ j).real B/(r/2)^2 + (e j + (K^2/2)*(μ j).real B) :=
        add_le_add_right hBound _
      _ = (128/r^2+K^2/2)*(μ j).real B + e j := by
        field_simp [hr.ne']
        ring
      _ ≤ (C/r^2)*(μ j).real A + e j := by
        gcongr
  have hLim := hv.lower_real_open_of_eventual_compact hAKcomp Metric.isOpen_ball hAr hvU
    (show 0 ≤ C/r^2 by positivity) he hEvent
  have hLim' : Real.pi ≤ ν.real (Metric.ball x r) * (C/r^2) := by
    rw [mul_comm]
    exact hLim
  have aux : Real.pi/(C/r^2) ≤ ν.real (Metric.ball x r) :=
    (div_le_iff₀ (show 0 < C/r^2 by positivity)).2 hLim'
  have hRewrite : Real.pi/(C/r^2) = Real.pi/C*r^2 := by
    field_simp [hC.ne',hr.ne']
  simpa only [hRewrite] using aux


/-- A local lower area bound for the actual low-defect limit, at every point
of its support. At each fixed radius the centers of the approximants are
selected from their genuine material images before testing the vague limit. -/
public theorem lower_ball_mass_of_vague_unit_defect
    [IsManifold 𝓘(ℝ,Plane) (↑(⊤ : ℕ∞)) M]
    (S : ℕ → ProperImmersedSurfaceSlice M E) (W : Measure (SurfaceVarifoldPoint E))
    [IsFiniteMeasureOnCompacts W]
    (hV : VagueMeasureTendsto (fun j ↦ (S j).varifold) atTop W)
    (hDef : ∀ R : ℝ, 0 < R →
      Tendsto (fun j ↦ (S j).defectLIntegral 1 R) atTop (𝓝 0))
    {x : E} (hx : x ∈ (surfaceVarifoldMass W).support) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    Real.pi / (128+(‖x‖+1)^2/2) * r^2 ≤
      (surfaceVarifoldMass W).real (Metric.ball x r) := by
  apply quadratic_lower_of_local_critical_bound S W hV hDef _ hx hr hr1
  intro j y hy R hR
  rw [(S j).surfaceVarifoldMass_eq, measureReal_def, Measure.map_apply
    (S j).proper.continuous.measurable Metric.isOpen_ball.measurableSet]
  exact (S j).pi_le_mass_and_energy_of_mem_range hy hR

/-- At each support point of the weak static limit of the actual normalized
low-defect slices, the two-dimensional area density exists and is positive. -/
public theorem exists_positive_weakStaticShrinker_areaDensity_of_vague_unit_defect
    [IsManifold 𝓘(ℝ,Plane) (↑(⊤ : ℕ∞)) M]
    (S : ℕ → ProperImmersedSurfaceSlice M E) (W : Measure (SurfaceVarifoldPoint E))
    [IsFiniteMeasureOnCompacts W]
    (hV : VagueMeasureTendsto (fun j ↦ (S j).varifold) atTop W)
    (hDef : ∀ R : ℝ, 0 < R →
      Tendsto (fun j ↦ (S j).defectLIntegral 1 R) atTop (𝓝 0))
    (hW : IsWeakStaticSurfaceShrinker W) {x : E} (hx : x ∈ (surfaceVarifoldMass W).support) :
    ∃ θ : ℝ, (128+(‖x‖+1)^2/2)⁻¹ ≤ θ ∧ 0 < θ ∧ Tendsto
      (fun r : ℝ ↦ (surfaceVarifoldMass W).real (Metric.ball x r) / (Real.pi * r^2))
      (𝓝[>] 0) (𝓝 θ) := by
  let C : ℝ := 128+(‖x‖+1)^2/2
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨θ,_,hθ⟩ := exists_finite_weakStaticShrinker_areaDensity W hW x
  have hl : C⁻¹ ≤ θ := by
    apply ge_of_tendsto hθ
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with r hr
    have hRhs : 0 < Real.pi * r^2 := mul_pos Real.pi_pos (sq_pos_of_pos hr.1)
    apply (le_div_iff₀ hRhs).2
    have heq : C⁻¹ * (Real.pi*r^2) = Real.pi/C*r^2 := by
      rw [div_eq_mul_inv]
      ring
    rw [heq]
    exact lower_ball_mass_of_vague_unit_defect S W hV hDef hx hr.1 hr.2.le
  exact ⟨θ,hl,(inv_pos.mpr hC).trans_le hl,hθ⟩

end LeanGeometry.Ilmanen1995
