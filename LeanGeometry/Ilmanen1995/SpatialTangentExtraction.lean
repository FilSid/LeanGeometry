module

public import LeanGeometry.Ilmanen1995.SpatialTangentBallMass
public import LeanGeometry.Ilmanen1995.ParabolicSurfaceVarifold
public import LeanGeometry.Ilmanen1995.VagueCompactness
public import LeanGeometry.Ilmanen1995.WeakStaticShrinkerLimit

/-! # Spatial tangent compactness at a point of positive area density -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- Every joint spatial tangent obtained along given positive scales has
the exact ball masses prescribed by the original normalized area density. -/
public theorem centered_ball_mass_of_vague_spatial_rescale
    (W V : Measure (SurfaceVarifoldPoint E)) [IsFiniteMeasureOnCompacts W] [V.Regular]
    (y : E) (r : ℕ → ℝ) (hr : ∀ j, 0 < r j) (hzero : Tendsto r atTop (𝓝 0))
    (hV : VagueMeasureTendsto (fun j ↦ parabolicSurfaceVarifoldRescale y (r j) W) atTop V)
    {θ : ℝ} (hθ : Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass W).real (Metric.ball y s) /
      (Real.pi*s^2)) (𝓝[>] 0) (𝓝 θ)) {R : ℝ} (hR : 0 < R) :
    surfaceVarifoldMass V (Metric.ball 0 R) = ENNReal.ofReal ((Real.pi*θ)*R^2) := by
  let μ : Measure E := surfaceVarifoldMass W
  let m (j : ℕ) := parabolicAreaRescale y (r j) μ
  let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  let (j : ℕ) : IsFiniteMeasureOnCompacts (m j) :=
    isFiniteMeasureOnCompacts_parabolicAreaRescale y (hr j) μ
  let : IsFiniteMeasureOnCompacts (surfaceVarifoldMass V) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  let : (surfaceVarifoldMass V).Regular := inferInstance
  have hm : VagueMeasureTendsto m atTop (surfaceVarifoldMass V) := by
    simpa only [m, μ, surfaceVarifoldMass_parabolicSurfaceVarifoldRescale] using hV.surfaceVarifoldMass
  exact hm.ball_eq_of_real_ball_tendsto 0 (Real.pi*θ)
    (fun R hR ↦ tendsto_real_ball_parabolicAreaRescale_of_density μ y r hr hzero hθ R hR) hR

/-- At a point of finite positive two-dimensional spatial density,
every positive sequence of radii tending to zero has a subsequence with
a nonzero genuine Radon position–plane tangent. The exact mass holds for
open and closed centered balls, and every positive centered sphere is null. -/
public theorem exists_radon_spatial_tangent_of_positive_density
    (W : Measure (SurfaceVarifoldPoint E)) [IsFiniteMeasureOnCompacts W]
    (y : E) (r : ℕ → ℝ) (hr : ∀ j, 0 < r j) (hzero : Tendsto r atTop (𝓝 0))
    {θ : ℝ} (hθPos : 0 < θ)
    (hθ : Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass W).real (Metric.ball y s) /
      (Real.pi*s^2)) (𝓝[>] 0) (𝓝 θ)) :
    ∃ (φ : ℕ → ℕ) (V : Measure (SurfaceVarifoldPoint E)), StrictMono φ ∧ V.Regular ∧ V ≠ 0 ∧
      VagueMeasureTendsto (fun j ↦ parabolicSurfaceVarifoldRescale y (r (φ j)) W) atTop V ∧
      (∀ R > 0, surfaceVarifoldMass V (Metric.ball 0 R) = ENNReal.ofReal ((Real.pi*θ)*R^2)) ∧
      (∀ R > 0, surfaceVarifoldMass V (Metric.closedBall 0 R) = ENNReal.ofReal ((Real.pi*θ)*R^2)) ∧
      ∀ R > 0, surfaceVarifoldMass V (Metric.sphere 0 R) = 0 := by
  let μ : Measure E := surfaceVarifoldMass W
  let m (j : ℕ) := parabolicAreaRescale y (r j) μ
  let Vj (j : ℕ) := parabolicSurfaceVarifoldRescale y (r j) W
  let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  let (j : ℕ) : IsFiniteMeasureOnCompacts (m j) :=
    isFiniteMeasureOnCompacts_parabolicAreaRescale y (hr j) μ
  have hKBound (K : Set (SurfaceVarifoldPoint E)) (hK : IsCompact K) :
      ∃ C : ℝ≥0, ∀ j, Vj j K ≤ C := by
    obtain ⟨R₀,hR₀⟩ := (hK.image continuous_fst).isBounded.subset_ball (0:E)
    let R := max 1 R₀
    have hR : 0 < R := zero_lt_one.trans_le (le_max_left ..)
    have hKR : Prod.fst '' K ⊆ Metric.ball 0 R := hR₀.trans (Metric.ball_subset_ball (le_max_right ..))
    let g (j : ℕ) := (m j).real (Metric.ball 0 R)
    have hg : Tendsto g atTop (𝓝 ((Real.pi*θ)*R^2)) :=
      tendsto_real_ball_parabolicAreaRescale_of_density μ y r hr hzero hθ R hR
    obtain ⟨D,hD⟩ := Bornology.IsBounded.exists_norm_le (Metric.isBounded_range_of_tendsto g hg)
    refine ⟨Real.toNNReal (max D 0),fun j ↦ ?_⟩
    have hB : Vj j K ≤ m j (Metric.ball 0 R) := by
      have hEq : surfaceVarifoldMass (Vj j) = m j :=
        surfaceVarifoldMass_parabolicSurfaceVarifoldRescale y (r j) W
      rw [← hEq, surfaceVarifoldMass, Measure.map_apply measurable_fst Metric.isOpen_ball.measurableSet]
      exact measure_mono (fun q hq ↦ hKR (mem_image_of_mem Prod.fst hq))
    have hFin : m j (Metric.ball 0 R) ≠ ⊤ :=
      ne_top_of_le_ne_top (isCompact_closedBall (0:E) R).measure_lt_top.ne
        (measure_mono Metric.ball_subset_closedBall)
    have hg' : g j ≤ max D 0 := by
      have hm := hD (g j) (mem_range_self j)
      rw [Real.norm_eq_abs] at hm
      exact (le_abs_self _).trans (hm.trans (le_max_left _ _))
    exact hB.trans ((ofReal_measureReal hFin).symm.le.trans (ENNReal.ofReal_le_ofReal hg'))
  obtain ⟨V,φ,hφ,hVReg,hV⟩ := exists_vague_subseq_of_uniform_compact_mass Vj hKBound
  let : V.Regular := hVReg
  have hOpen (R : ℝ) (hR : 0 < R) :=
    centered_ball_mass_of_vague_spatial_rescale W V y (r ∘ φ) (fun j ↦ hr (φ j))
      (hzero.comp hφ.tendsto_atTop) hV hθ hR
  have hNonzero : V ≠ 0 := by
    intro h
    have hi := hOpen 1 one_pos
    have hz : surfaceVarifoldMass (0 : Measure (SurfaceVarifoldPoint E)) (Metric.ball 0 1) = 0 := by
      simp [surfaceVarifoldMass]
    rw [h, hz, one_pow, mul_one] at hi
    exact (ENNReal.ofReal_pos.mpr (mul_pos Real.pi_pos hθPos)).ne' hi.symm
  exact ⟨φ,V,hφ,hVReg,hNonzero,hV,hOpen,
    fun R hR ↦ closedBall_eq_of_quadratic_ball_mass _ _ _ hOpen hR,
    fun R hR ↦ sphere_eq_zero_of_quadratic_ball_mass _ _ _ hOpen hR⟩

end LeanGeometry.Ilmanen1995
