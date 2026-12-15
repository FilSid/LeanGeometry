module

public import LeanGeometry.Ilmanen1995.MovingBallRatios
public import LeanGeometry.Ilmanen1995.UniformStationaryDisks
import Mathlib.Tactic.Positivity

/-! # Compactness and single-plane limits for moving support centers -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

variable {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
  {θ : E → ℝ} {x : E} {p : ℕ → E} {r : ℕ → ℝ}

/-- The real-valued first-variation test identities pass to a moving
limit. In isolation this does not imply local finiteness or even test
integrability for an arbitrary target of `VagueMeasureTendsto`. Use
`integrable_stationary_of_moving_limit` for the geometric statement. -/
public theorem IsWeakStaticSurfaceShrinker.stationary_of_moving_limit
    (h : IsWeakStaticSurfaceShrinker W) (hp : Tendsto p atTop (𝓝 x))
    (hr : ∀ i, 0 < r i) (hz : Tendsto r atTop (𝓝 0))
    {V : Measure (SurfaceVarifoldPoint E)}
    (hv : VagueMeasureTendsto (fun i ↦ parabolicSurfaceVarifoldRescale (p i) (r i) W) atTop V) :
    IsStationarySurfaceVarifold V := by
  intro Y hY hYc
  obtain ⟨R,hR,hYS⟩ := hYc.isBounded.subset_ball_lt 0 (0 : E)
  obtain ⟨B,hB⟩ := hYc.exists_bound_of_continuousOn hY.continuous.continuousOn
  have hB' (x : E) (_ : x ∈ Metric.ball 0 R) : ‖Y x‖ ≤ max B 0 := by
    by_cases hx : x ∈ tsupport Y
    · exact (hB x hx).trans (le_max_left ..)
    have h0 : Y x = 0 := notMem_support.mp fun hn ↦ hx (subset_tsupport _ hn)
    rw [h0,norm_zero]
    exact le_max_right ..
  let μ (i : ℕ) := surfaceVarifoldMass (parabolicSurfaceVarifoldRescale (p i) (r i) W)
  let (i : ℕ) : IsFiniteMeasureOnCompacts (μ i) := by
    let := isFiniteMeasureOnCompacts_parabolicSurfaceVarifoldRescale (p i) (hr i) W
    exact isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  obtain ⟨A,hA⟩ := (show VagueMeasureTendsto μ atTop (surfaceVarifoldMass V)
    from hv.surfaceVarifoldMass).exists_uniform_compact_mass (isCompact_closedBall 0 R) 0
  have ht : Tendsto (fun i ↦ ((r i/2) * (‖p i‖ + r i*R) * max B 0) * (A:ℝ)) atTop (𝓝 0) := by
    simpa using (((hz.div_const (2:ℝ)).mul (hp.norm.add (hz.mul_const R))).mul_const
      (max B 0)).mul_const (A:ℝ)
  apply tendsto_nhds_unique (hv.firstVariation hY hYc)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun i ↦ norm_nonneg _)
  intro i
  have hi := hr i
  have ha : (μ i).real (Metric.ball 0 R) ≤ (A:ℝ) :=
    (ENNReal.toReal_mono ENNReal.coe_ne_top
      ((measure_mono Metric.ball_subset_closedBall).trans (hA i))).trans_eq (ENNReal.coe_toReal A)
  simp only [Real.norm_eq_abs]
  exact (h.abs_firstVariation_spatialRescale_le (p i) hi hY hYS hB').trans
    (mul_le_mul_of_nonneg_left ha (by positivity))

/-- For a locally finite moving-center limit the divergence tests are
integrable and their integrals vanish. No bound on the ratio of the
center displacement to the scale is required. -/
public theorem IsWeakStaticSurfaceShrinker.integrable_stationary_of_moving_limit
    (h : IsWeakStaticSurfaceShrinker W) (hp : Tendsto p atTop (𝓝 x))
    (hr : ∀ i, 0 < r i) (hz : Tendsto r atTop (𝓝 0))
    {V : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts V]
    (hv : VagueMeasureTendsto (fun i ↦ parabolicSurfaceVarifoldRescale (p i) (r i) W) atTop V) :
    IsStationarySurfaceVarifold V ∧ ∀ Y : E → E, ContDiff ℝ 1 Y → HasCompactSupport Y →
      Integrable (surfaceVarifoldDivergence Y) V := by
  refine ⟨h.stationary_of_moving_limit hp hr hz hv,fun _ hY hc ↦ ?_⟩
  exact (continuous_surfaceVarifoldDivergence hY).integrable_of_hasCompactSupport
    (hasCompactSupport_surfaceVarifoldDivergence hc)

/-- At a relative density minimum every moving-center tangent with
centers in the support is a single plane with the original multiplicity.
The same plane describes the local Hausdorff limit. -/
public theorem IsWeakStaticSurfaceShrinker.flat_of_moving_limit
    (h : IsWeakStaticSurfaceShrinker W) (hθ : HasIntegralPlaneTangents W θ)
    (hx : x ∈ (surfaceVarifoldMass W).support)
    (hmin : ∀ᶠ y in 𝓝 x, y ∈ (surfaceVarifoldMass W).support → θ x ≤ θ y)
    (hs : ∀ i, p i ∈ (surfaceVarifoldMass W).support) (hp : Tendsto p atTop (𝓝 x))
    (hr : ∀ i, 0 < r i) (hz : Tendsto r atTop (𝓝 0))
    {V : Measure (SurfaceVarifoldPoint E)} [V.Regular]
    (hv : VagueMeasureTendsto (fun i ↦ parabolicSurfaceVarifoldRescale (p i) (r i) W) atTop V) :
    ∃ P : SurfacePlane E, V = ENNReal.ofReal (θ x) • P.markedArea ∧
      TendstoLocallyHausdorff (fun i ↦ {z | p i + r i • z ∈ (surfaceVarifoldMass W).support})
        {z | P.val z = z} := by
  let μ := surfaceVarifoldMass W
  let ν := surfaceVarifoldMass V
  let : IsFiniteMeasureOnCompacts ν := isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  have hm : VagueMeasureTendsto (fun i ↦ parabolicAreaRescale (p i) (r i) μ) atTop ν := by
    simpa only [μ,ν,surfaceVarifoldMass_parabolicSurfaceVarifoldRescale] using hv.surfaceVarifoldMass
  obtain ⟨n,hn,he⟩ := (hθ x hx).1
  have hd : 0 < θ x := he.symm ▸ Nat.cast_pos.mpr hn
  have h0 : (0:E) ∈ ν.support := by
    have hl := h.lower_bound_at_moving_centers hθ hp hr hz hm hmin
      (tendsto_const_nhds (x := (0:E))) (fun i ↦
        (mem_support_parabolicAreaRescale_iff _ _ _ (hr i)).mpr (by simpa using hs i))
    rw [Metric.nhds_basis_ball.mem_measureSupport]
    intro R hR
    by_contra! hbad
    have hb := hl R hR
    rw [measureReal_def,nonpos_iff_eq_zero.mp hbad,ENNReal.toReal_zero,zero_div] at hb
    exact hd.not_ge hb
  obtain ⟨P,hP,hS⟩ := (h.integrable_stationary_of_moving_limit hp hr hz hv).1.eq_markedArea_of_uniform_disks
    h0 hd (fun _ hy _ hR ↦ h.ball_eq_of_moving_limit hθ hx hmin hp hr hz hm hy hR)
  refine ⟨P,hP,?_⟩
  have ht := h.tendstoLocallyHausdorff_spatial hθ hp hr hz hm
  have ha (i : ℕ) : (parabolicAreaRescale (p i) (r i) (surfaceVarifoldMass W)).support =
      {z | p i + r i • z ∈ μ.support} := by
    ext z
    exact mem_support_parabolicAreaRescale_iff _ _ _ (hr i)
  simpa only [ha,ν,hS] using ht

/-- Every sequence at such a point, with *both* center and scale
varying, has a subsequence with joint and two-sided convergence. -/
public theorem IsWeakStaticSurfaceShrinker.exists_moving_plane_subseq
    (h : IsWeakStaticSurfaceShrinker W) (hθ : HasIntegralPlaneTangents W θ)
    (hx : x ∈ (surfaceVarifoldMass W).support)
    (hmin : ∀ᶠ y in 𝓝 x, y ∈ (surfaceVarifoldMass W).support → θ x ≤ θ y)
    (hs : ∀ i, p i ∈ (surfaceVarifoldMass W).support) (hp : Tendsto p atTop (𝓝 x))
    (hr : ∀ i, 0 < r i) (hz : Tendsto r atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (P : SurfacePlane E), StrictMono φ ∧
      VagueMeasureTendsto (fun i ↦ parabolicSurfaceVarifoldRescale (p (φ i)) (r (φ i)) W)
        atTop (ENNReal.ofReal (θ x) • P.markedArea) ∧
      TendstoLocallyHausdorff (fun i ↦
        {z | p (φ i) + r (φ i) • z ∈ (surfaceVarifoldMass W).support}) {z | P.val z = z} := by
  let μ := surfaceVarifoldMass W
  let m (i : ℕ) := parabolicAreaRescale (p i) (r i) μ
  let U (i : ℕ) := parabolicSurfaceVarifoldRescale (p i) (r i) W
  let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  let (i : ℕ) : IsFiniteMeasureOnCompacts (m i) :=
    isFiniteMeasureOnCompacts_parabolicAreaRescale _ (hr i) _
  have hK (K : Set (SurfaceVarifoldPoint E)) (hk : IsCompact K) :
      ∃ C : ℝ≥0, ∀ i, U i K ≤ C := by
    obtain ⟨R,hR,hKR⟩ := (hk.image continuous_fst).isBounded.subset_ball_lt 0 (0:E)
    let g (i : ℕ) := (m i).real (Metric.ball 0 R)
    have hg : Tendsto g atTop (𝓝 ((Real.pi*R^2)*θ x)) :=
      h.tendsto_ball_of_local_min hθ hx hmin hs hp hr hz hR
    obtain ⟨D,hD⟩ := (Metric.isBounded_range_of_tendsto g hg).exists_norm_le
    refine ⟨D.toNNReal,fun i ↦ ?_⟩
    have hi : U i K ≤ m i (Metric.ball 0 R) := by
      have he : surfaceVarifoldMass (U i) = m i :=
        surfaceVarifoldMass_parabolicSurfaceVarifoldRescale _ _ _
      rw [← he,surfaceVarifoldMass,Measure.map_apply measurable_fst Metric.isOpen_ball.measurableSet]
      exact measure_mono (fun q hq ↦ hKR (mem_image_of_mem Prod.fst hq))
    have hd := hD (g i) (mem_range_self i)
    rw [Real.norm_eq_abs] at hd
    exact hi.trans ((ofReal_measureReal measure_ball_lt_top.ne).symm.le.trans
      (ENNReal.ofReal_le_ofReal ((le_abs_self (g i)).trans hd)))
  obtain ⟨V,φ,hφ,hreg,hv⟩ := exists_vague_subseq_of_uniform_compact_mass U hK
  obtain ⟨P,hP,ht⟩ := h.flat_of_moving_limit hθ hx hmin (p := p ∘ φ) (r := r ∘ φ)
    (fun _ ↦ hs _) (hp.comp hφ.tendsto_atTop) (fun _ ↦ hr _) (hz.comp hφ.tendsto_atTop) hv
  rw [hP] at hv
  exact ⟨φ,P,hφ,hv,ht⟩

end LeanGeometry.Ilmanen1995
