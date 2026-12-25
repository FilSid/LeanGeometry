module

public import LeanGeometry.Ilmanen1995.EmbeddedEndAnnuliClosure
public import LeanGeometry.Ilmanen1995.EmbeddedEndDecompositionClosure
public import LeanGeometry.Ilmanen1995.EmbeddedEndFlatness
public import LeanGeometry.Ilmanen1995.EmbeddedEndFlatness2
public import LeanGeometry.Ilmanen1995.EmbeddedEndSingleSheet
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # End Annuli Closure Infrastructure (Ilmanen 1995, Theorem 2)

Provides verified zero-sorry building blocks toward eliminating the remaining
`hAnn` hypothesis in `EmbeddedEndDecompositionClosure.lean`:

1. `exists_single_plane_of_isIntegralPlaneSum`: reduces a nonzero
   `IsIntegralPlaneSum C_W θ₀` with no distinct pair of planes to
   `C_W = (N₀ : ℝ≥0∞) • P₀.markedArea` and `θ₀ = (N₀ : ℝ)`.
2. `vague_tendsto_zero_of_isCompact_disjoint_support`: Portmanteau upper bound
   showing that under `VagueMeasureTendsto μ atTop ν`, any compact set `K`
   disjoint from `ν.support` satisfies `Tendsto (fun n ↦ μ n K) atTop (𝓝 0)`.
3. `radial_noncrit_compact_null_of_isIntegralPlaneSum`: for any
   `IsIntegralPlaneSum C_W θ₀`, the compact bad radial set
   `{p | 1/2 ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 3/2 ∧ ‖p.2.val p.1‖ ≤ 1/4}` is disjoint from
   `C_W.support` and hence has `C_W`-measure `0` (and vanishes in the limit
   along any vaguely converging rescale sequence).
4. `height_flatness_of_single_plane_tangent`: along any rescale sequence
   `r_n → 0⁺` with `parabolicSurfaceVarifoldRescale q (r n) W → N₀ • P₀.markedArea`
   vaguely, every point `z ∈ spt ‖W‖ ∩ (ball q (2 * r n) \ closedBall q ((β / 2) * r n))`
   with `θ z ≥ 1` satisfies `‖(z - q) - P₀.val (z - q)‖ < (η / 4) * ‖z - q‖`
   eventually for `n`.
5. `hasEmbeddedPuncturedDecomposition_of_single_graph_annuli` and
   `smooth_everywhere_of_single_graph_annuli`: end-to-end assembly bridges
   using `HasSingleGraphAnnuli` and `hasEmbeddedAnnularEndAt_of_single_graph_annuli`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology ProperImmersedSurfaceSlice
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

section SinglePlaneAndPortmanteau

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- If `IsIntegralPlaneSum C_W θ₀`, `C_W ≠ 0`, and all planes in the support
of `C_W` coincide, then `C_W` is a single positive integer multiple of
`P₀.markedArea` with `θ₀ = (N₀ : ℝ)`. -/
public theorem exists_single_plane_of_isIntegralPlaneSum
    {C_W : Measure (SurfaceVarifoldPoint E)} {θ₀ : ℝ}
    (hsum : IsIntegralPlaneSum C_W θ₀)
    (hne : C_W ≠ 0)
    (huniq : ∀ P₁ P₂ : SurfacePlane E,
      (∃ x : E, (x, P₁) ∈ C_W.support) →
      (∃ x : E, (x, P₂) ∈ C_W.support) →
      P₁ = P₂) :
    ∃ (P₀ : SurfacePlane E) (N₀ : ℕ),
      0 < N₀ ∧
      C_W = (N₀ : ℝ≥0∞) • P₀.markedArea ∧
      θ₀ = (N₀ : ℝ) := by
  obtain ⟨F, n, hn_iff, hCW_eq, hθ_eq⟩ := hsum
  have hF_ne : F.Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    apply hne
    rw [hCW_eq, hEmp, Finset.sum_empty]
  have hmem_supp : ∀ P ∈ F, (0, P) ∈ C_W.support := by
    intro P hP
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU
    have hV_sub : Prod.fst ⁻¹' ball (0 : E) r ∩ Prod.snd ⁻¹' ({P} : Set (SurfacePlane E)) ⊆ U := by
      rintro ⟨x, Q⟩ ⟨hx, hQ⟩
      apply hr_sub
      change dist (x, Q) (0, P) < r
      simp only [mem_preimage, mem_singleton_iff] at hQ
      subst hQ
      simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using mem_ball.mp hx
    have hpos_m : 0 < P.markedArea
        (Prod.fst ⁻¹' ball (0 : E) r ∩ Prod.snd ⁻¹' ({P} : Set (SurfacePlane E))) := by
      have hf : Measurable (fun x : E ↦ (x, P)) := measurable_id.prodMk measurable_const
      have hms : MeasurableSet
          (Prod.fst ⁻¹' ball (0 : E) r ∩ Prod.snd ⁻¹' ({P} : Set (SurfacePlane E))) :=
        (isOpen_ball.measurableSet.preimage measurable_fst).inter
          (measurableSet_singleton P |>.preimage measurable_snd)
      rw [SurfacePlane.markedArea, Measure.map_apply hf hms]
      have hpre : (fun x : E ↦ (x, P)) ⁻¹'
          (Prod.fst ⁻¹' ball (0 : E) r ∩ Prod.snd ⁻¹' ({P} : Set (SurfacePlane E))) =
          ball (0 : E) r := by
        ext x; simp
      rw [hpre, P.area_ball hr_pos.le]
      exact ENNReal.ofReal_pos.mpr (mul_pos Real.pi_pos (sq_pos_of_pos hr_pos))
    have hn_pos : 0 < n P := (hn_iff P).mpr hP
    have hterm_le : (n P : ℝ≥0∞) • P.markedArea
        (Prod.fst ⁻¹' ball (0 : E) r ∩ Prod.snd ⁻¹' ({P} : Set (SurfacePlane E))) ≤ C_W U := by
      calc (n P : ℝ≥0∞) • P.markedArea
            (Prod.fst ⁻¹' ball (0 : E) r ∩ Prod.snd ⁻¹' ({P} : Set (SurfacePlane E)))
          = ((n P : ℝ≥0∞) • P.markedArea)
              (Prod.fst ⁻¹' ball (0 : E) r ∩ Prod.snd ⁻¹' ({P} : Set (SurfacePlane E))) := rfl
        _ ≤ (∑ Q ∈ F, (n Q : ℝ≥0∞) • Q.markedArea)
              (Prod.fst ⁻¹' ball (0 : E) r ∩ Prod.snd ⁻¹' ({P} : Set (SurfacePlane E))) := by
            rw [sum_apply]
            exact Finset.single_le_sum
              (f := fun Q : SurfacePlane E ↦ ((n Q : ℝ≥0∞) • Q.markedArea)
                (Prod.fst ⁻¹' ball (0 : E) r ∩ Prod.snd ⁻¹' ({P} : Set (SurfacePlane E))))
              (fun _ _ ↦ bot_le) hP
        _ = C_W (Prod.fst ⁻¹' ball (0 : E) r ∩ Prod.snd ⁻¹' ({P} : Set (SurfacePlane E))) := by
            rw [← hCW_eq]
        _ ≤ C_W U := measure_mono hV_sub
    have hterm_pos : 0 < (n P : ℝ≥0∞) • P.markedArea
        (Prod.fst ⁻¹' ball (0 : E) r ∩ Prod.snd ⁻¹' ({P} : Set (SurfacePlane E))) := by
      rw [smul_eq_mul]
      exact ENNReal.mul_pos (by exact_mod_cast hn_pos.ne') hpos_m.ne'
    exact lt_of_lt_of_le hterm_pos hterm_le
  obtain ⟨P₀, hP₀⟩ := hF_ne
  have hF_eq : F = {P₀} := by
    ext P
    constructor
    · intro hP
      exact Finset.mem_singleton.mpr (huniq P P₀ ⟨0, hmem_supp P hP⟩ ⟨0, hmem_supp P₀ hP₀⟩)
    · intro hP
      rwa [Finset.mem_singleton.mp hP]
  refine ⟨P₀, n P₀, (hn_iff P₀).mpr hP₀, ?_, ?_⟩
  · rw [hCW_eq, hF_eq, Finset.sum_singleton]
  · rw [hθ_eq, hF_eq, Finset.sum_singleton]

/-- Portmanteau vanishing on compact sets disjoint from the support of a vague
limit measure. -/
public theorem vague_tendsto_zero_of_isCompact_disjoint_support
    {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : ℕ → Measure X} {ν : Measure X} [∀ n, IsFiniteMeasureOnCompacts (μ n)]
    [IsFiniteMeasureOnCompacts ν]
    (hV : VagueMeasureTendsto μ atTop ν)
    {K : Set X} (hK : IsCompact K) (hdisj : Disjoint K ν.support) :
    Tendsto (fun n ↦ μ n K) atTop (𝓝 0) := by
  let U : Set X := ν.supportᶜ
  have hU : IsOpen U := Measure.isClosed_support.isOpen_compl
  have hKU : K ⊆ U := Set.subset_compl_iff_disjoint_right.mpr hdisj
  obtain ⟨f, hfK, hf0, hfC, hf01⟩ :=
    exists_continuous_one_zero_of_isCompact hK hU.isClosed_compl
      (disjoint_compl_right_iff_subset.mpr hKU)
  have hν_int : ∫ x, f x ∂ν = 0 := by
    have hzero_ae : ∀ᵐ x ∂ν, f x = 0 := by
      rw [ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) (Measure.measure_compl_support (μ := ν))
      intro hS
      exact hx (hf0 (by simpa [U] using hS))
    simpa only [integral_zero] using integral_congr_ae hzero_ae
  have ht_real : Tendsto (fun n ↦ ∫ x, f x ∂μ n) atTop (𝓝 0) := by
    simpa only [hν_int] using hV f f.continuous hfC
  have ht_enn : Tendsto (fun n ↦ ENNReal.ofReal (∫ x, f x ∂μ n)) atTop (𝓝 0) := by
    have hc : Tendsto (fun x : ℝ ↦ ENNReal.ofReal x) (𝓝 0) (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.tendsto 0
    exact hc.comp ht_real
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_enn
    (fun _ ↦ bot_le) (fun n ↦ ?_)
  exact (f.continuous.integrable_of_hasCompactSupport hfC).measure_le_integral
    (.of_forall fun x ↦ (hf01 x).1) (fun x hx ↦ (hfK hx).ge)

/-- Every point `(x, P)` in the support of an integral plane sum satisfies
`P.val x = x`. -/
public theorem plane_fix_of_mem_support_isIntegralPlaneSum
    {C_W : Measure (SurfaceVarifoldPoint E)} {θ₀ : ℝ}
    (hsum : IsIntegralPlaneSum C_W θ₀)
    {x : E} {P : SurfacePlane E} (hmem : (x, P) ∈ C_W.support) :
    P.val x = x := by
  obtain ⟨F, n, _, hCW_eq, _⟩ := hsum
  have hclosed : IsClosed {p : SurfaceVarifoldPoint E | p.2.val p.1 = p.1} := by
    have hc1 : Continuous (fun p : SurfaceVarifoldPoint E ↦ p.2.val p.1) :=
      (isBoundedBilinearMap_apply.continuous).comp
        ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
    exact isClosed_eq hc1 continuous_fst
  have hsub : C_W.support ⊆ {p : SurfaceVarifoldPoint E | p.2.val p.1 = p.1} := by
    refine Measure.support_subset_of_isClosed hclosed ?_
    rw [mem_ae_iff, hCW_eq, sum_apply]
    have hzero : ∀ Q ∈ F, ((n Q : ℝ≥0∞) • Q.markedArea)
        ({p : SurfaceVarifoldPoint E | p.2.val p.1 = p.1}ᶜ) = 0 := by
      intro Q _
      rw [smul_apply, smul_eq_mul, SurfacePlane.markedArea]
      have hf : Measurable (fun y : E ↦ (y, Q)) := measurable_id.prodMk measurable_const
      rw [Measure.map_apply hf hclosed.isOpen_compl.measurableSet]
      have hpre : (fun y : E ↦ (y, Q)) ⁻¹'
          ({p : SurfaceVarifoldPoint E | p.2.val p.1 = p.1}ᶜ) =
          ({y : E | Q.val y = y}ᶜ) := rfl
      have hmeas_compl : MeasurableSet ({y : E | Q.val y = y}ᶜ) :=
        (isClosed_eq Q.val.continuous continuous_id).isOpen_compl.measurableSet
      rw [hpre, SurfacePlane.area, Measure.restrict_apply hmeas_compl]
      simp
    exact Finset.sum_eq_zero hzero
  exact hsub hmem

/-- For any integral plane sum `C_W`, the compact set of points at radius
`‖x‖ ∈ [1/2, 3/2]` with radial projection `‖P.val x‖ ≤ 1/4` is disjoint from
`C_W.support`. -/
public theorem disjoint_badRadialCompact_isIntegralPlaneSum
    {C_W : Measure (SurfaceVarifoldPoint E)} {θ₀ : ℝ}
    (hsum : IsIntegralPlaneSum C_W θ₀) :
    let K_bad : Set (SurfaceVarifoldPoint E) :=
      {p | (1 / 2 : ℝ) ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 3 / 2 ∧ ‖p.2.val p.1‖ ≤ 1 / 4}
    IsCompact K_bad ∧ Disjoint K_bad C_W.support := by
  intro K_bad
  refine ⟨?_, ?_⟩
  · have hclosed_norm1 : IsClosed {p : SurfaceVarifoldPoint E | (1 / 2 : ℝ) ≤ ‖p.1‖} :=
      isClosed_le continuous_const continuous_fst.norm
    have hclosed_norm2 : IsClosed {p : SurfaceVarifoldPoint E | ‖p.1‖ ≤ 3 / 2} :=
      isClosed_le continuous_fst.norm continuous_const
    have hc_apply : Continuous (fun p : SurfaceVarifoldPoint E ↦ p.2.val p.1) :=
      (isBoundedBilinearMap_apply.continuous).comp
        ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
    have hclosed_rad : IsClosed {p : SurfaceVarifoldPoint E | ‖p.2.val p.1‖ ≤ 1 / 4} :=
      isClosed_le hc_apply.norm continuous_const
    have hK_closed : IsClosed K_bad := hclosed_norm1.inter (hclosed_norm2.inter hclosed_rad)
    refine (isCompact_closedBall (0 : E) (3 / 2) |>.prod isCompact_univ).of_isClosed_subset
      hK_closed ?_
    rintro ⟨x, P⟩ ⟨_, hx_le, _⟩
    exact ⟨mem_closedBall_zero_iff.mpr hx_le, trivial⟩
  · refine Set.disjoint_left.mpr fun ⟨x, P⟩ ⟨hx_ge, _, hrad_le⟩ hmem ↦ ?_
    have hfix : P.val x = x := plane_fix_of_mem_support_isIntegralPlaneSum hsum hmem
    rw [hfix] at hrad_le
    linarith

/-- Along any vaguely converging spatial rescale sequence to an integral plane
sum `C_W`, the mass of the compact bad radial set tends to `0`. -/
public theorem tendsto_badRadialCompact_zero_of_isIntegralPlaneSum
    {W C_W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    [IsFiniteMeasureOnCompacts C_W]
    {q : E} {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) {θ₀ : ℝ}
    (ht : VagueMeasureTendsto (fun n ↦ parabolicSurfaceVarifoldRescale q (r n) W) atTop C_W)
    (hsum : IsIntegralPlaneSum C_W θ₀) :
    Tendsto (fun n ↦ parabolicSurfaceVarifoldRescale q (r n) W
      {p : SurfaceVarifoldPoint E | (1 / 2 : ℝ) ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 3 / 2 ∧
        ‖p.2.val p.1‖ ≤ 1 / 4}) atTop (𝓝 0) := by
  let _ : ∀ n, IsFiniteMeasureOnCompacts (parabolicSurfaceVarifoldRescale q (r n) W) :=
    fun n ↦ isFiniteMeasureOnCompacts_parabolicSurfaceVarifoldRescale q (hr n) W
  obtain ⟨hK, hdisj⟩ := disjoint_badRadialCompact_isIntegralPlaneSum hsum
  exact vague_tendsto_zero_of_isCompact_disjoint_support ht hK hdisj

end SinglePlaneAndPortmanteau

section HeightFlatness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- **Height flatness along a single-plane tangent sequence**:
If `parabolicSurfaceVarifoldRescale q (r n) W → (N₀ : ℝ≥0∞) • P₀.markedArea`
vaguely with `r n → 0⁺`, `W` is a weak static self-shrinker, and every
`z ∈ spt ‖W‖ ∩ (ball q r₀ \ {q})` has 2D density `≥ 1`, then for every
`η ∈ (0, 1/4)` and `β ∈ (0, 1/2)`, eventually every
`z ∈ spt ‖W‖ ∩ (ball q (2 * r n) \ closedBall q ((β / 2) * r n))` satisfies
`‖(z - q) - P₀.val (z - q)‖ < (η / 4) * ‖z - q‖`. -/
public theorem height_flatness_of_single_plane_tangent
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    (hW : IsWeakStaticSurfaceShrinker W)
    {q : E} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hden_ge : ∀ z ∈ (surfaceVarifoldMass W).support ∩ (ball q r₀ \ {q}),
      ∃ θ_z : ℝ, 1 ≤ θ_z ∧
        Tendsto (fun s : ℝ ↦ (surfaceVarifoldMass W).real (ball z s) / (Real.pi * s ^ 2))
          (𝓝[>] 0) (𝓝 θ_z))
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hzero : Tendsto r atTop (𝓝 0))
    {P₀ : SurfacePlane E} {N₀ : ℕ}
    (ht : VagueMeasureTendsto (fun n ↦ parabolicSurfaceVarifoldRescale q (r n) W) atTop
      ((N₀ : ℝ≥0∞) • P₀.markedArea))
    {η β : ℝ} (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) (hβ : β ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∀ᶠ n in atTop,
      ∀ z ∈ (surfaceVarifoldMass W).support ∩ (ball q (2 * r n) \ closedBall q ((β / 2) * r n)),
        ‖(z - q) - P₀.val (z - q)‖ < (η / 4) * ‖z - q‖ := by
  let _ : ∀ n, IsFiniteMeasureOnCompacts (parabolicSurfaceVarifoldRescale q (r n) W) :=
    fun n ↦ isFiniteMeasureOnCompacts_parabolicSurfaceVarifoldRescale q (hr n) W
  let _ : IsFiniteMeasureOnCompacts ((N₀ : ℝ≥0∞) • P₀.markedArea) := by
    refine ⟨fun K hK ↦ ?_⟩
    rw [smul_apply, smul_eq_mul]
    have hfin : P₀.markedArea K < ⊤ := by
      obtain ⟨R, hR⟩ := (hK.image continuous_fst).isBounded.subset_ball (0 : E)
      have hsub : K ⊆ Prod.fst ⁻¹' ball (0 : E) R := fun p hp ↦ hR (mem_image_of_mem _ hp)
      have hf : Measurable (fun x : E ↦ (x, P₀)) := measurable_id.prodMk measurable_const
      calc P₀.markedArea K
          ≤ P₀.markedArea (Prod.fst ⁻¹' ball (0 : E) R) := measure_mono hsub
        _ = P₀.area (ball (0 : E) R) := by
            rw [SurfacePlane.markedArea,
              Measure.map_apply hf (isOpen_ball.measurableSet.preimage measurable_fst)]
            rfl
        _ < ⊤ := by
            have hR_le : R ≤ max R 0 := le_max_left R 0
            exact lt_of_le_of_lt (measure_mono (ball_subset_ball hR_le)) (by
              rw [P₀.area_ball (le_max_right R 0)]
              exact ENNReal.ofReal_lt_top)
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top N₀) hfin
  let c_ht : ℝ := η * β / 16
  have hc_ht_pos : 0 < c_ht := by dsimp [c_ht]; positivity [hη.1, hβ.1]
  let K_ht : Set (SurfaceVarifoldPoint E) :=
    {p | ‖p.1‖ ≤ 3 ∧ c_ht ≤ ‖p.1 - P₀.val p.1‖}
  have hK_ht_comp : IsCompact K_ht := by
    have hcl1 : IsClosed {p : SurfaceVarifoldPoint E | ‖p.1‖ ≤ 3} :=
      isClosed_le continuous_fst.norm continuous_const
    have hcl2 : IsClosed {p : SurfaceVarifoldPoint E | c_ht ≤ ‖p.1 - P₀.val p.1‖} :=
      isClosed_le continuous_const (continuous_fst.sub (P₀.val.continuous.comp continuous_fst)).norm
    refine (isCompact_closedBall (0 : E) 3 |>.prod isCompact_univ).of_isClosed_subset
      (hcl1.inter hcl2) ?_
    rintro ⟨x, P⟩ ⟨hx, _⟩
    exact ⟨mem_closedBall_zero_iff.mpr hx, trivial⟩
  have hK_ht_disj : Disjoint K_ht (((N₀ : ℝ≥0∞) • P₀.markedArea).support) := by
    have hclosed_P0 : IsClosed {p : SurfaceVarifoldPoint E | p.1 = P₀.val p.1} :=
      isClosed_eq continuous_fst (P₀.val.continuous.comp continuous_fst)
    have hsub_P0 : ((N₀ : ℝ≥0∞) • P₀.markedArea).support ⊆
        {p : SurfaceVarifoldPoint E | p.1 = P₀.val p.1} := by
      refine Measure.support_subset_of_isClosed hclosed_P0 ?_
      rw [mem_ae_iff, smul_apply, smul_eq_mul, SurfacePlane.markedArea]
      have hf : Measurable (fun y : E ↦ (y, P₀)) := measurable_id.prodMk measurable_const
      rw [Measure.map_apply hf hclosed_P0.isOpen_compl.measurableSet]
      have hpre : (fun y : E ↦ (y, P₀)) ⁻¹'
          ({p : SurfaceVarifoldPoint E | p.1 = P₀.val p.1}ᶜ) =
          ({y : E | P₀.val y = y}ᶜ) := by
        ext y; simp [eq_comm]
      have hmeas_compl : MeasurableSet ({y : E | P₀.val y = y}ᶜ) :=
        (isClosed_eq P₀.val.continuous continuous_id).isOpen_compl.measurableSet
      rw [hpre, SurfacePlane.area, Measure.restrict_apply hmeas_compl]
      simp
    refine Set.disjoint_left.mpr fun p ⟨_, hge⟩ hsupp ↦ ?_
    have heq : p.1 = P₀.val p.1 := hsub_P0 hsupp
    rw [← heq, sub_self, norm_zero] at hge
    linarith
  have ht_K_zero :
      Tendsto (fun n ↦ parabolicSurfaceVarifoldRescale q (r n) W K_ht) atTop (𝓝 0) :=
    vague_tendsto_zero_of_isCompact_disjoint_support ht hK_ht_comp hK_ht_disj
  let ρ_c : ℝ := η * β / 16
  have hρ_c_pos : 0 < ρ_c := by dsimp [ρ_c]; positivity [hη.1, hβ.1]
  have hρ_c_lt_one : ρ_c < 1 := by dsimp [ρ_c]; nlinarith [hη.1, hη.2, hβ.1, hβ.2]
  have hmass_pos : 0 < ENNReal.ofReal ((Real.pi / 2) * ρ_c ^ 2) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  have hsmall_ev := ht_K_zero.eventually (gt_mem_nhds hmass_pos)
  have hr_small_ev : ∀ᶠ n in atTop,
      2 * r n < r₀ ∧ ρ_c * r n < 1 ∧
      (1 / 2 : ℝ) ≤ Real.exp (-(((‖q‖ + 2 * r n + 1) / 2) * (ρ_c * r n))) := by
    have h1 : ∀ᶠ n in atTop, r n < r₀ / 2 := hzero.eventually (gt_mem_nhds (half_pos hr₀))
    have h2 : ∀ᶠ n in atTop, r n < 1 := hzero.eventually (gt_mem_nhds zero_lt_one)
    have h3 : Tendsto (fun n ↦ -(((‖q‖ + 2 * r n + 1) / 2) * (ρ_c * r n)))
        atTop (𝓝 0) := by
      have hc : Continuous (fun s : ℝ ↦ -(((‖q‖ + 2 * s + 1) / 2) * (ρ_c * s))) := by fun_prop
      have ht0 : Tendsto (fun s : ℝ ↦ -(((‖q‖ + 2 * s + 1) / 2) * (ρ_c * s)))
          (𝓝 0) (𝓝 0) := by
        simpa using hc.tendsto 0
      exact ht0.comp hzero
    have h4 : ∀ᶠ n in atTop,
        Real.log (1 / 2 : ℝ) ≤ -(((‖q‖ + 2 * r n + 1) / 2) * (ρ_c * r n)) :=
      h3.eventually (le_mem_nhds (Real.log_neg (by norm_num) (by norm_num)))
    filter_upwards [h1, h2, h4] with n h1n h2n h4n
    refine ⟨by linarith, by nlinarith, ?_⟩
    calc (1 / 2 : ℝ) = Real.exp (Real.log (1 / 2)) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp _ := Real.exp_le_exp.mpr h4n
  filter_upwards [hsmall_ev, hr_small_ev] with n hK_lt ⟨hr_r0, hρ_lt1, hexp_ge⟩
  intro z ⟨hzW, hz_ball, hz_not_cb⟩
  by_contra hbad
  push Not at hbad
  have hz_dist_lt : ‖z - q‖ < 2 * r n := by simpa [mem_ball, dist_eq_norm] using hz_ball
  have hz_dist_gt : (β / 2) * r n < ‖z - q‖ := by
    have : ¬ dist z q ≤ (β / 2) * r n := fun h ↦ hz_not_cb (mem_closedBall.mpr h)
    simpa [dist_eq_norm] using lt_of_not_ge this
  have hz_ne_q : z ≠ q := fun heq ↦ by
    subst heq; simp at hz_dist_gt; linarith [mul_pos (half_pos hβ.1) (hr n)]
  have hz_in_r0 : z ∈ (surfaceVarifoldMass W).support ∩ (ball q r₀ \ {q}) :=
    ⟨hzW, ball_subset_ball hr_r0.le hz_ball, hz_ne_q⟩
  obtain ⟨θ_z, hθ_ge, hθ_lim⟩ := hden_ge z hz_in_r0
  let ρ : ℝ := ρ_c * r n
  have hρ_pos : 0 < ρ := mul_pos hρ_c_pos (hr n)
  have hmono : θ_z ≤ Real.exp (((‖z‖ + 1) / 2) * ρ) *
      ((surfaceVarifoldMass W).real (ball z ρ) / (Real.pi * ρ ^ 2)) := by
    have hlim_corr : Tendsto (fun s : ℝ ↦ Real.exp (((‖z‖ + 1) / 2) * s) *
        ((surfaceVarifoldMass W).real (ball z s) / (Real.pi * s ^ 2)))
        (𝓝[>] 0) (𝓝 θ_z) := by
      have hc : Continuous (fun s : ℝ ↦ Real.exp (((‖z‖ + 1) / 2) * s)) := by fun_prop
      have he : Tendsto (fun s : ℝ ↦ Real.exp (((‖z‖ + 1) / 2) * s)) (𝓝[>] 0) (𝓝 1) := by
        have ht0 : Tendsto (fun s : ℝ ↦ Real.exp (((‖z‖ + 1) / 2) * s)) (𝓝 0) (𝓝 1) := by
          simpa using hc.tendsto 0
        exact ht0.mono_left nhdsWithin_le_nhds
      simpa only [one_mul] using he.mul hθ_lim
    refine le_of_tendsto hlim_corr ?_
    filter_upwards [Ioo_mem_nhdsGT hρ_pos] with s hs
    exact hW.corrected_ratio_mono z ⟨hs.1, lt_trans hs.2 hρ_lt1⟩ ⟨hρ_pos, hρ_lt1⟩ hs.2.le
  have hmass_ball_real : (Real.pi / 2) * ρ ^ 2 ≤ (surfaceVarifoldMass W).real (ball z ρ) := by
    have hz_norm_le : ‖z‖ ≤ ‖q‖ + 2 * r n := by
      have := norm_add_le (z - q) q
      rw [sub_add_cancel] at this
      linarith
    have hexp_inv : (1 / 2 : ℝ) ≤ Real.exp (-(((‖z‖ + 1) / 2) * ρ)) := by
      refine hexp_ge.trans (Real.exp_le_exp.mpr ?_)
      have harg_le : ((‖z‖ + 1) / 2) * ρ ≤ ((‖q‖ + 2 * r n + 1) / 2) * ρ := by
        apply mul_le_mul_of_nonneg_right _ hρ_pos.le
        linarith
      linarith
    have hdiv_ge : (1 / 2 : ℝ) ≤ (surfaceVarifoldMass W).real (ball z ρ) / (Real.pi * ρ ^ 2) := by
      have h1 : 1 ≤ Real.exp (((‖z‖ + 1) / 2) * ρ) *
          ((surfaceVarifoldMass W).real (ball z ρ) / (Real.pi * ρ ^ 2)) := hθ_ge.trans hmono
      calc (1 / 2 : ℝ)
          ≤ Real.exp (-(((‖z‖ + 1) / 2) * ρ)) * 1 := by simpa using hexp_inv
        _ ≤ Real.exp (-(((‖z‖ + 1) / 2) * ρ)) *
              (Real.exp (((‖z‖ + 1) / 2) * ρ) *
                ((surfaceVarifoldMass W).real (ball z ρ) / (Real.pi * ρ ^ 2))) :=
              mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = (surfaceVarifoldMass W).real (ball z ρ) / (Real.pi * ρ ^ 2) := by
              rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have hmul := (le_div_iff₀ (mul_pos Real.pi_pos (sq_pos_of_pos hρ_pos))).mp hdiv_ge
    linarith
  let g : SurfaceVarifoldPoint E → SurfaceVarifoldPoint E :=
    fun p ↦ ((r n)⁻¹ • (p.1 - q), p.2)
  have hg_meas : Measurable g :=
    (((continuous_fst.sub continuous_const).const_smul (r n)⁻¹).prodMk continuous_snd).measurable
  have hmass_ball : ENNReal.ofReal ((Real.pi / 2) * ρ_c ^ 2) ≤
      parabolicSurfaceVarifoldRescale q (r n) W K_ht := by
    have hsub : Prod.fst ⁻¹' ball z ρ ⊆ g ⁻¹' K_ht := by
      intro p hp
      have hpd : ‖p.1 - z‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hp
      refine ⟨?_, ?_⟩
      · have hnorm_pq : ‖p.1 - q‖ ≤ 3 * r n := by
          have := norm_add_le (p.1 - z) (z - q)
          rw [sub_add_sub_cancel] at this
          have hρ_le : ρ ≤ r n := by nlinarith
          linarith
        change ‖(r n)⁻¹ • (p.1 - q)‖ ≤ 3
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr n).le)]
        calc (r n)⁻¹ * ‖p.1 - q‖ ≤ (r n)⁻¹ * (3 * r n) :=
              mul_le_mul_of_nonneg_left hnorm_pq (inv_nonneg.mpr (hr n).le)
          _ = 3 := by field_simp [(hr n).ne']
      · change c_ht ≤ ‖(r n)⁻¹ • (p.1 - q) - P₀.val ((r n)⁻¹ • (p.1 - q))‖
        rw [map_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr n).le)]
        have hproj_norm : ‖(p.1 - z) - P₀.val (p.1 - z)‖ ≤ ‖p.1 - z‖ := by
          obtain ⟨L₀, _, hLP₀⟩ := P₀.property
          rw [← hLP₀]
          have horth : (p.1 - z) - L₀.starProjection (p.1 - z) =
              L₀ᗮ.starProjection (p.1 - z) :=
            sub_eq_of_eq_add' (L₀.starProjection_add_starProjection_orthogonal (p.1 - z)).symm
          rw [horth]
          exact L₀ᗮ.norm_starProjection_apply_le _
        have hz_perp_ge : (η * β / 8) * r n ≤ ‖(z - q) - P₀.val (z - q)‖ := by
          calc (η * β / 8) * r n = (η / 4) * ((β / 2) * r n) := by ring
            _ ≤ (η / 4) * ‖z - q‖ := mul_le_mul_of_nonneg_left hz_dist_gt.le (by positivity [hη.1])
            _ ≤ ‖(z - q) - P₀.val (z - q)‖ := hbad
        have htri : ‖(z - q) - P₀.val (z - q)‖ ≤
            ‖(p.1 - q) - P₀.val (p.1 - q)‖ + ‖(p.1 - z) - P₀.val (p.1 - z)‖ := by
          have heq : (z - q) - P₀.val (z - q) =
              ((p.1 - q) - P₀.val (p.1 - q)) - ((p.1 - z) - P₀.val (p.1 - z)) := by
            simp [map_sub]; abel
          rw [heq]
          exact norm_sub_le _ _
        have hp_perp_ge : c_ht * r n ≤ ‖(p.1 - q) - P₀.val (p.1 - q)‖ := by
          dsimp [c_ht, ρ, ρ_c] at *
          linarith
        calc c_ht = (r n)⁻¹ * (c_ht * r n) := by field_simp [(hr n).ne']
          _ ≤ (r n)⁻¹ * ‖(p.1 - q) - P₀.val (p.1 - q)‖ :=
              mul_le_mul_of_nonneg_left hp_perp_ge (inv_nonneg.mpr (hr n).le)
    have hK_ht_meas : MeasurableSet K_ht :=
      (isClosed_le continuous_fst.norm continuous_const).measurableSet.inter
        (isClosed_le continuous_const
          (continuous_fst.sub (P₀.val.continuous.comp continuous_fst)).norm).measurableSet
    have hscale_eq : parabolicSurfaceVarifoldRescale q (r n) W K_ht =
        ENNReal.ofReal ((r n)⁻¹ ^ 2) * W (g ⁻¹' K_ht) := by
      unfold parabolicSurfaceVarifoldRescale
      rw [smul_apply, smul_eq_mul]
      congr 1
      exact Measure.map_apply hg_meas hK_ht_meas
    rw [hscale_eq]
    have hW_ball : ENNReal.ofReal ((Real.pi / 2) * ρ ^ 2) ≤ W (Prod.fst ⁻¹' ball z ρ) := by
      have hmap : W (Prod.fst ⁻¹' ball z ρ) = surfaceVarifoldMass W (ball z ρ) := by
        rw [surfaceVarifoldMass, Measure.map_apply measurable_fst isOpen_ball.measurableSet]
      rw [hmap]
      let _ : IsFiniteMeasureOnCompacts (surfaceVarifoldMass W) :=
        isFiniteMeasureOnCompacts_surfaceVarifoldMass W
      have hfin : surfaceVarifoldMass W (ball z ρ) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono ball_subset_closedBall)
          ((isCompact_closedBall z ρ).measure_lt_top (μ := surfaceVarifoldMass W))).ne
      calc ENNReal.ofReal ((Real.pi / 2) * ρ ^ 2)
          ≤ ENNReal.ofReal ((surfaceVarifoldMass W).real (ball z ρ)) :=
              ENNReal.ofReal_le_ofReal hmass_ball_real
        _ = surfaceVarifoldMass W (ball z ρ) := ofReal_measureReal hfin
    calc ENNReal.ofReal ((Real.pi / 2) * ρ_c ^ 2)
        = ENNReal.ofReal ((r n)⁻¹ ^ 2) * ENNReal.ofReal ((Real.pi / 2) * ρ ^ 2) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; dsimp [ρ]; field_simp [(hr n).ne']
      _ ≤ ENNReal.ofReal ((r n)⁻¹ ^ 2) * W (Prod.fst ⁻¹' ball z ρ) :=
            mul_le_mul_right hW_ball _
      _ ≤ ENNReal.ofReal ((r n)⁻¹ ^ 2) * W (g ⁻¹' K_ht) :=
            mul_le_mul_right (measure_mono hsub) _
  exact (not_lt_of_ge hmass_ball) hK_lt

end HeightFlatness

section SingleGraphDecompositionBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- **Closure bridge from single-sheet annular graphs on approaching components**:
mirrors `EmbeddedEndDecompositionClosure.hasEmbeddedPuncturedDecomposition_of_dyadic_annuli`
using `HasSingleGraphAnnuli` and `hasEmbeddedAnnularEndAt_of_single_graph_annuli`. -/
public theorem hasEmbeddedPuncturedDecomposition_of_single_graph_annuli
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    {F : ℝ × M → E} {σ : ℝ → Measure M} {μ : ℝ → Measure E} {y : E} {T : ℝ}
    {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E} {ν : ℝ → Measure E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}
    {d C : ℝ} {B : ℝ → ℝ}
    (hdim : Module.finrank ℝ E = 3)
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F σ y T k t S W (ν (-1)) Λ C B)
    (hInj : ∀ j, Injective (S j).position)
    (hSingle : ∀ q ∈ (ν (-1)).support,
      ∀ (r₀ : ℝ) (W_c : Set E) (m : ℕ),
        0 < r₀ → 0 < m → IsOpen W_c → W_c ⊆ ball q r₀ \ {q} →
        (∀ z ∈ (surfaceVarifoldMass W).support ∩ W_c, θ z = (m : ℝ)) →
        (closure ((surfaceVarifoldMass W).support ∩ W_c) ∩ ball q r₀ ⊆
          ((surfaceVarifoldMass W).support ∩ W_c) ∪ {q}) →
        q ∈ closure ((surfaceVarifoldMass W).support ∩ W_c) →
        HasSingleGraphAnnuli (((m : ℝ≥0∞))⁻¹ • W.restrict (Prod.fst ⁻¹' W_c)) q r₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ Q,
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B ∧
      HasEmbeddedPuncturedDecomposition W Q := by
  let _ : W.Regular := h.2.1
  have hW : IsWeakStaticSurfaceShrinker W := h.2.2.1
  have hg : HasSurfaceTangentGraph W A θ τ := h.2.2.2.2.1
  have hInt : HasIntegralPlaneTangents W θ := h.2.2.2.2.2.2.1
  have hsupp_eq : (surfaceVarifoldMass W).support = (ν (-1)).support := by
    rw [h.2.2.2.1]
  filter_upwards [h.embedded_regular_locus_smooth hdim hsel hInj] with ε ⟨Q, hQ, hreg_all⟩
  refine ⟨Q, hQ, ?_⟩
  refine hasEmbeddedPuncturedDecomposition_of_component_ends hdim hW hg
    (fun p hp ↦ (hreg_all p hp).2) (fun q hq ↦ ?_)
  have hq_supp_ν : q ∈ (ν (-1)).support := hQ.2.2.1 hq
  have hq_supp : q ∈ (surfaceVarifoldMass W).support := hsupp_eq.symm ▸ hq_supp_ν
  have hq_zero : surfaceVarifoldMass W {q} = 0 := surfaceVarifoldMass_singleton_eq_zero hg q
  obtain ⟨r₁, hr₁_pos, hr₁_le, hiso, hcond, _⟩ :=
    exists_isolating_radius_of_concentrationSet hQ hq zero_lt_one
  have hr₁_cond2 : (‖q‖ + r₁) * r₁ < 2 := by nlinarith
  have hReg_punct : ∀ p ∈ (surfaceVarifoldMass W).support ∩ (ball q r₁ \ {q}),
      IsMultiplicitySmoothEmbeddedShrinkerAt W θ p := fun p ⟨hpW, hpb, hpq⟩ ↦
    (hreg_all p ⟨hpW, fun hpQ ↦ hpq (hiso ⟨ball_subset_ball (by linarith) hpb, hpQ⟩)⟩).1
  obtain ⟨r₀, s, A_comp, W_sep, m, hr₀_pos, hr₀_lt, hs, hWspec, hSuppW, hApp, hm_const,
    hWdisj, hcover⟩ :=
    exists_finite_approaching_components_of_integral hdim hr₁_pos hr₁_le hr₁_cond2
      hW hInt hReg_punct hq_supp hq_zero
  let V_comp : Fin s → Measure (SurfaceVarifoldPoint E) :=
    fun i ↦ ((m i : ℝ≥0∞))⁻¹ • W.restrict (Prod.fst ⁻¹' W_sep i)
  have hrel (i : Fin s) :
      closure ((surfaceVarifoldMass W).support ∩ W_sep i) ∩ ball q r₀ ⊆
        ((surfaceVarifoldMass W).support ∩ W_sep i) ∪ {q} :=
    rel_closed_of_separated_cover hWspec hSuppW hWdisj hcover i
  have hq_null : (μHE[2] : Measure E) {q} = 0 := by
    let b : OrthonormalBasis (Fin 3) ℝ E := stdOrthonormalBasis ℝ E |>.reindex (finCongr hdim)
    let L : Submodule ℝ E := Submodule.span ℝ {b 0, b 1}
    have hL : Module.finrank ℝ L = 2 := by
      have horth : Orthonormal ℝ (b ∘ (![0, 1] : Fin 2 → Fin 3)) :=
        b.orthonormal.comp ![0, 1] (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
      have hsp : Submodule.span ℝ (range (b ∘ (![0, 1] : Fin 2 → Fin 3))) = L := by
        congr 1; ext v; simp [eq_comm]
      rw [← hsp, finrank_span_eq_card horth.linearIndependent]; simp
    have hν_orth : b 2 ∈ Lᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by
        rw [inner_add_left, hx, hy, add_zero]) (fun c x _ hx ↦ by
        rw [real_inner_smul_left, hx, mul_zero]) hv
      rintro _ (rfl | rfl)
      · exact b.orthonormal.2 (by decide : (0 : Fin 3) ≠ 2)
      · exact b.orthonormal.2 (by decide : (1 : Fin 3) ≠ 2)
    have hle : ∀ r : ℝ, 0 < r → (μHE[2] : Measure E) {q} ≤ ENNReal.ofReal (Real.pi * r ^ 2) := by
      intro r hr
      have hsub : ({q} : Set E) ⊆ (fun x : L ↦ q + (x : E) + (0 : ℝ) • b 2) '' ball (0 : L) r := by
        intro x hx; rw [mem_singleton_iff.mp hx]; exact ⟨0, mem_ball_self hr, by simp⟩
      have hlip : LipschitzOnWith (Real.toNNReal 0) (fun _ : L ↦ (0 : ℝ)) (ball (0 : L) r) :=
        LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp
      refine (measure_mono hsub).trans ((euclideanHausdorffArea_graph_image_le L hL hν_orth
        (b.orthonormal.1 2) q hr.le le_rfl subset_rfl hlip).trans_eq ?_)
      ring_nf
    have hlim : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (Real.pi * r ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ ↦ Real.pi * r ^ 2) := by fun_prop
      have ht0 : Tendsto (fun r : ℝ ↦ Real.pi * r ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have ht' : Tendsto (fun r : ℝ ↦ Real.pi * r ^ 2) (𝓝 0) (𝓝 0) := by
          simpa using hc.tendsto 0
        exact ht'.mono_left nhdsWithin_le_nhds
      have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp ht0
      rw [ENNReal.ofReal_zero] at hcomp
      exact hcomp
    exact le_antisymm (ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with r hr; exact hle r hr)) bot_le
  refine ⟨r₀, s, A_comp, W_sep, V_comp, hs,
    fun x ⟨hxb, hxQ⟩ ↦ hiso ⟨ball_subset_ball (by linarith) hxb, hxQ⟩,
    hcover, hWdisj,
    fun i x hx ↦ ((hSuppW i).symm ▸ hx).2,
    fun i ↦ by
      rw [← hSuppW i]
      exact support_componentVarifold_inter_punctured (hm_const i).1 (hWspec i).1 (hWspec i).2
        (hrel i),
    fun i ↦ ?_⟩
  have hθm : ∀ z ∈ (surfaceVarifoldMass W).support ∩ W_sep i, θ z = (m i : ℝ) :=
    fun z hz ↦ (hm_const i).2 z (hSuppW i ▸ hz)
  have hq_cl : q ∈ closure ((surfaceVarifoldMass W).support ∩ W_sep i) := by
    rw [hSuppW i]; exact (hApp i).2
  exact hasEmbeddedAnnularEndAt_of_single_graph_annuli hW hg hInt hr₀_pos (hm_const i).1
    (hWspec i).1 (hWspec i).2 hθm (hrel i) hq_cl hq_null
    (hSingle q hq_supp_ν r₀ (W_sep i) (m i) hr₀_pos (hm_const i).1 (hWspec i).1 (hWspec i).2
      hθm (hrel i) hq_cl)

/-- **Global negative-time smoothness from `HasSingleGraphAnnuli`**: packages
`hasEmbeddedPuncturedDecomposition_of_single_graph_annuli` with
`HasEmbeddedPuncturedDecomposition.smooth_everywhere`. -/
public theorem smooth_everywhere_of_single_graph_annuli
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    {F : ℝ × M → E} {σ : ℝ → Measure M} {μ : ℝ → Measure E} {y : E} {T : ℝ}
    {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E} {ν : ℝ → Measure E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}
    {d C : ℝ} {B : ℝ → ℝ}
    (hdim : Module.finrank ℝ E = 3)
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F σ y T k t S W (ν (-1)) Λ C B)
    (hInj : ∀ j, Injective (S j).position)
    (hSingle : ∀ q ∈ (ν (-1)).support,
      ∀ (r₀ : ℝ) (W_c : Set E) (m : ℕ),
        0 < r₀ → 0 < m → IsOpen W_c → W_c ⊆ ball q r₀ \ {q} →
        (∀ z ∈ (surfaceVarifoldMass W).support ∩ W_c, θ z = (m : ℝ)) →
        (closure ((surfaceVarifoldMass W).support ∩ W_c) ∩ ball q r₀ ⊆
          ((surfaceVarifoldMass W).support ∩ W_c) ∪ {q}) →
        q ∈ closure ((surfaceVarifoldMass W).support ∩ W_c) →
        HasSingleGraphAnnuli (((m : ℝ≥0∞))⁻¹ • W.restrict (Prod.fst ⁻¹' W_c)) q r₀) :
    ∀ p ∈ (surfaceVarifoldMass W).support, IsSmoothEmbeddedShrinkerAt W p := by
  let _ : W.Regular := h.2.1
  have hg : HasSurfaceTangentGraph W A θ τ := h.2.2.2.2.1
  obtain ⟨_, _, _, hdec⟩ :=
    (hasEmbeddedPuncturedDecomposition_of_single_graph_annuli hdim h hsel hInj hSingle).exists
  exact hdec.smooth_everywhere hg

end SingleGraphDecompositionBridge

end LeanGeometry.Ilmanen1995
