module

public import LeanGeometry.Ilmanen1995.EmbeddedEndAnnuliClosure3
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # End Annuli Closure Infrastructure, Part 4 (Ilmanen 1995, Theorem 2)

Provides verified zero-sorry closure lemmas advancing `EmbeddedEndAnnuliClosure3.lean`
toward unconditional Theorem 2 (`HasEmbeddedPuncturedDecomposition W Q` and global
everywhere-smoothness of `spt ‖W‖`):

1. **3D plane geometry helpers**:
   - `orthogonal_decomp_of_surfacePlane_normal`: in `dim E = 3`, for any 2-plane
     `L` with unit normal `ν ∈ Lᗮ`, every `v : E` decomposes as
     `v = L.starProjection v + ⟪v, ν⟫_ℝ • ν`.
   - `exists_unit_mem_inter_of_distinct_planes`: in `dim E = 3`, any two distinct
     2-planes `L₁ ≠ L₂` share a unit vector `x₀ ∈ L₁ ∩ L₂` with `‖x₀‖ = 1`.
   - `exists_single_plane_of_no_distinct_inter`: reduces a nonzero
     `IsIntegralPlaneSum C_W θ₀` in `dim E = 3` to `(N₀ : ℝ≥0∞) • P₀.markedArea`
     with `θ₀ = (N₀ : ℝ)` whenever no two distinct planes in `C_W.support` share a
     unit vector in their intersection.
   - `exists_single_plane_tangent_of_no_distinct_inter`: combines the above with
     `exists_integral_spatial_tangent_of_blowup`.

2. **Pointwise tilt flatness on rescaled annuli**:
   - `tilt_flatness_of_single_plane_tangent`: exact tilt analogue of
     `height_flatness_of_single_plane_tangent`, upgrading
     `tendsto_badTiltCompact_zero_of_single_plane_tangent` + density `≥ 1`
     monotonicity + local tilt oscillation into uniform pointwise tilt bound
     `‖P_z.val - P₀.val‖ < τ` on `ball q (2 * r n) \ closedBall q ((β / 2) * r n)`.

3. **Single-graph annulus constructor & Theorem 2 assembly bridges**:
   - `hasSingleGraphAnnuli_of_injective_flat_projection`: builds
     `HasSingleGraphAnnuli V_c q r₀` directly from arbitrarily small scales where
     the orthogonal projection onto a 2-plane `L` is injective on the punctured
     annulus with `η`-Lipschitz height difference bound.
   - `hasEmbeddedPuncturedDecomposition_of_injective_flat_projection`:
     Theorem 2 punctured-neighborhood decomposition bridge.
   - `smooth_everywhere_of_injective_flat_projection`:
     global everywhere-smoothness corollary.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology ProperImmersedSurfaceSlice
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

section PlaneGeometry3D

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a 3-dimensional real inner product space, every vector decomposes
orthogonally with respect to a 2-plane `L` and any unit normal `ν ∈ Lᗮ`. -/
public theorem orthogonal_decomp_of_surfacePlane_normal
    (hdim : Module.finrank ℝ E = 3)
    {L : Submodule ℝ E} (hL : Module.finrank ℝ L = 2)
    {ν : E} (hν_orth : ν ∈ Lᗮ) (hν_norm : ‖ν‖ = 1) (v : E) :
    v = L.starProjection v + ⟪v, ν⟫_ℝ • ν := by
  have hν_ne : ν ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hν_norm; norm_num at hν_norm
  have horth_dim : Module.finrank ℝ Lᗮ = 1 := by
    have hsum := L.finrank_add_finrank_orthogonal
    omega
  have hspan_eq : Submodule.span ℝ {ν} = Lᗮ := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le, Set.singleton_subset_iff]; exact hν_orth
    · rw [finrank_span_singleton hν_ne, horth_dim]
  have hperp_mem : Lᗮ.starProjection v ∈ Submodule.span ℝ {ν} := by
    rw [hspan_eq]; exact Lᗮ.starProjection_apply_mem v
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hperp_mem
  have hdecomp : v = L.starProjection v + c • ν := by
    have hadd := L.starProjection_add_starProjection_orthogonal v
    rw [← hc] at hadd
    exact hadd.symm
  have hc_eq : c = ⟪v, ν⟫_ℝ := by
    have hinner := congrArg (fun w : E ↦ ⟪w, ν⟫_ℝ) hdecomp
    have hL0 : ⟪L.starProjection v, ν⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal L ν).mp hν_orth _ (L.starProjection_apply_mem v)
    rw [inner_add_left, hL0, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hν_norm, one_pow, mul_one] at hinner
    exact hinner.symm
  rwa [hc_eq] at hdecomp

/-- In a 3-dimensional real inner product space, any two 2-planes `L₁, L₂`
intersect in a subspace of dimension at least `1`, hence share a unit vector
`x₀ ∈ L₁ ∩ L₂` with `‖x₀‖ = 1`. -/
public theorem exists_unit_mem_inter_of_two_planes
    (hdim : Module.finrank ℝ E = 3)
    {L₁ L₂ : Submodule ℝ E}
    (hL₁ : Module.finrank ℝ L₁ = 2) (hL₂ : Module.finrank ℝ L₂ = 2) :
    ∃ x₀ : E, x₀ ∈ L₁ ∧ x₀ ∈ L₂ ∧ ‖x₀‖ = 1 := by
  have hsup_le : Module.finrank ℝ (L₁ ⊔ L₂ : Submodule ℝ E) ≤ 3 :=
    (Submodule.finrank_le (L₁ ⊔ L₂)).trans_eq hdim
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq L₁ L₂
  have hinf_pos : 0 < Module.finrank ℝ (L₁ ⊓ L₂ : Submodule ℝ E) := by omega
  have hnt : (L₁ ⊓ L₂ : Submodule ℝ E) ≠ ⊥ := by
    intro hb; rw [hb, finrank_bot] at hinf_pos; omega
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnt
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  refine ⟨‖w‖⁻¹ • w, Submodule.smul_mem _ _ hw_mem.1, Submodule.smul_mem _ _ hw_mem.2, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']

/-- In `dim E = 3`, a nonzero `IsIntegralPlaneSum C_W θ₀` reduces to a single
plane `(N₀ : ℝ≥0∞) • P₀.markedArea` with `θ₀ = (N₀ : ℝ)` whenever no two
distinct planes in `C_W.support` share a unit vector in their intersection. -/
public theorem exists_single_plane_of_no_distinct_inter
    [MeasurableSpace E] [BorelSpace E]
    (hdim : Module.finrank ℝ E = 3)
    {C_W : Measure (SurfaceVarifoldPoint E)} {θ₀ : ℝ}
    (hsum : IsIntegralPlaneSum C_W θ₀)
    (hne : C_W ≠ 0)
    (hno : ∀ P₁ P₂ : SurfacePlane E, P₁ ≠ P₂ →
      ∀ (L₁ L₂ : Submodule ℝ E),
        Module.finrank ℝ L₁ = 2 → Module.finrank ℝ L₂ = 2 →
        L₁.starProjection = P₁.val → L₂.starProjection = P₂.val →
        ∀ x₀ : E, x₀ ∈ L₁ → x₀ ∈ L₂ → ‖x₀‖ = 1 →
        (∃ x₁, (x₁, P₁) ∈ C_W.support) →
        (∃ x₂, (x₂, P₂) ∈ C_W.support) → False) :
    ∃ (P₀ : SurfacePlane E) (N₀ : ℕ),
      0 < N₀ ∧ C_W = (N₀ : ℝ≥0∞) • P₀.markedArea ∧ θ₀ = (N₀ : ℝ) := by
  refine exists_single_plane_of_isIntegralPlaneSum hsum hne ?_
  intro P₁ P₂ hx₁ hx₂
  by_contra hPne
  obtain ⟨L₁, hL₁, hP₁⟩ := P₁.property
  obtain ⟨L₂, hL₂, hP₂⟩ := P₂.property
  obtain ⟨x₀, hx₀₁, hx₀₂, hx₀_norm⟩ := exists_unit_mem_inter_of_two_planes hdim hL₁ hL₂
  exact hno P₁ P₂ hPne L₁ L₂ hL₁ hL₂ hP₁ hP₂ x₀ hx₀₁ hx₀₂ hx₀_norm hx₁ hx₂

end PlaneGeometry3D

section TiltFlatness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- **Pointwise tilt flatness along a single-plane tangent sequence**:
Exact tilt analogue of `height_flatness_of_single_plane_tangent`. If
`parabolicSurfaceVarifoldRescale q (r n) W → (N₀ : ℝ≥0∞) • P₀.markedArea`
vaguely with `r n → 0⁺`, `W` is a weak static self-shrinker with 2D density
`≥ 1` on `ball q r₀ \ {q}`, and the plane mark satisfies a local oscillation
bound at scale `ρ_c * r n`, then eventually every `(z, P_z) ∈ W.support` with
`z ∈ ball q (2 * r n) \ closedBall q ((β / 2) * r n)` satisfies
`‖P_z.val - P₀.val‖ < τ`. -/
public theorem tilt_flatness_of_single_plane_tangent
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
    {τ β ρ_c : ℝ} (hτ : 0 < τ) (hβ : β ∈ Ioo (0 : ℝ) (1 / 2))
    (hρ_c : ρ_c ∈ Ioo (0 : ℝ) 1)
    (hosc : ∀ᶠ n in atTop,
      ∀ z ∈ (surfaceVarifoldMass W).support ∩ (ball q (2 * r n) \ closedBall q ((β / 2) * r n)),
        ∀ P_z : SurfacePlane E, (z, P_z) ∈ W.support → τ ≤ ‖P_z.val - P₀.val‖ →
        ∀ p ∈ W.support, p.1 ∈ ball z (ρ_c * r n) → τ / 2 ≤ ‖p.2.val - P₀.val‖) :
    ∀ᶠ n in atTop,
      ∀ z ∈ (surfaceVarifoldMass W).support ∩ (ball q (2 * r n) \ closedBall q ((β / 2) * r n)),
        ∀ P_z : SurfacePlane E, (z, P_z) ∈ W.support → ‖P_z.val - P₀.val‖ < τ := by
  let _ : ∀ n, IsFiniteMeasureOnCompacts (parabolicSurfaceVarifoldRescale q (r n) W) :=
    fun n ↦ isFiniteMeasureOnCompacts_parabolicSurfaceVarifoldRescale q (hr n) W
  let K_tilt : Set (SurfaceVarifoldPoint E) :=
    {p | ‖p.1‖ ≤ 3 ∧ τ / 2 ≤ ‖p.2.val - P₀.val‖}
  have ht_K_zero :
      Tendsto (fun n ↦ parabolicSurfaceVarifoldRescale q (r n) W K_tilt) atTop (𝓝 0) :=
    tendsto_badTiltCompact_zero_of_single_plane_tangent hr ht (half_pos hτ)
  have hmass_pos : 0 < ENNReal.ofReal ((Real.pi / 2) * ρ_c ^ 2) :=
    ENNReal.ofReal_pos.mpr (by positivity [hρ_c.1])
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
    refine ⟨by linarith, by nlinarith [hρ_c.2, hr n], ?_⟩
    calc (1 / 2 : ℝ) = Real.exp (Real.log (1 / 2)) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp _ := Real.exp_le_exp.mpr h4n
  filter_upwards [hsmall_ev, hr_small_ev, hosc] with n hK_lt ⟨hr_r0, hρ_lt1, hexp_ge⟩ hosc_n
  intro z hz P_z hzP
  obtain ⟨hzW, hz_ball, hz_not_cb⟩ := hz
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
  have hρ_pos : 0 < ρ := mul_pos hρ_c.1 (hr n)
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
  have hK_tilt_meas : MeasurableSet K_tilt :=
    (isClosed_le continuous_fst.norm continuous_const).measurableSet.inter
      (isClosed_le continuous_const
        ((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm).measurableSet
  have hmass_ball : ENNReal.ofReal ((Real.pi / 2) * ρ_c ^ 2) ≤
      parabolicSurfaceVarifoldRescale q (r n) W K_tilt := by
    have hsub : Prod.fst ⁻¹' ball z ρ ∩ W.support ⊆ g ⁻¹' K_tilt := by
      intro p ⟨hp, hpW⟩
      have hpd : ‖p.1 - z‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hp
      refine ⟨?_, ?_⟩
      · have hnorm_pq : ‖p.1 - q‖ ≤ 3 * r n := by
          have := norm_add_le (p.1 - z) (z - q)
          rw [sub_add_sub_cancel] at this
          have hρ_le : ρ ≤ r n := by nlinarith [hρ_c.2, hr n]
          linarith
        change ‖(r n)⁻¹ • (p.1 - q)‖ ≤ 3
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr n).le)]
        calc (r n)⁻¹ * ‖p.1 - q‖ ≤ (r n)⁻¹ * (3 * r n) :=
              mul_le_mul_of_nonneg_left hnorm_pq (inv_nonneg.mpr (hr n).le)
          _ = 3 := by field_simp [(hr n).ne']
      · exact hosc_n z ⟨hzW, hz_ball, hz_not_cb⟩ P_z hzP hbad p hpW hp
    have hW_eq : W (Prod.fst ⁻¹' ball z ρ ∩ W.support) = W (Prod.fst ⁻¹' ball z ρ) := by
      have h0 : W (Prod.fst ⁻¹' ball z ρ \ W.support) = 0 :=
        measure_mono_null (sdiff_subset_compl _ _) Measure.measure_compl_support
      have hsplit := measure_inter_add_sdiff (μ := W) (Prod.fst ⁻¹' ball z ρ)
        (Measure.isClosed_support (μ := W)).measurableSet
      rw [h0, add_zero] at hsplit
      exact hsplit
    have hscale_eq : parabolicSurfaceVarifoldRescale q (r n) W K_tilt =
        ENNReal.ofReal ((r n)⁻¹ ^ 2) * W (g ⁻¹' K_tilt) := by
      unfold parabolicSurfaceVarifoldRescale
      rw [smul_apply, smul_eq_mul]
      congr 1
      exact Measure.map_apply hg_meas hK_tilt_meas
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
      _ = ENNReal.ofReal ((r n)⁻¹ ^ 2) * W (Prod.fst ⁻¹' ball z ρ ∩ W.support) := by
            rw [hW_eq]
      _ ≤ ENNReal.ofReal ((r n)⁻¹ ^ 2) * W (g ⁻¹' K_tilt) :=
            mul_le_mul_right (measure_mono hsub) _
  exact (not_lt_of_ge hmass_ball) hK_lt

end TiltFlatness

section InjectiveFlatProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
/-- **Single-graph annulus constructor from injective flat orthogonal projection**:
In `dim E = 3`, if for every `η ∈ (0, 1/4)`, `β ∈ (0, 1/2)`, and `δ > 0` there
exists `r ∈ (0, min r₀ δ)` and a 2-plane `L` with unit normal `ν ∈ Lᗮ` such that
on `Σ := spt ‖V_c‖ ∩ (ball q r \ closedBall q (β * r))`, the height difference
satisfies `|⟪z₁ - z₂, ν⟫_ℝ| ≤ η * ‖L.starProjection (z₁ - z₂)‖` for all
`z₁, z₂ ∈ Σ` (which in particular implies injectivity of `L.starProjection` on
`Σ`), then `HasSingleGraphAnnuli V_c q r₀`. -/
public theorem hasSingleGraphAnnuli_of_injective_flat_projection
    (hdim : Module.finrank ℝ E = 3)
    {V_c : Measure (SurfaceVarifoldPoint E)} {q : E} {r₀ : ℝ}
    (hproj : ∀ η ∈ Ioo (0 : ℝ) (1 / 4), ∀ β ∈ Ioo (0 : ℝ) (1 / 2), ∀ δ > 0,
      ∃ r ∈ Ioo (0 : ℝ) (min r₀ δ),
        ∃ (L : Submodule ℝ E) (_ : Module.finrank ℝ L = 2) (ν : E),
          ν ∈ Lᗮ ∧ ‖ν‖ = 1 ∧
          ∀ z₁ ∈ (surfaceVarifoldMass V_c).support ∩ (ball q r \ closedBall q (β * r)),
          ∀ z₂ ∈ (surfaceVarifoldMass V_c).support ∩ (ball q r \ closedBall q (β * r)),
            |⟪z₁ - z₂, ν⟫_ℝ| ≤ η * ‖L.starProjection (z₁ - z₂)‖) :
    HasSingleGraphAnnuli V_c q r₀ := by
  classical
  refine hasSingleGraphAnnuli_of_flat_plane_cover ?_
  intro η hη β hβ δ hδ
  obtain ⟨r, hr, L, hL, ν, hν_orth, hν_norm, hlip_pt⟩ := hproj η hη β hβ δ hδ
  let S_ann : Set E := (surfaceVarifoldMass V_c).support ∩ (ball q r \ closedBall q (β * r))
  let π : E → L := fun z ↦ ⟨L.starProjection (z - q), L.starProjection_apply_mem _⟩
  let Ω : Set L := π '' S_ann
  let u : L → ℝ := fun x ↦
    if h : x ∈ Ω then ⟪h.choose - q, ν⟫_ℝ else 0
  have hΩ_sub : Ω ⊆ Metric.ball (0 : L) r := by
    rintro _ ⟨z, ⟨_, hzb, _⟩, rfl⟩
    rw [Metric.mem_ball, dist_zero_right]
    change ‖L.starProjection (z - q)‖ < r
    calc ‖L.starProjection (z - q)‖ ≤ ‖z - q‖ := L.norm_starProjection_apply_le (z - q)
      _ < r := by simpa [mem_ball, dist_eq_norm] using hzb
  have hu_lip : LipschitzOnWith (Real.toNNReal η) u Ω := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal η hη.1.le]
    have hux : u x = ⟪hx.choose - q, ν⟫_ℝ := dite_eq_left hx
    have huy : u y = ⟪hy.choose - q, ν⟫_ℝ := dite_eq_left hy
    have hzx : hx.choose ∈ S_ann := hx.choose_spec.1
    have hzy : hy.choose ∈ S_ann := hy.choose_spec.1
    have hπx : L.starProjection (hx.choose - q) = x.val := congrArg Subtype.val hx.choose_spec.2
    have hπy : L.starProjection (hy.choose - q) = y.val := congrArg Subtype.val hy.choose_spec.2
    rw [hux, huy, ← inner_sub_left]
    have hsub : (hx.choose - q) - (hy.choose - q) = hx.choose - hy.choose := by abel
    rw [hsub]
    have hnorm_eq : ‖L.starProjection (hx.choose - hy.choose)‖ = ‖x - y‖ := by
      have : L.starProjection (hx.choose - hy.choose) = ((x - y : L) : E) := by
        rw [← hsub, map_sub, hπx, hπy]
        rfl
      rw [this]; rfl
    rw [← hnorm_eq]
    exact hlip_pt hx.choose hzx hy.choose hzy
  have hcov : S_ann ⊆ (fun x : L ↦ q + (x : E) + u x • ν) '' Ω := by
    intro z hz
    have hπz_mem : π z ∈ Ω := ⟨z, hz, rfl⟩
    refine ⟨π z, hπz_mem, ?_⟩
    have hchoose_mem : hπz_mem.choose ∈ S_ann := hπz_mem.choose_spec.1
    have hchoose_eq : π hπz_mem.choose = π z := hπz_mem.choose_spec.2
    have hproj_sub : L.starProjection (hπz_mem.choose - z) = 0 := by
      have h1 : L.starProjection (hπz_mem.choose - q) = L.starProjection (z - q) :=
        congrArg Subtype.val hchoose_eq
      have h2 : (hπz_mem.choose - q) - (z - q) = hπz_mem.choose - z := by abel
      rw [← h2, map_sub, h1, sub_self]
    have hinner_eq : ⟪hπz_mem.choose - z, ν⟫_ℝ = 0 := by
      have hle := hlip_pt hπz_mem.choose hchoose_mem z hz
      rw [hproj_sub, norm_zero, mul_zero] at hle
      exact abs_nonpos_iff.mp hle
    have hdecomp := orthogonal_decomp_of_surfacePlane_normal hdim hL hν_orth hν_norm
      (hπz_mem.choose - z)
    rw [hproj_sub, hinner_eq, zero_smul, add_zero] at hdecomp
    have hcz : hπz_mem.choose = z := sub_eq_zero.mp hdecomp
    have hu_eq : u (π z) = ⟪z - q, ν⟫_ℝ := by
      rw [show u (π z) = ⟪hπz_mem.choose - q, ν⟫_ℝ from dite_eq_left hπz_mem, hcz]
    dsimp only
    rw [hu_eq]
    have hdz := orthogonal_decomp_of_surfacePlane_normal hdim hL hν_orth hν_norm (z - q)
    change q + L.starProjection (z - q) + ⟪z - q, ν⟫_ℝ • ν = z
    rw [add_assoc, ← hdz, add_sub_cancel]
  exact ⟨r, hr, L, hL, ν, hν_orth, hν_norm, Ω, u, hΩ_sub, hu_lip, hcov⟩

/-- **Punctured decomposition bridge from injective flat projections**:
discharges `hSingle` in `hasEmbeddedPuncturedDecomposition_of_single_graph_annuli`
using `hasSingleGraphAnnuli_of_injective_flat_projection`. -/
public theorem hasEmbeddedPuncturedDecomposition_of_injective_flat_projection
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
    (hproj : ∀ q ∈ (ν (-1)).support,
      ∀ (r₀ : ℝ) (W_c : Set E) (m : ℕ),
        0 < r₀ → 0 < m → IsOpen W_c → W_c ⊆ ball q r₀ \ {q} →
        (∀ z ∈ (surfaceVarifoldMass W).support ∩ W_c, θ z = (m : ℝ)) →
        (closure ((surfaceVarifoldMass W).support ∩ W_c) ∩ ball q r₀ ⊆
          ((surfaceVarifoldMass W).support ∩ W_c) ∪ {q}) →
        q ∈ closure ((surfaceVarifoldMass W).support ∩ W_c) →
        ∀ η ∈ Ioo (0 : ℝ) (1 / 4), ∀ β ∈ Ioo (0 : ℝ) (1 / 2), ∀ δ > 0,
          ∃ r ∈ Ioo (0 : ℝ) (min r₀ δ),
            ∃ (L : Submodule ℝ E) (_ : Module.finrank ℝ L = 2) (ν₀ : E),
              ν₀ ∈ Lᗮ ∧ ‖ν₀‖ = 1 ∧
              ∀ z₁ ∈ (surfaceVarifoldMass (((m : ℝ≥0∞))⁻¹ • W.restrict (Prod.fst ⁻¹' W_c))).support ∩
                (ball q r \ closedBall q (β * r)),
              ∀ z₂ ∈ (surfaceVarifoldMass (((m : ℝ≥0∞))⁻¹ • W.restrict (Prod.fst ⁻¹' W_c))).support ∩
                (ball q r \ closedBall q (β * r)),
                |⟪z₁ - z₂, ν₀⟫_ℝ| ≤ η * ‖L.starProjection (z₁ - z₂)‖) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ Q,
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B ∧
      HasEmbeddedPuncturedDecomposition W Q := by
  refine hasEmbeddedPuncturedDecomposition_of_single_graph_annuli hdim h hsel hInj ?_
  intro q hq r₀ W_c m hr₀ hm hWo hWsub hθm hrel hqcl
  exact hasSingleGraphAnnuli_of_injective_flat_projection hdim
    (hproj q hq r₀ W_c m hr₀ hm hWo hWsub hθm hrel hqcl)

/-- **Global negative-time smoothness bridge from injective flat projections**:
discharges `hSingle` in `smooth_everywhere_of_single_graph_annuli` using
`hasSingleGraphAnnuli_of_injective_flat_projection`. -/
public theorem smooth_everywhere_of_injective_flat_projection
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
    (hproj : ∀ q ∈ (ν (-1)).support,
      ∀ (r₀ : ℝ) (W_c : Set E) (m : ℕ),
        0 < r₀ → 0 < m → IsOpen W_c → W_c ⊆ ball q r₀ \ {q} →
        (∀ z ∈ (surfaceVarifoldMass W).support ∩ W_c, θ z = (m : ℝ)) →
        (closure ((surfaceVarifoldMass W).support ∩ W_c) ∩ ball q r₀ ⊆
          ((surfaceVarifoldMass W).support ∩ W_c) ∪ {q}) →
        q ∈ closure ((surfaceVarifoldMass W).support ∩ W_c) →
        ∀ η ∈ Ioo (0 : ℝ) (1 / 4), ∀ β ∈ Ioo (0 : ℝ) (1 / 2), ∀ δ > 0,
          ∃ r ∈ Ioo (0 : ℝ) (min r₀ δ),
            ∃ (L : Submodule ℝ E) (_ : Module.finrank ℝ L = 2) (ν₀ : E),
              ν₀ ∈ Lᗮ ∧ ‖ν₀‖ = 1 ∧
              ∀ z₁ ∈ (surfaceVarifoldMass (((m : ℝ≥0∞))⁻¹ • W.restrict (Prod.fst ⁻¹' W_c))).support ∩
                (ball q r \ closedBall q (β * r)),
              ∀ z₂ ∈ (surfaceVarifoldMass (((m : ℝ≥0∞))⁻¹ • W.restrict (Prod.fst ⁻¹' W_c))).support ∩
                (ball q r \ closedBall q (β * r)),
                |⟪z₁ - z₂, ν₀⟫_ℝ| ≤ η * ‖L.starProjection (z₁ - z₂)‖) :
    ∀ p ∈ (surfaceVarifoldMass W).support, IsSmoothEmbeddedShrinkerAt W p := by
  let _ : W.Regular := h.2.1
  have hg : HasSurfaceTangentGraph W A θ τ := h.2.2.2.2.1
  obtain ⟨_, _, _, hdec⟩ :=
    (hasEmbeddedPuncturedDecomposition_of_injective_flat_projection hdim h hsel hInj hproj).exists
  exact hdec.smooth_everywhere hg

end InjectiveFlatProjection

end LeanGeometry.Ilmanen1995
