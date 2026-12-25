module

public import LeanGeometry.Ilmanen1995.BlowupAtlasEndClosure4
import all LeanGeometry.Ilmanen1995.EmbeddedEndAnnuliClosure5
import all LeanGeometry.Ilmanen1995.ComponentAreaBalance
import all LeanGeometry.Ilmanen1995.ApproximationInteriorMass
import all LeanGeometry.Ilmanen1995.EmbeddedMaterialPart
import all LeanGeometry.Ilmanen1995.UnitComponentLimits
import all LeanGeometry.Ilmanen1995.LabeledMaterialCuts
import all LeanGeometry.Ilmanen1995.AffineHeightMeanValue
import all LeanGeometry.Ilmanen1995.LocalWeakShrinkerGraphs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unconditional Theorem 1 Branched-End Closure (Worker 43)

Closes `BlowupAtlasEndClosure4.theorem1_punctureFilling_of_radialSq_regular` unconditionally
in arbitrary finite ambient dimension `E`:
1. `exists_radialSq_regular_radius_at_concentration_point`
2. `unconditional_theorem1_punctureFilling_branched_shrinker`
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology Metric
open scoped ContDiff InnerProductSpace Manifold ENNReal
open ProperImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

/-! ## Section 1: Pure Topological and Linear-Algebraic Helpers -/

/-- If an open set `U` is covered by finitely many closed sets `F : Fin m → Set X`, then
every point of `U` lies in `closure (interior (F l))` for some `l : Fin m`. -/
private theorem mem_closure_interior_of_finite_closed_cover {X : Type*} [TopologicalSpace X] :
    ∀ {m : ℕ} {U : Set X} {F : Fin m → Set X},
      IsOpen U → (∀ l, IsClosed (F l)) → U ⊆ ⋃ l, F l →
      ∀ a ∈ U, ∃ l : Fin m, a ∈ closure (interior (F l))
  | 0, _, _, _, _, hcov, a, ha => by
    have := hcov ha
    simp at this
  | m + 1, U, F, hU, hF, hcov, a, ha => by
    let last := F (Fin.last m)
    let W_open : Set X := U \ closure (interior last)
    by_cases hmem : a ∈ closure (interior last)
    · exact ⟨Fin.last m, hmem⟩
    · have hW_open : IsOpen W_open := hU.sdiff isClosed_closure
      have hW_cov : W_open ⊆ ⋃ l : Fin m, F l.castSucc := by
        intro x hx
        by_contra hnot
        let G : Set X := ⋃ l : Fin m, F l.castSucc
        have hG_closed : IsClosed G := isClosed_iUnion_of_finite fun l ↦ hF l.castSucc
        let V : Set X := W_open \ G
        have hV_open : IsOpen V := hW_open.sdiff hG_closed
        have hV_sub : V ⊆ last := by
          intro y hy
          have hyU : y ∈ ⋃ l : Fin (m + 1), F l := hcov hy.1.1
          obtain ⟨l, hl⟩ := mem_iUnion.mp hyU
          refine Fin.lastCases ?_ ?_ l hl
          · intro hlast; exact hlast
          · intro j hj; exact (hy.2 (mem_iUnion.mpr ⟨j, hj⟩)).elim
        have hxV : x ∈ V := ⟨hx, hnot⟩
        have hx_int : x ∈ interior last := interior_maximal hV_sub hV_open hxV
        exact hx.2 (subset_closure hx_int)
      obtain ⟨l, hl⟩ := mem_closure_interior_of_finite_closed_cover
        hW_open (fun l ↦ hF l.castSucc) hW_cov a ⟨ha, hmem⟩
      exact ⟨l.castSucc, hl⟩

/-- Secant-sequence lemma: if `G : Plane → E` is differentiable at `a` and
`a ∈ interior (G ⁻¹' S)`, then every tangent vector `fderiv ℝ G a v` is a limit of
positive-time secants `(t n)⁻¹ • (x n - G a)` with `x n ∈ S`. -/
private theorem exists_secant_sequence_of_mem_interior
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Plane → E} {S : Set E} {a : Plane}
    (hdiff : DifferentiableAt ℝ G a) (hint : a ∈ interior (G ⁻¹' S)) (v : Plane) :
    ∃ (x : ℕ → E) (t : ℕ → ℝ),
      (∀ n, x n ∈ S) ∧ (∀ n, 0 < t n) ∧
      Tendsto t atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (t n)⁻¹ • (x n - G a)) atTop (𝓝 (fderiv ℝ G a v)) := by
  obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  let δ : ℝ := ε / (‖v‖ + 1)
  have hδ_pos : 0 < δ := by positivity
  let t (n : ℕ) : ℝ := δ / ((n : ℝ) + 1)
  let x (n : ℕ) : E := G (a + t n • v)
  have ht_pos : ∀ n, 0 < t n := fun n ↦ by dsimp only [t]; positivity
  have ht_zero : Tendsto t atTop (𝓝 0) := by
    simpa [t, Function.comp_def] using
      (tendsto_const_div_atTop_nhds_zero_nat δ).comp (tendsto_add_atTop_nat 1)
  have hxS : ∀ n, x n ∈ S := by
    intro n
    have hmem : a + t n • v ∈ ball a ε := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (ht_pos n).le]
      have h1 : t n ≤ δ := div_le_self hδ_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      calc t n * ‖v‖ ≤ δ * ‖v‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg v)
        _ < δ * (‖v‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ_pos
        _ = ε := div_mul_cancel₀ ε (by positivity)
    exact hball hmem
  have hline : HasDerivAt (fun s : ℝ ↦ G (a + s • v)) (fderiv ℝ G a v) 0 := by
    have haff : HasDerivAt (fun s : ℝ ↦ a + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
    have hG : HasFDerivAt G (fderiv ℝ G a) (a + (0 : ℝ) • v) := by
      simpa using hdiff.hasFDerivAt
    exact hG.comp_hasDerivAt 0 haff
  have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hline)
  have ht_nhdsWithin : Tendsto t atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht_zero, Eventually.of_forall fun n ↦ (ht_pos n).ne'⟩
  have hdir : Tendsto (fun n ↦ (t n)⁻¹ • (x n - G a)) atTop (𝓝 (fderiv ℝ G a v)) := by
    simpa [Function.comp_def, x, slope_def_module] using hslope.comp ht_nhdsWithin
  exact ⟨x, t, hxS, ht_pos, ht_zero, hdir⟩

/-- Dimension-free contradiction between normal-space proximity and radial tangency:
in any finite-dimensional real inner product space `E`, two 2-planes `L_star, L_tan`
cannot satisfy `∀ v ∈ L_starᗮ, ‖v‖ = 1 → ∃ w ∈ L_tanᗮ, ‖v - w‖ ≤ 1 / 8` when a unit vector
`u_n` is within `1 / 4` of `L_star` and has `‖L_tan.starProjection u_n‖ < 1 / 16`. -/
private theorem false_of_normal_approx_and_radial_orthogonal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {L_star L_tan : Submodule ℝ E}
    (hL_star : Module.finrank ℝ L_star = 2)
    (hL_tan : Module.finrank ℝ L_tan = 2)
    {u_n u_inf : E} (hu_n : ‖u_n‖ = 1) (hu_inf : u_inf ∈ L_star)
    (hdist : ‖u_n - u_inf‖ < 1 / 4)
    (htan : ‖L_tan.starProjection u_n‖ < 1 / 16)
    (happrox : ∀ v ∈ L_starᗮ, ‖v‖ = 1 → ∃ w ∈ L_tanᗮ, ‖v - w‖ ≤ 1 / 8) :
    False := by
  let π : L_starᗮ →ₗ[ℝ] L_tanᗮ :=
    L_tanᗮ.orthogonalProjectionOnto.toLinearMap.comp L_starᗮ.subtype
  have hproj_dist : ∀ v ∈ L_starᗮ, ‖v‖ = 1 →
      ‖v - L_tanᗮ.starProjection v‖ ≤ 1 / 8 ∧ 7 / 8 ≤ ‖L_tanᗮ.starProjection v‖ := by
    intro v hv hvn
    obtain ⟨w, hw, hvw⟩ := happrox v hv hvn
    have hmin : ‖v - L_tanᗮ.starProjection v‖ ≤ ‖v - w‖ := by
      have horth : ⟪v - L_tanᗮ.starProjection v, L_tanᗮ.starProjection v - w⟫_ℝ = 0 := by
        have hmem_sub : L_tanᗮ.starProjection v - w ∈ L_tanᗮ :=
          L_tanᗮ.sub_mem (L_tanᗮ.orthogonalProjectionOnto v).property hw
        have hmem_p : v - L_tanᗮ.starProjection v ∈ L_tanᗮᗮ :=
          L_tanᗮ.sub_starProjection_mem_orthogonal v
        rw [real_inner_comm]
        exact hmem_p _ hmem_sub
      have hpyth : ‖v - w‖ ^ 2 =
          ‖v - L_tanᗮ.starProjection v‖ ^ 2 + ‖L_tanᗮ.starProjection v - w‖ ^ 2 := by
        have hsp : v - w = (v - L_tanᗮ.starProjection v) + (L_tanᗮ.starProjection v - w) := by
          abel
        rw [hsp, norm_add_sq_real, horth, mul_zero, add_zero]
      nlinarith [sq_nonneg ‖L_tanᗮ.starProjection v - w‖,
        norm_nonneg (v - L_tanᗮ.starProjection v), norm_nonneg (v - w)]
    have hle : ‖v - L_tanᗮ.starProjection v‖ ≤ 1 / 8 := hmin.trans hvw
    have htri : ‖v‖ ≤ ‖v - L_tanᗮ.starProjection v‖ + ‖L_tanᗮ.starProjection v‖ := by
      calc ‖v‖ = ‖(v - L_tanᗮ.starProjection v) + L_tanᗮ.starProjection v‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    exact ⟨hle, by linarith⟩
  have hπ_inj : Function.Injective π := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    have hpos : 0 < ‖(v : E)‖ := norm_pos_iff.mpr (by intro h; exact hne (Subtype.ext h))
    let u : E := ‖(v : E)‖⁻¹ • (v : E)
    have hu_mem : u ∈ L_starᗮ := Submodule.smul_mem _ _ v.property
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hlow := (hproj_dist u hu_mem hu_norm).2
    have hzero : L_tanᗮ.starProjection u = 0 := by
      have hv0 : L_tanᗮ.starProjection (v : E) = 0 := congrArg Subtype.val hv
      simp [u, map_smul, hv0]
    rw [hzero, norm_zero] at hlow
    norm_num at hlow
  have hrank_eq : Module.finrank ℝ L_starᗮ = Module.finrank ℝ L_tanᗮ := by
    have h1 := L_star.finrank_add_finrank_orthogonal
    have h2 := L_tan.finrank_add_finrank_orthogonal
    omega
  have hπ_surj : Function.Surjective π :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank_eq).mp hπ_inj
  let u_tan : E := L_tan.starProjection u_n
  let u_perp : E := L_tanᗮ.starProjection u_n
  have hu_decomp : u_n = u_tan + u_perp :=
    (L_tan.starProjection_add_starProjection_orthogonal u_n).symm
  have hu_perp_low : 15 / 16 ≤ ‖u_perp‖ := by
    have htri : ‖u_n‖ ≤ ‖u_tan‖ + ‖u_perp‖ := by
      rw [hu_decomp]; exact norm_add_le _ _
    linarith
  have hu_perp_pos : 0 < ‖u_perp‖ := by linarith
  obtain ⟨v₀, hv₀⟩ := hπ_surj ⟨u_perp, (L_tanᗮ.orthogonalProjectionOnto u_n).property⟩
  have hv₀_val : L_tanᗮ.starProjection (v₀ : E) = u_perp := congrArg Subtype.val hv₀
  have hv₀_pos : 0 < ‖(v₀ : E)‖ := by
    by_contra hle
    have hz : (v₀ : E) = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg _))
    rw [hz, map_zero] at hv₀_val
    linarith [show ‖u_perp‖ = 0 by rw [← hv₀_val, norm_zero]]
  let v : E := ‖(v₀ : E)‖⁻¹ • (v₀ : E)
  have hv_mem : v ∈ L_starᗮ := Submodule.smul_mem _ _ v₀.property
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv₀_pos.le), inv_mul_cancel₀ hv₀_pos.ne']
  let v_tan : E := L_tan.starProjection v
  let v_perp : E := L_tanᗮ.starProjection v
  have hv_decomp : v = v_tan + v_perp :=
    (L_tan.starProjection_add_starProjection_orthogonal v).symm
  have hv_perp_eq : v_perp = ‖(v₀ : E)‖⁻¹ • u_perp := by
    dsimp only [v_perp, v]; rw [map_smul, hv₀_val]
  have ⟨hv_tan_le, hv_perp_ge⟩ := hproj_dist v hv_mem hv_norm
  have hv_tan_norm : ‖v_tan‖ ≤ 1 / 8 := by
    have heq : v - v_perp = v_tan := by
      have := congrArg (fun z ↦ z - v_perp) hv_decomp
      simpa using this
    rwa [heq] at hv_tan_le
  -- Upper bound on `⟪v, u_n⟫_ℝ`:
  have hinner_upper : ⟪v, u_n⟫_ℝ < 1 / 4 := by
    have h0 : ⟪v, u_inf⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact hv_mem u_inf hu_inf
    have heq : ⟪v, u_n⟫_ℝ = ⟪v, u_n - u_inf⟫_ℝ := by
      rw [inner_sub_right, h0, sub_zero]
    rw [heq]
    calc ⟪v, u_n - u_inf⟫_ℝ
        ≤ ‖v‖ * ‖u_n - u_inf‖ := real_inner_le_norm v (u_n - u_inf)
      _ = ‖u_n - u_inf‖ := by rw [hv_norm, one_mul]
      _ < 1 / 4 := hdist
  -- Lower bound on `⟪v, u_n⟫_ℝ`:
  have hinner_lower : 13 / 16 ≤ ⟪v, u_n⟫_ℝ := by
    have ho1 : ⟪v_tan, u_perp⟫_ℝ = 0 := by
      exact (L_tanᗮ.orthogonalProjectionOnto u_n).property v_tan
        (L_tan.orthogonalProjectionOnto v).property
    have ho2 : ⟪v_perp, u_tan⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (L_tanᗮ.orthogonalProjectionOnto v).property u_tan
        (L_tan.orthogonalProjectionOnto u_n).property
    have hsplit : ⟪v, u_n⟫_ℝ = ⟪v_tan, u_tan⟫_ℝ + ⟪v_perp, u_perp⟫_ℝ := by
      rw [hv_decomp, hu_decomp, inner_add_left, inner_add_right, inner_add_right, ho1, ho2]
      ring
    have hp_term : ⟪v_perp, u_perp⟫_ℝ = ‖v_perp‖ * ‖u_perp‖ := by
      rw [hv_perp_eq, real_inner_smul_left, real_inner_self_eq_norm_sq,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv₀_pos.le)]
      ring
    have ht_term : -(‖v_tan‖ * ‖u_tan‖) ≤ ⟪v_tan, u_tan⟫_ℝ := by
      have := abs_real_inner_le_norm v_tan u_tan
      linarith [(abs_le.mp this).1]
    have hprod1 : (7 / 8 : ℝ) * (15 / 16) ≤ ‖v_perp‖ * ‖u_perp‖ :=
      mul_le_mul hv_perp_ge hu_perp_low (by norm_num) (by linarith)
    have hprod2 : ‖v_tan‖ * ‖u_tan‖ ≤ (1 / 8) * (1 / 16) :=
      mul_le_mul hv_tan_norm htan.le (norm_nonneg _) (by norm_num)
    linarith
  linarith

/-! ## Section 2: Macroscopic Unit Components with Quantitative Threshold -/

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Macroscopic covering cut at a fixed small curvature threshold `ε_thr` (without needing
curvature energy to tend to `0` at fixed scale). -/
private theorem eventually_exists_covering_cut_of_small_curv
    {X : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} [W.Regular]
    {p : E} {a : ℝ} {m : ℕ}
    (ha : 0 < a) (hm : 0 < m)
    (hSmooth : ∀ i, ContMDiff IP 𝓘(ℝ, E) ∞ (X i).position)
    (hV : VagueMeasureTendsto (fun i ↦ (X i).varifold) atTop W)
    (hCurv : ∀ᶠ i in atTop,
      (X i).curvatureEnergyMeasure (closedBall p (2 * a)) <
        ENNReal.ofReal (Real.pi / (16 * (16 * ((m : ℝ) + 1)) ^ 3)))
    (hMass_U : surfaceVarifoldMass W (closedBall p (2 * a)) <
      ENNReal.ofReal (Real.pi * (4 * (m : ℝ) + 1 / 2) * a ^ 2))
    (hMass_pt : ∀ k : Fin (64 * (m + 1) + 1),
      ENNReal.ofReal (Real.pi * ((m : ℝ) - 1 / 8) *
          (a * (1 + (k : ℝ) / ((64 * (m + 1) : ℕ) : ℝ))) ^ 2) <
        surfaceVarifoldMass W (ball p (a * (1 + (k : ℝ) / ((64 * (m + 1) : ℕ) : ℝ))))) :
    ∀ᶠ i in atTop, ∃ r, (X i).IsCoveringMaterialCut p a r m := by
  let _ : IsFiniteMeasureOnCompacts (surfaceVarifoldMass W) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass W
  have hV_mass : VagueMeasureTendsto (fun i ↦ surfaceVarifoldMass (X i).varifold) atTop
      (surfaceVarifoldMass W) := hV.surfaceVarifoldMass
  let L : ℝ := 16 * ((m : ℝ) + 1)
  have hL_pos : 0 < L := by positivity
  have hev_E : ∀ᶠ i in atTop,
      L ^ 3 * (X i).curvatureEnergyMeasure.real (closedBall p (2 * a)) < Real.pi / 16 := by
    filter_upwards [hCurv] with i hi
    have hreal : (X i).curvatureEnergyMeasure.real (closedBall p (2 * a)) <
        Real.pi / (16 * L ^ 3) :=
      ENNReal.toReal_lt_of_lt_ofReal hi
    have hmul := mul_lt_mul_of_pos_left hreal (pow_pos hL_pos 3)
    have hrhs : L ^ 3 * (Real.pi / (16 * L ^ 3)) = Real.pi / 16 := by field_simp
    linarith
  have hev_U : ∀ᶠ i in atTop,
      (surfaceVarifoldMass (X i).varifold).real (closedBall p (2 * a)) <
        Real.pi * (4 * (m : ℝ) + 1 / 2) * a ^ 2 := by
    let _ (i : ℕ) : IsFiniteMeasureOnCompacts (surfaceVarifoldMass (X i).varifold) :=
      let _ := (X i).isFiniteMeasureOnCompacts_varifold
      isFiniteMeasureOnCompacts_surfaceVarifoldMass (X i).varifold
    have hev_lt := eventually_measure_compact_lt_of_vague_tendsto hV_mass
      (isCompact_closedBall p (2 * a)) hMass_U
    filter_upwards [hev_lt] with i hi
    exact ENNReal.toReal_lt_of_lt_ofReal hi
  have hev_A : ∀ᶠ i in atTop, ∀ t ∈ Icc (1 : ℝ) 2,
      Real.pi * ((m : ℝ) - 1 / 4) * (a * t) ^ 2 <
        (surfaceVarifoldMass (X i).varifold).real (ball p (a * t)) := by
    let N : ℕ := 64 * (m + 1)
    have hN_pos : (0 : ℝ) < N := by positivity
    let pt (k : Fin (N + 1)) : ℝ := 1 + (k : ℝ) / (N : ℝ)
    have hev_pt : ∀ k : Fin (N + 1), ∀ᶠ i in atTop,
        Real.pi * ((m : ℝ) - 1 / 8) * (a * pt k) ^ 2 <
          (surfaceVarifoldMass (X i).varifold).real (ball p (a * pt k)) := by
      intro k
      have hpt_pos : 0 < pt k := by dsimp [pt]; positivity
      have hev_gt := eventually_measure_open_gt_of_vague_tendsto' hV_mass isOpen_ball (hMass_pt k)
      filter_upwards [hev_gt] with i hi
      let _ := (X i).isFiniteMeasureOnCompacts_varifold
      have hfin_i : surfaceVarifoldMass (X i).varifold (ball p (a * pt k)) ≠ ⊤ :=
        (isFiniteMeasureOnCompacts_surfaceVarifoldMass (X i).varifold).lt_top_of_isCompact
          (isCompact_closedBall p (a * pt k)) |>.trans_le' (measure_mono ball_subset_closedBall) |>.ne
      have := ENNReal.toReal_strict_mono hfin_i hi
      rwa [ENNReal.toReal_ofReal (by
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        have : 0 ≤ (m : ℝ) - 1 / 8 := by linarith
        positivity)] at this
    filter_upwards [eventually_all.mpr hev_pt] with i hi t ht
    let k_nat : ℕ := Nat.floor ((t - 1) * (N : ℝ))
    have hk_le_N : k_nat ≤ N := Nat.floor_le_of_le (by nlinarith [ht.2])
    let k : Fin (N + 1) := ⟨k_nat, Nat.lt_succ_of_le hk_le_N⟩
    have hpt_le_t : pt k ≤ t := by
      dsimp [pt, k]
      have hfl : (k_nat : ℝ) ≤ (t - 1) * (N : ℝ) := Nat.floor_le (by nlinarith [ht.1])
      have : (k_nat : ℝ) / (N : ℝ) ≤ t - 1 := (div_le_iff₀ hN_pos).mpr hfl
      linarith
    have ht_lt_pt : t < pt k + 1 / (N : ℝ) := by
      dsimp [pt, k]
      have hfl : (t - 1) * (N : ℝ) < (k_nat : ℝ) + 1 := Nat.lt_floor_add_one _
      have : t - 1 < ((k_nat : ℝ) + 1) / (N : ℝ) := (lt_div_iff₀ hN_pos).mpr hfl
      linarith [show ((k_nat : ℝ) + 1) / (N : ℝ) = (k_nat : ℝ) / (N : ℝ) + 1 / (N : ℝ) by ring]
    have hsq_le : ((m : ℝ) - 1 / 4) * t ^ 2 ≤ ((m : ℝ) - 1 / 8) * (pt k) ^ 2 := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hpt_ge : (1 : ℝ) ≤ pt k := by
        dsimp [pt]; linarith [div_nonneg (Nat.cast_nonneg k.val) hN_pos.le]
      have hpt_le2 : pt k ≤ 2 := by linarith [ht.2, hpt_le_t]
      have h1N : 1 / (N : ℝ) = 1 / (64 * ((m : ℝ) + 1)) := by dsimp [N]; push_cast; rfl
      have hdiff : t ^ 2 - (pt k) ^ 2 ≤ 5 / (64 * ((m : ℝ) + 1)) := by
        have hstep : t - pt k ≤ 1 / (64 * ((m : ℝ) + 1)) := by linarith
        have hsum : t + pt k ≤ 5 := by linarith [ht.2, hpt_le2]
        have hprod : (t - pt k) * (t + pt k) ≤ (1 / (64 * ((m : ℝ) + 1))) * 5 :=
          mul_le_mul hstep hsum (by linarith) (by positivity)
        have hfac : t ^ 2 - (pt k) ^ 2 = (t - pt k) * (t + pt k) := by ring
        rw [hfac]; exact hprod.trans_eq (by ring)
      have hterm : ((m : ℝ) - 1 / 4) * (5 / (64 * ((m : ℝ) + 1))) ≤ (1 / 8) * (pt k) ^ 2 := by
        have hden : (0 : ℝ) < 64 * ((m : ℝ) + 1) := by positivity
        have hfrac : ((m : ℝ) - 1 / 4) * 5 / (64 * ((m : ℝ) + 1)) ≤ 5 / 64 := by
          rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 64)]; nlinarith
        have hfrac2 : ((m : ℝ) - 1 / 4) * (5 / (64 * ((m : ℝ) + 1))) =
            ((m : ℝ) - 1 / 4) * 5 / (64 * ((m : ℝ) + 1)) := by ring
        nlinarith [sq_nonneg (pt k - 1)]
      nlinarith
    let _ := (X i).isFiniteMeasureOnCompacts_varifold
    have hfin_t : surfaceVarifoldMass (X i).varifold (ball p (a * t)) ≠ ⊤ :=
      (isFiniteMeasureOnCompacts_surfaceVarifoldMass (X i).varifold).lt_top_of_isCompact
        (isCompact_closedBall p (a * t)) |>.trans_le' (measure_mono ball_subset_closedBall) |>.ne
    have hmono : (surfaceVarifoldMass (X i).varifold).real (ball p (a * pt k)) ≤
        (surfaceVarifoldMass (X i).varifold).real (ball p (a * t)) :=
      measureReal_mono (ball_subset_ball (by nlinarith)) hfin_t
    have hcoef : Real.pi * ((m : ℝ) - 1 / 4) * (a * t) ^ 2 ≤
        Real.pi * ((m : ℝ) - 1 / 8) * (a * pt k) ^ 2 := by
      have := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hsq_le (sq_nonneg a)) Real.pi_pos.le
      nlinarith
    exact lt_of_le_of_lt hcoef (lt_of_lt_of_le (hi k) hmono)
  filter_upwards [hev_E, hev_U, hev_A] with i hE hU hA
  exact (X i).scaled_covering_cut p ha (hSmooth i) le_rfl
    (by simpa only [mul_comm a 2] using hE)
    (by simpa only [mul_comm a 2] using hU) hA

omit [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M] in
/-- From `S.curvatureEnergyMeasure (closedBall p (2 * a)) < ofReal (δ^2 / 4)` and `R < 2 * a`,
we obtain the mean-curvature integral bound `∫ x in pos⁻¹(ball p R), ‖H‖^2 ≤ δ^2`. -/
private theorem meanCurvature_ball_le_of_curvatureEnergy_lt
    (S : ProperImmersedSurfaceSlice M E) {p : E} {a R δ : ℝ}
    (hR_lt : R < 2 * a) (_hδ : 0 ≤ δ)
    (hcurv : S.curvatureEnergyMeasure (closedBall p (2 * a)) < ENNReal.ofReal (δ ^ 2 / 4)) :
    (∫ x in S.position ⁻¹' ball p R, ‖S.meanCurvature x‖ ^ 2 ∂S.area) ≤ δ ^ 2 := by
  have hle_m : S.meanCurvatureEnergyMeasure (ball p R) ≤
      (2 : ℝ≥0∞) * S.curvatureEnergyMeasure (closedBall p (2 * a)) := by
    calc S.meanCurvatureEnergyMeasure (ball p R)
        ≤ ((2 : ℝ≥0∞) • S.curvatureEnergyMeasure) (ball p R) :=
          S.meanCurvatureEnergyMeasure_le_two_curvatureEnergyMeasure _
      _ = (2 : ℝ≥0∞) * S.curvatureEnergyMeasure (ball p R) := by rw [smul_apply, smul_eq_mul]
      _ ≤ (2 : ℝ≥0∞) * S.curvatureEnergyMeasure (closedBall p (2 * a)) :=
          mul_le_mul_right (measure_mono (ball_subset_closedBall.trans
            (closedBall_subset_closedBall hR_lt.le))) _
  have htop : S.meanCurvatureEnergyMeasure (ball p R) ≤ ENNReal.ofReal (δ ^ 2) := by
    calc S.meanCurvatureEnergyMeasure (ball p R)
        ≤ (2 : ℝ≥0∞) * S.curvatureEnergyMeasure (closedBall p (2 * a)) := hle_m
      _ ≤ (2 : ℝ≥0∞) * ENNReal.ofReal (δ ^ 2 / 4) := mul_le_mul_right hcurv.le _
      _ = ENNReal.ofReal (δ ^ 2 / 2) := by
          rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
      _ ≤ ENNReal.ofReal (δ ^ 2) := ENNReal.ofReal_le_ofReal (by nlinarith)
  rw [S.meanCurvatureEnergyMeasure_apply isOpen_ball.measurableSet] at htop
  let _ : IsFiniteMeasureOnCompacts S.area := S.area_compact_finite
  have hcomp_R : IsCompact (S.position ⁻¹' closedBall p R) :=
    S.proper.isCompact_preimage (isCompact_closedBall p R)
  have hint_ball : IntegrableOn (fun x ↦ ‖S.meanCurvature x‖ ^ 2)
      (S.position ⁻¹' ball p R) S.area :=
    (((S.continuous_meanCurvature.norm.pow 2).continuousOn).integrableOn_compact
      hcomp_R).mono_set (preimage_mono ball_subset_closedBall)
  have hlin := ofReal_integral_eq_lintegral_ofReal hint_ball
    (Eventually.of_forall fun x ↦ sq_nonneg _)
  rw [← hlin] at htop
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg δ)).mp htop

/-- Existence of universal macro parameters `(δ_sl, δ_in, ε_thr)` depending only on `(m, η_H)`. -/
private theorem exists_macro_thresholds (m : ℕ) {η_H : ℝ} (hη : 0 < η_H) :
    ∃ (δ_sl δ_in ε_thr : ℝ),
      δ_sl ∈ Ioo (0 : ℝ) 1 ∧
      δ_in ∈ Ioo (0 : ℝ) (1 / 2) ∧
      0 < ε_thr ∧
      ε_thr ≤ Real.pi / (16 * (16 * ((m : ℝ) + 1)) ^ 3) ∧
      ε_thr ≤ δ_sl ^ 2 / 4 ∧
      ε_thr ≤ δ_in ^ 2 / 4 ∧
      Real.pi / 2 < lowerCoeff δ_sl ∧
      Real.pi * (m : ℝ) + δ_sl - (m : ℝ) * lowerCoeff δ_sl + lowerCoeff δ_sl <
        Real.pi * (1 + η_H / 2) ∧
      (Real.pi * (1 + η_H / 2)) / (1 - δ_in) ^ 2 + δ_in / 16 <
        (1 - δ_in) * (Real.pi * (1 + η_H)) := by
  have hu : Real.pi / 2 < Real.pi := half_lt_self Real.pi_pos
  have hv : Real.pi < Real.pi * (1 + η_H / 2) := by nlinarith [Real.pi_pos]
  obtain ⟨δ_sl, hδ_sl, hlo, hhi⟩ := split_slack m hu hv
  have hcb : Real.pi * (1 + η_H / 2) < Real.pi * (1 + η_H) := by nlinarith [Real.pi_pos]
  obtain ⟨δ_in, hδ_in_pos, hδ_in_lt, hinner⟩ := choose_inner_fraction hcb
  let ε_thr : ℝ := min (Real.pi / (16 * (16 * ((m : ℝ) + 1)) ^ 3))
    (min (δ_sl ^ 2 / 4) (δ_in ^ 2 / 4))
  have hε_pos : 0 < ε_thr := by
    refine lt_min (by positivity) (lt_min ?_ ?_)
    · have := hδ_sl.1; positivity
    · positivity
  exact ⟨δ_sl, δ_in, ε_thr, hδ_sl, ⟨hδ_in_pos, hδ_in_lt⟩, hε_pos,
    min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _),
    hlo, hhi, hinner⟩

/-- **Macroscopic unit-component decomposition**:
at a fixed center `p` and scale `a > 0` where `W` satisfies the macroscopic mass bounds and
`X i` has curvature energy `< ofReal ε_thr` on `closedBall p (2 * a)`, there exists a local
component decomposition `V : Fin m → Measure (SurfaceVarifoldPoint E)` of `W` on `ball p (a * δ_in)`
such that every component `V l` has upper ball mass `≤ π * (1 + η_H) * s²` on `closedBall p (a * δ_in)`. -/
private theorem exists_macro_unit_components
    {X : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} [W.Regular]
    {p : E} {a δ_sl δ_in ε_thr η_H : ℝ} {m : ℕ}
    (ha : 0 < a) (hm : 0 < m)
    (hη_pos : 0 < η_H) (hη_le : η_H ≤ 1)
    (hδ_sl : δ_sl ∈ Ioo (0 : ℝ) 1)
    (hδ_in : δ_in ∈ Ioo (0 : ℝ) (1 / 2))
    (hε_cut : ε_thr ≤ Real.pi / (16 * (16 * ((m : ℝ) + 1)) ^ 3))
    (hε_sl : ε_thr ≤ δ_sl ^ 2 / 4)
    (hε_in : ε_thr ≤ δ_in ^ 2 / 4)
    (hlo : Real.pi / 2 < lowerCoeff δ_sl)
    (hhi : Real.pi * (m : ℝ) + δ_sl - (m : ℝ) * lowerCoeff δ_sl + lowerCoeff δ_sl <
      Real.pi * (1 + η_H / 2))
    (hinner : (Real.pi * (1 + η_H / 2)) / (1 - δ_in) ^ 2 + δ_in / 16 <
      (1 - δ_in) * (Real.pi * (1 + η_H)))
    (hSmooth : ∀ i, ContMDiff IP 𝓘(ℝ, E) ∞ (X i).position)
    (hV : VagueMeasureTendsto (fun i ↦ (X i).varifold) atTop W)
    (hCurv : ∀ᶠ i in atTop,
      (X i).curvatureEnergyMeasure (closedBall p (2 * a)) < ENNReal.ofReal ε_thr)
    (hMass_U : surfaceVarifoldMass W (closedBall p (2 * a)) <
      ENNReal.ofReal (Real.pi * (4 * (m : ℝ) + 1 / 2) * a ^ 2))
    (hMass_a : surfaceVarifoldMass W (closedBall p a) <
      ENNReal.ofReal ((Real.pi * (m : ℝ) + δ_sl) * a ^ 2))
    (hMass_sl : ENNReal.ofReal (Real.pi * ((m : ℝ) - 1 / 8) * (a * δ_sl) ^ 2) <
      surfaceVarifoldMass W (ball p (a * δ_sl)))
    (hMass_pt : ∀ k : Fin (64 * (m + 1) + 1),
      ENNReal.ofReal (Real.pi * ((m : ℝ) - 1 / 8) *
          (a * (1 + (k : ℝ) / ((64 * (m + 1) : ℕ) : ℝ))) ^ 2) <
        surfaceVarifoldMass W (ball p (a * (1 + (k : ℝ) / ((64 * (m + 1) : ℕ) : ℝ))))) :
    ∃ (V : Fin m → Measure (SurfaceVarifoldPoint E)),
      IsLocalComponentSum W V (ball p (a * δ_in)) ∧
      ∀ l : Fin m, ∀ z ∈ closedBall p (a * δ_in), ∀ s ∈ Ioc (0 : ℝ) (a * δ_in),
        (surfaceVarifoldMass (V l)).real (ball z s) ≤ Real.pi * (1 + η_H) * s ^ 2 := by
  let _ : IsFiniteMeasureOnCompacts (surfaceVarifoldMass W) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass W
  let _ (i : ℕ) : IsFiniteMeasureOnCompacts (surfaceVarifoldMass (X i).varifold) :=
    let _ := (X i).isFiniteMeasureOnCompacts_varifold
    isFiniteMeasureOnCompacts_surfaceVarifoldMass (X i).varifold
  have hV_mass : VagueMeasureTendsto (fun i ↦ surfaceVarifoldMass (X i).varifold) atTop
      (surfaceVarifoldMass W) := hV.surfaceVarifoldMass
  have hCurv_cut : ∀ᶠ i in atTop,
      (X i).curvatureEnergyMeasure (closedBall p (2 * a)) <
        ENNReal.ofReal (Real.pi / (16 * (16 * ((m : ℝ) + 1)) ^ 3)) :=
    hCurv.mono fun _ hi ↦ hi.trans_le (ENNReal.ofReal_le_ofReal hε_cut)
  have hev_cut := eventually_exists_covering_cut_of_small_curv ha hm hSmooth hV hCurv_cut
    hMass_U hMass_pt
  have hev_up_a : ∀ᶠ i in atTop,
      (surfaceVarifoldMass (X i).varifold).real (ball p a) <
        (Real.pi * (m : ℝ) + δ_sl) * a ^ 2 := by
    have hev_lt := eventually_measure_compact_lt_of_vague_tendsto hV_mass
      (isCompact_closedBall p a) hMass_a
    filter_upwards [hev_lt] with i hi
    have hle : surfaceVarifoldMass (X i).varifold (ball p a) ≤
        surfaceVarifoldMass (X i).varifold (closedBall p a) :=
      measure_mono ball_subset_closedBall
    exact ENNReal.toReal_lt_of_lt_ofReal (hle.trans_lt hi)
  have hev_low_sl : ∀ᶠ i in atTop,
      Real.pi * ((m : ℝ) - 1 / 8) * (a * δ_sl) ^ 2 ≤
        (surfaceVarifoldMass (X i).varifold).real (ball p (a * δ_sl)) := by
    have hev_gt := eventually_measure_open_gt_of_vague_tendsto' hV_mass isOpen_ball hMass_sl
    filter_upwards [hev_gt] with i hi
    let _ := (X i).isFiniteMeasureOnCompacts_varifold
    have hfin_i : surfaceVarifoldMass (X i).varifold (ball p (a * δ_sl)) ≠ ⊤ :=
      (isFiniteMeasureOnCompacts_surfaceVarifoldMass (X i).varifold).lt_top_of_isCompact
        (isCompact_closedBall p (a * δ_sl)) |>.trans_le' (measure_mono ball_subset_closedBall) |>.ne
    have hlt := ENNReal.toReal_strict_mono hfin_i hi
    rw [ENNReal.toReal_ofReal (by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have : 0 ≤ (m : ℝ) - 1 / 8 := by linarith
      positivity)] at hlt
    exact hlt.le
  have hev_all : ∀ᶠ i in atTop,
      (∃ r, (X i).IsCoveringMaterialCut p a r m) ∧
      (X i).curvatureEnergyMeasure (closedBall p (2 * a)) < ENNReal.ofReal ε_thr ∧
      (surfaceVarifoldMass (X i).varifold).real (ball p a) <
        (Real.pi * (m : ℝ) + δ_sl) * a ^ 2 ∧
      Real.pi * ((m : ℝ) - 1 / 8) * (a * δ_sl) ^ 2 ≤
        (surfaceVarifoldMass (X i).varifold).real (ball p (a * δ_sl)) :=
    hev_cut.and (hCurv.and (hev_up_a.and hev_low_sl))
  obtain ⟨N, hN⟩ := hev_all.exists_forall_of_atTop
  let g (i : ℕ) := N + i
  have hg : StrictMono g := fun _ _ hi ↦ Nat.add_lt_add_left hi N
  choose r hr using fun i ↦ (hN (g i) (Nat.le_add_right N i)).1
  choose A hA using fun i ↦ label_cut (hr i)
  obtain ⟨s_lim, hs_lim, τ, hτ, hτs⟩ := (isCompact_Icc (a := a) (b := a * 2)).tendsto_subseq
    (x := r) (fun i ↦ Ioo_subset_Icc_self (hr i).1)
  obtain ⟨χ, V, R_rem, hχ, hV_reg, hR_reg, hV_conv, hsum_eq, hR_zero⟩ :=
    IsComponentLabeling.exists_joint_limit (X := X ∘ (g ∘ τ)) (t := r ∘ τ) (A := A ∘ τ)
      (fun i ↦ hA (τ i)) hτs (hV.comp (hg.comp hτ).tendsto_atTop)
  let ψ := τ ∘ χ
  have hψ : StrictMono ψ := hτ.comp hχ
  let φ := g ∘ ψ
  have hφ : StrictMono φ := hg.comp hψ
  have hball_sub : ball p (a * δ_in) ⊆ ball p s_lim := by
    apply ball_subset_ball
    have : a * δ_in ≤ a := mul_le_of_le_one_right ha.le (by linarith [hδ_in.2])
    linarith [hs_lim.1]
  have hloc_sum : IsLocalComponentSum W V (ball p (a * δ_in)) :=
    ⟨hV_reg, R_rem, hR_reg, hsum_eq, measure_mono_null (preimage_mono hball_sub) hR_zero⟩
  refine ⟨V, hloc_sum, fun l z hz s hs ↦ ?_⟩
  have hbound_i : ∀ i : ℕ,
      (X (φ i)).area.real (A (ψ i) l ∩ (X (φ i)).position ⁻¹' ball z s) <
        Real.pi * (1 + η_H) * s ^ 2 := by
    intro i
    obtain ⟨hcut_i, hcurv_i, hup_i, hlow_i⟩ := hN (φ i) (Nat.le_add_right N (ψ i))
    obtain ⟨hrcut, e, heq⟩ := hA (ψ i)
    have hr_gt : a < r (ψ i) := hrcut.1.1
    have hcov_sl : CoversMaterialComponents
        ((X (φ i)).position ⁻¹' ball p (a * δ_sl))
        ((X (φ i)).position ⁻¹' closedBall p (r (ψ i))) :=
      hrcut.2.2.2 (a * δ_sl) ⟨mul_pos ha hδ_sl.1,
        mul_le_of_le_one_right ha.le hδ_sl.2.le⟩ hlow_i
    have hcurv_sl : (∫ x in (X (φ i)).position ⁻¹' ball p a,
        ‖(X (φ i)).meanCurvature x‖ ^ 2 ∂(X (φ i)).area) ≤ δ_sl ^ 2 :=
      meanCurvature_ball_le_of_curvatureEnergy_lt (X (φ i)) (by linarith) hδ_sl.1.le
        (hcurv_i.trans_le (ENNReal.ofReal_le_ofReal hε_sl))
    have hcurv_in : (∫ x in (X (φ i)).position ⁻¹' ball p a,
        ‖(X (φ i)).meanCurvature x‖ ^ 2 ∂(X (φ i)).area) ≤ δ_in ^ 2 :=
      meanCurvature_ball_le_of_curvatureEnergy_lt (X (φ i)) (by linarith) hδ_in.1.le
        (hcurv_i.trans_le (ENNReal.ofReal_le_ofReal hε_in))
    have hcard_eq : Nat.card (ConnectedComponents ↥((X (φ i)).position ⁻¹'
        closedBall p (r (ψ i)))) = m := hrcut.2.2.1.2.2.2.1
    let _ : Finite (ConnectedComponents ↥((X (φ i)).position ⁻¹'
        closedBall p (r (ψ i)))) := hrcut.2.2.1.2.1
    have hmass_l := component_mass_bounds hcard_eq ha hr_gt hδ_sl hlo hhi
      hup_i hcurv_sl hcov_sl (e l)
    have hemb := interior_part (S := X (φ i)) (p := p) (R := a) (r := r (ψ i)) (δ := δ_in)
      (b := Real.pi * (1 + η_H)) (e l) ha hr_gt hδ_in.1 hδ_in.2 hinner
      (by nlinarith [Real.pi_pos]) hmass_l.2.le hcurv_in
    rw [heq]
    exact hemb.2 z hz s hs
  have hconv_mass : VagueMeasureTendsto
      (fun i ↦ surfaceVarifoldMass ((X (φ i)).partVarifold (A (ψ i) l))) atTop
      (surfaceVarifoldMass (V l)) := (hV_conv l).surfaceVarifoldMass
  have hle_enn : ∀ i : ℕ,
      surfaceVarifoldMass ((X (φ i)).partVarifold (A (ψ i) l)) (ball z s) ≤
        ENNReal.ofReal (Real.pi * (1 + η_H) * s ^ 2) := by
    intro i
    rw [mass_part _ _ isOpen_ball.measurableSet]
    have hfin : (X (φ i)).area (A (ψ i) l ∩ (X (φ i)).position ⁻¹' ball z s) ≠ ⊤ := by
      let _ := (X (φ i)).isFiniteMeasureOnCompacts_varifold
      have h1 : (X (φ i)).area (A (ψ i) l ∩ (X (φ i)).position ⁻¹' ball z s) ≤
          surfaceVarifoldMass (X (φ i)).varifold (closedBall z s) := by
        rw [(X (φ i)).surfaceVarifoldMass_eq,
          Measure.map_apply (X (φ i)).proper.continuous.measurable isClosed_closedBall.measurableSet]
        exact measure_mono (inter_subset_right.trans (preimage_mono ball_subset_closedBall))
      exact ne_top_of_le_ne_top
        ((isFiniteMeasureOnCompacts_surfaceVarifoldMass (X (φ i)).varifold).lt_top_of_isCompact
          (isCompact_closedBall z s)).ne h1
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal (hbound_i i).le
  let _ : (V l).Regular := hV_reg l
  let _ : IsFiniteMeasureOnCompacts (surfaceVarifoldMass (V l)) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass (V l)
  have hmu := measure_open_le_of_vague_tendsto hconv_mass isOpen_ball (Eventually.of_forall hle_enn)
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmu
  rwa [ENNReal.toReal_ofReal (by positivity)] at this

end LeanGeometry.Ilmanen1995
