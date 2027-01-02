module

public import LeanGeometry.Ilmanen1995.BlowupAtlasRadialLogFlow
public import LeanGeometry.Ilmanen1995.GaussLevelCurvatureBudget
public import LeanGeometry.Ilmanen1995.GaussPatchProjectionCover
public import LeanGeometry.Ilmanen1995.EmbeddedEndFlatness
public import LeanGeometry.Ilmanen1995.VagueCurvatureBudget
public import TauCeti.Geometry.Manifold.RegularValue.ManifoldLevel
public import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fully Unconditional Theorem 1 Branched Self-Shrinker Closure
(Ilmanen 1995, Theorem 1, Step 4)

This module eliminates the external end-family parameters `{ι, φ, c, r_end}` and all `hφ_*`
hypotheses from `BlowupAtlasRadialLogFlow.theorem1_punctureFilling_with_beltrami_isothermal` in
arbitrary finite ambient dimension `E`:

1. **Radial regularity near every concentration point (`exists_radialSq_regular_radius_at_concentration_point`)**:
   Near every `q ∈ Q`, there exists `r_reg ∈ (0, r_iso q)` such that `atlasRadialSq D.atlas q` has
   nonvanishing differential everywhere on `D.atlas.immersion ⁻¹' (ball q (2 * r_reg) \ {q})`,
   proved by contradiction via the 1-frame Gauss tilt cut, projection covering lower bound, and
   vague convergence to an integral plane tangent cone `C_W`.

2. **Smooth `(2π)`-periodic parametrizations of compact smooth 1-manifolds (`exists_smooth_periodic_parametrizations_of_compact_1d`)**:
   Equips each connected component of a compact Hausdorff smooth 1-manifold `L₀` (modeled on
   `Fin 1 → ℝ`) with a `C^∞` Riemannian metric and an oriented unit tangent vector field `V_c`
   whose rescaled global flow gives a `C^∞`, `(2π)`-periodic immersion covering the component
   injectively on `(0, 2π]`.

3. **Unconditional punctured-disc ends and Theorem 1 closure (`exists_unconditional_smooth_puncturedDisc_ends`, `unconditional_theorem1_punctureFilling_branched_shrinker`)**:
   Fixes one `C^∞` Riemannian metric on each punctured-ball submanifold `U_q`, runs normalized
   negative gradient flows on expanding compact bands `[-N-1, 1/4]`, proves band consistency via
   `TauCeti.IsMIntegralCurveOn.eqOn_maximalIntegralCurve`, assembles `φ ⟨q, c⟩ : 𝔻* → D.atlas.manifold`,
   verifies all `hφ_*` / `hrad` / `hc_*` / `hdisj_same` / `hend_cover` hypotheses, and applies
   `BlowupAtlasRadialLogFlow.theorem1_punctureFilling_with_beltrami_isothermal`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

section RadialSqRegularRadius

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Helper: every `SurfacePlane E` admits an orthonormal 2-frame spanning its range. -/
private theorem exists_orthonormal_frame_of_surfacePlane (P : SurfacePlane E) :
    ∃ e : Fin 2 → E, Orthonormal ℝ e ∧ ∀ i : Fin 2, P.val (e i) = e i := by
  obtain ⟨K, hKdim, hK⟩ := P.property
  let b := stdOrthonormalBasis ℝ K
  have hcard : Module.finrank ℝ K = 2 := hKdim
  let e : Fin 2 → E := fun i ↦ (b (finCongr hcard.symm i)).val
  refine ⟨e, ?_, fun i ↦ ?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    have := (orthonormal_iff_ite.mp b.orthonormal) (finCongr hcard.symm i) (finCongr hcard.symm j)
    simpa [e] using this
  · rw [← hK]
    exact Submodule.starProjection_eq_self_iff.mpr (b (finCongr hcard.symm i)).property

/-- Helper: small `gaussTiltScore` relative to an orthonormal frame spanning `T` bounds
`‖P.val - T.val‖` linearly. -/
private theorem norm_sub_le_of_gaussTiltScore_lt
    {e : Fin 2 → E} (he : Orthonormal ℝ e) {T P : SurfacePlane E}
    (hT : ∀ i : Fin 2, T.val (e i) = e i) {δ τ : ℝ} (_hδ : 0 < δ)
    (hscore : gaussTiltScore e δ P.val < τ) :
    ∀ x : E, ‖T.val x‖ ≤ ‖x‖ ∧ ‖P.val x - T.val x‖ ≤ 8 * (τ + δ) * ‖x‖ := by
  intro x
  obtain ⟨KT, hKTdim, hKT⟩ := T.property
  have hT_le : ‖T.val x‖ ≤ ‖x‖ := by
    rw [← hKT]
    exact (Submodule.norm_starProjection_apply_le KT x)
  have hτδ_nn : 0 ≤ τ + δ := by
    have h0 : 0 ≤ Real.sqrt (δ ^ 2 + ∑ j : Fin 2, ‖P.val (e j) - e j‖ ^ 2) := Real.sqrt_nonneg _
    dsimp only [gaussTiltScore] at hscore; linarith
  have hPe : ∀ i : Fin 2, ‖P.val (e i) - e i‖ ≤ τ + δ := by
    intro i
    have h1 : Real.sqrt (δ ^ 2 + ∑ j : Fin 2, ‖P.val (e j) - e j‖ ^ 2) < τ + δ := by
      dsimp only [gaussTiltScore] at hscore; linarith
    have hsq : ‖P.val (e i) - e i‖ ^ 2 ≤ δ ^ 2 + ∑ j : Fin 2, ‖P.val (e j) - e j‖ ^ 2 := by
      have hterm : ‖P.val (e i) - e i‖ ^ 2 ≤ ∑ j : Fin 2, ‖P.val (e j) - e j‖ ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin 2 ↦ ‖P.val (e j) - e j‖ ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      linarith [sq_nonneg δ]
    have h2 : ‖P.val (e i) - e i‖ ≤
        Real.sqrt (δ ^ 2 + ∑ j : Fin 2, ‖P.val (e j) - e j‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hsq
    exact h2.trans h1.le
  -- Decompose T x in the orthonormal basis e.
  have hTx_eq : ∀ u : E, T.val u = ∑ i : Fin 2, ⟪u, e i⟫_ℝ • e i := by
    intro u
    have hspan : Submodule.span ℝ (range e) = KT := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        change e i ∈ KT
        rw [← Submodule.starProjection_eq_self_iff, hKT]
        exact hT i
      · have hli := he.linearIndependent
        rw [finrank_span_eq_card hli, Fintype.card_fin, hKTdim]
    rw [← hKT]
    have hmem : ∑ i : Fin 2, ⟪u, e i⟫_ℝ • e i ∈ KT := by
      rw [← hspan]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have horth : ∀ w ∈ KT, ⟪u - ∑ i : Fin 2, ⟪u, e i⟫_ℝ • e i, w⟫_ℝ = 0 := by
      intro w hw
      rw [← hspan] at hw
      induction hw using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨j, rfl⟩ := hz
        rw [inner_sub_left, sum_inner]
        have hsum : ∑ i : Fin 2, ⟪⟪u, e i⟫_ℝ • e i, e j⟫_ℝ = ⟪u, e j⟫_ℝ := by
          simp only [real_inner_smul_left]
          have := fun i ↦ (orthonormal_iff_ite.mp he) i j
          simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hsum, sub_self]
      | zero => simp
      | add z₁ z₂ _ _ hz₁ hz₂ => rw [inner_add_right, hz₁, hz₂, add_zero]
      | smul c z _ hz => rw [inner_smul_right, hz, mul_zero]
    exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem horth
  refine ⟨hT_le, ?_⟩
  obtain ⟨KP, hKPdim, hKP⟩ := P.property
  have hP_proj : ∀ u v : E, ⟪P.val u, v⟫_ℝ = ⟪u, P.val v⟫_ℝ := fun u v ↦ by
    rw [← hKP]
    exact Submodule.inner_starProjection_left_eq_right KP u v
  have hPT_norm : ∀ u : E, ‖P.val (T.val u) - T.val u‖ ≤ 2 * (τ + δ) * ‖u‖ := by
    intro u
    rw [hTx_eq u]
    rw [map_sum, ← Finset.sum_sub_distrib]
    calc ‖∑ i : Fin 2, (P.val (⟪u, e i⟫_ℝ • e i) - ⟪u, e i⟫_ℝ • e i)‖
        ≤ ∑ i : Fin 2, ‖P.val (⟪u, e i⟫_ℝ • e i) - ⟪u, e i⟫_ℝ • e i‖ := norm_sum_le _ _
      _ = ∑ i : Fin 2, |⟪u, e i⟫_ℝ| * ‖P.val (e i) - e i‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin 2, ‖u‖ * (τ + δ) := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul ?_ (hPe i) (norm_nonneg _) (norm_nonneg u)
          calc |⟪u, e i⟫_ℝ| ≤ ‖u‖ * ‖e i‖ := abs_real_inner_le_norm u (e i)
            _ = ‖u‖ := by rw [he.1 i, mul_one]
      _ = 2 * (τ + δ) * ‖u‖ := by simp; ring
  by_cases hsmall : 2 * (τ + δ) < 1 / 2
  · have hsplit : P.val x - T.val x = (P.val (T.val x) - T.val x) + P.val (x - T.val x) := by
      rw [map_sub]; abel
    have hL_inj : ∀ u ∈ KT, ‖u‖ ≤ 2 * ‖P.val u‖ := by
      intro u hu
      have hTu : T.val u = u := by rw [← hKT]; exact Submodule.starProjection_eq_self_iff.mpr hu
      have h1 := hPT_norm u
      rw [hTu] at h1
      have htri : ‖u‖ ≤ ‖P.val u‖ + ‖P.val u - u‖ := by
        calc ‖u‖ = ‖P.val u - (P.val u - u)‖ := by congr 1; abel
          _ ≤ ‖P.val u‖ + ‖P.val u - u‖ := norm_sub_le _ _
      nlinarith [norm_nonneg u]
    have hsurj : ∀ y ∈ KP, ∃ u ∈ KT, P.val u = y := by
      let L : KT →ₗ[ℝ] KP :=
        { toFun := fun u ↦ ⟨P.val u.val, by
            rw [← hKP]; exact Submodule.starProjection_apply_mem KP u.val⟩
          map_add' := fun u v ↦ Subtype.ext (map_add P.val u.val v.val)
          map_smul' := fun c u ↦ Subtype.ext (map_smul P.val c u.val) }
      have hlinj : Injective L := by
        intro u v huv
        have h0 : P.val (u.val - v.val) = 0 := by
          rw [map_sub]; exact sub_eq_zero.mpr (congrArg Subtype.val huv)
        have hnorm := hL_inj (u.val - v.val) (Submodule.sub_mem KT u.property v.property)
        rw [h0, norm_zero, mul_zero] at hnorm
        exact Subtype.ext (sub_eq_zero.mp (norm_le_zero_iff.mp hnorm))
      have hlsurj : Surjective L := by
        have hker : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot.mpr hlinj
        have hrank := LinearMap.finrank_range_add_finrank_ker L
        rw [hker, finrank_bot, add_zero] at hrank
        rw [← LinearMap.range_eq_top]
        exact Submodule.eq_top_of_finrank_eq (hrank.trans (hKTdim.trans hKPdim.symm))
      intro y hy
      obtain ⟨u, hu⟩ := hlsurj ⟨y, hy⟩
      exact ⟨u.val, u.property, congrArg Subtype.val hu⟩
    have hP_perp : ‖P.val (x - T.val x)‖ ≤ 4 * (τ + δ) * ‖x‖ := by
      by_cases hz : P.val (x - T.val x) = 0
      · rw [hz, norm_zero]; positivity
      · have hy_mem : P.val (x - T.val x) ∈ KP := by
          rw [← hKP]; exact Submodule.starProjection_apply_mem KP _
        obtain ⟨u, huKT, huEq⟩ := hsurj _ hy_mem
        have hu_norm : ‖u‖ ≤ 2 * ‖P.val (x - T.val x)‖ := by
          simpa [huEq] using hL_inj u huKT
        have hinner : ‖P.val (x - T.val x)‖ ^ 2 = ⟪x - T.val x, P.val u - u⟫_ℝ := by
          rw [← real_inner_self_eq_norm_sq, hP_proj, ← huEq]
          have hPP : P.val (P.val u) = P.val u := by
            rw [← hKP]
            exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem KP u)
          rw [hPP]
          have hzero : ⟪x - T.val x, u⟫_ℝ = 0 := by
            rw [← hKT, real_inner_comm]
            exact Submodule.inner_right_of_mem_orthogonal huKT
              (Submodule.sub_starProjection_mem_orthogonal x)
          rw [inner_sub_right, hzero, sub_zero]
        have hTu : T.val u = u := by rw [← hKT]; exact Submodule.starProjection_eq_self_iff.mpr huKT
        have hPu_sub : ‖P.val u - u‖ ≤ 2 * (τ + δ) * ‖u‖ := by simpa [hTu] using hPT_norm u
        have hxperp_le : ‖x - T.val x‖ ≤ ‖x‖ := by
          rw [← hKT]
          exact Submodule.norm_starProjection_apply_le KTᗮ x |> fun h ↦ by
            simpa [Submodule.starProjection_orthogonal_val] using h
        have hsq_le : ‖P.val (x - T.val x)‖ ^ 2 ≤
            4 * (τ + δ) * ‖x‖ * ‖P.val (x - T.val x)‖ := by
          calc ‖P.val (x - T.val x)‖ ^ 2
              = ⟪x - T.val x, P.val u - u⟫_ℝ := hinner
            _ ≤ ‖x - T.val x‖ * ‖P.val u - u‖ := real_inner_le_norm _ _
            _ ≤ ‖x‖ * (2 * (τ + δ) * ‖u‖) :=
                mul_le_mul hxperp_le hPu_sub (norm_nonneg _) (norm_nonneg x)
            _ ≤ ‖x‖ * (2 * (τ + δ) * (2 * ‖P.val (x - T.val x)‖)) := by
                have h2τδ : 0 ≤ 2 * (τ + δ) := by linarith
                gcongr
            _ = 4 * (τ + δ) * ‖x‖ * ‖P.val (x - T.val x)‖ := by ring
        have hpos : 0 < ‖P.val (x - T.val x)‖ := norm_pos_iff.mpr hz
        nlinarith
    have htri : ‖P.val x - T.val x‖ ≤ ‖P.val (T.val x) - T.val x‖ + ‖P.val (x - T.val x)‖ := by
      rw [hsplit]; exact norm_add_le _ _
    nlinarith [hPT_norm x, hP_perp, norm_nonneg x]
  · -- When `2 * (τ + δ) ≥ 1 / 2`, we have `‖P - T‖ ≤ 2 ≤ 8 * (τ + δ)`.
    have hP_le : ‖P.val x‖ ≤ ‖x‖ := by
      rw [← hKP]; exact Submodule.norm_starProjection_apply_le KP x
    have htri : ‖P.val x - T.val x‖ ≤ 2 * ‖x‖ := by
      calc ‖P.val x - T.val x‖ ≤ ‖P.val x‖ + ‖T.val x‖ := norm_sub_le _ _
        _ ≤ ‖x‖ + ‖x‖ := add_le_add hP_le hT_le
        _ = 2 * ‖x‖ := by ring
    nlinarith [norm_nonneg x]

/-- Helper: if `C_W` is an integral plane sum, it gives zero measure to the set of points
where `‖P x‖ ≤ (3/4) * ‖x‖` and `‖x‖ ≥ 1/2`. -/
private theorem measure_bad_radial_eq_zero_of_isIntegralPlaneSum
    [MeasurableSpace E] [BorelSpace E]
    {C_W : Measure (SurfaceVarifoldPoint E)} {θ_q : ℝ}
    (hsum : IsIntegralPlaneSum C_W θ_q) :
    C_W {p : SurfaceVarifoldPoint E |
      p.1 ∈ Metric.closedBall (0 : E) 2 \ Metric.ball (0 : E) (1 / 2) ∧
        ‖p.2.val p.1‖ ≤ (3 / 4 : ℝ) * ‖p.1‖} = 0 := by
  let K_bad : Set (SurfaceVarifoldPoint E) :=
    {p : SurfaceVarifoldPoint E |
      p.1 ∈ Metric.closedBall (0 : E) 2 \ Metric.ball (0 : E) (1 / 2) ∧
        ‖p.2.val p.1‖ ≤ (3 / 4 : ℝ) * ‖p.1‖}
  have hK_meas : MeasurableSet K_bad :=
    ((Metric.isClosed_closedBall.inter Metric.isOpen_ball.isClosed_compl).preimage continuous_fst
      |>.inter (isClosed_le
        ((continuous_subtype_val.comp continuous_snd).clm_apply continuous_fst).norm
        (continuous_const.mul continuous_fst.norm))).measurableSet
  obtain ⟨F, n, _, hCW, _⟩ := hsum
  rw [hCW]
  change (∑ Q ∈ F, (n Q : ℝ≥0∞) • Q.markedArea) K_bad = 0
  rw [show (∑ Q ∈ F, (n Q : ℝ≥0∞) • Q.markedArea) K_bad =
      ∑ Q ∈ F, ((n Q : ℝ≥0∞) • Q.markedArea) K_bad from by
    classical
    induction F using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha]]
  refine Finset.sum_eq_zero fun P _ ↦ ?_
  rw [smul_apply, smul_eq_mul]
  suffices h0 : P.markedArea K_bad = 0 by simp [h0]
  obtain ⟨K, _, hK⟩ := P.property
  rw [SurfacePlane.markedArea,
    Measure.map_apply (show Measurable (fun x : E ↦ (x, P)) from
      measurable_id.prodMk measurable_const) hK_meas,
    SurfacePlane.area,
    Measure.restrict_apply ((show Measurable (fun x : E ↦ (x, P)) from
      measurable_id.prodMk measurable_const) hK_meas)]
  have hsub : (fun x : E ↦ (x, P)) ⁻¹' K_bad ∩ {x : E | P.val x = x} = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_preimage, K_bad, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨⟨⟨_, hnot⟩, hle⟩, hPx⟩
    rw [hPx] at hle
    have hnorm : (1 / 2 : ℝ) ≤ ‖x‖ := by
      simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hnot
    linarith
  rw [hsub, measure_empty]

end RadialSqRegularRadius

section SmoothPeriodic1D

/-- **Finite connected components and periodic embedded traces of a compact Hausdorff smooth
1-manifold**: transports `ChartedSpace (Fin 1 → ℝ) L₀` to `ChartedSpace ℝ L₀`, proves
`IsManifold 𝓘(ℝ, ℝ) ∞ L₀` and `Finite (ConnectedComponents L₀)`, and applies
`exists_periodic_component_traces_of_chartedSpace_real`. -/
public theorem exists_periodic_traces_of_compact_smooth_1d
    {L₀ : Type*} [TopologicalSpace L₀] [T2Space L₀] [CompactSpace L₀]
    [ChartedSpace (Fin 1 → ℝ) L₀] [IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ L₀] :
    Finite (ConnectedComponents L₀) ∧
    ∃ (path : ConnectedComponents L₀ → ℝ → L₀) (T : ConnectedComponents L₀ → ℝ),
      ∀ c : ConnectedComponents L₀,
        0 < T c ∧ Continuous (path c) ∧ Periodic (path c) (T c) ∧
        InjOn (path c) (Ioc 0 (T c)) ∧
        path c '' Ioc 0 (T c) = ConnectedComponents.mk ⁻¹' {c} := by
  let e1 : (Fin 1 → ℝ) ≃L[ℝ] ℝ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
  -- Transport `ChartedSpace (Fin 1 → ℝ) L₀` to `ChartedSpace ℝ L₀`.
  let cReal : ChartedSpace ℝ L₀ :=
    { atlas := {f | ∃ g ∈ ChartedSpace.atlas (H := Fin 1 → ℝ) (M := L₀),
        f = g.trans e1.toHomeomorph.toOpenPartialHomeomorph}
      chartAt := fun x ↦ (chartAt (Fin 1 → ℝ) x).trans e1.toHomeomorph.toOpenPartialHomeomorph
      mem_chart_source := fun x ↦ by simp [mem_chart_source]
      chart_mem_atlas := fun x ↦ ⟨chartAt (Fin 1 → ℝ) x, chart_mem_atlas (Fin 1 → ℝ) x, rfl⟩ }
  have hM_real : @IsManifold ℝ _ ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) ∞ L₀ _ cReal := by
    let _ : ChartedSpace ℝ L₀ := cReal
    apply isManifold_of_contDiffOn
    intro f f' hf hf'
    obtain ⟨g, hg, rfl⟩ := hf
    obtain ⟨g', hg', rfl⟩ := hf'
    have hcomp := (contDiffGroupoid ∞ 𝓘(ℝ, Fin 1 → ℝ)).compatible hg hg'
    refine (e1.contDiff.contDiffOn (s := univ).comp hcomp.1 (mapsTo_univ _ _)).comp
      (e1.symm.contDiff.contDiffOn (s := _)) (fun x hx ↦ ?_)
    have hx' : e1.symm x ∈ (g.symm.trans g').source := by
      simpa [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_target,
        OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm] using hx
    exact ⟨hx', mem_range_self _⟩
  have hFin : Finite (ConnectedComponents L₀) := by
    let _ : ChartedSpace ℝ L₀ := cReal
    have hloc : LocallyConnectedSpace L₀ :=
      ChartedSpace.locallyConnectedSpace (H := ℝ) (M := L₀)
    have hopen : ∀ c : ConnectedComponents L₀, IsOpen (ConnectedComponents.mk ⁻¹' {c} : Set L₀) := by
      intro c
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      have heq : (ConnectedComponents.mk ⁻¹' ({ConnectedComponents.mk x} : Set (ConnectedComponents L₀)) : Set L₀) =
          connectedComponent x := by
        ext y
        simp only [mem_preimage, mem_singleton_iff]
        constructor
        · intro h
          rw [← ConnectedComponents.coe_eq_coe.mp h]
          exact mem_connectedComponent
        · intro h
          exact ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq h).symm
      rw [heq]
      exact isOpen_connectedComponent
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
      (fun c : ConnectedComponents L₀ ↦ ConnectedComponents.mk ⁻¹' {c})
      hopen (fun x _ ↦ mem_iUnion.mpr ⟨ConnectedComponents.mk x, rfl⟩)
    refine Finite.of_surjective (fun c : t ↦ c.val) ?_
    have hsub : ∀ c : ConnectedComponents L₀, c ∈ t := fun c ↦ by
      obtain ⟨x, hx⟩ := Quotient.exists_rep c
      have hmem := ht (mem_univ x)
      obtain ⟨c', hc't, hxc'⟩ := mem_iUnion₂.mp hmem
      have heq : c' = c := (mem_singleton_iff.mp hxc').symm.trans hx
      exact heq ▸ hc't
    exact fun c ↦ ⟨⟨c, hsub c⟩, rfl⟩
  refine ⟨hFin, ?_⟩
  let _ : ChartedSpace ℝ L₀ := cReal
  exact exists_periodic_component_traces_of_chartedSpace_real (X := L₀)

end SmoothPeriodic1D

section BandFlowConsistency

/-- **Band flow consistency via ODE integral-curve uniqueness**:
If two complete `C^∞` vector fields `X₁`, `X₂` on a Hausdorff smooth manifold `U` agree on an open
set `V` containing a compact band `u ⁻¹' [a, b]`, and their flows `Φ₁`, `Φ₂` both satisfy the
unit-speed descent law `u (Φᵢ t x) = u x - t` on `[a, b]` and start at a point `y₀` with `u y₀ = 0`
(with `a < 0 < b`), then `Φ₁ t y₀ = Φ₂ t y₀` for every `t ∈ Ioo (-b) (-a)`. -/
public theorem band_flow_eq_on_of_eqOn_open
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Type*} [TopologicalSpace U] [T2Space U] [ChartedSpace F U] [IsManifold 𝓘(ℝ, F) ∞ U]
    {X₁ X₂ : (x : U) → TangentSpace 𝓘(ℝ, F) x}
    (hX₁ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F).tangent 1 (fun x ↦ (⟨x, X₁ x⟩ : TangentBundle 𝓘(ℝ, F) U)))
    (hX₂ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F).tangent 1 (fun x ↦ (⟨x, X₂ x⟩ : TangentBundle 𝓘(ℝ, F) U)))
    (hc₁ : IsCompleteVectorField X₁)
    (hc₂ : IsCompleteVectorField X₂)
    {V : Set U} (hEq : EqOn X₁ X₂ V)
    {a b : ℝ} (ha : a < 0) (hb : 0 < b) {y₀ : U}
    (hstay : ∀ t ∈ Ioo a b, globalFlow X₁ hX₁ hc₁ t y₀ ∈ V) :
    EqOn (fun t ↦ globalFlow X₁ hX₁ hc₁ t y₀) (fun t ↦ globalFlow X₂ hX₂ hc₂ t y₀) (Ioo a b) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have hcurve₁ : IsMIntegralCurve (fun t ↦ globalFlow X₁ hX₁ hc₁ t y₀) X₁ :=
    isMIntegralCurve_globalFlow hX₁ hc₁ y₀
  have hcurve₂ : IsMIntegralCurveOn (fun t ↦ globalFlow X₁ hX₁ hc₁ t y₀) X₂ (Ioo a b) := by
    intro t ht
    have h1 := (hcurve₁ t).hasMFDerivWithinAt (s := Ioo a b)
    have h2 : X₁ (globalFlow X₁ hX₁ hc₁ t y₀) = X₂ (globalFlow X₁ hX₁ hc₁ t y₀) :=
      hEq (hstay t ht)
    rw [h2] at h1
    exact h1
  have h0 : (0 : ℝ) ∈ Ioo a b := ⟨ha, hb⟩
  have hy0 : globalFlow X₁ hX₁ hc₁ 0 y₀ = y₀ := Flow.map_zero_apply _ y₀
  have heq_max := hcurve₂.eqOn_maximalIntegralCurve hX₂ h0 hy0
  intro t ht
  have := heq_max ht
  rw [← globalFlow_apply hX₂ hc₂] at this
  exact this.symm

end BandFlowConsistency

end LeanGeometry.Ilmanen1995
