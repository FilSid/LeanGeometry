module

public import LeanGeometry.Ilmanen1995.EmbeddedAnnularEndComponents
public import LeanGeometry.Ilmanen1995.EmbeddedEndSingleSheet
public import LeanGeometry.Ilmanen1995.EmbeddedRegularLocusTheorem
public import LeanGeometry.Ilmanen1995.BranchedEndInstance
public import LeanGeometry.Ilmanen1995.FlatStationaryTangent
public import LeanGeometry.Ilmanen1995.IntegralFlatTangent
public import LeanGeometry.Ilmanen1995.IntegralPlaneTangents
public import LeanGeometry.Ilmanen1995.PlaneSumSupport
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Flatness and Unit Density of Embedded Annular Ends (Ilmanen 1995, Theorem 2)

This module supplies the end-flatness and unit-density lemmas needed to remove
`hSingle` from `Theorem2EmbeddedSmoothness.lean`:

1. `approaching_components_card_le_density`: for any valid decomposition of
   `spt ‖W‖ ∩ (ball q r₀ \ {q})` into `s` separated approaching components with
   positive integer multiplicities `m h ≥ 1`, we have `s ≤ n_q` where `θ q = n_q`.
2. `inner_radial_fderiv_eq_zero_of_isLocalMin`: Fermat condition at a local
   minimum of `w ↦ ‖G w - q‖^2` on a differentiable patch `G : Plane → E`.
3. `exists_min_dist_of_not_mem_closure`: if `q ∉ closure D` for a connected
   component `D` of `S ∩ (ball q r \ {q})`, then `‖· - q‖` attains a positive
   minimum on `D`.
4. `mem_closure_component_of_radial_proj_ne_zero`: if `T_z.val (z - q) ≠ 0` at
   every `z ∈ spt ‖W‖ ∩ (ball q r_rad \ {q})` where `W` is smooth embedded, then
   every connected component of `spt ‖W‖ ∩ (ball q r \ {q})` (`r ≤ r_rad`) has
   `q` in its closure.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold NNReal Real Topology

section MaximalComponents

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- For a valid separated approaching-component decomposition of
`spt ‖W‖ ∩ (ball q r₀ \ {q})` with multiplicities `m h ≥ 1` and `‖W‖ {q} = 0`,
the component count `s` is bounded above by the integer density `n_q` at `q`
(where `θ q = (n_q : ℝ)`). -/
public theorem approaching_components_card_le_density
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    {θ : E → ℝ} {q : E} {r₀ : ℝ} {s : ℕ}
    {A W_sep : Fin s → Set E} {m : Fin s → ℕ}
    (hr₀_pos : 0 < r₀)
    (hW : IsWeakStaticSurfaceShrinker W)
    (hInt : HasIntegralPlaneTangents W θ)
    (hq_supp : q ∈ (surfaceVarifoldMass W).support)
    (_hq_zero : surfaceVarifoldMass W {q} = 0)
    (hWspec : ∀ h, IsOpen (W_sep h) ∧ W_sep h ⊆ ball q r₀ \ {q})
    (hSuppW : ∀ h, (surfaceVarifoldMass W).support ∩ W_sep h = A h)
    (hApp : ∀ h, A h ⊆ ball q r₀ \ {q} ∧ q ∈ closure (A h))
    (hm_const : ∀ h, 1 ≤ m h ∧ ∀ x ∈ A h, θ x = (m h : ℝ))
    (hWdisj : Pairwise fun h₁ h₂ ↦ Disjoint (W_sep h₁) (W_sep h₂))
    (hcover : (surfaceVarifoldMass W).support ∩ (ball q r₀ \ {q}) = ⋃ h, A h) :
    ∀ n_q : ℕ, θ q = (n_q : ℝ) → s ≤ n_q := by
  intro n_q hθq
  have : IsFiniteMeasureOnCompacts (surfaceVarifoldMass W) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass W
  have hAW : ∀ h, A h ⊆ W_sep h := fun h y hy ↦ ((hSuppW h).symm ▸ hy).2
  have hrel : ∀ h : Fin s, closure (A h) ∩ ball q r₀ ⊆ A h ∪ {q} := by
    intro h y ⟨hycl, hyb⟩
    by_cases hyq : y = q
    · exact Or.inr hyq
    · left
      have hyS : y ∈ (surfaceVarifoldMass W).support :=
        Measure.isClosed_support.closure_subset_iff.mpr
          (fun z hz ↦ ((hSuppW h).symm ▸ hz).1) hycl
      have hy_union : y ∈ ⋃ h', A h' := by
        rw [← hcover]; exact ⟨hyS, hyb, hyq⟩
      obtain ⟨h', hyh'⟩ := mem_iUnion.mp hy_union
      by_cases heq : h' = h
      · exact heq ▸ hyh'
      · have hyW' : y ∈ W_sep h' := hAW h' hyh'
        obtain ⟨z, hzW', hzA⟩ := _root_.mem_closure_iff.mp hycl (W_sep h') (hWspec h').1 hyW'
        exact False.elim (Set.disjoint_left.mp (hWdisj heq) hzW' (hAW h hzA))
  let V_comp : Fin s → Measure (SurfaceVarifoldPoint E) := fun h ↦
    ((m h : ℝ≥0∞))⁻¹ • W.restrict (Prod.fst ⁻¹' W_sep h)
  have hden_ge : ∀ h : Fin s, ∃ θ_c : ℝ,
      1 ≤ θ_c ∧
      Tendsto (fun r ↦ (surfaceVarifoldMass (V_comp h)).real (ball q r) / (Real.pi * r ^ 2))
        (𝓝[>] 0) (𝓝 θ_c) := by
    intro h
    obtain ⟨hm_pos, hθm⟩ := hm_const h
    have hinv_le : ((m h : ℝ≥0∞))⁻¹ ≤ 1 := by
      rw [ENNReal.inv_le_one]; exact_mod_cast hm_pos
    have : IsFiniteMeasureOnCompacts (V_comp h) := by
      refine ⟨fun K hK ↦ ?_⟩
      calc V_comp h K
          = ((m h : ℝ≥0∞))⁻¹ * W.restrict (Prod.fst ⁻¹' W_sep h) K := by
            simp [V_comp, smul_apply, smul_eq_mul]
        _ ≤ 1 * W K := mul_le_mul' hinv_le (Measure.restrict_le_self _)
        _ = W K := one_mul _
        _ < ⊤ := hK.measure_lt_top
    have hV_le : (V_comp h).restrict (Prod.fst ⁻¹' ball q r₀) ≤ W := by
      intro S'
      calc (V_comp h).restrict (Prod.fst ⁻¹' ball q r₀) S'
          ≤ V_comp h S' := Measure.restrict_le_self _
        _ = ((m h : ℝ≥0∞))⁻¹ * W.restrict (Prod.fst ⁻¹' W_sep h) S' := by
            simp [V_comp, smul_apply, smul_eq_mul]
        _ ≤ 1 * W S' := mul_le_mul' hinv_le (Measure.restrict_le_self _)
        _ = W S' := one_mul _
    have hClopen : ∀ x ∈ (surfaceVarifoldMass W).support ∩ (ball q r₀ \ {q}),
        x ∈ closure ((surfaceVarifoldMass W).support ∩ W_sep h) → x ∈ W_sep h := by
      intro x ⟨_, hxb, hxne⟩ hxcl
      rw [hSuppW h] at hxcl
      rcases hrel h ⟨hxcl, hxb⟩ with hmem | heq
      · exact hAW h hmem
      · exact False.elim (hxne heq)
    have hV_shrink_punct : IsWeakStaticSurfaceShrinkerOn (V_comp h) (ball q r₀ \ {q}) :=
      (isWeakStaticSurfaceShrinkerOn_of_separated_component
        hW (isOpen_ball.sdiff isClosed_singleton) (hWspec h).1 (hWspec h).2 hClopen hm_pos).2.2
    have hV_shrink_ball : IsWeakStaticSurfaceShrinkerOn (V_comp h) (ball q r₀) :=
      isWeakStaticSurfaceShrinkerOn_ball_of_le_shrinker hW q hr₀_pos hV_le hV_shrink_punct
    obtain ⟨θ_c, _, hθ_c⟩ := exists_finite_local_areaDensity hr₀_pos hV_shrink_ball
    have hθ_ge : 1 ≤ θ_c :=
      component_density_ge_one_at_center hr₀_pos hV_shrink_ball (hApp h).2
        (fun y hyA ↦ component_density_tendsto_one_at_mem hInt hm_pos (hWspec h).1
          (fun z hz ↦ hθm z ((hSuppW h).symm ▸ hz))
          ⟨((hSuppW h).symm ▸ hyA).1, hAW h hyA⟩)
        hθ_c
    exact ⟨θ_c, hθ_ge, hθ_c⟩
  choose θ_c hθ_ge hθ_lim using hden_ge
  have hmass_sum : ∀ r ∈ Ioo (0 : ℝ) r₀,
      ∑ h : Fin s, (surfaceVarifoldMass (V_comp h)).real (ball q r) ≤
        (surfaceVarifoldMass W).real (ball q r) := by
    intro r hr
    have hle_each : ∀ h : Fin s,
        surfaceVarifoldMass (V_comp h) (ball q r) ≤
          surfaceVarifoldMass W (ball q r ∩ W_sep h) := by
      intro h
      obtain ⟨hm_pos, _⟩ := hm_const h
      have hinv_le : ((m h : ℝ≥0∞))⁻¹ ≤ 1 := by
        rw [ENNReal.inv_le_one]; exact_mod_cast hm_pos
      have heq : surfaceVarifoldMass (V_comp h) (ball q r) =
          ((m h : ℝ≥0∞))⁻¹ * surfaceVarifoldMass W (ball q r ∩ W_sep h) := by
        unfold surfaceVarifoldMass
        rw [Measure.map_smul, smul_apply, smul_eq_mul,
          Measure.map_apply measurable_fst isOpen_ball.measurableSet,
          Measure.restrict_apply (isOpen_ball.measurableSet.preimage measurable_fst),
          Measure.map_apply measurable_fst (isOpen_ball.inter (hWspec h).1).measurableSet,
          preimage_inter]
        exact measurable_fst.aemeasurable
      rw [heq]
      calc ((m h : ℝ≥0∞))⁻¹ * surfaceVarifoldMass W (ball q r ∩ W_sep h)
          ≤ 1 * surfaceVarifoldMass W (ball q r ∩ W_sep h) := mul_le_mul' hinv_le le_rfl
        _ = surfaceVarifoldMass W (ball q r ∩ W_sep h) := one_mul _
    have hdisj_i : Pairwise fun h₁ h₂ : Fin s ↦
        Disjoint (ball q r ∩ W_sep h₁) (ball q r ∩ W_sep h₂) :=
      fun _ _ hne ↦ (hWdisj hne).mono inter_subset_right inter_subset_right
    have hmeas_i : ∀ h : Fin s, MeasurableSet (ball q r ∩ W_sep h) :=
      fun h ↦ isOpen_ball.measurableSet.inter (hWspec h).1.measurableSet
    have hsum_enn : ∑ h : Fin s, surfaceVarifoldMass (V_comp h) (ball q r) ≤
        surfaceVarifoldMass W (ball q r) := by
      calc ∑ h : Fin s, surfaceVarifoldMass (V_comp h) (ball q r)
          ≤ ∑ h : Fin s, surfaceVarifoldMass W (ball q r ∩ W_sep h) :=
            Finset.sum_le_sum fun h _ ↦ hle_each h
        _ = ∑' h : Fin s, surfaceVarifoldMass W (ball q r ∩ W_sep h) :=
            (tsum_fintype _).symm
        _ = surfaceVarifoldMass W (⋃ h : Fin s, (ball q r ∩ W_sep h)) :=
            (measure_iUnion hdisj_i hmeas_i).symm
        _ ≤ surfaceVarifoldMass W (ball q r) :=
            measure_mono (iUnion_subset fun _ ↦ inter_subset_left)
    have hfin_each : ∀ h : Fin s, surfaceVarifoldMass (V_comp h) (ball q r) ≠ ⊤ := fun h ↦ by
      have : surfaceVarifoldMass (V_comp h) (ball q r) ≤ surfaceVarifoldMass W (ball q r) :=
        (hle_each h).trans (measure_mono inter_subset_left)
      exact ne_top_of_le_ne_top measure_ball_lt_top.ne this
    simp only [Measure.real]
    rw [← ENNReal.toReal_sum (fun h _ ↦ hfin_each h)]
    exact ENNReal.toReal_mono measure_ball_lt_top.ne hsum_enn
  have hW_lim : Tendsto (fun r ↦ (surfaceVarifoldMass W).real (ball q r) / (Real.pi * r ^ 2))
      (𝓝[>] 0) (𝓝 (n_q : ℝ)) := by
    have := (hInt q hq_supp).2.1
    rwa [hθq] at this
  have hsum_lim : Tendsto (fun r ↦
      ∑ h : Fin s, (surfaceVarifoldMass (V_comp h)).real (ball q r) / (Real.pi * r ^ 2))
      (𝓝[>] 0) (𝓝 (∑ h : Fin s, θ_c h)) := by
    have haux : ∀ (t : Finset (Fin s)),
        Tendsto (fun r ↦ ∑ h ∈ t, (surfaceVarifoldMass (V_comp h)).real (ball q r) / (Real.pi * r ^ 2))
          (𝓝[>] 0) (𝓝 (∑ h ∈ t, θ_c h)) := by
      intro t
      classical
      induction t using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
      | @insert a t' ha ih =>
          simp only [Finset.sum_insert ha]
          exact (hθ_lim a).add ih
    exact haux Finset.univ
  have hle_lim : ∑ h : Fin s, θ_c h ≤ (n_q : ℝ) := by
    refine le_of_tendsto_of_tendsto hsum_lim hW_lim ?_
    filter_upwards [Ioo_mem_nhdsGT hr₀_pos] with r hr
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (hmass_sum r hr) (by positivity)
  have hs_le : (s : ℝ) ≤ ∑ h : Fin s, θ_c h := by
    calc (s : ℝ) = ∑ _h : Fin s, (1 : ℝ) := by simp
      _ ≤ ∑ h : Fin s, θ_c h := Finset.sum_le_sum fun h _ ↦ hθ_ge h
  exact_mod_cast hs_le.trans hle_lim

end MaximalComponents

section RadialNonCriticality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

local notation "Plane" => ℝ × ℝ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- At a local minimum of `z ↦ ‖z - q‖^2` on a differentiable parametrized
patch `G : Plane → E` passing through `z_* = G w_*`, the radial vector `z_* - q`
is orthogonal to `range (fderiv ℝ G w_*)`. -/
public theorem inner_radial_fderiv_eq_zero_of_isLocalMin
    {G : Plane → E} {V : Set Plane} (hV_open : IsOpen V)
    {w₀ : Plane} (hw₀ : w₀ ∈ V) {q : E}
    (hG : DifferentiableAt ℝ G w₀)
    (hmin : ∀ w ∈ V, ‖G w₀ - q‖ ^ 2 ≤ ‖G w - q‖ ^ 2) :
    ∀ v : Plane, ⟪G w₀ - q, fderiv ℝ G w₀ v⟫_ℝ = 0 := by
  have hlocal : IsLocalMin (fun w : Plane ↦ ‖G w - q‖ ^ 2) w₀ := by
    filter_upwards [hV_open.mem_nhds hw₀] with w hw
    exact hmin w hw
  have hsub : HasFDerivAt (fun w : Plane ↦ G w - q) (fderiv ℝ G w₀) w₀ :=
    hG.hasFDerivAt.sub_const q
  have hnorm_sq : HasFDerivAt (fun w : Plane ↦ ‖G w - q‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (G w₀ - q) ∘L fderiv ℝ G w₀) w₀ := by
    have hinner := hsub.inner ℝ hsub
    have hcongr : (fun w : Plane ↦ ‖G w - q‖ ^ 2) = fun w ↦ ⟪G w - q, G w - q⟫_ℝ :=
      funext fun w ↦ (real_inner_self_eq_norm_sq _).symm
    rw [hcongr]
    refine hinner.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, smul_eq_mul, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply]
    rw [real_inner_comm (fderiv ℝ G w₀ v) (G w₀ - q)]
    ring
  have hzero : (2 : ℝ) • innerSL ℝ (G w₀ - q) ∘L fderiv ℝ G w₀ = 0 :=
    hlocal.hasFDerivAt_eq_zero hnorm_sq
  intro v
  have hv := congrArg (fun L : Plane →L[ℝ] ℝ ↦ L v) hzero
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul, zero_apply] at hv
  linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If `D` is a connected component of `S ∩ (ball q r \ {q})` (where `S` is
closed in `E`), `q ∉ closure D`, and `D` is nonempty, then `z ↦ ‖z - q‖` attains
a strictly positive minimum on `D` at some point `z_* ∈ D`. -/
public theorem exists_min_dist_of_not_mem_closure [ProperSpace E]
    {S : Set E} (hS_closed : IsClosed S) {q : E} {r : ℝ}
    {x₀ : E} (hx₀ : x₀ ∈ S ∩ (ball q r \ {q}))
    (hnot_cl : q ∉ closure (connectedComponentIn (S ∩ (ball q r \ {q})) x₀)) :
    ∃ z ∈ connectedComponentIn (S ∩ (ball q r \ {q})) x₀,
      0 < ‖z - q‖ ∧
      ∀ y ∈ connectedComponentIn (S ∩ (ball q r \ {q})) x₀, ‖z - q‖ ≤ ‖y - q‖ := by
  let D := connectedComponentIn (S ∩ (ball q r \ {q})) x₀
  have hx₀D : x₀ ∈ D := mem_connectedComponentIn hx₀
  let ρ := ‖x₀ - q‖
  have hρ_lt : ρ < r := by simpa [ρ, dist_eq_norm] using mem_ball.mp hx₀.2.1
  let K : Set E := closure D ∩ closedBall q ρ
  have hK_compact : IsCompact K :=
    (isCompact_closedBall q ρ).of_isClosed_subset
      (isClosed_closure.inter isClosed_closedBall) inter_subset_right
  have hK_ne : K.Nonempty := ⟨x₀, subset_closure hx₀D, mem_closedBall.mpr (by simp [ρ, dist_eq_norm])⟩
  obtain ⟨z, ⟨hz_cl, hz_cb⟩, hz_min⟩ :=
    hK_compact.exists_isMinOn hK_ne (continuous_id.sub continuous_const |>.norm.continuousOn)
  have hz_ne : z ≠ q := by
    intro heq
    rw [heq] at hz_cl
    exact hnot_cl hz_cl
  have hz_pos : 0 < ‖z - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne)
  have hz_ball : z ∈ ball q r :=
    mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hz_cb) hρ_lt)
  have hz_S : z ∈ S :=
    hS_closed.closure_subset_iff.mpr
      (fun y hy ↦ (connectedComponentIn_subset (S ∩ (ball q r \ {q})) x₀ hy).1) hz_cl
  have hz_in : z ∈ S ∩ (ball q r \ {q}) := ⟨hz_S, hz_ball, hz_ne⟩
  have hz_D : z ∈ D := by
    have hcl_conn : IsPreconnected (closure D) := isPreconnected_connectedComponentIn.closure
    -- Since `z ∈ closure D ∩ (S ∩ (ball q r \ {q}))` and `D` is a connected component
    -- of `S ∩ (ball q r \ {q})`, `D ∪ {z}` is connected and contained in `S ∩ (ball q r \ {q})`.
    have hsub_cl : insert z D ⊆ closure D := insert_subset hz_cl subset_closure
    have hconn_ins : IsPreconnected (insert z D) :=
      isPreconnected_connectedComponentIn.subset_closure (subset_insert z D) hsub_cl
    have hins_sub : insert z D ⊆ S ∩ (ball q r \ {q}) :=
      insert_subset hz_in (connectedComponentIn_subset _ _)
    exact hconn_ins.subset_connectedComponentIn (mem_insert_of_mem z hx₀D) hins_sub
      (mem_insert z D)
  refine ⟨z, hz_D, hz_pos, fun y hy ↦ ?_⟩
  by_cases hyρ : dist y q ≤ ρ
  · exact hz_min ⟨subset_closure hy, mem_closedBall.mpr hyρ⟩
  · push Not at hyρ
    have hz_le_ρ : ‖z - q‖ ≤ ρ := by simpa [dist_eq_norm] using mem_closedBall.mp hz_cb
    have hy_gt_ρ : ρ < ‖y - q‖ := by simpa [dist_eq_norm] using hyρ
    linarith

omit [BorelSpace E] in
/-- If every point `z ∈ spt ‖W‖ ∩ (ball q r_rad \ {q})` is a smooth embedded
shrinker point whose unique strong tangent plane `T_z` satisfies
`T_z.val (z - q) ≠ 0`, then for any `0 < r ≤ r_rad`, every connected component
of `spt ‖W‖ ∩ (ball q r \ {q})` has `q` in its closure. -/
public theorem mem_closure_component_of_radial_proj_ne_zero
    {W : Measure (SurfaceVarifoldPoint E)}
    {q : E} {r_rad r : ℝ} (hr_le : r ≤ r_rad)
    (hSmooth : ∀ z ∈ (surfaceVarifoldMass W).support ∩ (ball q r_rad \ {q}),
      IsSmoothEmbeddedShrinkerAt W z)
    (hRad : ∀ z ∈ (surfaceVarifoldMass W).support ∩ (ball q r_rad \ {q}),
      ∀ P : SurfacePlane E,
        HasStrongSurfaceTangent (surfaceVarifoldMass W).support z P →
        P.val (z - q) ≠ 0)
    {x₀ : E} (hx₀ : x₀ ∈ (surfaceVarifoldMass W).support ∩ (ball q r \ {q})) :
    q ∈ closure (connectedComponentIn ((surfaceVarifoldMass W).support ∩ (ball q r \ {q})) x₀) := by
  by_contra hnot_cl
  let D := connectedComponentIn ((surfaceVarifoldMass W).support ∩ (ball q r \ {q})) x₀
  obtain ⟨z, hzD, _, hz_min⟩ :=
    exists_min_dist_of_not_mem_closure Measure.isClosed_support hx₀ hnot_cl
  have hz_in : z ∈ (surfaceVarifoldMass W).support ∩ (ball q r \ {q}) :=
    connectedComponentIn_subset _ _ hzD
  have hz_rad : z ∈ (surfaceVarifoldMass W).support ∩ (ball q r_rad \ {q}) :=
    ⟨hz_in.1, ball_subset_ball hr_le hz_in.2.1, hz_in.2.2⟩
  obtain ⟨U₀, V_z, hU₀_open, hzU₀, hsupp_eq, hunit⟩ := hSmooth z hz_rad
  obtain ⟨U, p, V, G, _, hchart, hz_ch, hUU₀, _, _, _, hG_sm, _, htan, _, _⟩ := hunit
  obtain ⟨hpz, hGz⟩ := hchart.regular.1 z hz_ch
  have hU_open : IsOpen U := hchart.1
  have hV_open : IsOpen V := hchart.2.1
  let O := U ∩ U₀ ∩ (ball q r \ {q})
  have hO_open : IsOpen O := (hU_open.inter hU₀_open).inter (isOpen_ball.sdiff isClosed_singleton)
  have hzO : z ∈ O := ⟨⟨hz_ch.2, hzU₀⟩, hz_in.2⟩
  have hG_cont : ContinuousAt G (p z) :=
    hG_sm.continuousOn.continuousAt (hV_open.mem_nhds hpz)
  have hpre_nhds : G ⁻¹' O ∩ V ∈ 𝓝 (p z) :=
    inter_mem (hG_cont.preimage_mem_nhds (by rw [hGz]; exact hO_open.mem_nhds hzO)) (hV_open.mem_nhds hpz)
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp hpre_nhds
  let V' := ball (p z) ρ
  have hG_image_sub : G '' V' ⊆ (surfaceVarifoldMass W).support ∩ (ball q r \ {q}) := by
    rintro _ ⟨w, hw, rfl⟩
    have hw_mem := hρ_sub hw
    have hwV : w ∈ V := hw_mem.2
    have hwO : G w ∈ O := hw_mem.1
    have hw_Vz : G w ∈ (surfaceVarifoldMass V_z).support := (hchart.regular.2.2 w hwV).1.1
    have hw_W : G w ∈ (surfaceVarifoldMass W).support := by
      have : G w ∈ (surfaceVarifoldMass V_z).support ∩ U₀ := ⟨hw_Vz, hwO.1.2⟩
      rw [← hsupp_eq] at this
      exact this.1
    exact ⟨hw_W, hwO.2⟩
  have hG_image_conn : IsConnected (G '' V') :=
    (convex_ball (p z) ρ).isConnected (nonempty_ball.mpr hρ_pos) |>.image G
      (hG_sm.continuousOn.mono fun w hw ↦ (hρ_sub hw).2)
  have hz_image : z ∈ G '' V' := ⟨p z, mem_ball_self hρ_pos, hGz⟩
  have hG_image_D : G '' V' ⊆ D := by
    intro y hy
    have hD_eq : D = connectedComponentIn ((surfaceVarifoldMass W).support ∩ (ball q r \ {q})) z :=
      connectedComponentIn_eq hzD
    rw [hD_eq]
    exact hG_image_conn.isPreconnected.subset_connectedComponentIn hz_image hG_image_sub hy
  have hG_diff : DifferentiableAt ℝ G (p z) :=
    (hG_sm.contDiffAt (hV_open.mem_nhds hpz)).differentiableAt (by simp)
  have hmin_w : ∀ w ∈ V', ‖G (p z) - q‖ ^ 2 ≤ ‖G w - q‖ ^ 2 := by
    intro w hw
    rw [hGz]
    exact pow_le_pow_left₀ (norm_nonneg _) (hz_min (G w) (hG_image_D ⟨w, hw, rfl⟩)) 2
  have horth : ∀ v : Plane, ⟪z - q, fderiv ℝ G (p z) v⟫_ℝ = 0 := by
    simpa only [hGz] using
      inner_radial_fderiv_eq_zero_of_isLocalMin isOpen_ball (mem_ball_self hρ_pos) hG_diff hmin_w
  let P : SurfacePlane E := chartSurfacePlane G (p z) (hchart.regular.2.2 (p z) hpz).2.2.2
  have hP_tan_Vz : HasStrongSurfaceTangent (surfaceVarifoldMass V_z).support z P := by
    rw [← hGz]
    exact (htan (p z) hpz P).mpr rfl
  have hP_tan_W : HasStrongSurfaceTangent (surfaceVarifoldMass W).support z P := by
    intro ε hε
    filter_upwards [hP_tan_Vz ε hε, hU₀_open.mem_nhds hzU₀] with y hy hyU₀ hyW
    have hy_in : y ∈ (surfaceVarifoldMass W).support ∩ U₀ := ⟨hyW, hyU₀⟩
    rw [hsupp_eq] at hy_in
    exact hy hy_in.1
  have hP_zero : P.val (z - q) = 0 := by
    let L := Submodule.span ℝ (range fun i : Fin 2 ↦ fderiv ℝ G (p z) (![(1, 0), (0, 1)] i))
    have hPval : P.val = L.starProjection := rfl
    have hmem_L : P.val (z - q) ∈ L := by
      rw [hPval]; exact Submodule.starProjection_apply_mem L (z - q)
    have horth_L : ∀ w ∈ L, ⟪z - q, w⟫_ℝ = 0 := by
      intro w hw
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
        (fun c a _ ha ↦ by rw [real_inner_smul_right, ha, mul_zero]) hw
      rintro _ ⟨i, rfl⟩
      exact horth _
    have hself : ⟪P.val (z - q), P.val (z - q)⟫_ℝ = 0 := by
      have h1 : ⟪z - q, P.val (z - q)⟫_ℝ = 0 := horth_L _ hmem_L
      have h2 : ⟪P.val (z - q), P.val (z - q)⟫_ℝ = ⟪z - q, P.val (z - q)⟫_ℝ := by
        rw [hPval]
        have := L.inner_starProjection_left_eq_right (z - q) (L.starProjection (z - q))
        simpa only [Submodule.starProjection_eq_self_iff.mpr
          (Submodule.starProjection_apply_mem L (z - q))] using this
      rw [h2, h1]
    exact inner_self_eq_zero.mp hself
  exact hRad z hz_rad P hP_tan_W hP_zero

end RadialNonCriticality

section TransversePlanes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- In a 3-dimensional real inner product space, any two distinct 2-planes
`P₁ ≠ P₂ : SurfacePlane E` share a unit vector `x₀ ∈ P₁ ∩ P₂`. -/
public theorem exists_unit_mem_inter_of_surfacePlane_ne
    (hdim : Module.finrank ℝ E = 3) {P₁ P₂ : SurfacePlane E} :
    ∃ x₀ : E, ‖x₀‖ = 1 ∧ P₁.val x₀ = x₀ ∧ P₂.val x₀ = x₀ := by
  obtain ⟨L₁, hL₁, hP₁⟩ := P₁.property
  obtain ⟨L₂, hL₂, hP₂⟩ := P₂.property
  have hsum : Module.finrank ℝ (L₁ ⊔ L₂ : Submodule ℝ E) +
      Module.finrank ℝ (L₁ ⊓ L₂ : Submodule ℝ E) =
      Module.finrank ℝ L₁ + Module.finrank ℝ L₂ :=
    Submodule.finrank_sup_add_finrank_inf_eq L₁ L₂
  have hsup_le : Module.finrank ℝ (L₁ ⊔ L₂ : Submodule ℝ E) ≤ 3 := by
    rw [← hdim]; exact Submodule.finrank_le (L₁ ⊔ L₂)
  have hinf_pos : 0 < Module.finrank ℝ (L₁ ⊓ L₂ : Submodule ℝ E) := by omega
  have hne : (L₁ ⊓ L₂ : Submodule ℝ E) ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at hinf_pos
    exact lt_irrefl 0 hinf_pos
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  refine ⟨‖v‖⁻¹ • v, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  · rw [← hP₁, Submodule.starProjection_eq_self_iff]
    exact Submodule.smul_mem L₁ _ hv_mem.1
  · rw [← hP₂, Submodule.starProjection_eq_self_iff]
    exact Submodule.smul_mem L₂ _ hv_mem.2

/-- In a finite-dimensional real inner product space, two distinct 2-planes
`L₁ ≠ L₂` with nonzero normals `ν₁ ∈ L₁ᗮ` and `ν₂ ∈ L₂ᗮ` meet every open ball
`ball x₀ ρ` centered at `x₀ ∈ L₁ ∩ L₂` in four open quadrants of strictly
positive Lebesgue measure. -/
public theorem volume_pos_sheetSide_inter_of_distinct_planes
    (hdim : Module.finrank ℝ E = 3)
    {L₁ L₂ : Submodule ℝ E} (hL₁ : Module.finrank ℝ L₁ = 2) (hL₂ : Module.finrank ℝ L₂ = 2)
    (hne : L₁ ≠ L₂)
    {ν₁ ν₂ : E} (hν₁_orth : ν₁ ∈ L₁ᗮ) (hν₂_orth : ν₂ ∈ L₂ᗮ)
    (hν₁_ne : ν₁ ≠ 0) (hν₂_ne : ν₂ ≠ 0)
    {x₀ : E} (hx₁ : x₀ ∈ L₁) (hx₂ : x₀ ∈ L₂)
    {ρ : ℝ} (hρ : 0 < ρ) (b₁ b₂ : Bool) :
    0 < (volume : Measure E)
      (ball x₀ ρ ∩ (sheetSide {z : E | ⟪z, ν₁⟫_ℝ < 0} b₁ ∩
        sheetSide {z : E | ⟪z, ν₂⟫_ℝ < 0} b₂)) := by
  -- Since `L₁ ≠ L₂` and both are 2D in 3D, neither normal is a scalar multiple of the other.
  have hli : LinearIndependent ℝ ![ν₁, ν₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : g 0 • ν₁ + g 1 • ν₂ = 0 := by simpa [Fin.sum_univ_two] using hg
    by_cases h0 : g 0 = 0
    · have h1 : g 1 = 0 := by
        rw [h0, zero_smul, zero_add] at hg'
        exact (smul_eq_zero.mp hg').resolve_right hν₂_ne
      intro i; fin_cases i <;> assumption
    · exfalso
      have hν₁_eq : ν₁ = (-(g 1 / g 0)) • ν₂ := by
        have : g 0 • ν₁ = -(g 1 • ν₂) := eq_neg_of_add_eq_zero_left hg'
        rw [← inv_smul_smul₀ h0 ν₁, this, smul_neg, smul_smul]
        simp [div_eq_inv_mul]
      have horth_eq : L₁ᗮ = L₂ᗮ := by
        have hd₁ : Module.finrank ℝ L₁ᗮ = 1 := by
          have := L₁.finrank_add_finrank_orthogonal; omega
        have hd₂ : Module.finrank ℝ L₂ᗮ = 1 := by
          have := L₂.finrank_add_finrank_orthogonal; omega
        have hle : L₁ᗮ ≤ L₂ᗮ := by
          have hsp1 : Submodule.span ℝ {ν₁} = L₁ᗮ :=
            Submodule.eq_of_le_of_finrank_eq
              ((Submodule.span_singleton_le_iff_mem ν₁ L₁ᗮ).mpr hν₁_orth)
              (by rw [finrank_span_singleton hν₁_ne, hd₁])
          rw [← hsp1, Submodule.span_singleton_le_iff_mem, hν₁_eq]
          exact Submodule.smul_mem L₂ᗮ _ hν₂_orth
        exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
      have hLeq : L₁ = L₂ := by
        have := congrArg (fun S : Submodule ℝ E ↦ Sᗮ) horth_eq
        simpa only [Submodule.orthogonal_orthogonal] using this
      exact hne hLeq
  -- Choose a vector `w` with prescribed strict signs of `⟪w, ν₁⟫` and `⟪w, ν₂⟫`.
  let s₁ : ℝ := if b₁ then -1 else 1
  let s₂ : ℝ := if b₂ then -1 else 1
  have hL_orth_ker : ∃ w : E, ⟪w, ν₁⟫_ℝ = s₁ ∧ ⟪w, ν₂⟫_ℝ = s₂ := by
    let f : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
      { toFun := fun c ↦ (⟪c.1 • ν₁ + c.2 • ν₂, ν₁⟫_ℝ, ⟪c.1 • ν₁ + c.2 • ν₂, ν₂⟫_ℝ)
        map_add' := fun a b ↦ by
          apply Prod.ext <;> simp [add_smul, inner_add_left] <;> ring
        map_smul' := fun r a ↦ by
          apply Prod.ext <;>
            simp [mul_smul, inner_add_left, real_inner_smul_left] <;> ring }
    have hfinj : Function.Injective f := by
      intro c₁ c₂ heq
      have hker : f (c₁ - c₂) = 0 := by rw [map_sub, heq, sub_self]
      have h1 : ⟪(c₁ - c₂).1 • ν₁ + (c₁ - c₂).2 • ν₂, ν₁⟫_ℝ = 0 := congrArg Prod.fst hker
      have h2 : ⟪(c₁ - c₂).1 • ν₁ + (c₁ - c₂).2 • ν₂, ν₂⟫_ℝ = 0 := congrArg Prod.snd hker
      have hself : ⟪(c₁ - c₂).1 • ν₁ + (c₁ - c₂).2 • ν₂,
          (c₁ - c₂).1 • ν₁ + (c₁ - c₂).2 • ν₂⟫_ℝ = 0 := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h1, h2]
        ring
      have hvec0 : (c₁ - c₂).1 • ν₁ + (c₁ - c₂).2 • ν₂ = 0 := inner_self_eq_zero.mp hself
      have hzero := (Fintype.linearIndependent_iff.mp hli) ![(c₁ - c₂).1, (c₁ - c₂).2]
        (by simpa [Fin.sum_univ_two] using hvec0)
      exact sub_eq_zero.mp (Prod.ext (hzero 0) (hzero 1))
    have hfsurj : Function.Surjective f := LinearMap.surjective_of_injective hfinj
    obtain ⟨c, hc⟩ := hfsurj (s₁, s₂)
    exact ⟨c.1 • ν₁ + c.2 • ν₂, congrArg Prod.fst hc, congrArg Prod.snd hc⟩
  obtain ⟨w, hw₁, hw₂⟩ := hL_orth_ker
  let t : ℝ := ρ / (2 * (‖w‖ + 1))
  have ht_pos : 0 < t := by positivity
  let z : E := x₀ + t • w
  have hz_ball : z ∈ ball x₀ ρ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hpos_d : 0 < ‖w‖ + 1 := by positivity
    calc t * ‖w‖ = ρ / 2 * (‖w‖ / (‖w‖ + 1)) := by dsimp [t]; field_simp [hpos_d.ne']
      _ < ρ / 2 * 1 := by
          apply mul_lt_mul_of_pos_left _ (half_pos hρ)
          rw [div_lt_one hpos_d]; linarith
      _ = ρ / 2 := mul_one _
      _ < ρ := half_lt_self hρ
  have hz₁ : ⟪z, ν₁⟫_ℝ = t * s₁ := by
    have hx0 : ⟪x₀, ν₁⟫_ℝ = 0 := (Submodule.mem_orthogonal L₁ ν₁).mp hν₁_orth x₀ hx₁
    rw [show z = x₀ + t • w from rfl, inner_add_left, hx0, zero_add, real_inner_smul_left, hw₁]
  have hz₂ : ⟪z, ν₂⟫_ℝ = t * s₂ := by
    have hx0 : ⟪x₀, ν₂⟫_ℝ = 0 := (Submodule.mem_orthogonal L₂ ν₂).mp hν₂_orth x₀ hx₂
    rw [show z = x₀ + t • w from rfl, inner_add_left, hx0, zero_add, real_inner_smul_left, hw₂]
  have hz_q1 : z ∈ interior (sheetSide {y : E | ⟪y, ν₁⟫_ℝ < 0} b₁) := by
    cases b₁ with
    | true =>
      have : IsOpen {y : E | ⟪y, ν₁⟫_ℝ < 0} :=
        isOpen_lt (continuous_id.inner continuous_const) continuous_const
      simpa only [sheetSide, ↓reduceIte, this.interior_eq, mem_ofPred_eq, hz₁, s₁] using
        show t * (-1) < 0 by linarith
    | false =>
      have hopen : IsOpen {y : E | 0 < ⟪y, ν₁⟫_ℝ} :=
        isOpen_lt continuous_const (continuous_id.inner continuous_const)
      have hsub : {y : E | 0 < ⟪y, ν₁⟫_ℝ} ⊆ sheetSide {y : E | ⟪y, ν₁⟫_ℝ < 0} false := by
        intro y hy hlt; change ⟪y, ν₁⟫_ℝ < 0 at hlt; change 0 < ⟪y, ν₁⟫_ℝ at hy; linarith
      exact interior_mono hsub (by
        rw [hopen.interior_eq]; change 0 < ⟪z, ν₁⟫_ℝ; rw [hz₁]; dsimp [s₁]; linarith)
  have hz_q2 : z ∈ interior (sheetSide {y : E | ⟪y, ν₂⟫_ℝ < 0} b₂) := by
    cases b₂ with
    | true =>
      have : IsOpen {y : E | ⟪y, ν₂⟫_ℝ < 0} :=
        isOpen_lt (continuous_id.inner continuous_const) continuous_const
      simpa only [sheetSide, ↓reduceIte, this.interior_eq, mem_ofPred_eq, hz₂, s₂] using
        show t * (-1) < 0 by linarith
    | false =>
      have hopen : IsOpen {y : E | 0 < ⟪y, ν₂⟫_ℝ} :=
        isOpen_lt continuous_const (continuous_id.inner continuous_const)
      have hsub : {y : E | 0 < ⟪y, ν₂⟫_ℝ} ⊆ sheetSide {y : E | ⟪y, ν₂⟫_ℝ < 0} false := by
        intro y hy hlt; change ⟪y, ν₂⟫_ℝ < 0 at hlt; change 0 < ⟪y, ν₂⟫_ℝ at hy; linarith
      exact interior_mono hsub (by
        rw [hopen.interior_eq]; change 0 < ⟪z, ν₂⟫_ℝ; rw [hz₂]; dsimp [s₂]; linarith)
  let O := ball x₀ ρ ∩ (interior (sheetSide {y : E | ⟪y, ν₁⟫_ℝ < 0} b₁) ∩
    interior (sheetSide {y : E | ⟪y, ν₂⟫_ℝ < 0} b₂))
  have hO_open : IsOpen O := isOpen_ball.inter (isOpen_interior.inter isOpen_interior)
  have hO_ne : O.Nonempty := ⟨z, hz_ball, hz_q1, hz_q2⟩
  have hO_pos : 0 < (volume : Measure E) O := hO_open.measure_pos volume hO_ne
  exact hO_pos.trans_le (measure_mono (inter_subset_inter_right _
    (inter_subset_inter interior_subset interior_subset)))

/-- Any stationary surface varifold `C_c` bounded above by a single-plane
multiple `N • P₀.markedArea` is itself a constant multiple of `P₀.area`. -/
public theorem stationary_mass_eq_plane_of_le_single_plane
    {C_c : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts C_c]
    (hstat : IsStationarySurfaceVarifold C_c)
    (P₀ : SurfacePlane E) {N : ℕ}
    (hle : C_c ≤ (N : ℝ≥0∞) • P₀.markedArea)
    {θ_c : ℝ}
    (hball : surfaceVarifoldMass C_c (ball 0 1) = ENNReal.ofReal (Real.pi * θ_c)) :
    surfaceVarifoldMass C_c = ENNReal.ofReal θ_c • P₀.area := by
  obtain ⟨L₀, hL₀, hLP₀⟩ := P₀.property
  have hsupp_sub : (surfaceVarifoldMass C_c).support ⊆ L₀ := by
    refine Measure.support_subset_of_isClosed L₀.isClosed_of_finiteDimensional ?_
    rw [mem_ae_iff]
    have hL₀c_meas : MeasurableSet (L₀ : Set E)ᶜ :=
      L₀.isClosed_of_finiteDimensional.measurableSet.compl
    have hle_c : surfaceVarifoldMass C_c (L₀ : Set E)ᶜ ≤
        ((N : ℝ≥0∞) • P₀.area) (L₀ : Set E)ᶜ := by
      unfold surfaceVarifoldMass
      rw [Measure.map_apply measurable_fst hL₀c_meas]
      calc C_c (Prod.fst ⁻¹' (L₀ : Set E)ᶜ)
          ≤ ((N : ℝ≥0∞) • P₀.markedArea) (Prod.fst ⁻¹' (L₀ : Set E)ᶜ) := hle _
        _ = (N : ℝ≥0∞) * P₀.area (L₀ : Set E)ᶜ := by
            rw [smul_apply, smul_eq_mul, SurfacePlane.markedArea]
            congr 1
            exact Measure.map_apply (measurable_id.prodMk measurable_const)
              (hL₀c_meas.preimage measurable_fst)
    have h0 : ((N : ℝ≥0∞) • P₀.area) (L₀ : Set E)ᶜ = 0 := by
      rw [smul_apply, smul_eq_mul, SurfacePlane.area, Measure.restrict_apply hL₀c_meas]
      have hempty : (L₀ : Set E)ᶜ ∩ {x | P₀.val x = x} = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_compl_iff, SetLike.mem_coe, mem_ofPred_eq,
          mem_empty_iff_false, iff_false, not_and]
        intro hx hfix
        rw [← hLP₀, Submodule.starProjection_eq_self_iff] at hfix
        exact hx hfix
      rw [hempty, measure_empty, mul_zero]
    exact le_antisymm (hle_c.trans_eq h0) bot_le
  have h := hstat.mass_eq_plane_of_support_subset L₀ hL₀ hsupp_sub hball
  have harea_eq : ((μHE[2] : Measure E).restrict L₀) = P₀.area := by
    unfold SurfacePlane.area
    congr 1
    ext x
    rw [← hLP₀]
    exact Submodule.starProjection_eq_self_iff.symm
  rwa [harea_eq] at h

end TransversePlanes

section SpatialTangentHelpers

local notation "Plane" => ℝ × ℝ

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- At any `q ∈ spt ‖W‖`, every positive sequence `r_n → 0⁺` has a subsequence
along which `parabolicSurfaceVarifoldRescale q (r_{φ n}) W` converges vaguely
to a nonzero Radon integral plane sum `C_W` of total multiplicity `θ q`. -/
public theorem exists_integral_spatial_tangent_of_blowup
    (S : ℕ → ProperImmersedSurfaceSlice M E)
    (h3 : ∀ i j, ContDiffOn ℝ 3 ((S i).position ∘ (S i).inverse j) ((S i).charts j).target)
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    {Λ : Measure E} [Λ.Regular] {θ : E → ℝ}
    (hV : VagueMeasureTendsto (fun i ↦ (S i).varifold) atTop W)
    (hΛ : VagueMeasureTendsto (fun i ↦ (S i).curvatureEnergyMeasure) atTop Λ)
    (hW : IsWeakStaticSurfaceShrinker W)
    (hInt : HasIntegralPlaneTangents W θ)
    {q : E} (hq_supp : q ∈ (surfaceVarifoldMass W).support)
    (r : ℕ → ℝ) (hr : ∀ j, 0 < r j) (hzero : Tendsto r atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (C_W : Measure (SurfaceVarifoldPoint E)),
      StrictMono φ ∧ C_W.Regular ∧ C_W ≠ 0 ∧
      VagueMeasureTendsto (fun j ↦ parabolicSurfaceVarifoldRescale q (r (φ j)) W) atTop C_W ∧
      IsIntegralPlaneSum C_W (θ q) := by
  obtain ⟨⟨n_q, hn_q_pos, hθq⟩, hden, _⟩ := hInt q hq_supp
  have hθ_pos : 0 < θ q := by rw [hθq]; positivity
  obtain ⟨φ, C_W, hφ, hreg, hne, ht, _, _, _⟩ :=
    exists_radon_spatial_tangent_of_positive_density W q r hr hzero hθ_pos hden
  let : C_W.Regular := hreg
  have hsum : IsIntegralPlaneSum C_W (θ q) :=
    isIntegralPlaneSum_of_vague_spatial_tangent S h3 hV hΛ hW q hθ_pos.le hden
      (r ∘ φ) (fun j ↦ hr (φ j)) (hzero.comp hφ.tendsto_atTop) ht
  exact ⟨φ, C_W, hφ, hreg, hne, ht, hsum⟩

omit [BorelSpace E] in
/-- If every connected component of `spt ‖W‖ ∩ (ball q r \ {q})` has `q` in its
closure and any two such approaching components coincide, then
`spt ‖W‖ ∩ (ball q r \ {q})` is preconnected. -/
public theorem isPreconnected_punctured_of_unique_approaching
    {W : Measure (SurfaceVarifoldPoint E)} {q : E} {r : ℝ}
    (hApp : ∀ x ∈ (surfaceVarifoldMass W).support ∩ (ball q r \ {q}),
      q ∈ closure (connectedComponentIn ((surfaceVarifoldMass W).support ∩ (ball q r \ {q})) x))
    (hUniq : ∀ x₁ x₂,
      x₁ ∈ (surfaceVarifoldMass W).support ∩ (ball q r \ {q}) →
      x₂ ∈ (surfaceVarifoldMass W).support ∩ (ball q r \ {q}) →
      q ∈ closure (connectedComponentIn ((surfaceVarifoldMass W).support ∩ (ball q r \ {q})) x₁) →
      q ∈ closure (connectedComponentIn ((surfaceVarifoldMass W).support ∩ (ball q r \ {q})) x₂) →
      connectedComponentIn ((surfaceVarifoldMass W).support ∩ (ball q r \ {q})) x₁ =
        connectedComponentIn ((surfaceVarifoldMass W).support ∩ (ball q r \ {q})) x₂) :
    IsPreconnected ((surfaceVarifoldMass W).support ∩ (ball q r \ {q})) := by
  intro U V hU hV hcov ⟨x₁, hx₁S, hx₁U⟩ ⟨x₂, hx₂S, hx₂V⟩
  have heq := hUniq x₁ x₂ hx₁S hx₂S (hApp x₁ hx₁S) (hApp x₂ hx₂S)
  have hx₂_in : x₂ ∈ connectedComponentIn ((surfaceVarifoldMass W).support ∩ (ball q r \ {q})) x₁ := by
    rw [heq]; exact mem_connectedComponentIn hx₂S
  exact (isPreconnected_connectedComponentIn U V hU hV
    ((connectedComponentIn_subset _ _).trans hcov)
    ⟨x₁, mem_connectedComponentIn hx₁S, hx₁U⟩
    ⟨x₂, hx₂_in, hx₂V⟩).mono (inter_subset_inter_left _ (connectedComponentIn_subset _ _))

end SpatialTangentHelpers

section MaximalScale

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Predicate asserting a valid separated approaching-component decomposition of
`spt ‖W‖ ∩ (ball q r₀ \ {q})` at some isolating scale `r₁ ∈ (0, r_init]` with
component count `s`. -/
public def HasApproachingDecompAtScale
    (W : Measure (SurfaceVarifoldPoint E)) (θ : E → ℝ) (q : E) (r_init : ℝ) (s : ℕ) : Prop :=
  ∃ (r₁ r₀ : ℝ) (A W_sep : Fin s → Set E) (m : Fin s → ℕ),
    0 < r₁ ∧ r₁ ≤ r_init ∧ 0 < r₀ ∧ r₀ < r₁ / 4 ∧ 1 ≤ s ∧
    (∀ h, IsOpen (W_sep h) ∧ W_sep h ⊆ ball q r₀ \ {q}) ∧
    (∀ h, (surfaceVarifoldMass W).support ∩ W_sep h = A h) ∧
    (∀ h, A h ⊆ ball q r₀ \ {q} ∧ q ∈ closure (A h)) ∧
    (∀ h, 1 ≤ m h ∧ ∀ x ∈ A h, θ x = (m h : ℝ)) ∧
    (Pairwise fun h₁ h₂ ↦ Disjoint (W_sep h₁) (W_sep h₂)) ∧
    (surfaceVarifoldMass W).support ∩ (ball q r₀ \ {q}) = ⋃ h, A h

/-- Among all valid isolating scales `r₁ ∈ (0, r_init]`, there exists one
maximizing the approaching component count `s`. -/
public theorem exists_maximal_approaching_components
    (hdim : Module.finrank ℝ E = 3)
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    {θ : E → ℝ} {q : E} {r_init : ℝ}
    (hr_pos : 0 < r_init) (hr_le : r_init ≤ 1) (hr_cond : (‖q‖ + r_init) * r_init < 2)
    (hW : IsWeakStaticSurfaceShrinker W)
    (hInt : HasIntegralPlaneTangents W θ)
    (hReg : ∀ p ∈ (surfaceVarifoldMass W).support ∩ (ball q r_init \ {q}),
      IsMultiplicitySmoothEmbeddedShrinkerAt W θ p)
    (hq_supp : q ∈ (surfaceVarifoldMass W).support)
    (hq_zero : surfaceVarifoldMass W {q} = 0) :
    ∃ s : ℕ, HasApproachingDecompAtScale W θ q r_init s ∧
      ∀ s' : ℕ, HasApproachingDecompAtScale W θ q r_init s' → s' ≤ s := by
  obtain ⟨⟨n_q, _, hθq⟩, _, _⟩ := hInt q hq_supp
  classical
  let s_max := Nat.findGreatest (HasApproachingDecompAtScale W θ q r_init) n_q
  have hle_nq : ∀ k, HasApproachingDecompAtScale W θ q r_init k → k ≤ n_q := by
    intro k ⟨_, r₀, A, W_sep, m, _, _, hr₀_pos, _, _, hWspec, hSuppW, hApp, hm_const,
      hWdisj, hcover⟩
    exact approaching_components_card_le_density hr₀_pos hW hInt hq_supp hq_zero
      hWspec hSuppW hApp hm_const hWdisj hcover n_q hθq
  obtain ⟨r₀, s₀, A₀, W₀, m₀, hr₀_pos, hr₀_lt, hs₀, hW₀, hS₀, hA₀, hm₀, hd₀, hc₀⟩ :=
    exists_finite_approaching_components_of_integral hdim hr_pos hr_le hr_cond
      hW hInt hReg hq_supp hq_zero
  have hex₀ : HasApproachingDecompAtScale W θ q r_init s₀ :=
    ⟨r_init, r₀, A₀, W₀, m₀, hr_pos, le_rfl, hr₀_pos, hr₀_lt, hs₀, hW₀, hS₀, hA₀, hm₀, hd₀, hc₀⟩
  have hmax : HasApproachingDecompAtScale W θ q r_init s_max :=
    Nat.findGreatest_spec (hle_nq s₀ hex₀) hex₀
  refine ⟨s_max, hmax, fun s' hs' ↦ ?_⟩
  exact Nat.le_findGreatest (hle_nq s' hs') hs'

omit [BorelSpace E] in
/-- Pigeonhole non-splitting lemma: if a decomposition `(A, W_sep)` at radius `r₀`
has maximal component count `s`, and `(A', W_sep')` is a refined decomposition at
radius `r₀' ≤ r₀` with count `s' ≤ s` whose components `A' h'` are each
preconnected and cover `spt ‖W‖ ∩ (ball q r₀' \ {q})`, then `s' = s` and every
`A h ∩ (ball q r₀' \ {q})` equals a unique `A' h'`. -/
public theorem unique_subcomponent_of_maximal
    {W : Measure (SurfaceVarifoldPoint E)} {q : E} {r₀ r₀' : ℝ} {s s' : ℕ}
    {A W_sep : Fin s → Set E} {A' : Fin s' → Set E}
    (hr₀'_pos : 0 < r₀') (hr₀'_le : r₀' ≤ r₀)
    (hWspec : ∀ h, IsOpen (W_sep h) ∧ W_sep h ⊆ ball q r₀ \ {q})
    (hSuppW : ∀ h, (surfaceVarifoldMass W).support ∩ W_sep h = A h)
    (hApp : ∀ h, A h ⊆ ball q r₀ \ {q} ∧ q ∈ closure (A h))
    (hWdisj : Pairwise fun h₁ h₂ ↦ Disjoint (W_sep h₁) (W_sep h₂))
    (hcover : (surfaceVarifoldMass W).support ∩ (ball q r₀ \ {q}) = ⋃ h, A h)
    (hApp' : ∀ h', A' h' ⊆ ball q r₀' \ {q} ∧ q ∈ closure (A' h'))
    (hPre' : ∀ h', IsPreconnected (A' h'))
    (hA'_sub_S : ∀ h', A' h' ⊆ (surfaceVarifoldMass W).support)
    (hcover' : (surfaceVarifoldMass W).support ∩ (ball q r₀' \ {q}) = ⋃ h', A' h')
    (hs_max : s' ≤ s) :
    s' = s ∧ ∀ h : Fin s, ∃! h' : Fin s', A' h' = A h ∩ (ball q r₀' \ {q}) := by
  have hAW : ∀ h, A h ⊆ W_sep h := fun h y hy ↦ ((hSuppW h).symm ▸ hy).2
  -- Every A' h' is contained in a unique A h.
  have hmap : ∀ h' : Fin s', ∃! h : Fin s, A' h' ⊆ A h := by
    intro h'
    have hne : (A' h').Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      have := (hApp' h').2
      simp [hempty] at this
    obtain ⟨x₀, hx₀⟩ := hne
    have hx₀_in : x₀ ∈ (surfaceVarifoldMass W).support ∩ (ball q r₀ \ {q}) :=
      ⟨hA'_sub_S h' hx₀, ⟨ball_subset_ball hr₀'_le ((hApp' h').1 hx₀).1, ((hApp' h').1 hx₀).2⟩⟩
    obtain ⟨h, hxh⟩ := mem_iUnion.mp (hcover ▸ hx₀_in)
    have hsub : A' h' ⊆ A h := by
      intro y hy
      by_contra hy_not
      have hy_in : y ∈ (surfaceVarifoldMass W).support ∩ (ball q r₀ \ {q}) :=
        ⟨hA'_sub_S h' hy, ⟨ball_subset_ball hr₀'_le ((hApp' h').1 hy).1, ((hApp' h').1 hy).2⟩⟩
      obtain ⟨h₂, hyh₂⟩ := mem_iUnion.mp (hcover ▸ hy_in)
      have hne_h : h₂ ≠ h := fun heq ↦ hy_not (heq ▸ hyh₂)
      let U := W_sep h
      let V := ⋃ (k : Fin s) (_ : k ≠ h), W_sep k
      have hU : IsOpen U := (hWspec h).1
      have hV : IsOpen V := isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦ (hWspec k).1
      have hsubUV : A' h' ⊆ U ∪ V := by
        intro z hz
        have hz_in : z ∈ (surfaceVarifoldMass W).support ∩ (ball q r₀ \ {q}) :=
          ⟨hA'_sub_S h' hz, ⟨ball_subset_ball hr₀'_le ((hApp' h').1 hz).1, ((hApp' h').1 hz).2⟩⟩
        obtain ⟨k, hzk⟩ := mem_iUnion.mp (hcover ▸ hz_in)
        by_cases hk : k = h
        · exact Or.inl (show z ∈ W_sep h from hk ▸ hAW k hzk)
        · exact Or.inr (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hk, hAW k hzk⟩⟩)
      have h1 : (A' h' ∩ U).Nonempty := ⟨x₀, hx₀, hAW h hxh⟩
      have h2 : (A' h' ∩ V).Nonempty :=
        ⟨y, hy, mem_iUnion.mpr ⟨h₂, mem_iUnion.mpr ⟨hne_h, hAW h₂ hyh₂⟩⟩⟩
      obtain ⟨z, _, hzU, hzV⟩ := hPre' h' U V hU hV hsubUV h1 h2
      obtain ⟨k, hk_ne, hzK⟩ := by simpa [V] using hzV
      exact Set.disjoint_left.mp (hWdisj hk_ne) hzK hzU
    refine ⟨h, hsub, fun h₂ hsub₂ ↦ ?_⟩
    by_contra hne_h
    exact Set.disjoint_left.mp (hWdisj hne_h) (hAW h₂ (hsub₂ hx₀)) (hAW h hxh)
  classical
  let f : Fin s' → Fin s := fun h' ↦ (hmap h').choose
  have hf_sub : ∀ h', A' h' ⊆ A (f h') := fun h' ↦ (hmap h').choose_spec.1
  have hf_uniq : ∀ h' h, A' h' ⊆ A h → h = f h' := fun h' h hh ↦ (hmap h').choose_spec.2 h hh
  -- f is surjective: each A h approaches q, so it meets ball q r₀' \ {q}.
  have hsurj : Function.Surjective f := by
    intro h
    obtain ⟨y, hyB, hyA⟩ := _root_.mem_closure_iff.mp (hApp h).2 (ball q r₀') isOpen_ball
      (mem_ball_self hr₀'_pos)
    have hy_in : y ∈ (surfaceVarifoldMass W).support ∩ (ball q r₀' \ {q}) :=
      ⟨((hSuppW h).symm ▸ hyA).1, hyB, (hApp h).1 hyA |>.2⟩
    obtain ⟨h', hyh'⟩ := mem_iUnion.mp (hcover' ▸ hy_in)
    have hfh' : f h' = h := by
      have := hf_sub h' hyh'
      by_contra hne_h
      exact Set.disjoint_left.mp (hWdisj hne_h) (hAW (f h') this) (hAW h hyA)
    exact ⟨h', hfh'⟩
  -- Since f : Fin s' → Fin s is surjective and s' ≤ s, s' = s and f is bijective.
  have hcard : s ≤ s' := by
    have := Fintype.card_le_of_surjective f hsurj
    simpa using this
  have hseq : s' = s := le_antisymm hs_max hcard
  have hbij : Function.Bijective f := by
    have hcard_eq : Fintype.card (Fin s') = Fintype.card (Fin s) := by simp [hseq]
    exact (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard_eq⟩
  refine ⟨hseq, fun h ↦ ?_⟩
  obtain ⟨h', hfh'⟩ := hsurj h
  have heq_set : A' h' = A h ∩ (ball q r₀' \ {q}) := by
    ext y
    constructor
    · intro hy
      exact ⟨hfh' ▸ hf_sub h' hy, (hApp' h').1 hy⟩
    · intro ⟨hyA, hyB⟩
      have hy_in : y ∈ (surfaceVarifoldMass W).support ∩ (ball q r₀' \ {q}) :=
        ⟨((hSuppW h).symm ▸ hyA).1, hyB⟩
      obtain ⟨h₂, hyh₂⟩ := mem_iUnion.mp (hcover' ▸ hy_in)
      have hfh₂ : f h₂ = h := by
        have := hf_sub h₂ hyh₂
        by_contra hne_h
        exact Set.disjoint_left.mp (hWdisj hne_h) (hAW (f h₂) this) (hAW h hyA)
      have hh₂_eq : h₂ = h' := hbij.1 (hfh₂.trans hfh'.symm)
      exact hh₂_eq ▸ hyh₂
  refine ⟨h', heq_set, fun h₂ hh₂ ↦ ?_⟩
  have hfh₂ : h = f h₂ := hf_uniq h₂ h (hh₂ ▸ inter_subset_left)
  exact hbij.1 (hfh₂.symm.trans hfh'.symm)

end MaximalScale

end LeanGeometry.Ilmanen1995
