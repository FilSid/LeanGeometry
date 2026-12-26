module

public import LeanGeometry.Ilmanen1995.EmbeddedAnnularEnds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Closure of embedded annular ends and punctured decomposition (Ilmanen 1995, Theorem 2)

Builds on the prebuilt infrastructure in `EmbeddedAnnularEnds.lean` and
`EmbeddedPointRemoval.lean` to prove:

1. `surfaceVarifoldMass_singleton_eq_zero`: from `HasSurfaceTangentGraph W A θ τ`,
   every singleton has zero spatial varifold mass (`‖W‖ {q} = 0`).
2. `exists_finite_approaching_components_of_integral`: finiteness and separation
   of approaching smooth components in `ball q r₀ \ {q}` directly from
   `IsWeakStaticSurfaceShrinkerOn.density_le_corrected_ratio` and
   `HasIntegralPlaneTangents W θ` (eliminating `ball_area_ratio_ge_eighth`).
3. `component_mass_restrict_eq_hausdorff`: on `ball q r₀`, the component
   varifold `V_h = m_h⁻¹ • W.restrict (Prod.fst ⁻¹' W_sep h)` has unit 2D
   Hausdorff mass restricted to its support.
4. `component_density_tendsto_one_at_mem`: at every `y ∈ spt ‖W‖ ∩ W_c`,
   the 2D area density of `V_c` at `y` equals `1`.
5. `exists_finite_local_areaDensity`: at `q`, the 2D area density `θ_h` of
   `V_h` exists and is finite and nonnegative.
6. `component_density_ge_one_at_center`: at `q`, `1 ≤ θ_h`.
7. `unique_embedded_annular_end_of_unit_density`: given `HasEmbeddedAnnularEndAt`
   for each approaching component, applies `HasEmbeddedAnnularEndAt.smooth_at_center`
   and `not_disjoint_punctured_of_unitSmoothShrinkerGraphs` to prove uniqueness
   `s = 1` and support equality on `ball q r₀`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Any varifold with a `HasSurfaceTangentGraph` representation assigns zero
spatial mass to every singleton. -/
public theorem surfaceVarifoldMass_singleton_eq_zero
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    (hg : HasSurfaceTangentGraph W A θ τ) (q : E) :
    surfaceVarifoldMass W {q} = 0 := by
  have : IsFiniteMeasureOnCompacts (surfaceVarifoldMass W) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass W
  have hden := (hg.2.2.2.2.2.2.2.2.2.2.1 q).2.2
  have hprod : Tendsto (fun r : ℝ ↦
      ((surfaceVarifoldMass W).real (ball q r) / (Real.pi * r ^ 2)) * (Real.pi * r ^ 2))
      (𝓝[>] 0) (𝓝 (θ q * 0)) :=
    hden.mul (by
      simpa using (((tendsto_id.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).pow 2).const_mul Real.pi))
  have hball_zero : Tendsto (fun r : ℝ ↦ (surfaceVarifoldMass W).real (ball q r))
      (𝓝[>] 0) (𝓝 0) := by
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hne : Real.pi * r ^ 2 ≠ 0 := mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 (ne_of_gt hr))
    field_simp [hne, hr.ne']
  have hreal0 : (surfaceVarifoldMass W).real {q} = 0 :=
    le_antisymm (ge_of_tendsto hball_zero (by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact measureReal_mono (singleton_subset_iff.mpr (mem_ball_self hr))
        measure_ball_lt_top.ne)) measureReal_nonneg
  have hfin : surfaceVarifoldMass W {q} ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne
      (measure_mono (singleton_subset_iff.mpr (mem_ball_self zero_lt_one)))
  exact (ENNReal.toReal_eq_zero_iff _).mp hreal0 |>.resolve_right hfin

/-- On an open set `W_c` where `θ = m` (`m > 0`) on `spt ‖W‖ ∩ W_c`, the
rescaled restricted varifold `V_c = m⁻¹ • W.restrict (Prod.fst ⁻¹' W_c)` has
unit 2D area density at every `y ∈ spt ‖W‖ ∩ W_c`. -/
public theorem component_density_tendsto_one_at_mem
    {W : Measure (SurfaceVarifoldPoint E)} {θ : E → ℝ}
    (hInt : HasIntegralPlaneTangents W θ)
    {W_c : Set E} {m : ℕ} (hm : 0 < m) (hWc_open : IsOpen W_c)
    (hθm : ∀ y ∈ (surfaceVarifoldMass W).support ∩ W_c, θ y = (m : ℝ))
    {y : E} (hy : y ∈ (surfaceVarifoldMass W).support ∩ W_c) :
    let V_c : Measure (SurfaceVarifoldPoint E) :=
      ((m : ℝ≥0∞))⁻¹ • W.restrict (Prod.fst ⁻¹' W_c)
    Tendsto (fun r : ℝ ↦ (surfaceVarifoldMass V_c).real (ball y r) / (Real.pi * r ^ 2))
      (𝓝[>] 0) (𝓝 1) := by
  intro V_c
  obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp hWc_open y hy.2
  have hmass_eq : ∀ r ∈ Ioo (0 : ℝ) δ,
      surfaceVarifoldMass V_c (ball y r) =
        ((m : ℝ≥0∞))⁻¹ * surfaceVarifoldMass W (ball y r) := by
    intro r hr
    have hsub : ball y r ⊆ W_c := (ball_subset_ball hr.2.le).trans hδsub
    unfold surfaceVarifoldMass
    rw [Measure.map_smul, smul_apply, smul_eq_mul,
      Measure.map_apply measurable_fst isOpen_ball.measurableSet,
      Measure.restrict_apply (isOpen_ball.measurableSet.preimage measurable_fst),
      Measure.map_apply measurable_fst isOpen_ball.measurableSet,
      inter_eq_self_of_subset_left (preimage_mono hsub)]
    exact measurable_fst.aemeasurable
  have hW_den : Tendsto (fun r : ℝ ↦
      (surfaceVarifoldMass W).real (ball y r) / (Real.pi * r ^ 2)) (𝓝[>] 0) (𝓝 (m : ℝ)) := by
    have := (hInt y hy.1).2.1
    rwa [hθm y hy] at this
  have hscaled : Tendsto (fun r : ℝ ↦
      (m : ℝ)⁻¹ * ((surfaceVarifoldMass W).real (ball y r) / (Real.pi * r ^ 2)))
      (𝓝[>] 0) (𝓝 1) := by
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    simpa [hm_ne] using hW_den.const_mul (m : ℝ)⁻¹
  refine hscaled.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have hreal_eq : (surfaceVarifoldMass V_c).real (ball y r) =
      (m : ℝ)⁻¹ * (surfaceVarifoldMass W).real (ball y r) := by
    simp only [Measure.real, hmass_eq r hr, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
  rw [hreal_eq, mul_div_assoc]

/-- **Step 2 (Finiteness of components & shrinking to approaching components)**:
On a sufficiently small punctured ball `ball q r₀ \ {q}` (`0 < r₀ < r₁ / 4`),
only finitely many connected components `A_0, ..., A_{s-1}` of
`(surfaceVarifoldMass W).support ∩ (ball q (r₁ / 2) \ {q})` meet `ball q r₀ \ {q}`;
every such component approaches `q` (`q ∈ closure A_h`), is separated by pairwise
disjoint open sets `W_sep h ⊆ ball q r₀ \ {q}`, has constant positive integer
multiplicity `m h ≥ 1`, and `1 ≤ s` when `q ∈ spt ‖W‖` and `‖W‖ {q} = 0`.

Uses `IsWeakStaticSurfaceShrinkerOn.density_le_corrected_ratio` and
`HasIntegralPlaneTangents W θ` directly (no `ball_area_ratio_ge_eighth`). -/
public theorem exists_finite_approaching_components_of_integral
    (hdim : Module.finrank ℝ E = 3)
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    {θ : E → ℝ} {q : E} {r₁ : ℝ}
    (hr₁_pos : 0 < r₁) (hr₁_le : r₁ ≤ 1) (hr₁_cond : (‖q‖ + r₁) * r₁ < 2)
    (hW : IsWeakStaticSurfaceShrinker W)
    (hInt : HasIntegralPlaneTangents W θ)
    (hReg : ∀ p ∈ (surfaceVarifoldMass W).support ∩ (ball q r₁ \ {q}),
      IsMultiplicitySmoothEmbeddedShrinkerAt W θ p)
    (hq_supp : q ∈ (surfaceVarifoldMass W).support)
    (hq_zero : surfaceVarifoldMass W {q} = 0) :
    ∃ (r₀ : ℝ) (s : ℕ) (A W_sep : Fin s → Set E) (m : Fin s → ℕ),
      0 < r₀ ∧ r₀ < r₁ / 4 ∧ 1 ≤ s ∧
      (∀ h, IsOpen (W_sep h) ∧ W_sep h ⊆ ball q r₀ \ {q}) ∧
      (∀ h, (surfaceVarifoldMass W).support ∩ W_sep h = A h) ∧
      (∀ h, A h ⊆ ball q r₀ \ {q} ∧ q ∈ closure (A h)) ∧
      (∀ h, 1 ≤ m h ∧ ∀ x ∈ A h, θ x = (m h : ℝ)) ∧
      (Pairwise fun h₁ h₂ ↦ Disjoint (W_sep h₁) (W_sep h₂)) ∧
      (surfaceVarifoldMass W).support ∩ (ball q r₀ \ {q}) = ⋃ h, A h := by
  have : IsFiniteMeasureOnCompacts (surfaceVarifoldMass W) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass W
  let S_half : Set E := (surfaceVarifoldMass W).support ∩ (ball q (r₁ / 2) \ {q})
  have hS_half_sub : S_half ⊆ (surfaceVarifoldMass W).support ∩ (ball q r₁ \ {q}) :=
    fun x hx ↦ ⟨hx.1, ball_subset_ball (by linarith) hx.2.1, hx.2.2⟩
  have hopen_punct : IsOpen (ball q (r₁ / 2) \ {q}) :=
    isOpen_ball.sdiff isClosed_singleton
  have hSupp_closed : IsClosed (surfaceVarifoldMass W).support :=
    Measure.isClosed_support
  have hcc_eq : ∀ {x₁ x₂ y : E},
      y ∈ connectedComponentIn S_half x₁ → y ∈ connectedComponentIn S_half x₂ →
      connectedComponentIn S_half x₁ = connectedComponentIn S_half x₂ := by
    intro x₁ x₂ y hy1 hy2
    exact (connectedComponentIn_eq hy1).trans (connectedComponentIn_eq hy2).symm
  have hcl_in_half : ∀ x ∈ S_half,
      closure (connectedComponentIn S_half x) ∩ ball q (r₁ / 2) ⊆
        connectedComponentIn S_half x ∪ {q} := by
    intro x hx y ⟨hycl, hyb⟩
    by_cases hyq : y = q
    · exact Or.inr hyq
    · left
      obtain ⟨_, _, _, _, _, _, _, _, hclosed⟩ :=
        component_clopen_and_const_multiplicity hopen_punct
          (fun p hp ↦ hReg p (hS_half_sub hp)) hx
      have hy_supp : y ∈ (surfaceVarifoldMass W).support :=
        hSupp_closed.closure_subset_iff.mpr
          (fun z hz ↦ (connectedComponentIn_subset S_half x hz).1) hycl
      exact hclosed y ⟨hy_supp, hyb, hyq⟩ hycl
  let Comp := { C : Set E // ∃ x ∈ S_half, C = connectedComponentIn S_half x ∧
    (C ∩ (ball q (r₁ / 4) \ {q})).Nonempty }
  have hcomp_props : ∀ c : Comp,
      ∃ (m : ℕ) (W_C : Set E),
        0 < m ∧ IsOpen W_C ∧ W_C ⊆ ball q (r₁ / 2) \ {q} ∧
        c.1 ⊆ W_C ∧ S_half ∩ W_C = c.1 ∧
        (surfaceVarifoldMass W).support ∩ W_C = c.1 ∧
        (∀ y ∈ c.1, θ y = (m : ℝ)) ∧
        (∀ y ∈ S_half, y ∈ closure c.1 → y ∈ c.1) ∧
        (∃ z ∈ c.1, dist z q = 5 * r₁ / 16) := by
    intro ⟨C, x, hxS, hCeq, x₀, hx₀C, hx₀B⟩
    subst hCeq
    obtain ⟨m, W_C, hm, hWC_open, hWC_sub, hC_sub_WC, hSWC, hθ, hclosed⟩ :=
      component_clopen_and_const_multiplicity hopen_punct
        (fun p hp ↦ hReg p (hS_half_sub hp)) hxS
    have hSuppWC : (surfaceVarifoldMass W).support ∩ W_C = connectedComponentIn S_half x := by
      rw [← hSWC]
      ext y
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hWC_sub h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
    have hz_cross : ∃ z ∈ connectedComponentIn S_half x, dist z q = 5 * r₁ / 16 :=
      component_meets_sphere_of_not_closure_subset_ball hdim hr₁_pos hr₁_cond
        (isPreconnected_connectedComponentIn)
        (fun y hy ↦ (connectedComponentIn_subset S_half x hy).2)
        (hcl_in_half x hxS)
        (fun y hy ↦ by
          obtain ⟨U₀, V_y, hU₀, hyU₀, hsup_eq, hunit⟩ :=
            (hReg y (hS_half_sub (connectedComponentIn_subset S_half x hy))).isSmoothEmbeddedShrinkerAt
          refine ⟨V_y, U₀, W_C, hWC_open, hC_sub_WC hy, hunit, fun z ⟨hzV, hzU₀, hzWC⟩ ↦ ?_⟩
          have hz_in : z ∈ (surfaceVarifoldMass V_y).support ∩ U₀ := ⟨hzV, hzU₀⟩
          rw [← hsup_eq] at hz_in
          rw [← hSuppWC]
          exact ⟨hz_in.1, hzWC⟩)
        hx₀C hx₀B.1
    exact ⟨m, W_C, hm, hWC_open, hWC_sub, hC_sub_WC, hSWC, hSuppWC, hθ, hclosed, hz_cross⟩
  -- Finiteness via uniform lower area bound on `ball (z c) (r₁ / 32) ∩ c.1` from localized monotonicity.
  let c₀ : ℝ := Real.exp (-((‖q‖ + r₁ + 1) / 2)) * Real.pi / 64 ^ 2
  have hc₀_pos : 0 < c₀ := by positivity
  have hfin_comp : Finite Comp := by
    classical
    let m_c : Comp → ℕ := fun c ↦ (hcomp_props c).choose
    let W_c : Comp → Set E := fun c ↦ (hcomp_props c).choose_spec.choose
    have hspec (c : Comp) := (hcomp_props c).choose_spec.choose_spec
    let z : Comp → E := fun c ↦ (hspec c).2.2.2.2.2.2.2.2.choose
    let A_set : Comp → Set E := fun c ↦ c.1 ∩ ball (z c) (r₁ / 32)
    have hdisj : Pairwise fun c₁ c₂ : Comp ↦ Disjoint (A_set c₁) (A_set c₂) := by
      intro ⟨C₁, x₁, hx₁, hC₁, _⟩ ⟨C₂, x₂, hx₂, hC₂, _⟩ hne
      subst hC₁ hC₂
      refine Set.disjoint_left.mpr fun y hy1 hy2 ↦ hne ?_
      exact Subtype.ext (hcc_eq hy1.1 hy2.1)
    have hmeas : ∀ c : Comp, MeasurableSet (A_set c) := by
      intro c
      have hSuppWC : (surfaceVarifoldMass W).support ∩ W_c c = c.1 := (hspec c).2.2.2.2.2.1
      change MeasurableSet (c.1 ∩ ball (z c) (r₁ / 32))
      rw [← hSuppWC]
      exact (hSupp_closed.measurableSet.inter (hspec c).2.1.measurableSet).inter
        isOpen_ball.measurableSet
    have hlow : ∀ c : Comp, ENNReal.ofReal (c₀ * r₁ ^ 2) ≤ surfaceVarifoldMass W (A_set c) := by
      intro c
      obtain ⟨hm, hWC_open, hWC_sub, hC_sub_WC, _, hSuppWC, hθ, hclosed, hz_spec⟩ := hspec c
      have hzC : z c ∈ c.1 := hz_spec.choose_spec.1
      have hzdist : dist (z c) q = 5 * r₁ / 16 := hz_spec.choose_spec.2
      have hconst_m : ∀ y ∈ (surfaceVarifoldMass W).support ∩ W_c c, θ y = (m_c c : ℝ) :=
        fun y hy ↦ hθ y (hSuppWC ▸ hy)
      let V_c : Measure (SurfaceVarifoldPoint E) :=
        ((m_c c : ℝ≥0∞))⁻¹ • W.restrict (Prod.fst ⁻¹' W_c c)
      have hVc_shrink : IsWeakStaticSurfaceShrinkerOn V_c (ball q (r₁ / 2) \ {q}) :=
        (isWeakStaticSurfaceShrinkerOn_of_separated_component hW hopen_punct hWC_open hWC_sub
          (fun y hy hycl ↦ by
            rw [hSuppWC] at hycl
            exact hC_sub_WC (hclosed y hy hycl))
          hm).2.2
      have hball_sub : ball (z c) (r₁ / 32) ⊆ ball q (r₁ / 2) \ {q} := by
        intro y hy
        constructor
        · calc dist y q ≤ dist y (z c) + dist (z c) q := dist_triangle _ _ _
            _ < r₁ / 32 + 5 * r₁ / 16 := by linarith [mem_ball.mp hy, hzdist]
            _ < r₁ / 2 := by linarith
        · intro hyq
          have : dist q (z c) < r₁ / 32 := by rw [← hyq]; exact mem_ball.mp hy
          rw [dist_comm] at this
          linarith
      have hz_supp_W : z c ∈ (surfaceVarifoldMass W).support ∩ W_c c := hSuppWC.symm ▸ hzC
      have hden_zc : Tendsto (fun r : ℝ ↦
          (surfaceVarifoldMass V_c).real (ball (z c) r) / (Real.pi * r ^ 2)) (𝓝[>] 0) (𝓝 1) :=
        component_density_tendsto_one_at_mem hInt hm hWC_open hconst_m hz_supp_W
      have h1_le : (1 : ℝ) ≤ Real.exp (((‖z c‖ + 1) / 2) * (r₁ / 64)) *
          ((surfaceVarifoldMass V_c).real (ball (z c) (r₁ / 64)) / (Real.pi * (r₁ / 64) ^ 2)) :=
        hVc_shrink.density_le_corrected_ratio hball_sub (by linarith) hden_zc
          ⟨by positivity, by linarith⟩
      have hnorm_z : ‖z c‖ ≤ ‖q‖ + r₁ := by
        calc ‖z c‖ = ‖(z c - q) + q‖ := by abel_nf
          _ ≤ ‖z c - q‖ + ‖q‖ := norm_add_le _ _
          _ = dist (z c) q + ‖q‖ := by rw [dist_eq_norm]
          _ ≤ r₁ + ‖q‖ := by linarith
          _ = ‖q‖ + r₁ := by ring
      have hexp_le : Real.exp (((‖z c‖ + 1) / 2) * (r₁ / 64)) ≤
          Real.exp ((‖q‖ + r₁ + 1) / 2) :=
        Real.exp_le_exp.mpr (by
          have hnn : 0 ≤ (‖z c‖ + 1) / 2 := by positivity
          calc ((‖z c‖ + 1) / 2) * (r₁ / 64)
              ≤ ((‖z c‖ + 1) / 2) * 1 := mul_le_mul_of_nonneg_left (by linarith) hnn
            _ = (‖z c‖ + 1) / 2 := mul_one _
            _ ≤ (‖q‖ + r₁ + 1) / 2 := by linarith)
      have hreal_low : c₀ * r₁ ^ 2 ≤ (surfaceVarifoldMass V_c).real (ball (z c) (r₁ / 64)) := by
        have hpos_den : 0 < Real.pi * (r₁ / 64) ^ 2 := by positivity
        have h1 : (1 : ℝ) ≤ Real.exp ((‖q‖ + r₁ + 1) / 2) *
            ((surfaceVarifoldMass V_c).real (ball (z c) (r₁ / 64)) / (Real.pi * (r₁ / 64) ^ 2)) :=
          h1_le.trans (mul_le_mul_of_nonneg_right hexp_le (by positivity))
        have hexp_pos : 0 < Real.exp ((‖q‖ + r₁ + 1) / 2) := Real.exp_pos _
        have h2 : Real.exp (-((‖q‖ + r₁ + 1) / 2)) * (Real.pi * (r₁ / 64) ^ 2) ≤
            (surfaceVarifoldMass V_c).real (ball (z c) (r₁ / 64)) := by
          rw [Real.exp_neg]
          have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hexp_pos.le)
          rw [mul_one, ← mul_assoc, inv_mul_cancel₀ hexp_pos.ne', one_mul] at hmul
          exact (le_div_iff₀ hpos_den).mp hmul
        calc c₀ * r₁ ^ 2
            = Real.exp (-((‖q‖ + r₁ + 1) / 2)) * (Real.pi * (r₁ / 64) ^ 2) := by
                dsimp [c₀]; ring
          _ ≤ (surfaceVarifoldMass V_c).real (ball (z c) (r₁ / 64)) := h2
      have hVc_le_W : surfaceVarifoldMass V_c (ball (z c) (r₁ / 64)) ≤
          surfaceVarifoldMass W (A_set c) := by
        have hsm : surfaceVarifoldMass V_c (ball (z c) (r₁ / 64)) =
            ((m_c c : ℝ≥0∞))⁻¹ * surfaceVarifoldMass (W.restrict (Prod.fst ⁻¹' W_c c))
              (ball (z c) (r₁ / 64)) := by
          unfold surfaceVarifoldMass
          rw [Measure.map_smul, smul_apply, smul_eq_mul]
          exact measurable_fst.aemeasurable
        have hres : surfaceVarifoldMass (W.restrict (Prod.fst ⁻¹' W_c c)) (ball (z c) (r₁ / 64)) =
            surfaceVarifoldMass W (ball (z c) (r₁ / 64) ∩ W_c c) := by
          unfold surfaceVarifoldMass
          rw [Measure.map_apply measurable_fst isOpen_ball.measurableSet,
            Measure.restrict_apply (isOpen_ball.measurableSet.preimage measurable_fst),
            Measure.map_apply measurable_fst (isOpen_ball.inter hWC_open).measurableSet,
            preimage_inter]
        rw [hsm, hres]
        have hinv_le : ((m_c c : ℝ≥0∞))⁻¹ ≤ 1 := by
          rw [ENNReal.inv_le_one]; exact_mod_cast hm
        have hsupp_inter : surfaceVarifoldMass W
              (ball (z c) (r₁ / 64) ∩ W_c c ∩ (surfaceVarifoldMass W).support) =
            surfaceVarifoldMass W (ball (z c) (r₁ / 64) ∩ W_c c) := by
          have h0 : surfaceVarifoldMass W
              ((ball (z c) (r₁ / 64) ∩ W_c c) \ (surfaceVarifoldMass W).support) = 0 :=
            measure_mono_null (sdiff_subset_compl _ _) Measure.measure_compl_support
          rw [← measure_inter_add_sdiff (ball (z c) (r₁ / 64) ∩ W_c c) hSupp_closed.measurableSet,
            h0, add_zero]
        calc ((m_c c : ℝ≥0∞))⁻¹ * surfaceVarifoldMass W (ball (z c) (r₁ / 64) ∩ W_c c)
            ≤ 1 * surfaceVarifoldMass W (ball (z c) (r₁ / 64) ∩ W_c c) :=
              mul_le_mul_of_nonneg_right hinv_le (by positivity)
          _ = surfaceVarifoldMass W (ball (z c) (r₁ / 64) ∩ W_c c) := one_mul _
          _ = surfaceVarifoldMass W (ball (z c) (r₁ / 64) ∩ W_c c ∩
                (surfaceVarifoldMass W).support) := hsupp_inter.symm
          _ ≤ surfaceVarifoldMass W (A_set c) := by
              apply measure_mono
              intro y ⟨⟨hyb, hyw⟩, hys⟩
              exact ⟨hSuppWC ▸ ⟨hys, hyw⟩, ball_subset_ball (by linarith) hyb⟩
      calc ENNReal.ofReal (c₀ * r₁ ^ 2)
          ≤ ENNReal.ofReal ((surfaceVarifoldMass V_c).real (ball (z c) (r₁ / 64))) :=
            ENNReal.ofReal_le_ofReal hreal_low
        _ = surfaceVarifoldMass V_c (ball (z c) (r₁ / 64)) := by
            rw [Measure.real, ENNReal.ofReal_toReal]
            exact ne_top_of_le_ne_top measure_ball_lt_top.ne (hVc_le_W.trans (measure_mono
              fun y hy ↦ (hWC_sub (hSuppWC.symm ▸ hy.1).2).1))
        _ ≤ surfaceVarifoldMass W (A_set c) := hVc_le_W
    have hmass_lt : surfaceVarifoldMass W (ball q (r₁ / 2)) ≠ ⊤ := measure_ball_lt_top.ne
    let C_area : ℝ := (surfaceVarifoldMass W).real (ball q (r₁ / 2)) / r₁ ^ 2
    have hup : surfaceVarifoldMass W (ball q (r₁ / 2)) ≤ ENNReal.ofReal (C_area * r₁ ^ 2) := by
      dsimp [C_area]
      rw [div_mul_cancel₀ _ (by positivity), Measure.real, ENNReal.ofReal_toReal hmass_lt]
    exact (finite_components_of_uniform_area_lower hc₀_pos hr₁_pos (by positivity)
      hmeas hdisj (fun c y hy ↦ ((hspec c).2.2.1 ((hspec c).2.2.2.2.2.1.symm ▸ hy.1).2).1)
      hlow hup).1
  -- Separate approaching components from non-approaching ones.
  classical
  let : Fintype Comp := Fintype.ofFinite Comp
  let nonApp : Finset Comp := Finset.univ.filter fun c ↦ q ∉ closure c.1
  have hnonApp_pos : ∀ c ∈ nonApp, ∃ δ > 0, ∀ y ∈ c.1, δ ≤ dist y q := by
    intro c hc
    have hnot : q ∉ closure c.1 := (Finset.mem_filter.mp hc).2
    obtain ⟨δ, hδ, hδball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl q hnot
    exact ⟨δ, hδ, fun y hy ↦ by
      by_contra hlt
      push Not at hlt
      exact hδball (mem_ball.mpr hlt) (subset_closure hy)⟩
  let δ_min : ℝ :=
    if h : nonApp.Nonempty then
      (nonApp.image fun c ↦ if hc : c ∈ nonApp then (hnonApp_pos c hc).choose else r₁ / 4).min'
        (h.image _)
    else r₁ / 4
  have hδ_pos : 0 < δ_min := by
    dsimp [δ_min]
    split_ifs with h
    · obtain ⟨c, hc, hceq⟩ := Finset.mem_image.mp (Finset.min'_mem
        (nonApp.image fun c ↦ if hc : c ∈ nonApp then (hnonApp_pos c hc).choose else r₁ / 4)
        (h.image _))
      rw [← hceq, dite_eq_left hc]
      exact (hnonApp_pos c hc).choose_spec.1
    · linarith
  let r₀ : ℝ := min (r₁ / 8) δ_min
  have hr₀_pos : 0 < r₀ := lt_min (by linarith) hδ_pos
  have hr₀_lt : r₀ < r₁ / 4 := (min_le_left _ _).trans_lt (by linarith)
  let app : Finset Comp := Finset.univ.filter fun c ↦ q ∈ closure c.1
  let e : Fin app.card ≃ ↥app := (app.equivFin).symm
  let A_out : Fin app.card → Set E := fun h ↦ (e h).1.1 ∩ (ball q r₀ \ {q})
  let W_out : Fin app.card → Set E := fun h ↦
    { y ∈ ball q r₀ \ {q} | ∀ h' : Fin app.card, h' ≠ h →
      Metric.infDist y (A_out h) < Metric.infDist y (A_out h') }
  let m_out : Fin app.card → ℕ := fun h ↦ (hcomp_props (e h).1).choose
  have hA_ne : ∀ h : Fin app.card, (A_out h).Nonempty := by
    intro h
    have hqcl : q ∈ closure (e h).1.1 := (Finset.mem_filter.mp (e h).2).2
    obtain ⟨y, hyB, hyC⟩ := _root_.mem_closure_iff.mp hqcl (ball q r₀) isOpen_ball
      (mem_ball_self hr₀_pos)
    have hyq : y ≠ q := by
      obtain ⟨_, _, hWC_sub, _, hSWC, _, _, _, _, _⟩ :=
        (hcomp_props (e h).1).choose_spec.choose_spec
      exact (hWC_sub (hSWC.symm ▸ hyC).2).2
    exact ⟨y, hyC, hyB, hyq⟩
  have hcover : (surfaceVarifoldMass W).support ∩ (ball q r₀ \ {q}) = ⋃ h, A_out h := by
    ext y
    constructor
    · intro ⟨hysup, hyb, hyq⟩
      have hySh : y ∈ S_half := ⟨hysup, ball_subset_ball (by linarith) hyb, hyq⟩
      let cy : Comp := ⟨connectedComponentIn S_half y, y, hySh, rfl,
        y, mem_connectedComponentIn hySh, ball_subset_ball (by linarith) hyb, hyq⟩
      have hcy_app : cy ∈ app := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hnot
        have hmem_non : cy ∈ nonApp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
        have hδ_le : δ_min ≤ dist y q := by
          have h1 : δ_min ≤ (hnonApp_pos cy hmem_non).choose := by
            dsimp [δ_min]
            rw [dite_eq_left ⟨cy, hmem_non⟩]
            exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨cy, hmem_non, dite_eq_left hmem_non⟩)
          exact h1.trans ((hnonApp_pos cy hmem_non).choose_spec.2 y (mem_connectedComponentIn hySh))
        have hlt : dist y q < δ_min := (mem_ball.mp hyb).trans_le (min_le_right _ _)
        linarith
      refine mem_iUnion.mpr ⟨e.symm ⟨cy, hcy_app⟩, ?_⟩
      simp only [A_out, Equiv.apply_symm_apply]
      exact ⟨mem_connectedComponentIn hySh, hyb, hyq⟩
    · intro hy
      obtain ⟨h, hyC, hyb, hyq⟩ := mem_iUnion.mp hy
      obtain ⟨_, _, _, _, hSWC, _, _, _, _⟩ := (hcomp_props (e h).1).choose_spec.choose_spec
      exact ⟨(hSWC.symm ▸ hyC).1.1, hyb, hyq⟩
  have hs_pos : 1 ≤ app.card := by
    by_contra h0
    have hemp : (surfaceVarifoldMass W).support ∩ (ball q r₀ \ {q}) = ∅ := by
      rw [hcover]
      ext y; simp only [mem_iUnion, mem_empty_iff_false, iff_false, not_exists]
      intro h; exact False.elim (h0 (Nat.succ_le_of_lt (Nat.zero_lt_of_lt h.isLt)))
    have hzero_ball : surfaceVarifoldMass W (ball q r₀) = 0 := by
      have hdecomp : ball q r₀ ⊆ (ball q r₀ \ {q}) ∪ {q} := fun y hy ↦ by
        by_cases hyq : y = q <;> [exact Or.inr hyq; exact Or.inl ⟨hy, hyq⟩]
      have hsupp_punct : surfaceVarifoldMass W
            ((ball q r₀ \ {q}) ∩ (surfaceVarifoldMass W).support) =
          surfaceVarifoldMass W (ball q r₀ \ {q}) := by
        have h0' : surfaceVarifoldMass W ((ball q r₀ \ {q}) \ (surfaceVarifoldMass W).support) = 0 :=
          measure_mono_null (sdiff_subset_compl _ _) Measure.measure_compl_support
        rw [← measure_inter_add_sdiff (ball q r₀ \ {q}) hSupp_closed.measurableSet, h0', add_zero]
      refine le_antisymm ?_ (by positivity)
      calc surfaceVarifoldMass W (ball q r₀)
          ≤ surfaceVarifoldMass W (ball q r₀ \ {q}) + surfaceVarifoldMass W {q} :=
            (measure_mono hdecomp).trans (measure_union_le _ _)
        _ = surfaceVarifoldMass W (ball q r₀ \ {q}) := by rw [hq_zero, add_zero]
        _ = surfaceVarifoldMass W ((ball q r₀ \ {q}) ∩ (surfaceVarifoldMass W).support) :=
            hsupp_punct.symm
        _ = 0 := by rw [inter_comm, hemp, measure_empty]
    have hq_pos : 0 < surfaceVarifoldMass W (ball q r₀) :=
      (Measure.mem_support_iff_forall q).mp hq_supp (ball q r₀)
        (isOpen_ball.mem_nhds (mem_ball_self hr₀_pos))
    exact hq_pos.ne' hzero_ball
  have hA_disj : Pairwise fun h₁ h₂ : Fin app.card ↦ Disjoint (A_out h₁) (A_out h₂) := by
    intro h₁ h₂ hne
    refine Set.disjoint_left.mpr fun y hy1 hy2 ↦ hne ?_
    obtain ⟨x₁, _, hC₁, _⟩ := (e h₁).1.2
    obtain ⟨x₂, _, hC₂, _⟩ := (e h₂).1.2
    have h1 : y ∈ connectedComponentIn S_half x₁ := hC₁ ▸ hy1.1
    have h2 : y ∈ connectedComponentIn S_half x₂ := hC₂ ▸ hy2.1
    exact e.injective (Subtype.ext (Subtype.ext (hC₁.trans ((hcc_eq h1 h2).trans hC₂.symm))))
  refine ⟨r₀, app.card, A_out, W_out, m_out, hr₀_pos, hr₀_lt, hs_pos, ?_, ?_, ?_, ?_, ?_, hcover⟩
  · intro h
    have hopen_inter : IsOpen (⋂ h' : Fin app.card, ⋂ (_ : h' ≠ h),
        { y : E | Metric.infDist y (A_out h) < Metric.infDist y (A_out h') }) :=
      isOpen_iInter_of_finite fun h' ↦ isOpen_iInter_of_finite fun _ ↦
        isOpen_lt (Metric.continuous_infDist_pt _) (Metric.continuous_infDist_pt _)
    have hWeq : W_out h = (ball q r₀ \ {q}) ∩ ⋂ h' : Fin app.card, ⋂ (_ : h' ≠ h),
        { y : E | Metric.infDist y (A_out h) < Metric.infDist y (A_out h') } := by
      ext y; simp only [W_out, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    rw [hWeq]
    exact ⟨(isOpen_ball.sdiff isClosed_singleton).inter hopen_inter, inter_subset_left⟩
  · intro h
    ext y
    constructor
    · intro ⟨hysup, hyU, hlt⟩
      have hmem_iU : y ∈ ⋃ h', A_out h' := hcover ▸ ⟨hysup, hyU⟩
      obtain ⟨h', hyh'⟩ := mem_iUnion.mp hmem_iU
      by_cases heq : h' = h
      · exact heq ▸ hyh'
      · have h0 : Metric.infDist y (A_out h') = 0 := Metric.infDist_zero_of_mem hyh'
        have := hlt h' heq
        rw [h0] at this
        exact False.elim (Metric.infDist_nonneg.not_gt this)
    · intro hyh
      have hyC : y ∈ (e h).1.1 := hyh.1
      have hyU : y ∈ ball q r₀ \ {q} := hyh.2
      have hysup : y ∈ (surfaceVarifoldMass W).support := by
        have hmem : y ∈ ⋃ h', A_out h' := mem_iUnion.mpr ⟨h, hyh⟩
        rw [← hcover] at hmem
        exact hmem.1
      refine ⟨hysup, hyU, fun h' hne ↦ ?_⟩
      rw [Metric.infDist_zero_of_mem hyh]
      by_contra hle
      push Not at hle
      have h0 : Metric.infDist y (A_out h') = 0 := le_antisymm hle Metric.infDist_nonneg
      have hcl : y ∈ closure (A_out h') :=
        (Metric.mem_closure_iff_infDist_zero (hA_ne h')).mpr h0
      have hcl_C : y ∈ closure (e h').1.1 := closure_mono inter_subset_left hcl
      have hclosed := (hcomp_props (e h').1).choose_spec.choose_spec.2.2.2.2.2.2.2.1
      have hySh : y ∈ S_half := ⟨hysup, ball_subset_ball (by linarith) hyU.1, hyU.2⟩
      have hy_in_h' : y ∈ A_out h' := ⟨hclosed y hySh hcl_C, hyU⟩
      exact Set.disjoint_left.mp (hA_disj hne) hy_in_h' hyh
  · intro h
    refine ⟨inter_subset_right, ?_⟩
    rw [_root_.mem_closure_iff]
    intro O hO hqO
    have hqcl : q ∈ closure (e h).1.1 := (Finset.mem_filter.mp (e h).2).2
    obtain ⟨y, hyO, hyC⟩ := _root_.mem_closure_iff.mp hqcl (O ∩ ball q r₀)
      (hO.inter isOpen_ball) ⟨hqO, mem_ball_self hr₀_pos⟩
    obtain ⟨_, _, hWC_sub, _, hSWC, _, _, _, _⟩ :=
      (hcomp_props (e h).1).choose_spec.choose_spec
    have hyq : y ≠ q := (hWC_sub (hSWC.symm ▸ hyC).2).2
    exact ⟨y, hyO.1, hyC, hyO.2, hyq⟩
  · intro h
    obtain ⟨hm, _, _, _, _, _, hθ, _, _⟩ := (hcomp_props (e h).1).choose_spec.choose_spec
    exact ⟨hm, fun y hy ↦ hθ y hy.1⟩
  · intro h₁ h₂ hne
    refine Set.disjoint_left.mpr fun y hy1 hy2 ↦ ?_
    exact lt_asymm (hy1.2 h₂ hne.symm) (hy2.2 h₁ hne)

/-- On `ball q r₀`, the rescaled component varifold
`V_c = m⁻¹ • W.restrict (Prod.fst ⁻¹' W_c)` (with `W_c ⊆ ball q r₀ \ {q}` open,
`θ = m` on `spt ‖W‖ ∩ W_c`, and `(spt ‖W‖ ∩ W_c) ∪ {q}` relatively closed in
`ball q r₀`) has unit 2D Hausdorff mass on its support. -/
public theorem component_mass_restrict_eq_hausdorff
    {W : Measure (SurfaceVarifoldPoint E)} {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    (hg : HasSurfaceTangentGraph W A θ τ)
    {q : E} {r₀ : ℝ} {W_c : Set E} {m : ℕ} (hm : 0 < m)
    (hWc_open : IsOpen W_c) (hWc_sub : W_c ⊆ ball q r₀ \ {q})
    (hθm : ∀ y ∈ (surfaceVarifoldMass W).support ∩ W_c, θ y = (m : ℝ))
    (hrel_closed : closure ((surfaceVarifoldMass W).support ∩ W_c) ∩ ball q r₀ ⊆
      ((surfaceVarifoldMass W).support ∩ W_c) ∪ {q})
    (hq_null : (μHE[2] : Measure E) {q} = 0) :
    let V_c : Measure (SurfaceVarifoldPoint E) :=
      ((m : ℝ≥0∞))⁻¹ • W.restrict (Prod.fst ⁻¹' W_c)
    (surfaceVarifoldMass V_c).restrict (ball q r₀) =
      (μHE[2] : Measure E).restrict ((surfaceVarifoldMass V_c).support ∩ ball q r₀) := by
  intro V_c
  have hν_eq : (μHE[2] : Measure E).restrict A =
      (μHE[2] : Measure E).restrict (surfaceVarifoldMass W).support :=
    hg.2.2.2.2.2.2.2.2.1
  have hμ_eq : surfaceVarifoldMass W =
      ((μHE[2] : Measure E).restrict A).withDensity (fun x ↦ ENNReal.ofReal (θ x)) :=
    hg.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hVc_mass : surfaceVarifoldMass V_c =
      ((m : ℝ≥0∞))⁻¹ • (surfaceVarifoldMass W).restrict W_c := by
    unfold surfaceVarifoldMass
    rw [Measure.map_smul, Measure.restrict_map measurable_fst hWc_open.measurableSet]
    exact measurable_fst.aemeasurable
  have hVc_mass_eq : surfaceVarifoldMass V_c =
      (μHE[2] : Measure E).restrict ((surfaceVarifoldMass W).support ∩ W_c) := by
    have hW_res : (surfaceVarifoldMass W).restrict W_c =
        ((μHE[2] : Measure E).restrict ((surfaceVarifoldMass W).support ∩ W_c)).withDensity
          (fun x ↦ ENNReal.ofReal (θ x)) := by
      have hsub : (μHE[2] : Measure E).restrict (W_c ∩ A) =
          (μHE[2] : Measure E).restrict ((surfaceVarifoldMass W).support ∩ W_c) := by
        rw [← Measure.restrict_restrict hWc_open.measurableSet,
          hν_eq, Measure.restrict_restrict hWc_open.measurableSet, inter_comm W_c]
      conv_lhs => rw [hμ_eq]
      rw [restrict_withDensity hWc_open.measurableSet,
        Measure.restrict_restrict hWc_open.measurableSet, hsub]
    rw [hVc_mass, hW_res]
    ext s hs
    rw [smul_apply, smul_eq_mul, withDensity_apply _ hs,
      ← lintegral_const_mul _ (show Measurable (fun x ↦ ENNReal.ofReal (θ x)) from
        ENNReal.measurable_ofReal.comp hg.2.2.1),
      Measure.restrict_restrict hs, Measure.restrict_apply hs]
    have hcongr : ∀ x ∈ (surfaceVarifoldMass W).support ∩ W_c,
        ((m : ℝ≥0∞))⁻¹ * ENNReal.ofReal (θ x) = 1 := by
      intro x hx
      rw [hθm x hx, ENNReal.ofReal_natCast]
      exact ENNReal.inv_mul_cancel (by exact_mod_cast hm.ne') (ENNReal.natCast_ne_top m)
    calc ∫⁻ a in s ∩ ((surfaceVarifoldMass W).support ∩ W_c), ((m : ℝ≥0∞))⁻¹ * ENNReal.ofReal (θ a) ∂μHE[2]
        = ∫⁻ _ in s ∩ ((surfaceVarifoldMass W).support ∩ W_c), (1 : ℝ≥0∞) ∂μHE[2] :=
          setLIntegral_congr_fun
            (hs.inter (Measure.isClosed_support.measurableSet.inter hWc_open.measurableSet))
            (fun x hx ↦ hcongr x hx.2)
      _ = (μHE[2] : Measure E) (s ∩ ((surfaceVarifoldMass W).support ∩ W_c)) := by simp
  have hsub_ball : (surfaceVarifoldMass W).support ∩ W_c ⊆ ball q r₀ :=
    fun x hx ↦ (hWc_sub hx.2).1
  have hsupp_sub : (surfaceVarifoldMass W).support ∩ W_c ⊆
      (surfaceVarifoldMass V_c).support ∩ ball q r₀ := by
    intro x ⟨hxW, hxWc⟩
    refine ⟨?_, (hWc_sub hxWc).1⟩
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨O, hOU, hOopen, hxO⟩ := _root_.mem_nhds_iff.mp hU
    have hOW_open : IsOpen (O ∩ W_c) := hOopen.inter hWc_open
    have hposW := (Measure.mem_support_iff_forall x).mp hxW (O ∩ W_c)
      (hOW_open.mem_nhds ⟨hxO, hxWc⟩)
    have hposV : 0 < surfaceVarifoldMass V_c (O ∩ W_c) := by
      rw [hVc_mass, smul_apply, smul_eq_mul,
        Measure.restrict_apply hOW_open.measurableSet,
        inter_eq_self_of_subset_left inter_subset_right]
      exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top m)) hposW.ne'
    exact hposV.trans_le (measure_mono (inter_subset_left.trans hOU))
  have hsupp_sup : (surfaceVarifoldMass V_c).support ∩ ball q r₀ ⊆
      ((surfaceVarifoldMass W).support ∩ W_c) ∪ {q} := by
    intro x ⟨hxV, hxb⟩
    apply hrel_closed
    refine ⟨?_, hxb⟩
    rw [_root_.mem_closure_iff]
    intro O hO hxO
    have hpos := (Measure.mem_support_iff_forall x).mp hxV O (hO.mem_nhds hxO)
    rw [hVc_mass_eq, Measure.restrict_apply hO.measurableSet] at hpos
    exact nonempty_of_measure_ne_zero hpos.ne'
  have hdiff_null : (μHE[2] : Measure E)
      (((surfaceVarifoldMass V_c).support ∩ ball q r₀) \
        ((surfaceVarifoldMass W).support ∩ W_c)) = 0 := by
    refine measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) hq_null
    rcases hsupp_sup hx1 with h | h
    · exact False.elim (hx2 h)
    · exact h
  have hae : ((surfaceVarifoldMass W).support ∩ W_c : Set E) =ᵐ[(μHE[2] : Measure E)]
      ((surfaceVarifoldMass V_c).support ∩ ball q r₀) :=
    ae_eq_set.mpr ⟨by rw [sdiff_eq_empty.mpr hsupp_sub, measure_empty], hdiff_null⟩
  have hlhs : (surfaceVarifoldMass V_c).restrict (ball q r₀) =
      (μHE[2] : Measure E).restrict ((surfaceVarifoldMass W).support ∩ W_c) := by
    rw [hVc_mass_eq, Measure.restrict_restrict isOpen_ball.measurableSet,
      inter_eq_self_of_subset_right hsub_ball]
  rw [hlhs]
  exact Measure.restrict_congr_set hae

/-- Existence of a finite nonnegative 2D area density at `q` for any varifold
satisfying `IsWeakStaticSurfaceShrinkerOn V_h (ball q r₀)`. -/
public theorem exists_finite_local_areaDensity
    {V_h : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts V_h]
    {q : E} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hShrink : IsWeakStaticSurfaceShrinkerOn V_h (ball q r₀)) :
    ∃ θ_h : ℝ, 0 ≤ θ_h ∧ Tendsto
      (fun r : ℝ ↦ (surfaceVarifoldMass V_h).real (ball q r) / (Real.pi * r ^ 2))
      (𝓝[>] 0) (𝓝 θ_h) := by
  let ρ_max : ℝ := min r₀ 1
  have hρ_max_pos : 0 < ρ_max := lt_min hr₀ zero_lt_one
  have : IsFiniteMeasureOnCompacts (surfaceVarifoldMass V_h) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass V_h
  let k : ℝ := (‖q‖ + 1) / 2
  let f (r : ℝ) : ℝ := Real.exp (k * r) * ((surfaceVarifoldMass V_h).real (ball q r) / (Real.pi * r ^ 2))
  have hMono : MonotoneOn f (Ioo (0 : ℝ) ρ_max) :=
    hShrink.corrected_ratio_mono (ball_subset_ball (min_le_left _ _)) (min_le_right _ _)
  have hNonempty : (Ioo (0 : ℝ) ρ_max).Nonempty := nonempty_Ioo.mpr hρ_max_pos
  have hLower : ∀ z ∈ f '' Ioo (0 : ℝ) ρ_max, 0 ≤ z := by
    rintro _ ⟨r, _, rfl⟩
    exact mul_nonneg (Real.exp_pos _).le (div_nonneg measureReal_nonneg (by positivity))
  let ℓ : ℝ := sInf (f '' Ioo (0 : ℝ) ρ_max)
  have hℓ₀ : 0 ≤ ℓ := le_csInf (hNonempty.image _) hLower
  have hlim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 ℓ) :=
    MonotoneOn.tendsto_nhdsWithin_Ioo_right hNonempty hMono ⟨0, hLower⟩
  have hexp : Tendsto (fun r : ℝ ↦ Real.exp (k * r)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using ((tendsto_id.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).const_mul k).rexp
  refine ⟨ℓ, hℓ₀, ?_⟩
  have hdiv : Tendsto (fun r : ℝ ↦ f r / Real.exp (k * r)) (𝓝[>] (0 : ℝ)) (𝓝 ℓ) := by
    simpa [div_one, Pi.div_def] using hlim.div hexp one_ne_zero
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r _
  dsimp [f]
  field_simp [(Real.exp_pos _).ne']

/-- Lower density bound `1 ≤ θ_h` at `q` for any approaching unit-density
component varifold `V_h` satisfying `IsWeakStaticSurfaceShrinkerOn V_h (ball q r₀)`. -/
public theorem component_density_ge_one_at_center
    {V_h : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts V_h]
    {q : E} {r₀ θ_h : ℝ} {A_h : Set E}
    (hr₀ : 0 < r₀)
    (hShrink : IsWeakStaticSurfaceShrinkerOn V_h (ball q r₀))
    (hq_cl : q ∈ closure A_h)
    (hA_den : ∀ y ∈ A_h, Tendsto
      (fun r : ℝ ↦ (surfaceVarifoldMass V_h).real (ball y r) / (Real.pi * r ^ 2))
      (𝓝[>] 0) (𝓝 1))
    (hθ_lim : Tendsto
      (fun r : ℝ ↦ (surfaceVarifoldMass V_h).real (ball q r) / (Real.pi * r ^ 2))
      (𝓝[>] 0) (𝓝 θ_h)) :
    1 ≤ θ_h := by
  have : IsFiniteMeasureOnCompacts (surfaceVarifoldMass V_h) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass V_h
  let ρ_max : ℝ := min r₀ 1
  have hρ_max_pos : 0 < ρ_max := lt_min hr₀ zero_lt_one
  have hstep : ∀ ρ ∈ Ioo (0 : ℝ) ρ_max,
      1 ≤ Real.exp (((‖q‖ + 1) / 2) * ρ) *
        ((surfaceVarifoldMass V_h).real (ball q ρ) / (Real.pi * ρ ^ 2)) := by
    intro ρ hρ
    let s (y : E) : ℝ := ρ - dist y q
    have hs_cont : Continuous s := continuous_const.sub (continuous_id.dist continuous_const)
    have hsq : s q = ρ := by simp [s]
    let f (y : E) : ℝ := Real.exp (((‖y‖ + 1) / 2) * s y) *
      ((surfaceVarifoldMass V_h).real (ball q ρ) / (Real.pi * (s y) ^ 2))
    have hf_cont : ContinuousAt f q := by
      have hn : Real.pi * (s q) ^ 2 ≠ 0 := by
        rw [hsq]; exact (mul_pos Real.pi_pos (sq_pos_of_pos hρ.1)).ne'
      exact (((continuous_norm.add continuous_const).div_const _ |>.mul hs_cont).rexp.continuousAt).mul
        (continuousAt_const.div (continuousAt_const.mul (hs_cont.continuousAt.pow _)) hn)
    have hfq : ∀ ε > 0, 1 ≤ f q + ε := by
      intro ε hε
      have hev : ∀ᶠ y in 𝓝 q, s y ∈ Ioo (0 : ℝ) ρ_max ∧ f y < f q + ε :=
        (hs_cont.continuousAt.eventually (isOpen_Ioo.mem_nhds (hsq.symm ▸ hρ))).and
          (hf_cont.eventually (gt_mem_nhds (by linarith : f q < f q + ε)))
      have hfreq : ∃ y ∈ A_h, s y ∈ Ioo (0 : ℝ) ρ_max ∧ f y < f q + ε := by
        obtain ⟨U, hU_sub, hU_open, hqU⟩ := _root_.mem_nhds_iff.mp hev
        obtain ⟨y, hyU, hyA⟩ := _root_.mem_closure_iff.mp hq_cl U hU_open hqU
        exact ⟨y, hyA, hU_sub hyU⟩
      obtain ⟨y, hyA, hsy_mem, hfy⟩ := hfreq
      have hsy_pos : 0 < s y := hsy_mem.1
      have hsy_sub : ball y (s y) ⊆ ball q ρ := fun z hz ↦ by
        rw [mem_ball] at hz ⊢
        exact (dist_triangle z y q).trans_lt (lt_sub_iff_add_lt.mp hz)
      have hball_y_sub : ball y (s y) ⊆ ball q r₀ :=
        hsy_sub.trans (ball_subset_ball (hρ.2.le.trans (min_le_left _ _)))
      have h1 : (1 : ℝ) ≤ Real.exp (((‖y‖ + 1) / 2) * (s y / 2)) *
          ((surfaceVarifoldMass V_h).real (ball y (s y / 2)) / (Real.pi * (s y / 2) ^ 2)) :=
        hShrink.density_le_corrected_ratio hball_y_sub
          (hsy_mem.2.le.trans (min_le_right _ _)) (hA_den y hyA)
          ⟨half_pos hsy_pos, half_lt_self hsy_pos⟩
      have h2 : Real.exp (((‖y‖ + 1) / 2) * (s y / 2)) *
          ((surfaceVarifoldMass V_h).real (ball y (s y / 2)) / (Real.pi * (s y / 2) ^ 2)) ≤
          Real.exp (((‖y‖ + 1) / 2) * (s y)) *
          ((surfaceVarifoldMass V_h).real (ball y (s y)) / (Real.pi * (s y) ^ 2)) := by
        let δ_ext : ℝ := min ((r₀ - ρ) / 2) ((1 - s y) / 2)
        have hδ_ext_pos : 0 < δ_ext := lt_min
          (by linarith [hρ.2.trans_le (min_le_left r₀ 1)])
          (by linarith [hsy_mem.2.trans_le (min_le_right r₀ 1)])
        have hs_ext_le1 : s y + δ_ext ≤ 1 := by
          have := hsy_mem.2.le.trans (min_le_right r₀ 1)
          linarith [min_le_right ((r₀ - ρ) / 2) ((1 - s y) / 2)]
        have hsy_ext_sub : ball y (s y + δ_ext) ⊆ ball q r₀ := by
          intro z hz
          calc dist z q ≤ dist z y + dist y q := dist_triangle _ _ _
            _ < (s y + δ_ext) + dist y q := by linarith [mem_ball.mp hz]
            _ = ρ + δ_ext := by dsimp [s]; ring
            _ ≤ ρ + (r₀ - ρ) / 2 := by linarith [min_le_left ((r₀ - ρ) / 2) ((1 - s y) / 2)]
            _ < r₀ := by linarith [hρ.2.trans_le (min_le_left r₀ 1)]
        exact hShrink.corrected_ratio_mono hsy_ext_sub hs_ext_le1
          ⟨half_pos hsy_pos, by linarith⟩ ⟨hsy_pos, by linarith⟩ (by linarith)
      have h3 : (surfaceVarifoldMass V_h).real (ball y (s y)) ≤
          (surfaceVarifoldMass V_h).real (ball q ρ) :=
        measureReal_mono hsy_sub measure_ball_lt_top.ne
      have h4 : Real.exp (((‖y‖ + 1) / 2) * s y) *
          ((surfaceVarifoldMass V_h).real (ball y (s y)) / (Real.pi * (s y) ^ 2)) ≤ f y :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 (by positivity))
          (Real.exp_pos _).le
      linarith
    have h1le : 1 ≤ f q := le_of_forall_pos_le_add fun ε hε ↦ hfq ε hε
    simpa [f, hsq] using h1le
  have hexp : Tendsto (fun ρ : ℝ ↦ Real.exp (((‖q‖ + 1) / 2) * ρ)) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((tendsto_id.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).const_mul ((‖q‖ + 1) / 2)).rexp
  simpa only [one_mul] using ge_of_tendsto (hexp.mul hθ_lim)
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hρ_max_pos)).mono hstep)

/-- **Uniqueness of approaching ends (`s = 1`) and punctured decomposition**:
If every approaching component `V_h` (`h : Fin s`, `1 ≤ s`) has unit 2D density
at `q`, then each extends smoothly across `q` by
`HasEmbeddedAnnularEndAt.smooth_at_center`, and by the strong maximum principle
(`not_disjoint_punctured_of_unitSmoothShrinkerGraphs`) we must have `s = 1`. -/
public theorem unique_embedded_annular_end_of_unit_density
    (hdim : Module.finrank ℝ E = 3)
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    (hW : IsWeakStaticSurfaceShrinker W)
    (hg : HasSurfaceTangentGraph W A θ τ)
    {q : E} {r₀ : ℝ} {s : ℕ} (hs : 1 ≤ s)
    {A_comp W_sep : Fin s → Set E} {V_comp : Fin s → Measure (SurfaceVarifoldPoint E)}
    (hcover : (surfaceVarifoldMass W).support ∩ (ball q r₀ \ {q}) = ⋃ h, A_comp h)
    (hdisj : Pairwise fun h₁ h₂ ↦ Disjoint (W_sep h₁) (W_sep h₂))
    (hA_sub_W : ∀ h, A_comp h ⊆ W_sep h)
    (hV_supp : ∀ h, (surfaceVarifoldMass (V_comp h)).support ∩ (ball q r₀ \ {q}) = A_comp h)
    (hEnds : ∀ h, HasEmbeddedAnnularEndAt W (V_comp h) q r₀) :
    s = 1 ∧
    (surfaceVarifoldMass W).support ∩ ball q r₀ =
      (surfaceVarifoldMass (V_comp ⟨0, hs⟩)).support ∩ ball q r₀ := by
  have hr₀ : 0 < r₀ := (hEnds ⟨0, hs⟩).1
  have hsub : Subsingleton (Fin s) := by
    refine ⟨fun h₁ h₂ ↦ ?_⟩
    by_contra hne
    have hsm₁ := ((hEnds h₁).smooth_at_center hW hg).2
    have hsm₂ := ((hEnds h₂).smooth_at_center hW hg).2
    have hnd := not_disjoint_punctured_of_unitSmoothShrinkerGraphs hdim hr₀ hsm₁ hsm₂
    apply hnd
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    have h1 : x ∈ A_comp h₁ := hV_supp h₁ ▸ ⟨hx₁.1, hx₁.2.1, hx₁.2.2⟩
    have h2 : x ∈ A_comp h₂ := hV_supp h₂ ▸ ⟨hx₂.1, hx₂.2.1, hx₂.2.2⟩
    exact Set.disjoint_left.mp (hdisj hne) (hA_sub_W h₁ h1) (hA_sub_W h₂ h2)
  have hs_eq : s = 1 := by
    have : ∀ h : Fin s, h = ⟨0, hs⟩ := fun h ↦ Subsingleton.elim h ⟨0, hs⟩
    have hle : s ≤ 1 := by
      by_contra hgt
      have h1 : (⟨1, by omega⟩ : Fin s) = ⟨0, hs⟩ := this ⟨1, by omega⟩
      exact by cases h1
    omega
  refine ⟨hs_eq, ?_⟩
  ext x
  constructor
  · intro ⟨hxW, hxb⟩
    by_cases hxq : x = q
    · exact ⟨hxq ▸ (hEnds ⟨0, hs⟩).2.2.2.1, hxb⟩
    · have hmem : x ∈ ⋃ h, A_comp h := hcover ▸ ⟨hxW, hxb, hxq⟩
      obtain ⟨h, hxh⟩ := mem_iUnion.mp hmem
      have hh0 : h = ⟨0, hs⟩ := Subsingleton.elim h ⟨0, hs⟩
      subst hh0
      exact ⟨((hV_supp ⟨0, hs⟩).symm ▸ hxh).1, hxb⟩
  · intro ⟨hxV, hxb⟩
    by_cases hxq : x = q
    · refine ⟨?_, hxb⟩
      have hV0 := hEnds ⟨0, hs⟩
      rw [Measure.mem_support_iff_forall]
      intro U hU
      obtain ⟨O, hOU, hOopen, hxO⟩ := _root_.mem_nhds_iff.mp hU
      have hpos := (Measure.mem_support_iff_forall q).mp hV0.2.2.2.1 (O ∩ ball q r₀)
        ((hOopen.inter isOpen_ball).mem_nhds ⟨hxq ▸ hxO, mem_ball_self hr₀⟩)
      have hle : surfaceVarifoldMass (V_comp ⟨0, hs⟩) (O ∩ ball q r₀) ≤
          surfaceVarifoldMass W (O ∩ ball q r₀) := by
        have hres : (surfaceVarifoldMass (V_comp ⟨0, hs⟩)).restrict (ball q r₀) =
            surfaceVarifoldMass ((V_comp ⟨0, hs⟩).restrict (Prod.fst ⁻¹' ball q r₀)) := by
          unfold surfaceVarifoldMass
          exact Measure.restrict_map (f := (Prod.fst : SurfaceVarifoldPoint E → E)) measurable_fst isOpen_ball.measurableSet
        calc surfaceVarifoldMass (V_comp ⟨0, hs⟩) (O ∩ ball q r₀)
            = (surfaceVarifoldMass (V_comp ⟨0, hs⟩)).restrict (ball q r₀) (O ∩ ball q r₀) := by
                rw [Measure.restrict_apply (hOopen.inter isOpen_ball).measurableSet,
                  inter_eq_self_of_subset_left inter_subset_right]
          _ = surfaceVarifoldMass ((V_comp ⟨0, hs⟩).restrict (Prod.fst ⁻¹' ball q r₀))
                (O ∩ ball q r₀) := by rw [hres]
          _ ≤ surfaceVarifoldMass W (O ∩ ball q r₀) := Measure.map_mono hV0.2.2.1 measurable_fst _
      exact (hpos.trans_le hle).trans_le (measure_mono (inter_subset_left.trans (by exact hOU)))
    · have hxh : x ∈ A_comp ⟨0, hs⟩ := by rw [← hV_supp ⟨0, hs⟩]; exact ⟨hxV, hxb, hxq⟩
      have hmem : x ∈ ⋃ h', A_comp h' := mem_iUnion.mpr ⟨⟨0, hs⟩, hxh⟩
      rw [← hcover] at hmem
      exact ⟨hmem.1, hxb⟩

end Helpers

end LeanGeometry.Ilmanen1995
