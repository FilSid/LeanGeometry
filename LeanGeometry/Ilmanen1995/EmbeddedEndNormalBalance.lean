module

public import LeanGeometry.Ilmanen1995.EmbeddedEndPlaneSumFlatness
public import LeanGeometry.Ilmanen1995.BlowupAtlasPeriodicTraces
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # End Annuli Closure Infrastructure, Part 3 (Ilmanen 1995, Theorem 2)

Provides verified zero-sorry building blocks toward discharging `HasSingleGraphAnnuli`
in `EmbeddedEndPlaneSumFlatness.lean`:

1. **Orthonormal frame & Gauss tilt bounds**:
   - `exists_orthonormal_frame_of_surfacePlane`
   - `norm_sub_le_of_gaussTiltScore_lt`
   - `radial_projection_ge_of_gaussTiltScore_lt`

2. **Step A — Half-plane normal balance & pigeonhole multiplicity rigidity**:
   - `eq_neg_of_add_eq_zero_of_norm_eq_one`
   - `surfacePlane_eq_of_unit_mem_and_conormal_eq_neg`
   - `halfPlane_normal_balance_forces_single_plane`
   - `sum_eq_two_of_forall_ge_two_of_sum_eq_two_mul`
   - `exists_distinct_plane_indices_of_decomposition`

3. **Step B — Single-plane tilt Portmanteau vanishing**:
   - `disjoint_badTiltCompact_single_plane`
   - `tendsto_badTiltCompact_zero_of_single_plane_tangent`

4. **Step C — Single-graph annulus helper**:
   - `hasSingleGraphAnnuli_of_flat_plane_cover`
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology ProperImmersedSurfaceSlice
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

section FrameAndTilt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every `SurfacePlane E` admits an orthonormal 2-frame spanning its range. -/
public theorem exists_orthonormal_frame_of_surfacePlane (P : SurfacePlane E) :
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

/-- Small `gaussTiltScore` relative to an orthonormal frame spanning `T` bounds
`‖P.val x - T.val x‖` linearly in `‖x‖`. -/
public theorem norm_sub_le_of_gaussTiltScore_lt
    {e : Fin 2 → E} (he : Orthonormal ℝ e) {T P : SurfacePlane E}
    (hT : ∀ i : Fin 2, T.val (e i) = e i) {δ τ : ℝ} (_hδ : 0 < δ)
    (hscore : gaussTiltScore e δ P.val < τ) :
    ∀ x : E, ‖T.val x‖ ≤ ‖x‖ ∧ ‖P.val x - T.val x‖ ≤ 8 * (τ + δ) * ‖x‖ := by
  intro x
  obtain ⟨KT, hKTdim, hKT⟩ := T.property
  have hT_le : ‖T.val x‖ ≤ ‖x‖ := by
    rw [← hKT]
    exact Submodule.norm_starProjection_apply_le KT x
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
    rw [hTx_eq u, map_sum, ← Finset.sum_sub_distrib]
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
  · have hP_le : ‖P.val x‖ ≤ ‖x‖ := by
      rw [← hKP]; exact Submodule.norm_starProjection_apply_le KP x
    have htri : ‖P.val x - T.val x‖ ≤ 2 * ‖x‖ := by
      calc ‖P.val x - T.val x‖ ≤ ‖P.val x‖ + ‖T.val x‖ := norm_sub_le _ _
        _ ≤ ‖x‖ + ‖x‖ := add_le_add hP_le hT_le
        _ = 2 * ‖x‖ := by ring
    nlinarith [norm_nonneg x]

/-- If `gaussTiltScore e δ P.val < τ` for an orthonormal frame `e` spanning `T`,
then `‖P.val x‖ ≥ ‖T.val x‖ - 8 * (τ + δ) * ‖x‖`. -/
public theorem radial_projection_ge_of_gaussTiltScore_lt
    {e : Fin 2 → E} (he : Orthonormal ℝ e) {T P : SurfacePlane E}
    (hT : ∀ i : Fin 2, T.val (e i) = e i) {δ τ : ℝ} (hδ : 0 < δ)
    (hscore : gaussTiltScore e δ P.val < τ) (x : E) :
    ‖T.val x‖ - 8 * (τ + δ) * ‖x‖ ≤ ‖P.val x‖ := by
  have hdiff := (norm_sub_le_of_gaussTiltScore_lt he hT hδ hscore x).2
  have htri : ‖T.val x‖ ≤ ‖P.val x‖ + ‖P.val x - T.val x‖ := by
    calc ‖T.val x‖ = ‖P.val x - (P.val x - T.val x)‖ := by congr 1; abel
      _ ≤ ‖P.val x‖ + ‖P.val x - T.val x‖ := norm_sub_le _ _
  linarith

end FrameAndTilt

section HalfPlaneNormalBalance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Two unit vectors summing to zero are negatives of each other. -/
public theorem eq_neg_of_add_eq_zero_of_norm_eq_one
    {v₁ v₂ : E} (hadd : v₁ + v₂ = 0) : v₂ = -v₁ :=
  eq_neg_of_add_eq_zero_right hadd

/-- Two 2-planes containing the same unit vector `x₀` and having collinear unit
conormals `u₂ = ± u₁` perpendicular to `x₀` are equal. -/
public theorem surfacePlane_eq_of_unit_mem_and_conormal_collinear
    {x₀ : E} (hx₀ : ‖x₀‖ = 1)
    {P₁ P₂ : SurfacePlane E} {L₁ L₂ : Submodule ℝ E}
    (hL₁ : Module.finrank ℝ L₁ = 2) (hL₂ : Module.finrank ℝ L₂ = 2)
    (hP₁ : L₁.starProjection = P₁.val) (hP₂ : L₂.starProjection = P₂.val)
    (hx₁ : x₀ ∈ L₁) (hx₂ : x₀ ∈ L₂)
    {u₁ u₂ : E} (hu₁_mem : u₁ ∈ L₁) (hu₂_mem : u₂ ∈ L₂)
    (hu₁_orth : ⟪u₁, x₀⟫_ℝ = 0) (hu₁_norm : ‖u₁‖ = 1)
    (hcol : u₂ = u₁ ∨ u₂ = -u₁) :
    P₁ = P₂ := by
  have hu₁_in_L₂ : u₁ ∈ L₂ := by
    rcases hcol with rfl | rfl
    · exact hu₂_mem
    · simpa using Submodule.neg_mem L₂ hu₂_mem
  have hspan_li : LinearIndependent ℝ ![x₀, u₁] := by
    have horth : Orthonormal ℝ ![x₀, u₁] := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j <;> simp [hx₀, hu₁_norm, hu₁_orth]
      rw [real_inner_comm]
      exact hu₁_orth
    exact horth.linearIndependent
  have hspan_dim : Module.finrank ℝ (Submodule.span ℝ (range ![x₀, u₁])) = 2 := by
    rw [finrank_span_eq_card hspan_li, Fintype.card_fin]
  have hsub₁ : Submodule.span ℝ (range ![x₀, u₁]) ≤ L₁ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> assumption
  have hsub₂ : Submodule.span ℝ (range ![x₀, u₁]) ≤ L₂ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> assumption
  have heq₁ : Submodule.span ℝ (range ![x₀, u₁]) = L₁ :=
    Submodule.eq_of_le_of_finrank_eq hsub₁ (hspan_dim.trans hL₁.symm)
  have heq₂ : Submodule.span ℝ (range ![x₀, u₁]) = L₂ :=
    Submodule.eq_of_le_of_finrank_eq hsub₂ (hspan_dim.trans hL₂.symm)
  have hL_eq : L₁ = L₂ := heq₁.symm.trans heq₂
  apply Subtype.ext
  rw [← hP₁, ← hP₂, hL_eq]

/-- **Half-plane normal balance rigidity (Step A core)**:
Given pairwise distinct 2-planes `P : Fin k → SurfacePlane E` all containing a
unit vector `x₀`, with unit conormals `u p ∈ L_p` perpendicular to `x₀`, if
nonnegative integer half-plane multiplicities `m_pos, m_neg : Fin k → ℕ` satisfy
`∑ p, (m_pos p + m_neg p) = 2` and the stationarity balance
`∑ p, ((m_pos p : ℝ) - (m_neg p : ℝ)) • u p = 0`, then there exists a unique
`p₀ : Fin k` with `m_pos p₀ = 1`, `m_neg p₀ = 1`, and `m_pos p = m_neg p = 0`
for all `p ≠ p₀`. -/
public theorem halfPlane_normal_balance_forces_single_plane
    {k : ℕ} {x₀ : E} (hx₀ : ‖x₀‖ = 1)
    {P : Fin k → SurfacePlane E} (hP_inj : Injective P)
    {L : Fin k → Submodule ℝ E}
    (hL_dim : ∀ p, Module.finrank ℝ (L p) = 2)
    (hP_eq : ∀ p, (L p).starProjection = (P p).val)
    (hx_mem : ∀ p, x₀ ∈ L p)
    {u : Fin k → E}
    (hu_mem : ∀ p, u p ∈ L p)
    (hu_orth : ∀ p, ⟪u p, x₀⟫_ℝ = 0)
    (hu_norm : ∀ p, ‖u p‖ = 1)
    {m_pos m_neg : Fin k → ℕ}
    (hsum : ∑ p : Fin k, (m_pos p + m_neg p) = 2)
    (hbal : ∑ p : Fin k, ((m_pos p : ℝ) - (m_neg p : ℝ)) • u p = 0) :
    ∃ p₀ : Fin k, m_pos p₀ = 1 ∧ m_neg p₀ = 1 ∧
      ∀ p : Fin k, p ≠ p₀ → m_pos p = 0 ∧ m_neg p = 0 := by
  have hex_pos : ∃ p₀ : Fin k, 0 < m_pos p₀ + m_neg p₀ := by
    by_contra hall
    push Not at hall
    have hz : ∑ p : Fin k, (m_pos p + m_neg p) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ Nat.eq_zero_of_le_zero (hall p)
    omega
  obtain ⟨p₀, hp₀_gt⟩ := hex_pos
  have hrest_sum : ∑ p ∈ Finset.univ.erase p₀, (m_pos p + m_neg p) =
      2 - (m_pos p₀ + m_neg p₀) := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun p : Fin k ↦ m_pos p + m_neg p)
      (Finset.mem_univ p₀)
    omega
  have hp₀_le : m_pos p₀ + m_neg p₀ ≤ 2 := by
    have := Finset.single_le_sum (f := fun p : Fin k ↦ m_pos p + m_neg p)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p₀)
    omega
  by_cases htwo : m_pos p₀ + m_neg p₀ = 2
  · have hrest_zero : ∀ p ∈ Finset.univ.erase p₀, m_pos p + m_neg p = 0 := by
      have h0 : ∑ p ∈ Finset.univ.erase p₀, (m_pos p + m_neg p) = 0 := by omega
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp h0
    have hbal_single : ((m_pos p₀ : ℝ) - (m_neg p₀ : ℝ)) • u p₀ = 0 := by
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun p : Fin k ↦ ((m_pos p : ℝ) - (m_neg p : ℝ)) • u p) (Finset.mem_univ p₀)
      have hzero_tail : ∑ p ∈ Finset.univ.erase p₀,
          ((m_pos p : ℝ) - (m_neg p : ℝ)) • u p = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hsum_p := hrest_zero p hp
        have h1 : m_pos p = 0 := by omega
        have h2 : m_neg p = 0 := by omega
        simp [h1, h2]
      rw [hzero_tail, add_zero] at hsplit
      exact hsplit.trans hbal
    have hu_ne : u p₀ ≠ 0 := by
      intro h0
      have := hu_norm p₀
      rw [h0, norm_zero] at this
      norm_num at this
    have hdiff_zero : (m_pos p₀ : ℝ) - (m_neg p₀ : ℝ) = 0 :=
      (smul_eq_zero.mp hbal_single).resolve_right hu_ne
    have hmn_eq : m_pos p₀ = m_neg p₀ := by
      have : (m_pos p₀ : ℝ) = (m_neg p₀ : ℝ) := sub_eq_zero.mp hdiff_zero
      exact_mod_cast this
    refine ⟨p₀, by omega, by omega, fun p hp ↦ ?_⟩
    have hsum_p := hrest_zero p (Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p⟩)
    exact ⟨by omega, by omega⟩
  · -- Impossible case: `m_pos p₀ + m_neg p₀ = 1` and some `p₁ ≠ p₀` also has weight `1`.
    have hp₀_eq1 : m_pos p₀ + m_neg p₀ = 1 := by omega
    have hrest_eq1 : ∑ p ∈ Finset.univ.erase p₀, (m_pos p + m_neg p) = 1 := by omega
    have hex_p₁ : ∃ p₁ ∈ Finset.univ.erase p₀, 0 < m_pos p₁ + m_neg p₁ := by
      by_contra hall
      push Not at hall
      have hz : ∑ p ∈ Finset.univ.erase p₀, (m_pos p + m_neg p) = 0 :=
        Finset.sum_eq_zero fun p hp ↦ Nat.eq_zero_of_le_zero (hall p hp)
      omega
    obtain ⟨p₁, hp₁_mem, hp₁_gt⟩ := hex_p₁
    have hp₁_ne : p₁ ≠ p₀ := (Finset.mem_erase.mp hp₁_mem).1
    have hp₁_le : m_pos p₁ + m_neg p₁ ≤ 1 := by
      have := Finset.single_le_sum (f := fun p : Fin k ↦ m_pos p + m_neg p)
        (fun _ _ ↦ Nat.zero_le _) hp₁_mem
      omega
    have hp₁_eq1 : m_pos p₁ + m_neg p₁ = 1 := by omega
    have hother_zero : ∀ p ∈ (Finset.univ.erase p₀).erase p₁, m_pos p + m_neg p = 0 := by
      have hsplit := Finset.add_sum_erase (Finset.univ.erase p₀)
        (fun p : Fin k ↦ m_pos p + m_neg p) hp₁_mem
      have h0 : ∑ p ∈ (Finset.univ.erase p₀).erase p₁, (m_pos p + m_neg p) = 0 := by omega
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp h0
    have hbal_pair :
        ((m_pos p₀ : ℝ) - (m_neg p₀ : ℝ)) • u p₀ +
        ((m_pos p₁ : ℝ) - (m_neg p₁ : ℝ)) • u p₁ = 0 := by
      have h1 := Finset.add_sum_erase Finset.univ
        (fun p : Fin k ↦ ((m_pos p : ℝ) - (m_neg p : ℝ)) • u p) (Finset.mem_univ p₀)
      have h2 := Finset.add_sum_erase (Finset.univ.erase p₀)
        (fun p : Fin k ↦ ((m_pos p : ℝ) - (m_neg p : ℝ)) • u p) hp₁_mem
      have hzero_tail : ∑ p ∈ (Finset.univ.erase p₀).erase p₁,
          ((m_pos p : ℝ) - (m_neg p : ℝ)) • u p = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hs := hother_zero p hp
        have ha : m_pos p = 0 := by omega
        have hb : m_neg p = 0 := by omega
        simp [ha, hb]
      rw [hzero_tail, add_zero] at h2
      rw [← h2] at h1
      exact h1.trans hbal
    have hsgn₀ : (m_pos p₀ : ℝ) - (m_neg p₀ : ℝ) = 1 ∨ (m_pos p₀ : ℝ) - (m_neg p₀ : ℝ) = -1 := by
      have hcases : (m_pos p₀ = 1 ∧ m_neg p₀ = 0) ∨ (m_pos p₀ = 0 ∧ m_neg p₀ = 1) := by omega
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    have hsgn₁ : (m_pos p₁ : ℝ) - (m_neg p₁ : ℝ) = 1 ∨ (m_pos p₁ : ℝ) - (m_neg p₁ : ℝ) = -1 := by
      have hcases : (m_pos p₁ = 1 ∧ m_neg p₁ = 0) ∨ (m_pos p₁ = 0 ∧ m_neg p₁ = 1) := by omega
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    have hcol : u p₁ = u p₀ ∨ u p₁ = -u p₀ := by
      rcases hsgn₀ with h0 | h0 <;> rcases hsgn₁ with h1 | h1
      · rw [h0, h1, one_smul, one_smul] at hbal_pair
        exact Or.inr (eq_neg_of_add_eq_zero_right hbal_pair)
      · rw [h0, h1, one_smul, neg_one_smul] at hbal_pair
        have : u p₀ = u p₁ := sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hbal_pair)
        exact Or.inl this.symm
      · rw [h0, h1, neg_one_smul, one_smul] at hbal_pair
        have : u p₁ = u p₀ := sub_eq_zero.mp (by
          rw [sub_eq_add_neg, add_comm]; exact hbal_pair)
        exact Or.inl this
      · rw [h0, h1, neg_one_smul, neg_one_smul] at hbal_pair
        have hpos : u p₀ + u p₁ = 0 := by
          have := congrArg Neg.neg hbal_pair
          simpa [add_comm] using this
        exact Or.inr (eq_neg_of_add_eq_zero_right hpos)
    have hP_eq_pair : P p₀ = P p₁ :=
      surfacePlane_eq_of_unit_mem_and_conormal_collinear hx₀
        (hL_dim p₀) (hL_dim p₁) (hP_eq p₀) (hP_eq p₁)
        (hx_mem p₀) (hx_mem p₁) (hu_mem p₀) (hu_mem p₁) (hu_orth p₀) (hu_norm p₀) hcol
    exact False.elim (hp₁_ne (hP_inj hP_eq_pair).symm)

/-- Pigeonhole helper: if `M₀` nonnegative integers are each `≥ 2` and sum to
`2 * M₀`, then every term equals `2`. -/
public theorem forall_eq_two_of_forall_ge_two_of_sum_eq_two_mul
    {M₀ : ℕ} {w : Fin M₀ → ℕ}
    (hge : ∀ l : Fin M₀, 2 ≤ w l)
    (hsum : ∑ l : Fin M₀, w l = 2 * M₀) :
    ∀ l : Fin M₀, w l = 2 := by
  intro l₀
  have hdiff : ∑ l : Fin M₀, (w l - 2) = 0 := by
    have hadd : ∑ l : Fin M₀, (w l - 2) + ∑ _l : Fin M₀, (2 : ℕ) = ∑ l : Fin M₀, w l := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ Nat.sub_add_cancel (hge l)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hadd
    omega
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp hdiff
    l₀ (Finset.mem_univ l₀)
  have h2 := hge l₀
  omega

/-- If a sum of `M₀` single-plane varifolds `P (p_of l)` equals a plane sum
containing two distinct planes `P₁ ≠ P₂`, then two distinct indices `l₁ ≠ l₂`
carry `P₁` and `P₂`. -/
public theorem exists_distinct_plane_indices_of_decomposition
    [MeasurableSpace E] [BorelSpace E]
    {M₀ : ℕ} {P_comp : Fin M₀ → SurfacePlane E} {F : Finset (SurfacePlane E)}
    {m : SurfacePlane E → ℕ}
    (hsum : ∑ l : Fin M₀, (P_comp l).markedArea =
      ∑ P ∈ F, (m P : ℝ≥0∞) • P.markedArea)
    {P₁ P₂ : SurfacePlane E} (hne : P₁ ≠ P₂)
    (hP₁ : P₁ ∈ F) (hm₁ : 0 < m P₁) (hP₂ : P₂ ∈ F) (hm₂ : 0 < m P₂) :
    ∃ l₁ l₂ : Fin M₀, l₁ ≠ l₂ ∧ P_comp l₁ = P₁ ∧ P_comp l₂ = P₂ := by
  have hex : ∀ P ∈ F, 0 < m P → ∃ l : Fin M₀, P_comp l = P := by
    intro P hP hm
    let S : Set (SurfaceVarifoldPoint E) :=
      Prod.fst ⁻¹' ball (0 : E) 1 ∩ Prod.snd ⁻¹' ({P} : Set (SurfacePlane E))
    have hS_meas : MeasurableSet S :=
      (isOpen_ball.measurableSet.preimage measurable_fst).inter
        ((measurableSet_singleton P).preimage measurable_snd)
    have hpos : 0 < (∑ Q ∈ F, (m Q : ℝ≥0∞) • Q.markedArea) S := by
      have hf : Measurable (fun x : E ↦ (x, P)) := measurable_id.prodMk measurable_const
      have hterm_pos : 0 < ((m P : ℝ≥0∞) • P.markedArea) S := by
        rw [smul_apply, smul_eq_mul, SurfacePlane.markedArea, Measure.map_apply hf hS_meas]
        have hpre : (fun x : E ↦ (x, P)) ⁻¹' S = ball (0 : E) 1 := by ext x; simp [S]
        rw [hpre, P.area_ball zero_le_one]
        exact ENNReal.mul_pos (by exact_mod_cast hm.ne')
          (ENNReal.ofReal_pos.mpr (by positivity [Real.pi_pos])).ne'
      rw [sum_apply]
      exact lt_of_lt_of_le hterm_pos
        (Finset.single_le_sum (f := fun Q : SurfacePlane E ↦ ((m Q : ℝ≥0∞) • Q.markedArea) S)
          (fun _ _ ↦ bot_le) hP)
    rw [← hsum, sum_apply] at hpos
    by_contra hnone
    push Not at hnone
    have hz : ∑ l : Fin M₀, (P_comp l).markedArea S = 0 := by
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hf : Measurable (fun x : E ↦ (x, P_comp l)) := measurable_id.prodMk measurable_const
      rw [SurfacePlane.markedArea, Measure.map_apply hf hS_meas]
      have hpre : (fun x : E ↦ (x, P_comp l)) ⁻¹' S = ∅ := by
        ext x; simp [S, hnone l]
      rw [hpre, measure_empty]
    rw [hz] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨l₁, hl₁⟩ := hex P₁ hP₁ hm₁
  obtain ⟨l₂, hl₂⟩ := hex P₂ hP₂ hm₂
  refine ⟨l₁, l₂, fun heq ↦ hne ?_, hl₁, hl₂⟩
  rw [← hl₁, heq, hl₂]

end HalfPlaneNormalBalance

section TiltPortmanteau

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- For a single plane `P₀`, the compact set of points in `closedBall 0 3` whose
plane mark deviates from `P₀.val` by at least `c_tilt > 0` is disjoint from
`((N₀ : ℝ≥0∞) • P₀.markedArea).support`. -/
public theorem disjoint_badTiltCompact_single_plane
    {P₀ : SurfacePlane E} {N₀ : ℕ} {c_tilt : ℝ} (hc : 0 < c_tilt) :
    let K_tilt : Set (SurfaceVarifoldPoint E) :=
      {p | ‖p.1‖ ≤ 3 ∧ c_tilt ≤ ‖p.2.val - P₀.val‖}
    IsCompact K_tilt ∧ Disjoint K_tilt (((N₀ : ℝ≥0∞) • P₀.markedArea).support) := by
  intro K_tilt
  refine ⟨?_, ?_⟩
  · have hcl1 : IsClosed {p : SurfaceVarifoldPoint E | ‖p.1‖ ≤ 3} :=
      isClosed_le continuous_fst.norm continuous_const
    have hcl2 : IsClosed {p : SurfaceVarifoldPoint E | c_tilt ≤ ‖p.2.val - P₀.val‖} :=
      isClosed_le continuous_const
        ((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm
    refine (isCompact_closedBall (0 : E) 3 |>.prod isCompact_univ).of_isClosed_subset
      (hcl1.inter hcl2) ?_
    rintro ⟨x, P⟩ ⟨hx, _⟩
    exact ⟨mem_closedBall_zero_iff.mpr hx, trivial⟩
  · have hclosed_eq : IsClosed {p : SurfaceVarifoldPoint E | p.2 = P₀} :=
      isClosed_eq continuous_snd continuous_const
    have hsub : ((N₀ : ℝ≥0∞) • P₀.markedArea).support ⊆
        {p : SurfaceVarifoldPoint E | p.2 = P₀} := by
      refine Measure.support_subset_of_isClosed hclosed_eq ?_
      rw [mem_ae_iff, smul_apply, smul_eq_mul, SurfacePlane.markedArea]
      have hf : Measurable (fun y : E ↦ (y, P₀)) := measurable_id.prodMk measurable_const
      rw [Measure.map_apply hf hclosed_eq.isOpen_compl.measurableSet]
      have hpre : (fun y : E ↦ (y, P₀)) ⁻¹'
          ({p : SurfaceVarifoldPoint E | p.2 = P₀}ᶜ) = ∅ := by
        ext y; simp
      rw [hpre, measure_empty, mul_zero]
    refine Set.disjoint_left.mpr fun p ⟨_, hge⟩ hsupp ↦ ?_
    have heq : p.2 = P₀ := hsub hsupp
    rw [heq, sub_self, norm_zero] at hge
    linarith

/-- Along any vaguely converging spatial rescale sequence to a single plane
`(N₀ : ℝ≥0∞) • P₀.markedArea`, the rescaled mass of the bad tilt set tends to `0`. -/
public theorem tendsto_badTiltCompact_zero_of_single_plane_tangent
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    {q : E} {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    {P₀ : SurfacePlane E} {N₀ : ℕ}
    (ht : VagueMeasureTendsto (fun n ↦ parabolicSurfaceVarifoldRescale q (r n) W) atTop
      ((N₀ : ℝ≥0∞) • P₀.markedArea))
    {c_tilt : ℝ} (hc : 0 < c_tilt) :
    Tendsto (fun n ↦ parabolicSurfaceVarifoldRescale q (r n) W
      {p : SurfaceVarifoldPoint E | ‖p.1‖ ≤ 3 ∧ c_tilt ≤ ‖p.2.val - P₀.val‖}) atTop (𝓝 0) := by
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
            exact lt_of_le_of_lt (measure_mono (ball_subset_ball (le_max_left R 0))) (by
              rw [P₀.area_ball (le_max_right R 0)]
              exact ENNReal.ofReal_lt_top)
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top N₀) hfin
  obtain ⟨hK, hdisj⟩ := disjoint_badTiltCompact_single_plane (P₀ := P₀) (N₀ := N₀) hc
  exact vague_tendsto_zero_of_isCompact_disjoint_support ht hK hdisj

end TiltPortmanteau

section SingleGraphHelper

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
/-- Constructor for `HasSingleGraphAnnuli` from arbitrarily small flat single-graph
annular coverings. -/
public theorem hasSingleGraphAnnuli_of_flat_plane_cover
    {V_c : Measure (SurfaceVarifoldPoint E)} {q : E} {r₀ : ℝ}
    (hcover : ∀ η ∈ Ioo (0 : ℝ) (1 / 4), ∀ β ∈ Ioo (0 : ℝ) (1 / 2), ∀ δ > 0,
      ∃ r ∈ Ioo (0 : ℝ) (min r₀ δ),
        ∃ (L : Submodule ℝ E) (_ : Module.finrank ℝ L = 2) (ν : E),
          ν ∈ Lᗮ ∧ ‖ν‖ = 1 ∧
          ∃ (Ω : Set L) (u : L → ℝ),
            Ω ⊆ Metric.ball (0 : L) r ∧
            LipschitzOnWith (Real.toNNReal η) u Ω ∧
            (surfaceVarifoldMass V_c).support ∩ (ball q r \ closedBall q (β * r)) ⊆
              (fun x : L ↦ q + (x : E) + u x • ν) '' Ω) :
    HasSingleGraphAnnuli V_c q r₀ := by
  intro η hη β hβ δ hδ
  let η' : ℝ := min η (1 / 8)
  have hη'_mem : η' ∈ Ioo (0 : ℝ) (1 / 4) :=
    ⟨lt_min hη (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  obtain ⟨r, hr, L, hL, ν, hν_orth, hν_norm, Ω, u, hΩ, hu, hsub⟩ := hcover η' hη'_mem β hβ δ hδ
  refine ⟨r, hr, L, hL, ν, hν_orth, hν_norm, Ω, u, hΩ, ?_, hsub⟩
  exact hu.weaken (Real.toNNReal_mono (min_le_left _ _))

end SingleGraphHelper

end LeanGeometry.Ilmanen1995
