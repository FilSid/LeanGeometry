module

public import LeanGeometry.Ilmanen1995.ClippedGaussSeamBudget
public import LeanGeometry.Ilmanen1995.EmbeddedRegularLocusClosure
public import LeanGeometry.Ilmanen1995.FixedResidualComparison
public import LeanGeometry.Ilmanen1995.GaussLevelCurvatureBudget
public import LeanGeometry.Ilmanen1995.GaussPatchProjectionCover
public import LeanGeometry.Ilmanen1995.JointGaussRadialCuts
public import LeanGeometry.Ilmanen1995.MaterialProjectionAreaBudget
public import LeanGeometry.Ilmanen1995.VagueCurvatureBudget
import LeanGeometry.Ilmanen1995.FiniteSeamBallCover
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sheet-count-1 vertical transversality over a zero-atom point

For Ilmanen (1995), Theorem 2 (Step 1): near a point `p ∈ spt ‖V_j‖` where
a unit-density smooth self-shrinker component limit `V_j` is tangent to
`span {e 0, e 1}`, pick a nearby graph point `q₀ = frameGraphParam e u y₀`
with `Λ {q₀} = 0`. Using `exists_gaussTilt_levels_with_arclength_budget` for
the single frame `![e 0, e 1]`, `ae_transverseToSphere_normalized`,
`exists_clipped_components_with_diameter_budget`,
`exists_pairwise_disjoint_closedBall_cover_sum_radii`,
`exists_connected_ball_sdiff_closedBalls`,
`proper_finite_projection_cover_of_clipped_patch`, and
`covering_fiber_card_mul_volume_le_area`, we obtain a connected open base
`D_i ⊆ ball y₀ r₀_i` over which the clipped material patch has constant
covering sheet count `m'_i = 1`, giving a unique transverse vertical segment
through the component. -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold NNReal Topology
open ProperImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

section FrameProjectionHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The 2-frame `![e 0, e 1]` extracted from an orthonormal 3-frame is orthonormal. -/
public theorem orthonormal_frameTwo (e : OrthonormalBasis (Fin 3) ℝ E) :
    Orthonormal ℝ (![e 0, e 1] : Fin 2 → E) := by
  constructor
  · intro i; fin_cases i
    · exact e.orthonormal.1 0
    · exact e.orthonormal.1 1
  · intro i j hij; fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact e.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1)
    · exact e.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0)
    · exact absurd rfl hij

omit [FiniteDimensional ℝ E] in
/-- Linear isometry identifying `span {e 0, e 1}` with `ℂ` via the frame coordinates. -/
public noncomputable def framePlaneEquivComplex (e : OrthonormalBasis (Fin 3) ℝ E) :
    (Submodule.span ℝ (range (![e 0, e 1] : Fin 2 → E))) ≃ₗᵢ[ℝ] ℂ :=
  let P := Submodule.span ℝ (range (![e 0, e 1] : Fin 2 → E))
  let toF : P →ₗ[ℝ] ℂ :=
    { toFun := fun v ↦ ⟨⟪v.val, e 0⟫_ℝ, ⟪v.val, e 1⟫_ℝ⟩
      map_add' := fun a b ↦ by
        apply Complex.ext <;> simp [inner_add_left]
      map_smul' := fun c a ↦ by
        apply Complex.ext <;> simp [inner_smul_left] }
  let invF : ℂ →ₗ[ℝ] P :=
    { toFun := fun z ↦ ⟨z.re • e 0 + z.im • e 1, Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))⟩
      map_add' := fun a b ↦ Subtype.ext (by simp [add_smul]; abel)
      map_smul' := fun c a ↦ Subtype.ext (by simp [smul_add, smul_smul]) }
  { toFun := toF
    invFun := invF
    map_add' := toF.map_add'
    map_smul' := toF.map_smul'
    left_inv := fun v ↦ Subtype.ext <| by
      have hv := v.property
      have hrepr : v.val = ⟪v.val, e 0⟫_ℝ • e 0 + ⟪v.val, e 1⟫_ℝ • e 1 := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨i, rfl⟩
          fin_cases i
          · simp [e.orthonormal.1 0, e.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1)]
          · simp [e.orthonormal.1 1, e.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0)]
        · simp
        · intro x y _ _ hx hy
          simp only [inner_add_left, add_smul]
          calc x + y = (⟪x, e 0⟫_ℝ • e 0 + ⟪x, e 1⟫_ℝ • e 1) +
                (⟪y, e 0⟫_ℝ • e 0 + ⟪y, e 1⟫_ℝ • e 1) := by rw [← hx, ← hy]
            _ = (⟪x, e 0⟫_ℝ • e 0 + ⟪y, e 0⟫_ℝ • e 0) +
                (⟪x, e 1⟫_ℝ • e 1 + ⟪y, e 1⟫_ℝ • e 1) := by abel
        · intro c x _ hx
          rw [real_inner_smul_left, real_inner_smul_left, mul_smul, mul_smul, ← smul_add, ← hx]
      exact hrepr.symm
    right_inv := fun z ↦ by
      apply Complex.ext
      · change ⟪z.re • e 0 + z.im • e 1, e 0⟫_ℝ = z.re
        have h1 : ⟪e 1, e 0⟫_ℝ = 0 := e.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0)
        simp [inner_add_left, inner_smul_left, h1, e.orthonormal.1 0]
      · change ⟪z.re • e 0 + z.im • e 1, e 1⟫_ℝ = z.im
        have h0 : ⟪e 0, e 1⟫_ℝ = 0 := e.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1)
        simp [inner_add_left, inner_smul_left, h0, e.orthonormal.1 1]
    norm_map' := fun v ↦ by
      have hv := v.property
      have hrepr : v.val = ⟪v.val, e 0⟫_ℝ • e 0 + ⟪v.val, e 1⟫_ℝ • e 1 := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨i, rfl⟩
          fin_cases i
          · simp [e.orthonormal.1 0, e.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1)]
          · simp [e.orthonormal.1 1, e.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0)]
        · simp
        · intro x y _ _ hx hy
          simp only [inner_add_left, add_smul]
          calc x + y = (⟪x, e 0⟫_ℝ • e 0 + ⟪x, e 1⟫_ℝ • e 1) +
                (⟪y, e 0⟫_ℝ • e 0 + ⟪y, e 1⟫_ℝ • e 1) := by rw [← hx, ← hy]
            _ = (⟪x, e 0⟫_ℝ • e 0 + ⟪y, e 0⟫_ℝ • e 0) +
                (⟪x, e 1⟫_ℝ • e 1 + ⟪y, e 1⟫_ℝ • e 1) := by abel
        · intro c x _ hx
          rw [real_inner_smul_left, real_inner_smul_left, mul_smul, mul_smul, ← smul_add, ← hx]
      have hsq : ‖toF v‖ ^ 2 = ‖v.val‖ ^ 2 := by
        have h1 : ‖toF v‖ ^ 2 = ⟪v.val, e 0⟫_ℝ ^ 2 + ⟪v.val, e 1⟫_ℝ ^ 2 := by
          change ‖(⟨⟪v.val, e 0⟫_ℝ, ⟪v.val, e 1⟫_ℝ⟩ : ℂ)‖ ^ 2 = _
          rw [Complex.sq_norm, Complex.normSq_mk]
          ring
        have h2 : ‖v.val‖ ^ 2 = ⟪v.val, e 0⟫_ℝ ^ 2 + ⟪v.val, e 1⟫_ℝ ^ 2 := by
          conv_lhs => rw [hrepr]
          rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
          have h01 : ⟪e 0, e 1⟫_ℝ = 0 := e.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1)
          have h10 : ⟪e 1, e 0⟫_ℝ = 0 := e.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0)
          simp [inner_smul_left, inner_smul_right, h01, h10, norm_smul,
            e.orthonormal.1 0, e.orthonormal.1 1]
        rw [h1, h2]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

/-- For any `z : E`, `Complex.equivRealProd (framePlaneEquivComplex e (π z)) = frameCoord e z`. -/
public theorem equivRealProd_framePlaneEquivComplex_proj
    (e : OrthonormalBasis (Fin 3) ℝ E) (z : E) :
    Complex.equivRealProd
      (framePlaneEquivComplex e
        ((Submodule.span ℝ (range (![e 0, e 1] : Fin 2 → E))).orthogonalProjectionOnto z)) =
      frameCoord e z := by
  let P := Submodule.span ℝ (range (![e 0, e 1] : Fin 2 → E))
  have hmem0 : e 0 ∈ P := Submodule.subset_span ⟨0, rfl⟩
  have hmem1 : e 1 ∈ P := Submodule.subset_span ⟨1, rfl⟩
  have h0 : ⟪(P.orthogonalProjectionOnto z : E), e 0⟫_ℝ = ⟪z, e 0⟫_ℝ := by
    have := P.inner_starProjection_left_eq_right z (⟨e 0, hmem0⟩ : P)
    simpa [Submodule.starProjection_eq_self_iff.mpr hmem0, real_inner_comm] using this
  have h1 : ⟪(P.orthogonalProjectionOnto z : E), e 1⟫_ℝ = ⟪z, e 1⟫_ℝ := by
    have := P.inner_starProjection_left_eq_right z (⟨e 1, hmem1⟩ : P)
    simpa [Submodule.starProjection_eq_self_iff.mpr hmem1, real_inner_comm] using this
  ext
  · change ⟪(P.orthogonalProjectionOnto z : E), e 0⟫_ℝ = ⟪e 0, z⟫_ℝ
    rw [h0, real_inner_comm]
  · change ⟪(P.orthogonalProjectionOnto z : E), e 1⟫_ℝ = ⟪e 1, z⟫_ℝ
    rw [h1, real_inner_comm]

omit [FiniteDimensional ℝ E] in
/-- `frameCoord e` is 1-Lipschitz (in the max norm on `Plane`). -/
public theorem norm_frameCoord_le (e : OrthonormalBasis (Fin 3) ℝ E) (z : E) :
    ‖frameCoord e z‖ ≤ ‖z‖ := by
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · rw [Real.norm_eq_abs, frameCoord]
    calc |⟪e 0, z⟫_ℝ| ≤ ‖e 0‖ * ‖z‖ := abs_real_inner_le_norm (e 0) z
      _ = ‖z‖ := by rw [e.orthonormal.1 0, one_mul]
  · rw [Real.norm_eq_abs, frameCoord]
    calc |⟪e 1, z⟫_ℝ| ≤ ‖e 1‖ * ‖z‖ := abs_real_inner_le_norm (e 1) z
      _ = ‖z‖ := by rw [e.orthonormal.1 1, one_mul]

omit [FiniteDimensional ℝ E] in
private lemma frameCoord_frameLift (e : OrthonormalBasis (Fin 3) ℝ E) (y : Plane) (h : ℝ) :
    frameCoord e (frameLift e y h) = y := by
  have h01 : ⟪e 0, e 1⟫_ℝ = 0 := e.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1)
  have h02 : ⟪e 0, e 2⟫_ℝ = 0 := e.orthonormal.2 (by decide : (0 : Fin 3) ≠ 2)
  have h10 : ⟪e 1, e 0⟫_ℝ = 0 := e.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0)
  have h12 : ⟪e 1, e 2⟫_ℝ = 0 := e.orthonormal.2 (by decide : (1 : Fin 3) ≠ 2)
  ext
  · change ⟪e 0, y.1 • e 0 + y.2 • e 1 + h • e 2⟫_ℝ = y.1
    simp [inner_add_right, inner_smul_right, h01, h02, e.orthonormal.1 0]
  · change ⟪e 1, y.1 • e 0 + y.2 • e 1 + h • e 2⟫_ℝ = y.2
    simp [inner_add_right, inner_smul_right, h10, h12, e.orthonormal.1 1]

omit [FiniteDimensional ℝ E] in
private lemma frameCoord_frameGraphParam (e : OrthonormalBasis (Fin 3) ℝ E) (u : Plane → ℝ) (y : Plane) :
    frameCoord e (frameGraphParam e u y) = y :=
  frameCoord_frameLift e y (u y)

omit [FiniteDimensional ℝ E] in
private lemma inner_frameLift_e2 (e : OrthonormalBasis (Fin 3) ℝ E) (y : Plane) (h : ℝ) :
    ⟪frameLift e y h, e 2⟫_ℝ = h := by
  have h02 : ⟪e 0, e 2⟫_ℝ = 0 := e.orthonormal.2 (by decide : (0 : Fin 3) ≠ 2)
  have h12 : ⟪e 1, e 2⟫_ℝ = 0 := e.orthonormal.2 (by decide : (1 : Fin 3) ≠ 2)
  change ⟪y.1 • e 0 + y.2 • e 1 + h • e 2, e 2⟫_ℝ = h
  simp [inner_add_left, inner_smul_left, h02, h12, e.orthonormal.1 2]

omit [FiniteDimensional ℝ E] in
/-- Pythagorean decomposition of `‖z - q‖^2` in an orthonormal 3-frame. -/
public theorem norm_sub_sq_le_two_frameCoord_sq_add_height_sq
    (e : OrthonormalBasis (Fin 3) ℝ E) (z q : E) :
    ‖z - q‖ ^ 2 ≤ 2 * ‖frameCoord e z - frameCoord e q‖ ^ 2 + ⟪z - q, e 2⟫_ℝ ^ 2 := by
  have hP : ∑ i : Fin 3, ‖⟪e i, z - q⟫_ℝ‖ ^ 2 = ‖z - q‖ ^ 2 := by
    have := e.sum_sq_norm_inner_right (z - q)
    simpa only [Fin.sum_univ_three] using this
  rw [← hP, Fin.sum_univ_three, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, sq_abs]
  have h0 : |⟪e 0, z - q⟫_ℝ| ≤ ‖frameCoord e z - frameCoord e q‖ := by
    have : ⟪e 0, z - q⟫_ℝ = (frameCoord e z - frameCoord e q).1 := by
      simp [frameCoord, inner_sub_right]
    rw [this, ← Real.norm_eq_abs]; exact le_max_left _ _
  have h1 : |⟪e 1, z - q⟫_ℝ| ≤ ‖frameCoord e z - frameCoord e q‖ := by
    have : ⟪e 1, z - q⟫_ℝ = (frameCoord e z - frameCoord e q).2 := by
      simp [frameCoord, inner_sub_right]
    rw [this, ← Real.norm_eq_abs]; exact le_max_right _ _
  have h2 : ⟪e 2, z - q⟫_ℝ = ⟪z - q, e 2⟫_ℝ := real_inner_comm _ _
  have s0 : ⟪e 0, z - q⟫_ℝ ^ 2 ≤ ‖frameCoord e z - frameCoord e q‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
  have s1 : ⟪e 1, z - q⟫_ℝ ^ 2 ≤ ‖frameCoord e z - frameCoord e q‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [h2]; linarith

/-- A 2-plane `Q` orthogonal to `e 2` has zero `gaussTiltScore` with respect to `![e 0, e 1]`. -/
public theorem gaussTiltScore_eq_zero_of_ortho_e2
    (e : OrthonormalBasis (Fin 3) ℝ E) (Q : SurfacePlane E) {δ : ℝ} (hδ : 0 < δ)
    (hOrtho : ∀ v : E, ⟪Q.val v, e 2⟫_ℝ = 0) :
    gaussTiltScore (![e 0, e 1] : Fin 2 → E) δ Q.val = 0 := by
  refine (gaussTiltScore_eq_zero_iff (![e 0, e 1] : Fin 2 → E) hδ Q.val).mpr ?_
  obtain ⟨U, hU_dim, hQ_eq⟩ := Q.property
  have hU_sub : U ≤ Submodule.span ℝ (range (![e 0, e 1] : Fin 2 → E)) := by
    intro w hw
    have hw0 : ⟪w, e 2⟫_ℝ = 0 := by
      have hself : Q.val w = w := by rw [← hQ_eq]; exact U.starProjection_eq_self_iff.mpr hw
      simpa [hself] using hOrtho w
    have hsum := e.sum_repr' w
    rw [Fin.sum_univ_three, real_inner_comm w (e 2), hw0, zero_smul, add_zero] at hsum
    rw [← hsum]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hspan_dim : Module.finrank ℝ (Submodule.span ℝ (range (![e 0, e 1] : Fin 2 → E))) = 2 := by
    rw [finrank_span_eq_card (orthonormal_frameTwo e).linearIndependent, Fintype.card_fin]
  have hU_eq : U = Submodule.span ℝ (range (![e 0, e 1] : Fin 2 → E)) :=
    Submodule.eq_of_le_of_finrank_eq hU_sub (hU_dim.trans hspan_dim.symm)
  intro i
  rw [← hQ_eq, hU_eq]
  exact (Submodule.span ℝ (range (![e 0, e 1] : Fin 2 → E))).starProjection_eq_self_iff.mpr
    (Submodule.subset_span ⟨i, rfl⟩)

/-- For any linear map `L : Plane →L[ℝ] E` whose `frameCoord e` projection is injective,
`(v₁, v₂) ↦ L v₁ - v₂ • (c • e 2)` is bijective when `c ≠ 0` and `dim E = 3`. -/
public theorem bijective_tangent_sub_e2_of_injective_frameCoord
    (hdim : Module.finrank ℝ E = 3)
    (e : OrthonormalBasis (Fin 3) ℝ E)
    {L : Plane →L[ℝ] E} (hInj : Injective ((frameCoord e).comp L)) {c : ℝ} (hc : c ≠ 0) :
    Bijective (fun v : Plane × ℝ ↦ L v.1 - v.2 • (c • e 2)) := by
  have hlin : (fun v : Plane × ℝ ↦ L v.1 - v.2 • (c • e 2)) =
      ⇑({ toFun := fun v : Plane × ℝ ↦ L v.1 - (v.2 * c) • e 2
          map_add' := fun a b ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, add_mul, add_smul]; abel
          map_smul' := fun r a ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul,
            RingHom.id_apply, smul_sub, mul_assoc, mul_smul] } : (Plane × ℝ) →ₗ[ℝ] E) := by
    ext v; simp [smul_smul]
  rw [hlin]
  have h_inj : Injective (fun v : Plane × ℝ ↦ L v.1 - (v.2 * c) • e 2) := by
    intro a b hab
    have hsub : L (a.1 - b.1) = ((a.2 - b.2) * c) • e 2 := by
      have h0 : L a.1 - L b.1 = (a.2 * c) • e 2 - (b.2 * c) • e 2 := by
        have := congrArg (fun x ↦ x + (a.2 * c) • e 2 - L b.1) hab
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
      rw [map_sub, sub_mul, sub_smul]; exact h0
    have hfc0 : frameCoord e (e 2) = 0 := by
      ext
      · exact e.orthonormal.2 (by decide : (0 : Fin 3) ≠ 2)
      · exact e.orthonormal.2 (by decide : (1 : Fin 3) ≠ 2)
    have h1 : (frameCoord e).comp L (a.1 - b.1) = 0 := by
      change frameCoord e (L (a.1 - b.1)) = 0
      rw [hsub, map_smul, hfc0, smul_zero]
    have ha1 : a.1 = b.1 := sub_eq_zero.mp (hInj (by simpa using h1))
    have ha2 : ((a.2 - b.2) * c) • e 2 = 0 := by rwa [ha1, sub_self, map_zero, eq_comm] at hsub
    have hsc : (a.2 - b.2) * c = 0 := (smul_eq_zero.mp ha2).resolve_right (by
      intro h0; have := e.orthonormal.1 2; rw [h0, norm_zero] at this; norm_num at this)
    have ha2' : a.2 = b.2 := sub_eq_zero.mp ((mul_eq_zero.mp hsc).resolve_right hc)
    exact Prod.ext ha1 ha2'
  have hdim_eq : Module.finrank ℝ (Plane × ℝ) = Module.finrank ℝ E := by
    simp [Module.finrank_prod, Module.finrank_self, hdim]
  exact ⟨h_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp h_inj⟩

/-- Volume of an open ball (square) in `Plane = ℝ × ℝ` with the max norm. -/
public theorem volume_ball_plane (y : Plane) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure Plane) (Metric.ball y r) = ENNReal.ofReal (4 * r ^ 2) := by
  have heq : Metric.ball y r = Ioo (y.1 - r) (y.1 + r) ×ˢ Ioo (y.2 - r) (y.2 + r) := by
    ext z; simp only [Metric.mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff,
      Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, abs_lt, mem_prod, mem_Ioo]
    constructor <;> rintro ⟨⟨a, b⟩, c, d⟩ <;> exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

/-- Volume of a closed ball (square) in `Plane = ℝ × ℝ` with the max norm. -/
public theorem volume_closedBall_plane (y : Plane) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure Plane) (Metric.closedBall y r) = ENNReal.ofReal (4 * r ^ 2) := by
  have heq : Metric.closedBall y r = Icc (y.1 - r) (y.1 + r) ×ˢ Icc (y.2 - r) (y.2 + r) := by
    ext z; simp only [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def, max_le_iff,
      Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, abs_le, mem_prod, mem_Icc]
    constructor <;> rintro ⟨⟨a, b⟩, c, d⟩ <;> exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

end FrameProjectionHelpers

section SheetCountOne

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 2000000 in
set_option linter.unusedSectionVars false in
/-- Over a zero-atom point `q₀` of `Λ` near `p` (where `V_j` is a smooth unit-density
self-shrinker graph tangent to `span {e 0, e 1}`), eventually for `i` there exists a
vertical segment `[z_bot', z_top']` in `frameCylinder e p δ' h'` meeting `A i j`
transversely at a single interior point `w₀ ∈ A₀_i`, with `z_bot'` connected to `z_bot`
below the trapped slab and `z_top'` connected to `z_top` above the trapped slab. -/
public theorem exists_single_transverse_vertical_segment
    (hdim : Module.finrank ℝ E = 3)
    (e : OrthonormalBasis (Fin 3) ℝ E)
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    (hC3 : ∀ k i, ContDiffOn ℝ 3 ((S k).position ∘ (S k).inverse i) ((S k).charts i).target)
    (hsm : ∀ k, ContMDiff IP 𝓘(ℝ, E) 2 (S k).position)
    {C : ℝ}
    (hMass_C : ∀ k x r, 0 < r →
      surfaceVarifoldMass (S k).varifold (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ 2))
    {Λ : Measure E} [Λ.Regular]
    (hΛ : VagueMeasureTendsto (fun k ↦ (S k).curvatureEnergyMeasure) atTop Λ)
    {p : E} {a s : ℝ} {m : ℕ} {V_j : Measure (SurfaceVarifoldPoint E)} [V_j.Regular]
    (hs_pos : 0 < s)
    (hgr : HasUnitSmoothShrinkerGraphAt V_j (Metric.ball p s) p)
    (hTan : ∀ Q : SurfacePlane E,
      HasStrongSurfaceTangent (surfaceVarifoldMass V_j).support p Q →
        ∀ v : E, ⟪Q.val v, e 2⟫_ℝ = 0)
    {δ h δ' h' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') (hδ'_le : δ' ≤ δ / 2)
    (hh' : 0 < h') (hh'_le : h' ≤ h / 2)
    (hCyl_sub : frameCylinder e p δ' h' ⊆ Metric.ball p (s / 2))
    {u : Plane → ℝ}
    (hu_sm : ContDiffOn ℝ ∞ u (Metric.ball (frameCoord e p) δ))
    (hu_p : u (frameCoord e p) = ⟪p, e 2⟫_ℝ)
    (hdu_p : fderiv ℝ u (frameCoord e p) = 0)
    (hu_bd : ∀ y ∈ Metric.ball (frameCoord e p) δ', |u y - ⟪p, e 2⟫_ℝ| < h' / 4)
    (hN_eq : (surfaceVarifoldMass V_j).support ∩ frameCylinder e p δ h =
      {z ∈ frameCylinder e p δ h | ⟪z, e 2⟫_ℝ = u (frameCoord e z)})
    (hDens_Vj : ∀ z ∈ Metric.ball p s, z ∈ (surfaceVarifoldMass V_j).support →
      Tendsto (fun r ↦ (surfaceVarifoldMass V_j).real (Metric.ball z r) / (Real.pi * r ^ 2))
        (𝓝[>] 0) (𝓝 1))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {t_seq : ℕ → ℝ} (ht_seq : Tendsto t_seq atTop (𝓝 s))
    {A : ℕ → Fin m → Set M} {j : Fin m}
    (hl : ∀ i, (S (φ i)).IsComponentLabeling p a (t_seq i) m (A i))
    (hDens : ∀ i, ∀ z ∈ Metric.closedBall p (t_seq i), ∀ r ∈ Ioc (0 : ℝ) (t_seq i),
      (S (φ i)).area.real (A i j ∩ (S (φ i)).position ⁻¹' Metric.ball z r) <
        Real.pi * (1 + (1 : ℝ) / 16) * r ^ 2)
    (hPart : VagueMeasureTendsto (fun i ↦ (S (φ i)).partVarifold (A i j)) atTop V_j)
    (hS_trap : ∀ ε_t : ℝ, 0 < ε_t → ∀ᶠ i in atTop,
      ∀ z ∈ frameCylinder e p δ' h' ∩
        (S (φ i)).position '' (A i j ∩ (S (φ i)).position ⁻¹' Metric.ball p (t_seq i)),
        |⟪z, e 2⟫_ℝ - u (frameCoord e z)| < ε_t) :
    ∀ᶠ i in atTop,
      let B_i := Metric.ball p (t_seq i)
      let A₀_i := A i j ∩ (S (φ i)).position ⁻¹' B_i
      let z_bot := frameGraphParam e (fun _ ↦ ⟪p, e 2⟫_ℝ - 3 * h' / 4) (frameCoord e p)
      let z_top := frameGraphParam e (fun _ ↦ ⟪p, e 2⟫_ℝ + 3 * h' / 4) (frameCoord e p)
      ∃ (y_seg : Plane) (w₀ : M) (s₀ : ℝ),
        y_seg ∈ Metric.ball (frameCoord e p) δ' ∧
        w₀ ∈ A₀_i ∧ s₀ ∈ Ioo (0 : ℝ) 1 ∧
        let z_bot' := frameLift e y_seg (⟪p, e 2⟫_ℝ - 3 * h' / 4)
        let z_top' := frameLift e y_seg (⟪p, e 2⟫_ℝ + 3 * h' / 4)
        z_bot' ∈ B_i \ (S (φ i)).position '' A₀_i ∧
        z_top' ∈ B_i \ (S (φ i)).position '' A₀_i ∧
        z_bot' ∈ connectedComponentIn (B_i \ (S (φ i)).position '' A₀_i) z_bot ∧
        z_top' ∈ connectedComponentIn (B_i \ (S (φ i)).position '' A₀_i) z_top ∧
        (S (φ i)).position w₀ = z_bot' + s₀ • (z_top' - z_bot') ∧
        (∀ w ∈ A i j, ∀ s_t ∈ Icc (0 : ℝ) 1,
          (S (φ i)).position w = z_bot' + s_t • (z_top' - z_bot') → w = w₀ ∧ s_t = s₀) ∧
        Bijective (fun v : Plane × ℝ ↦
          fderiv ℝ ((S (φ i)).position ∘ (extChartAt IP w₀).symm) (extChartAt IP w₀ w₀) v.1 -
          v.2 • (z_top' - z_bot')) := by
  let e₂ : Fin 2 → E := ![e 0, e 1]
  let P_sub : Submodule ℝ E := Submodule.span ℝ (range e₂)
  let π_P : E →L[ℝ] P_sub := P_sub.orthogonalProjectionOnto
  let b_P : P_sub ≃ₗᵢ[ℝ] ℂ := framePlaneEquivComplex e
  have he₂_ortho : Orthonormal ℝ e₂ := orthonormal_frameTwo e
  have hDim_P : Module.finrank ℝ P_sub = 2 := by
    rw [finrank_span_eq_card he₂_ortho.linearIndependent, Fintype.card_fin]
  have hTilt_cond : 2 * Real.sqrt (((1 : ℝ) / 8) ^ 2 + 2 * ((1 : ℝ) / 16) * ((1 : ℝ) / 8)) < 1 := by
    have : ((1 : ℝ) / 8) ^ 2 + 2 * ((1 : ℝ) / 16) * ((1 : ℝ) / 8) = 1 / 32 := by norm_num
    rw [this]
    have hsq : (2 * Real.sqrt (1 / 32)) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (1 / 32)]
  -- Step 1: Find an open neighborhood O_p of p where V_j's marked tangent planes have tilt < 1/16.
  obtain ⟨U_ch, p_ch, V_ch, G_ch, _, hch, hp_ch, _, _, _, _, _, _, htan_ch, _, hMark_ch⟩ := hgr
  obtain ⟨ha_p, hG_ap⟩ := hch.regular.1 p hp_ch
  let Q_p : SurfacePlane E := chartSurfacePlane G_ch (p_ch p) (hch.regular.2.2 (p_ch p) ha_p).2.2.2
  have hQp_strong : HasStrongSurfaceTangent (surfaceVarifoldMass V_j).support p Q_p := by
    have := (htan_ch (p_ch p) ha_p Q_p).mpr rfl
    rwa [hG_ap] at this
  have hQp_tilt : gaussTiltScore e₂ (1 / 16) Q_p.val = 0 :=
    gaussTiltScore_eq_zero_of_ortho_e2 e Q_p (by norm_num) (hTan Q_p hQp_strong)
  let T_open : Set (SurfacePlane E) := {Q : SurfacePlane E | gaussTiltScore e₂ (1 / 16) Q.val < 1 / 16}
  have hT_open : IsOpen T_open :=
    isOpen_lt ((contDiff_gaussTiltScore e₂ (by norm_num : (0 : ℝ) < 1 / 16)).continuous.comp
      continuous_subtype_val) continuous_const
  let W_V : Set V_ch := hch.marked ⁻¹' (univ ×ˢ T_open)
  have hWV_open : IsOpen W_V :=
    (isOpen_univ.prod hT_open).preimage hch.continuous_marked
  have hap_WV : (⟨p_ch p, ha_p⟩ : V_ch) ∈ W_V := by
    change (hch.marked ⟨p_ch p, ha_p⟩).1 ∈ univ ∧ gaussTiltScore e₂ (1 / 16) Q_p.val < 1 / 16
    exact ⟨trivial, by rw [hQp_tilt]; norm_num⟩
  let O_p : Set E := U_ch ∩ p_ch ⁻¹' (Subtype.val '' W_V)
  have hO_p_open : IsOpen O_p :=
    hch.1.inter ((hch.2.1.isOpenMap_subtype_val _ hWV_open).preimage p_ch.continuous)
  have hp_Op : p ∈ O_p := ⟨hp_ch.2, ⟨⟨p_ch p, ha_p⟩, hap_WV, rfl⟩⟩
  have hV_tilt_full : ∀ (B_sub : Set E), IsOpen B_sub → B_sub ⊆ O_p →
      V_j (B_sub ×ˢ T_open) = (surfaceVarifoldMass V_j) B_sub := by
    intro B_sub hBo hBsub
    have hB_U : B_sub ⊆ U_ch := hBsub.trans inter_subset_left
    have h1 : V_j (B_sub ×ˢ T_open) = (V_j.restrict (Prod.fst ⁻¹' U_ch)) (B_sub ×ˢ T_open) := by
      rw [Measure.restrict_apply (hBo.measurableSet.prod hT_open.measurableSet)]
      congr 1; ext z; simp only [mem_inter_iff, mem_prod, mem_preimage]
      exact ⟨fun hz ↦ ⟨hz, hB_U hz.1⟩, fun hz ↦ hz.1⟩
    have h2 : (surfaceVarifoldMass V_j) B_sub =
        (V_j.restrict (Prod.fst ⁻¹' U_ch)) (B_sub ×ˢ univ) := by
      rw [Measure.restrict_apply (hBo.measurableSet.prod MeasurableSet.univ),
        surfaceVarifoldMass, Measure.map_apply measurable_fst hBo.measurableSet]
      congr 1; ext z; simp only [mem_inter_iff, mem_prod, mem_univ, and_true, mem_preimage]
      exact ⟨fun hz ↦ ⟨hz, hB_U hz⟩, fun hz ↦ hz.1⟩
    rw [h1, h2, hMark_ch]
    have hcm := hch.continuous_marked.measurable
    rw [Measure.map_apply hcm (hBo.measurableSet.prod hT_open.measurableSet),
      Measure.map_apply hcm (hBo.measurableSet.prod MeasurableSet.univ)]
    congr 1; ext ⟨a', ha'⟩
    simp only [mem_preimage, mem_prod, mem_univ, and_true]
    refine and_iff_left_iff_imp.mpr fun haB ↦ ?_
    have hmem_Op : G_ch a' ∈ O_p := hBsub haB
    have hpa : p_ch (G_ch a') = a' := hch.2.2.2.1 a' ha'
    have hmem_W : a' ∈ Subtype.val '' W_V := by simpa [hpa] using hmem_Op.2
    obtain ⟨⟨a'', ha''⟩, ha''W, heq⟩ := hmem_W
    have ha_eq : a'' = a' := heq
    subst ha_eq
    exact ha''W.2
  -- Step 2: Pick r_y > 0 so ball (frameCoord e p) r_y graphs into O_p ∩ frameCylinder e p δ' h'
  -- and has ‖fderiv ℝ u‖ < 1/32.
  have hcont_G : ContinuousAt (frameGraphParam e u) (frameCoord e p) := by
    have hdu : ContinuousAt u (frameCoord e p) :=
      hu_sm.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
    change ContinuousAt (fun y : Plane ↦ y.1 • e 0 + y.2 • e 1 + u y • e 2) (frameCoord e p)
    exact ((continuous_fst.continuousAt.smul continuousAt_const).add
      (continuous_snd.continuousAt.smul continuousAt_const)).add
      (hdu.smul continuousAt_const)
  have hGp_eq : frameGraphParam e u (frameCoord e p) = p := by
    have hsum := e.sum_repr' p
    rw [Fin.sum_univ_three] at hsum
    change (frameCoord e p).1 • e 0 + (frameCoord e p).2 • e 1 + u (frameCoord e p) • e 2 = p
    rw [hu_p]
    simpa [frameCoord, real_inner_comm, add_assoc] using hsum
  obtain ⟨r_p, hr_p_pos, hr_p_sub⟩ := Metric.eventually_nhds_iff.mp
    (hcont_G.preimage_mem_nhds (hGp_eq.symm ▸ (hO_p_open.inter (isOpen_frameCylinder e p δ' h')).mem_nhds
      ⟨hp_Op, ⟨by simpa using hδ', by simpa using hh'⟩⟩))
  have hdu_cont : ContinuousAt (fderiv ℝ u) (frameCoord e p) :=
    ((hu_sm.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))).of_le
      (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).continuousAt_fderiv (by simp)
  obtain ⟨r_du, hr_du_pos, hr_du_sub⟩ := Metric.eventually_nhds_iff.mp
    (hdu_cont.eventually (by
      have : Metric.ball (0 : Plane →L[ℝ] ℝ) (1 / 32) ∈ 𝓝 (fderiv ℝ u (frameCoord e p)) := by
        rw [hdu_p]; exact Metric.ball_mem_nhds 0 (by norm_num)
      exact this))
  let r_y : ℝ := min r_p (min r_du (δ' / 2))
  have hr_y_pos : 0 < r_y := lt_min hr_p_pos (lt_min hr_du_pos (half_pos hδ'))
  have hG_inj : InjOn (frameGraphParam e u) (Metric.ball (frameCoord e p) r_y) := by
    intro y₁ _ y₂ _ heq
    rw [← frameCoord_frameGraphParam e u y₁, ← frameCoord_frameGraphParam e u y₂, heq]
  have hG_cont : ContinuousOn (frameGraphParam e u) (Metric.ball (frameCoord e p) r_y) := by
    have hsub : Metric.ball (frameCoord e p) r_y ⊆ Metric.ball (frameCoord e p) δ :=
      Metric.ball_subset_ball (((min_le_right _ _).trans (min_le_right _ _)).trans
        ((half_le_self hδ'.le).trans (hδ'_le.trans (half_le_self hδ.le))))
    change ContinuousOn (fun y : Plane ↦ y.1 • e 0 + y.2 • e 1 + u y • e 2) _
    exact ((continuous_fst.continuousOn.smul continuousOn_const).add
      (continuous_snd.continuousOn.smul continuousOn_const)).add
      ((hu_sm.continuousOn.mono hsub).smul continuousOn_const)
  obtain ⟨y₀, hy₀_ball, hΛ_zero⟩ :=
    exists_zero_atom_on_graph Λ hr_y_pos hG_cont hG_inj
  let q₀ : E := frameGraphParam e u y₀
  have hq₀_in : q₀ ∈ O_p ∩ frameCylinder e p δ' h' :=
    hGp_eq ▸ hr_p_sub ((Metric.mem_ball.mp hy₀_ball).trans_le (min_le_left _ _))
  have hq₀_coord : frameCoord e q₀ = y₀ := frameCoord_frameGraphParam e u y₀
  have hq₀_h : ⟪q₀, e 2⟫_ℝ = u y₀ := inner_frameLift_e2 e y₀ (u y₀)
  have hq₀_supp : q₀ ∈ (surfaceVarifoldMass V_j).support := by
    have hcyl_big : q₀ ∈ frameCylinder e p δ h :=
      ⟨hq₀_in.2.1.trans_le (hδ'_le.trans (half_le_self hδ.le)),
       hq₀_in.2.2.trans_le (hh'_le.trans (half_le_self (by linarith)))⟩
    have hmem : q₀ ∈ {z ∈ frameCylinder e p δ h | ⟪z, e 2⟫_ℝ = u (frameCoord e z)} :=
      ⟨hcyl_big, by rw [hq₀_h, hq₀_coord]⟩
    rw [← hN_eq] at hmem
    exact hmem.1
  have hq₀_ball_s : q₀ ∈ Metric.ball p s :=
    Metric.ball_subset_ball (by linarith) (hCyl_sub hq₀_in.2)
  -- Step 3: Universal tiny curvature threshold c_curv (r_cyl^2 cancels out!).
  let C_0 : ℝ := 512 * Real.sqrt (4 * max C 1)
  have hC0_pos : 0 < C_0 := by dsimp [C_0]; positivity
  let c_curv : ℝ := (1 / (1000 * C_0)) ^ 2
  have hc_pos : 0 < c_curv := by dsimp [c_curv]; positivity
  have hc_sqrt_le : C_0 * Real.sqrt c_curv = 1 / 1000 := by
    dsimp [c_curv]
    rw [Real.sqrt_sq (by positivity)]
    field_simp
  -- Step 4: Choose r_cyl > 0 small enough around q₀.
  have hΛ_small : ∀ᶠ r : ℝ in 𝓝[>] 0, Λ (Metric.closedBall q₀ (3 * r)) < ENNReal.ofReal c_curv := by
    have hseq : Tendsto (fun n : ℕ ↦ Λ (Metric.closedBall q₀ (1 / ((n : ℝ) + 1))))
        atTop (𝓝 (Λ (⋂ n : ℕ, Metric.closedBall q₀ (1 / ((n : ℝ) + 1))))) := by
      refine tendsto_measure_iInter_atTop
        (fun n ↦ Metric.isClosed_closedBall.nullMeasurableSet)
        (fun m n hmn ↦ Metric.closedBall_subset_closedBall
          (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)))
        ⟨0, (isCompact_closedBall q₀ (1 / (((0 : ℕ) : ℝ) + 1))).measure_lt_top.ne⟩
    have hinter : (⋂ n : ℕ, Metric.closedBall q₀ (1 / ((n : ℝ) + 1))) = {q₀} := by
      ext z; simp only [mem_iInter, Metric.mem_closedBall, mem_singleton_iff]
      constructor
      · intro hz
        refine dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)
        exact le_of_tendsto_of_tendsto' tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat hz
      · rintro rfl n; simp; positivity
    rw [hinter, hΛ_zero] at hseq
    obtain ⟨n, hn⟩ := (hseq.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hc_pos))).exists
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (3 * ((n : ℝ) + 1)) by positivity)] with r hr
    refine (measure_mono (Metric.closedBall_subset_closedBall ?_)).trans_lt hn
    have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * ((n : ℝ) + 1))).mp hr.2
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr (by linarith)
  have hDens_q0 : ∀ᶠ r : ℝ in 𝓝[>] 0,
      ENNReal.ofReal (r ^ 2 / 4) ≤ (surfaceVarifoldMass V_j) (Metric.ball q₀ (r / 2)) := by
    have ht := (hDens_Vj q₀ hq₀_ball_s hq₀_supp).comp
      (show Tendsto (fun r : ℝ ↦ r / 2) (𝓝[>] 0) (𝓝[>] 0) by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).div_const (2 : ℝ)
        · filter_upwards [self_mem_nhdsWithin] with r hr; exact half_pos (mem_Ioi.mp hr))
    filter_upwards [ht.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      self_mem_nhdsWithin] with r hr hr_pos
    have hr_p : 0 < r := mem_Ioi.mp hr_pos
    have hdenom : 0 < Real.pi * (r / 2) ^ 2 := by positivity
    have hreal : (1 / 2 : ℝ) * (Real.pi * (r / 2) ^ 2) <
        (surfaceVarifoldMass V_j).real (Metric.ball q₀ (r / 2)) := (lt_div_iff₀ hdenom).mp hr
    have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hle : r ^ 2 / 4 ≤ (surfaceVarifoldMass V_j).real (Metric.ball q₀ (r / 2)) := by
      nlinarith [sq_pos_of_pos hr_p]
    have hfin : (surfaceVarifoldMass V_j) (Metric.ball q₀ (r / 2)) ≠ ⊤ := fun htop ↦ by
      have h0 : (surfaceVarifoldMass V_j).real (Metric.ball q₀ (r / 2)) = 0 := by
        simp [Measure.real, htop]
      linarith [sq_pos_of_pos hr_p]
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hle
  have hOp_cyl : ∀ᶠ r : ℝ in 𝓝[>] 0,
      Metric.closedBall q₀ (3 * r) ⊆ O_p ∩ frameCylinder e p δ' h' := by
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp
      ((hO_p_open.inter (isOpen_frameCylinder e p δ' h')).mem_nhds hq₀_in)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ρ / 4 by positivity)] with r hr
    exact (Metric.closedBall_subset_ball (by linarith [hr.2])).trans hρ_sub
  have hy_in_ry : ∃ ρ_y > 0, Metric.ball y₀ (2 * ρ_y) ⊆ Metric.ball (frameCoord e p) r_y := by
    have hlt : dist y₀ (frameCoord e p) < r_y := Metric.mem_ball.mp hy₀_ball
    refine ⟨(r_y - dist y₀ (frameCoord e p)) / 2, by linarith, fun z hz ↦ ?_⟩
    rw [Metric.mem_ball] at hz ⊢
    linarith [dist_triangle z y₀ (frameCoord e p)]
  obtain ⟨ρ_y, hρ_y_pos, hρ_y_sub⟩ := hy_in_ry
  have hu_osc : ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ y ∈ Metric.ball y₀ (2 * r), |u y - u y₀| < r / 16 := by
    filter_upwards [Ioo_mem_nhdsGT hρ_y_pos] with r hr y hy
    have hr_p : 0 < r := hr.1
    have hsub_ball : Metric.ball y₀ (2 * r) ⊆ Metric.ball (frameCoord e p) r_y :=
      (Metric.ball_subset_ball (by linarith [hr.2])).trans hρ_y_sub
    have hmv : ‖u y - u y₀‖ ≤ (1 / 32 : ℝ) * ‖y - y₀‖ := by
      refine (convex_ball y₀ (2 * r)).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := u) (f' := fderiv ℝ u) (C := 1 / 32) ?_ ?_ (Metric.mem_ball_self (by positivity)) hy
      · intro w hw
        have hw_δ : w ∈ Metric.ball (frameCoord e p) δ :=
          Metric.ball_subset_ball (((min_le_right _ _).trans (min_le_right _ _)).trans
            ((half_le_self hδ'.le).trans (hδ'_le.trans (half_le_self hδ.le)))) (hsub_ball hw)
        exact ((hu_sm.contDiffAt (Metric.isOpen_ball.mem_nhds hw_δ)).differentiableAt
          (by simp)).hasFDerivAt.hasFDerivWithinAt
      · intro w hw
        have hdw : dist w (frameCoord e p) < r_du :=
          (Metric.mem_ball.mp (hsub_ball hw)).trans_le ((min_le_right _ _).trans (min_le_left _ _))
        have h := hr_du_sub hdw
        rw [dist_zero_right] at h
        exact h.le
    rw [Real.norm_eq_abs] at hmv
    have hdy : ‖y - y₀‖ < 2 * r := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    linarith
  have hDens_q0_r : ∀ᶠ r : ℝ in 𝓝[>] 0,
      ENNReal.ofReal ((15 : ℝ) / 16 * (Real.pi * r ^ 2)) ≤ (surfaceVarifoldMass V_j) (Metric.ball q₀ r) := by
    have ht := hDens_Vj q₀ hq₀_ball_s hq₀_supp
    filter_upwards [ht.eventually (lt_mem_nhds (by norm_num : (15 : ℝ) / 16 < 1)),
      self_mem_nhdsWithin] with r hr hr_pos
    have hr_p : 0 < r := mem_Ioi.mp hr_pos
    have hdenom : 0 < Real.pi * r ^ 2 := by positivity
    have hreal : (15 : ℝ) / 16 * (Real.pi * r ^ 2) <
        (surfaceVarifoldMass V_j).real (Metric.ball q₀ r) := (lt_div_iff₀ hdenom).mp hr
    have hfin : (surfaceVarifoldMass V_j) (Metric.ball q₀ r) ≠ ⊤ := fun htop ↦ by
      have h0 : (surfaceVarifoldMass V_j).real (Metric.ball q₀ r) = 0 := by
        simp [Measure.real, htop]
      linarith [mul_pos (by norm_num : (0 : ℝ) < 15 / 16) hdenom]
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hreal.le
  have hr_all : ∀ᶠ r : ℝ in 𝓝[>] 0,
      0 < r ∧
      Λ (Metric.closedBall q₀ (3 * r)) < ENNReal.ofReal c_curv ∧
      ENNReal.ofReal (r ^ 2 / 4) ≤ (surfaceVarifoldMass V_j) (Metric.ball q₀ (r / 2)) ∧
      ENNReal.ofReal ((15 : ℝ) / 16 * (Real.pi * r ^ 2)) ≤ (surfaceVarifoldMass V_j) (Metric.ball q₀ r) ∧
      Metric.closedBall q₀ (3 * r) ⊆ O_p ∩ frameCylinder e p δ' h' ∧
      (∀ y ∈ Metric.ball y₀ (2 * r), |u y - u y₀| < r / 16) ∧
      r ∈ Ioo (0 : ℝ) (s / 8) ∧
      r ∈ Ioo (0 : ℝ) ρ_y := by
    filter_upwards [self_mem_nhdsWithin, hΛ_small, hDens_q0, hDens_q0_r, hOp_cyl, hu_osc,
      Ioo_mem_nhdsGT (show (0 : ℝ) < s / 8 by positivity), Ioo_mem_nhdsGT hρ_y_pos] with
      r h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨mem_Ioi.mp h1, h2, h3, h4, h5, h6, h7, h8⟩
  obtain ⟨r_cyl, hr_cyl_pos, hr_Λ, hr_dens, hr_dens_r, hr_Op, hr_osc, hr_s, hr_y2⟩ := hr_all.exists
  have hB_q0_sub_s : Metric.closedBall q₀ (3 * r_cyl) ⊆ Metric.ball p (s / 2) :=
    fun z hz ↦ hCyl_sub (hr_Op hz).2
  have hΩ_var_ge : ENNReal.ofReal (r_cyl ^ 2 / 4) ≤ V_j (Metric.ball q₀ (r_cyl / 2) ×ˢ T_open) := by
    rw [hV_tilt_full (Metric.ball q₀ (r_cyl / 2)) Metric.isOpen_ball
      (fun z hz ↦ (hr_Op (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz))).1)]
    exact hr_dens
  have hΩ_var_ge_r : ENNReal.ofReal ((15 : ℝ) / 16 * (Real.pi * r_cyl ^ 2)) ≤
      V_j (Metric.ball q₀ r_cyl ×ˢ T_open) := by
    rw [hV_tilt_full (Metric.ball q₀ r_cyl) Metric.isOpen_ball
      (fun z hz ↦ (hr_Op (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz))).1)]
    exact hr_dens_r
  have hy_ball_δ' : Metric.ball y₀ (2 * r_cyl) ⊆ Metric.ball (frameCoord e p) δ' :=
    ((Metric.ball_subset_ball (by linarith [hr_y2.2])).trans hρ_y_sub).trans
      (Metric.ball_subset_ball (((min_le_right _ _).trans (min_le_right _ _)).trans
        (half_le_self hδ'.le)))
  -- Step 5: Eventually for i, run the Gauss tilt cut + projection cover + sheet-count-1 argument.
  have hΛ_ev : ∀ᶠ i in atTop,
      (S (φ i)).curvatureEnergyMeasure (Metric.closedBall q₀ (3 * r_cyl)) < ENNReal.ofReal c_curv := by
    let : ∀ k, IsFiniteMeasureOnCompacts (S k).curvatureEnergyMeasure :=
      fun k ↦ (S k).isFiniteMeasureOnCompacts_curvatureEnergyMeasure
    exact hφ.tendsto_atTop.eventually
      (hΛ.eventually_measure_compact_lt (isCompact_closedBall q₀ (3 * r_cyl)) hr_Λ)
  have hV_ev_of : ∀ (U : Set (SurfaceVarifoldPoint E)) (c₁ c₂ : ℝ), IsOpen U → 0 ≤ c₂ →
      c₂ < c₁ → ENNReal.ofReal c₁ ≤ V_j U →
      ∀ᶠ i in atTop, ENNReal.ofReal c₂ < ((S (φ i)).partVarifold (A i j)) U := by
    intro U c₁ c₂ hU _ hlt hle
    by_contra hnot
    have hfreq : ∃ᶠ i in atTop, ((S (φ i)).partVarifold (A i j)) U ≤ ENNReal.ofReal c₂ :=
      (not_eventually.mp hnot).mono fun _ hi ↦ le_of_not_gt hi
    obtain ⟨ψ, hψ, hψ_le⟩ := Filter.extraction_of_frequently_atTop hfreq
    have hlim := (hPart.comp hψ.tendsto_atTop).measure_open_le_of_tendsto_bound hU
      tendsto_const_nhds (Eventually.of_forall hψ_le)
    exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hlt).not_ge (hle.trans hlim)
  have hV_ev : ∀ᶠ i in atTop,
      ENNReal.ofReal (r_cyl ^ 2 / 8) <
        ((S (φ i)).partVarifold (A i j)) (Metric.ball q₀ (r_cyl / 2) ×ˢ T_open) :=
    hV_ev_of _ (r_cyl ^ 2 / 4) (r_cyl ^ 2 / 8) (Metric.isOpen_ball.prod hT_open)
      (by positivity) (by nlinarith [sq_pos_of_pos hr_cyl_pos]) hΩ_var_ge
  have hV_ev_r : ∀ᶠ i in atTop,
      ENNReal.ofReal ((7 : ℝ) / 8 * (Real.pi * r_cyl ^ 2)) <
        ((S (φ i)).partVarifold (A i j)) (Metric.ball q₀ r_cyl ×ˢ T_open) :=
    hV_ev_of _ ((15 : ℝ) / 16 * (Real.pi * r_cyl ^ 2)) ((7 : ℝ) / 8 * (Real.pi * r_cyl ^ 2))
      (Metric.isOpen_ball.prod hT_open) (by positivity)
      (by nlinarith [Real.pi_pos, sq_pos_of_pos hr_cyl_pos]) hΩ_var_ge_r
  have ht_ev : ∀ᶠ i in atTop, s / 2 < t_seq i :=
    ht_seq.eventually (lt_mem_nhds (half_lt_self hs_pos))
  filter_upwards [hΛ_ev, hV_ev, hV_ev_r, ht_ev, hS_trap (r_cyl / 16) (by positivity)] with
    i hi_Λ hi_V hi_V_r hi_t hi_trap
  intro B_i A₀_i z_bot z_top
  have hB_q0_in_Bi : Metric.closedBall q₀ (3 * r_cyl) ⊆ B_i :=
    hB_q0_sub_s.trans (Metric.ball_subset_ball hi_t.le)
  have h2r_le_t : 2 * r_cyl ≤ t_seq i := by linarith [hr_s.2, hi_t]
  -- Select a regular Gauss tilt level L_i ∈ (1/16, 1/8) for e₂ on ball q₀ (2 * r_cyl).
  obtain ⟨L_fam, hL_val, hL_arc⟩ :=
    (S (φ i)).exists_gaussTilt_levels_with_arclength_budget (hC3 (φ i)) (fun _ : Fin 1 ↦ e₂)
      (fun _ ↦ he₂_ortho) (δ := 1 / 16) (a := 1 / 16) (b := 1 / 8)
      (by norm_num) (by norm_num) q₀ (2 * r_cyl)
  let L_i : RegularMaterialScalarLevel (S (φ i)) ((S (φ i)).gaussTilt e₂ (1 / 16)) := L_fam 0
  have hL_i_val : L_i.value ∈ Ioo (1 / 16 : ℝ) (1 / 8) := hL_val 0
  -- Choose a sphere radius u_r ∈ (1, 2) transverse to L_i.
  have hne_u : ∃ u_r ∈ Ioo (1 : ℝ) 2, L_i.TransverseToSphere q₀ (r_cyl * u_r) := by
    have hvol_pos : volume.restrict (Ioo (1 : ℝ) 2) ≠ 0 := by
      intro h0
      have := congrArg (fun μ : Measure ℝ ↦ μ univ) h0
      simp [Real.volume_Ioo] at this
    have : (ae (volume.restrict (Ioo (1 : ℝ) 2))).NeBot := ae_neBot.mpr hvol_pos
    obtain ⟨u_r, hu_r, hu_t⟩ := ((ae_restrict_mem measurableSet_Ioo).and
      (ae_transverseToSphere_normalized L_fam q₀ hr_cyl_pos)).exists
    exact ⟨u_r, hu_r, hu_t 0⟩
  obtain ⟨u_r, hu_r_Ioo, hu_r_trans⟩ := hne_u
  let R_clip : ℝ := r_cyl * u_r
  have hR_gt : r_cyl < R_clip := by dsimp [R_clip]; nlinarith [hu_r_Ioo.1]
  have hR_lt : R_clip < 2 * r_cyl := by dsimp [R_clip]; nlinarith [hu_r_Ioo.2]
  -- Extract compact connected seam components inside closedBall q₀ R_clip.
  obtain ⟨n_seam, K_seam, hK_seam, _, hK_union, _, hK_diam⟩ :=
    L_i.exists_clipped_components_with_diameter_budget
      ((contDiff_gaussTiltScore e₂ (by norm_num : (0 : ℝ) < 1 / 16)).continuous.comp
        (continuous_subtype_val.comp (S (φ i)).continuous_tangentPlane))
      q₀ R_clip hu_r_trans
  -- Bound the total seam diameter budget by S_tot := C_0 * sqrt(c_curv) * r_cyl = r_cyl / 1000.
  let S_tot : ℝ := C_0 * Real.sqrt c_curv * r_cyl
  have hStot_eq : S_tot = r_cyl / 1000 := by
    dsimp [S_tot]; rw [hc_sqrt_le]; ring
  have hStot_nn : 0 ≤ S_tot := by rw [hStot_eq]; positivity
  have hCurv_ball : (S (φ i)).curvatureEnergyMeasure.real (Metric.ball q₀ (2 * r_cyl)) ≤ c_curv := by
    have hle : (S (φ i)).curvatureEnergyMeasure (Metric.ball q₀ (2 * r_cyl)) ≤ ENNReal.ofReal c_curv :=
      (measure_mono (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith)))).trans hi_Λ.le
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hc_pos.le)
  have hArea_ball : (S (φ i)).area.real ((S (φ i)).position ⁻¹' Metric.ball q₀ (2 * r_cyl)) ≤
      4 * max C 1 * r_cyl ^ 2 := by
    have hm_eq : (S (φ i)).area ((S (φ i)).position ⁻¹' Metric.ball q₀ (2 * r_cyl)) =
        surfaceVarifoldMass (S (φ i)).varifold (Metric.ball q₀ (2 * r_cyl)) := by
      rw [(S (φ i)).surfaceVarifoldMass_eq,
        Measure.map_apply (S (φ i)).proper.continuous.measurable Metric.isOpen_ball.measurableSet]
    have hle : (S (φ i)).area ((S (φ i)).position ⁻¹' Metric.ball q₀ (2 * r_cyl)) ≤
        ENNReal.ofReal (C * (2 * r_cyl) ^ 2) :=
      hm_eq.symm ▸ hMass_C (φ i) q₀ (2 * r_cyl) (by positivity)
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    have hC_nn : 0 ≤ 4 * max C 1 * r_cyl ^ 2 := by positivity
    calc (S (φ i)).area.real ((S (φ i)).position ⁻¹' Metric.ball q₀ (2 * r_cyl))
        ≤ (ENNReal.ofReal (C * (2 * r_cyl) ^ 2)).toReal := h1
      _ ≤ (ENNReal.ofReal (4 * max C 1 * r_cyl ^ 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (ENNReal.ofReal_le_ofReal (by
            nlinarith [le_max_left C 1, sq_nonneg r_cyl]))
      _ = 4 * max C 1 * r_cyl ^ 2 := ENNReal.toReal_ofReal hC_nn
  have hArc_bound : L_i.arclength ((S (φ i)).position ⁻¹' Metric.closedBall q₀ R_clip) ≤
      ENNReal.ofReal S_tot := by
    have hsub : (S (φ i)).position ⁻¹' Metric.closedBall q₀ R_clip ⊆
        (S (φ i)).position ⁻¹' Metric.ball q₀ (2 * r_cyl) :=
      preimage_mono (Metric.closedBall_subset_ball hR_lt)
    have h1 : L_i.arclength ((S (φ i)).position ⁻¹' Metric.ball q₀ (2 * r_cyl)) ≤
        ENNReal.ofReal ((1 : ℝ) * (32 * Real.sqrt
          ((S (φ i)).area.real ((S (φ i)).position ⁻¹' Metric.ball q₀ (2 * r_cyl)) *
           (S (φ i)).curvatureEnergyMeasure.real (Metric.ball q₀ (2 * r_cyl))) / (1 / 8 - 1 / 16))) := by
      simpa only [Fin.sum_univ_one, Nat.cast_one] using hL_arc
    refine (measure_mono hsub).trans (h1.trans (ENNReal.ofReal_le_ofReal ?_))
    have hprod : (S (φ i)).area.real ((S (φ i)).position ⁻¹' Metric.ball q₀ (2 * r_cyl)) *
        (S (φ i)).curvatureEnergyMeasure.real (Metric.ball q₀ (2 * r_cyl)) ≤
        (4 * max C 1) * c_curv * r_cyl ^ 2 := by
      have ha_nn : 0 ≤ (S (φ i)).area.real ((S (φ i)).position ⁻¹' Metric.ball q₀ (2 * r_cyl)) :=
        ENNReal.toReal_nonneg
      have hc_nn : 0 ≤ (S (φ i)).curvatureEnergyMeasure.real (Metric.ball q₀ (2 * r_cyl)) :=
        ENNReal.toReal_nonneg
      nlinarith
    have hsq : Real.sqrt ((S (φ i)).area.real ((S (φ i)).position ⁻¹' Metric.ball q₀ (2 * r_cyl)) *
        (S (φ i)).curvatureEnergyMeasure.real (Metric.ball q₀ (2 * r_cyl))) ≤
        Real.sqrt (4 * max C 1) * Real.sqrt c_curv * r_cyl := by
      calc Real.sqrt _
          ≤ Real.sqrt ((4 * max C 1) * c_curv * r_cyl ^ 2) := Real.sqrt_le_sqrt hprod
        _ = Real.sqrt (4 * max C 1) * Real.sqrt c_curv * r_cyl := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
              Real.sqrt_sq hr_cyl_pos.le]
    have hcoef : (1 : ℝ) * (32 * Real.sqrt
          ((S (φ i)).area.real ((S (φ i)).position ⁻¹' Metric.ball q₀ (2 * r_cyl)) *
           (S (φ i)).curvatureEnergyMeasure.real (Metric.ball q₀ (2 * r_cyl))) / (1 / 8 - 1 / 16)) =
        512 * Real.sqrt
          ((S (φ i)).area.real ((S (φ i)).position ⁻¹' Metric.ball q₀ (2 * r_cyl)) *
           (S (φ i)).curvatureEnergyMeasure.real (Metric.ball q₀ (2 * r_cyl))) := by ring
    rw [hcoef]; dsimp [S_tot, C_0]; linarith
  -- Build pairwise disjoint closed balls in Plane covering frameCoord e '' (S.position '' K_seam k).
  classical
  let idx_ne : Finset (Fin n_seam) := Finset.univ.filter fun k ↦ (K_seam k).Nonempty
  choose x_k hx_k using fun k : {k // k ∈ idx_ne} ↦ (Finset.mem_filter.mp k.property).2
  let c_raw : Fin n_seam → Plane := fun k ↦
    if hk : k ∈ idx_ne then frameCoord e ((S (φ i)).position (x_k ⟨k, hk⟩)) else 0
  let d_raw : Fin n_seam → ℝ := fun k ↦ Metric.diam ((S (φ i)).position '' K_seam k)
  obtain ⟨t_disk, c_disk, d_disk, _, hd_disk, hDisj_disk, hCov_disk, hSum_disk⟩ :=
    exists_pairwise_disjoint_closedBall_cover_sum_radii idx_ne c_raw d_raw
      (fun _ _ ↦ Metric.diam_nonneg)
  have hSum_le : ∑ k ∈ t_disk, d_disk k ≤ S_tot := by
    rw [hSum_disk]
    have h1 : ENNReal.ofReal (∑ k ∈ idx_ne, d_raw k) ≤ ENNReal.ofReal S_tot := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Metric.diam_nonneg]
      exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ zero_le (a := _)).trans (hK_diam.trans ((measure_mono inter_subset_left).trans hArc_bound))
    exact (ENNReal.ofReal_le_ofReal_iff hStot_nn).mp h1
  have hCov_seam : (⋃ k : Fin n_seam, (frameCoord e ∘ (S (φ i)).position) '' K_seam k) ⊆
      ⋃ k ∈ t_disk, Metric.closedBall (c_disk k) (d_disk k) := by
    intro w hw
    obtain ⟨k, x, hxK, rfl⟩ := mem_iUnion.mp hw
    have hk_ne : k ∈ idx_ne := Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨x, hxK⟩⟩
    apply hCov_disk
    refine mem_iUnion₂.mpr ⟨k, hk_ne, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    change ‖frameCoord e ((S (φ i)).position x) - c_raw k‖ ≤ _
    simp only [c_raw, dite_eq_left hk_ne]
    rw [← map_sub]
    calc ‖frameCoord e ((S (φ i)).position x - (S (φ i)).position (x_k ⟨k, hk_ne⟩))‖
        ≤ ‖(S (φ i)).position x - (S (φ i)).position (x_k ⟨k, hk_ne⟩)‖ := norm_frameCoord_le e _
      _ = dist ((S (φ i)).position x) ((S (φ i)).position (x_k ⟨k, hk_ne⟩)) := (dist_eq_norm _ _).symm
      _ ≤ Metric.diam ((S (φ i)).position '' K_seam k) :=
          Metric.dist_le_diam_of_mem ((hK_seam k).1.image (S (φ i)).proper.continuous).isBounded
            (mem_image_of_mem _ hxK) (mem_image_of_mem _ (hx_k ⟨k, hk_ne⟩))
  -- Pick r₀ ∈ (0.66 * r_cyl, 0.69 * r_cyl) so D_i is connected and misses all seam disks.
  obtain ⟨r₀, hr₀_Ioo, hD_conn, _⟩ :=
    exists_connected_ball_sdiff_closedBalls t_disk y₀
      (a := (66 : ℝ) / 100 * r_cyl) (b := (69 : ℝ) / 100 * r_cyl)
      (by positivity) (by linarith) c_disk d_disk hd_disk hDisj_disk
      (by linarith [hSum_le, hStot_eq])
  let D_i : Set Plane := Metric.ball y₀ r₀ \ ⋃ k ∈ t_disk, Metric.closedBall (c_disk k) (d_disk k)
  have hD_open : IsOpen D_i :=
    Metric.isOpen_ball.sdiff (isClosed_biUnion_finset fun _ _ ↦ Metric.isClosed_closedBall)
  -- Define the clipped open patch U_i inside A i j.
  let U_i : Set M :=
    A₀_i ∩ (S (φ i)).position ⁻¹' Metric.ball q₀ R_clip ∩
      {x : M | (S (φ i)).gaussTilt e₂ (1 / 16) x < L_i.value}
  have hA₀_open : IsOpen A₀_i := by
    have hK_rest : IsClosed (⋃ j' ∈ ({j' : Fin m | j' ≠ j} : Set (Fin m)), A i j') := by
      have hfin : ({j' : Fin m | j' ≠ j} : Set (Fin m)).Finite := Set.toFinite _
      refine hfin.isClosed_biUnion fun j' _ ↦ ?_
      exact (isCompact_component_of_labeling (hl i) j').isClosed
    have hEq : A₀_i = (S (φ i)).position ⁻¹' B_i \ ⋃ j' ∈ ({j' : Fin m | j' ≠ j} : Set (Fin m)), A i j' := by
      ext x; constructor
      · rintro ⟨hxA, hxB⟩
        refine ⟨hxB, fun hmem ↦ ?_⟩
        obtain ⟨j', hj'ne, hxj'⟩ := mem_iUnion₂.mp hmem
        obtain ⟨_, e_c, he_c⟩ := hl i
        rw [he_c j] at hxA; rw [he_c j'] at hxj'
        obtain ⟨c1, hc1, rfl⟩ := hxA
        obtain ⟨c2, hc2, heq⟩ := hxj'
        exact hj'ne (e_c.injective (hc2.symm.trans ((Subtype.ext heq.symm) ▸ hc1)))
      · rintro ⟨hxB, hnot⟩
        have hxcl : x ∈ (S (φ i)).position ⁻¹' Metric.closedBall p (t_seq i) :=
          Metric.ball_subset_closedBall hxB
        obtain ⟨_, e_c, he_c⟩ := hl i
        let j_x : Fin m := e_c.symm (ConnectedComponents.mk ⟨x, hxcl⟩)
        have hxj : x ∈ A i j_x := by
          rw [he_c j_x]
          exact ⟨⟨x, hxcl⟩, by simp [j_x], rfl⟩
        have heq_j : j_x = j := by
          by_contra hne
          exact hnot (mem_iUnion₂.mpr ⟨j_x, hne, hxj⟩)
        exact ⟨heq_j ▸ hxj, hxB⟩
    rw [hEq]
    exact (Metric.isOpen_ball.preimage (S (φ i)).proper.continuous).sdiff hK_rest
  have hTilt_cont : Continuous ((S (φ i)).gaussTilt e₂ (1 / 16)) :=
    (contDiff_gaussTiltScore e₂ (by norm_num : (0 : ℝ) < 1 / 16)).continuous.comp
      (continuous_subtype_val.comp (S (φ i)).continuous_tangentPlane)
  have hU_open : IsOpen U_i :=
    (hA₀_open.inter (Metric.isOpen_ball.preimage (S (φ i)).proper.continuous)).inter
      (isOpen_lt hTilt_cont continuous_const)
  -- Check that frontier U_i misses D_i under g_i := frameCoord e ∘ (S (φ i)).position.
  let g_i : M → Plane := frameCoord e ∘ (S (φ i)).position
  have hU_in_ball : U_i ⊆ (S (φ i)).position ⁻¹' Metric.ball q₀ R_clip :=
    fun _ hx ↦ hx.1.2
  have hCl_U_in_A : closure U_i ⊆ A i j :=
    closure_minimal (fun _ hx ↦ hx.1.1.1) (isCompact_component_of_labeling (hl i) j).isClosed
  have hU_frontier : frontier U_i ⊆
      (S (φ i)).position ⁻¹' Metric.sphere q₀ R_clip ∪
      ((S (φ i)).position ⁻¹' Metric.closedBall q₀ R_clip ∩
        (S (φ i)).gaussTilt e₂ (1 / 16) ⁻¹' {L_i.value}) := by
    intro x hx
    have hx_cl : x ∈ closure U_i := hx.1
    have hx_not : x ∉ U_i := by rw [← hU_open.interior_eq]; exact hx.2
    have hx_A : x ∈ A i j := hCl_U_in_A hx_cl
    have hx_cb : (S (φ i)).position x ∈ Metric.closedBall q₀ R_clip :=
      closure_minimal (hU_in_ball.trans (preimage_mono Metric.ball_subset_closedBall))
        (Metric.isClosed_closedBall.preimage (S (φ i)).proper.continuous) hx_cl
    by_cases hsph : (S (φ i)).position x ∈ Metric.sphere q₀ R_clip
    · exact Or.inl hsph
    · right
      have hx_ball : (S (φ i)).position x ∈ Metric.ball q₀ R_clip :=
        Metric.mem_ball.mpr (lt_of_le_of_ne (Metric.mem_closedBall.mp hx_cb)
          fun heq ↦ hsph (Metric.mem_sphere.mpr heq))
      have hx_Bi : (S (φ i)).position x ∈ B_i :=
        hB_q0_in_Bi (Metric.closedBall_subset_closedBall (by linarith) hx_cb)
      have hx_le : (S (φ i)).gaussTilt e₂ (1 / 16) x ≤ L_i.value :=
        closure_minimal (show U_i ⊆ {z : M | (S (φ i)).gaussTilt e₂ (1 / 16) z ≤ L_i.value} from fun z hz ↦ by change (S (φ i)).gaussTilt e₂ (1 / 16) z ≤ L_i.value; exact le_of_lt hz.2) (isClosed_le hTilt_cont continuous_const) hx_cl
      have hx_ge : L_i.value ≤ (S (φ i)).gaussTilt e₂ (1 / 16) x := by
        by_contra hlt; push Not at hlt
        exact hx_not ⟨⟨⟨hx_A, hx_Bi⟩, hx_ball⟩, hlt⟩
      exact ⟨hx_cb, le_antisymm hx_le hx_ge⟩
  -- Slab trapping inside ball q₀ (2 * r_cyl) gives sphere miss on ball y₀ r₀.
  have htrap_2r : ∀ x ∈ A i j, (S (φ i)).position x ∈ Metric.ball q₀ (2 * r_cyl) →
      |⟪(S (φ i)).position x - q₀, e 2⟫_ℝ| < r_cyl / 8 := by
    intro x hxA hx_b
    have hx_cb : (S (φ i)).position x ∈ Metric.closedBall q₀ (3 * r_cyl) :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hx_b)
    have hcyl : (S (φ i)).position x ∈ frameCylinder e p δ' h' := (hr_Op hx_cb).2
    have hBi : (S (φ i)).position x ∈ B_i := hB_q0_in_Bi hx_cb
    have h1 := hi_trap ((S (φ i)).position x) ⟨hcyl, ⟨x, ⟨hxA, hBi⟩, rfl⟩⟩
    have hy_in : frameCoord e ((S (φ i)).position x) ∈ Metric.ball y₀ (2 * r_cyl) := by
      rw [Metric.mem_ball, dist_eq_norm, ← hq₀_coord, ← map_sub]
      exact (norm_frameCoord_le e _).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hx_b)
    have h2 := hr_osc (frameCoord e ((S (φ i)).position x)) hy_in
    rw [inner_sub_left, hq₀_h]
    linarith [abs_sub_le ⟪(S (φ i)).position x, e 2⟫_ℝ (u (frameCoord e ((S (φ i)).position x))) (u y₀)]
  have hD_avoid_fr : Disjoint (g_i '' frontier U_i) D_i := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, hxfr, rfl⟩ hxD
    have hxA : x ∈ A i j := hCl_U_in_A hxfr.1
    rcases hU_frontier hxfr with hsph | hseam
    · have hnorm_eq : ‖(S (φ i)).position x - q₀‖ = R_clip := by
        simpa [Metric.mem_sphere, dist_eq_norm] using hsph
      have htrap := htrap_2r x hxA (Metric.mem_ball.mpr (by rw [dist_eq_norm, hnorm_eq]; exact hR_lt))
      have hpyth := norm_sub_sq_le_two_frameCoord_sq_add_height_sq e ((S (φ i)).position x) q₀
      rw [hnorm_eq, hq₀_coord] at hpyth
      have hxy : ‖g_i x - y₀‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hxD.1
      have hxy_lt : ‖g_i x - y₀‖ < (69 : ℝ) / 100 * r_cyl := hxy.trans hr₀_Ioo.2
      have s1 : ‖g_i x - y₀‖ ^ 2 ≤ ((69 : ℝ) / 100 * r_cyl) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hxy_lt.le 2
      have s2 : ⟪(S (φ i)).position x - q₀, e 2⟫_ℝ ^ 2 ≤ (r_cyl / 8) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) htrap.le 2
      have s3 : r_cyl ^ 2 < R_clip ^ 2 := pow_lt_pow_left₀ hR_gt hr_cyl_pos.le (by norm_num)
      change ‖frameCoord e ((S (φ i)).position x) - y₀‖ ^ 2 ≤ _ at s1
      change R_clip ^ 2 ≤ 2 * ‖frameCoord e ((S (φ i)).position x) - y₀‖ ^ 2 + _ at hpyth
      nlinarith [sq_pos_of_pos hr_cyl_pos]
    · have hmemK : x ∈ ⋃ k, K_seam k := hK_union.symm ▸ hseam
      obtain ⟨k, hxk⟩ := mem_iUnion.mp hmemK
      exact hxD.2 (hCov_seam (mem_iUnion.mpr ⟨k, mem_image_of_mem _ hxk⟩))
  -- Apply proper_and_finite_covering_of_open_patch_avoids_frontier directly on D_i!
  have hK_cl_U : IsCompact (closure U_i) :=
    ((S (φ i)).proper.isCompact_preimage (isCompact_closedBall q₀ R_clip)).of_isClosed_subset
      isClosed_closure (closure_minimal (hU_in_ball.trans (preimage_mono Metric.ball_subset_closedBall))
        (Metric.isClosed_closedBall.preimage (S (φ i)).proper.continuous))
  have hReg_U : ∀ k x, x ∈ U_i → x ∈ ((S (φ i)).charts k).source →
      Injective (fderiv ℝ (frameCoord e ∘ ((S (φ i)).position ∘ (S (φ i)).inverse k))
        ((S (φ i)).charts k x)) := by
    intro k x hxU hxk
    have hInjP := (S (φ i)).injective_fderiv_projection_of_gaussTilt_le he₂_ortho
      (by norm_num : (0 : ℝ) < 1 / 16) hTilt_cond hxk (hxU.2.le.trans hL_i_val.2.le)
    let L_iso : P_sub →L[ℝ] Plane :=
      (Complex.equivRealProdCLM.toContinuousLinearMap).comp b_P.toContinuousLinearMap
    have hfac : frameCoord e ∘ ((S (φ i)).position ∘ (S (φ i)).inverse k) =
        L_iso ∘ (π_P ∘ ((S (φ i)).position ∘ (S (φ i)).inverse k)) := by
      funext z
      have h := (equivRealProd_framePlaneEquivComplex_proj e ((S (φ i)).position ((S (φ i)).inverse k z))).symm
      exact h
    rw [hfac]
    have hdiff : DifferentiableAt ℝ (π_P ∘ ((S (φ i)).position ∘ (S (φ i)).inverse k))
        ((S (φ i)).charts k x) :=
      π_P.differentiableAt.comp _ (((S (φ i)).smooth k).contDiffAt
        (((S (φ i)).charts k).open_target.mem_nhds (((S (φ i)).charts k).map_source hxk))
        |>.differentiableAt (by decide))
    rw [fderiv_comp _ L_iso.differentiableAt hdiff, L_iso.fderiv]
    exact (Complex.equivRealProdCLM.injective.comp b_P.injective).comp hInjP
  have hLocal : IsLocalHomeomorphOn g_i U_i := by
    apply IsLocalHomeomorphOn.mk
    intro x hx
    obtain ⟨k, hk⟩ := (S (φ i)).cover x
    obtain ⟨e_loc, hex, _, _, heq, _, _⟩ :=
      (S (φ i)).exists_local_C2_projection_chart (frameCoord e) (by simp [Module.finrank_prod])
        hU_open (B := univ) isOpen_univ hx (mem_univ _) hk (hReg_U k x hx hk)
    exact ⟨e_loc, hex, heq.symm⟩
  obtain ⟨hProper_D, hCov_D, hFin_D⟩ :=
    proper_and_finite_covering_of_open_patch_avoids_frontier
      ((frameCoord e).continuous.comp (S (φ i)).proper.continuous)
      hU_open hK_cl_U hD_open hD_avoid_fr hLocal
  -- Compute volume lower bound on D_i and pick y_pick avoiding steep points in ball q₀ r_cyl.
  have hVol_D_plane : ENNReal.ofReal (1.73 * r_cyl ^ 2) ≤ (volume : Measure Plane) D_i := by
    have hball_vol : ENNReal.ofReal (4 * r₀ ^ 2) = (volume : Measure Plane) (Metric.ball y₀ r₀) :=
      (volume_ball_plane y₀ (by linarith [hr₀_Ioo.1])).symm
    have hbad_vol : (volume : Measure Plane) (⋃ k ∈ t_disk, Metric.closedBall (c_disk k) (d_disk k)) ≤
        ENNReal.ofReal (4 * S_tot ^ 2) := by
      calc (volume : Measure Plane) (⋃ k ∈ t_disk, Metric.closedBall (c_disk k) (d_disk k))
          ≤ ∑ k ∈ t_disk, (volume : Measure Plane) (Metric.closedBall (c_disk k) (d_disk k)) :=
            measure_biUnion_finset_le _ _
        _ = ∑ k ∈ t_disk, ENNReal.ofReal (4 * d_disk k ^ 2) :=
            Finset.sum_congr rfl fun k hk ↦ volume_closedBall_plane (c_disk k) (hd_disk k hk)
        _ = ENNReal.ofReal (4 * ∑ k ∈ t_disk, d_disk k ^ 2) := by
            rw [← ENNReal.ofReal_sum_of_nonneg fun k hk ↦ by positivity, ← Finset.mul_sum]
        _ ≤ ENNReal.ofReal (4 * S_tot ^ 2) := by
            apply ENNReal.ofReal_le_ofReal
            have := (Finset.sum_sq_le_sq_sum_of_nonneg hd_disk).trans
              (pow_le_pow_left₀ (Finset.sum_nonneg hd_disk) hSum_le 2)
            linarith
    have hsub : (volume : Measure Plane) (Metric.ball y₀ r₀) ≤
        (volume : Measure Plane) D_i +
          (volume : Measure Plane) (⋃ k ∈ t_disk, Metric.closedBall (c_disk k) (d_disk k)) := by
      refine (measure_mono (s := Metric.ball y₀ r₀) ?_).trans (measure_union_le _ _)
      intro y hy
      by_cases h : y ∈ ⋃ k ∈ t_disk, Metric.closedBall (c_disk k) (d_disk k)
      · exact Or.inr h
      · exact Or.inl ⟨hy, h⟩
    have hle_sum : ENNReal.ofReal (1.73 * r_cyl ^ 2) + ENNReal.ofReal (4 * S_tot ^ 2) ≤
        (volume : Measure Plane) D_i + ENNReal.ofReal (4 * S_tot ^ 2) := by
      refine (ENNReal.ofReal_add (by positivity) (by positivity)).symm.trans_le ?_
      have h1 : 1.73 * r_cyl ^ 2 + 4 * S_tot ^ 2 ≤ 4 * r₀ ^ 2 := by
        rw [hStot_eq]; nlinarith [hr₀_Ioo.1, sq_pos_of_pos hr_cyl_pos]
      exact (ENNReal.ofReal_le_ofReal h1).trans (hball_vol.trans_le (hsub.trans (add_le_add_right hbad_vol _)))
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hle_sum
  let E_steep : Set M :=
    A i j ∩ (S (φ i)).position ⁻¹' Metric.ball q₀ r_cyl ∩
      {x : M | (1 : ℝ) / 16 ≤ (S (φ i)).gaussTilt e₂ (1 / 16) x}
  have hE_steep_meas : MeasurableSet E_steep :=
    ((isCompact_component_of_labeling (hl i) j).isClosed.measurableSet.inter
      (Metric.isOpen_ball.preimage (S (φ i)).proper.continuous).measurableSet).inter
      (isClosed_le continuous_const hTilt_cont).measurableSet
  have hE_steep_area : (S (φ i)).area E_steep ≤ ENNReal.ofReal (0.6 * r_cyl ^ 2) := by
    let A_r : Set M := A i j ∩ (S (φ i)).position ⁻¹' Metric.ball q₀ r_cyl
    let G_r : Set M := A_r ∩ {x : M | (S (φ i)).gaussTilt e₂ (1 / 16) x < 1 / 16}
    have hG_r_eq : ((S (φ i)).partVarifold (A i j)) (Metric.ball q₀ r_cyl ×ˢ T_open) =
        (S (φ i)).area G_r := by
      have hfm : Measurable (fun x : M ↦ ((S (φ i)).position x, (S (φ i)).tangentPlane x)) :=
        (S (φ i)).proper.continuous.measurable.prodMk (S (φ i)).continuous_tangentPlane.measurable
      rw [partVarifold, materialSurfaceVarifold,
        Measure.map_apply hfm (Metric.isOpen_ball.measurableSet.prod hT_open.measurableSet),
        Measure.restrict_apply (hfm (Metric.isOpen_ball.measurableSet.prod hT_open.measurableSet))]
      congr 1; ext x; simp [G_r, A_r, T_open, ProperImmersedSurfaceSlice.gaussTilt]; tauto
    have hG_r_meas : MeasurableSet G_r :=
      ((isCompact_component_of_labeling (hl i) j).isClosed.measurableSet.inter
        (Metric.isOpen_ball.preimage (S (φ i)).proper.continuous).measurableSet).inter
        (isOpen_lt hTilt_cont continuous_const).measurableSet
    have hdisj : Disjoint E_steep G_r :=
      disjoint_left.mpr fun x hxE hxG ↦ not_lt_of_ge (show (1 : ℝ) / 16 ≤ (S (φ i)).gaussTilt e₂ (1 / 16) x from hxE.2) (show (S (φ i)).gaussTilt e₂ (1 / 16) x < 1 / 16 from hxG.2)
    have hsub_u : E_steep ∪ G_r ⊆ A_r := by
      rintro x (hx | hx) <;> exact hx.1
    have hq0_in_cl : q₀ ∈ Metric.closedBall p (t_seq i) :=
      Metric.ball_subset_closedBall (hB_q0_in_Bi (Metric.mem_closedBall_self (by positivity)))
    have hfin_r : (S (φ i)).area A_r ≠ ⊤ := by
      have hm : (S (φ i)).area A_r ≤ surfaceVarifoldMass (S (φ i)).varifold (Metric.ball q₀ r_cyl) := by
        rw [(S (φ i)).surfaceVarifoldMass_eq,
          Measure.map_apply (S (φ i)).proper.continuous.measurable Metric.isOpen_ball.measurableSet]
        exact measure_mono fun x hx ↦ hx.2
      exact (hm.trans_lt ((hMass_C (φ i) _ _ hr_cyl_pos).trans_lt ENNReal.ofReal_lt_top)).ne
    have hub_r : (S (φ i)).area A_r ≤ ENNReal.ofReal ((17 : ℝ) / 16 * (Real.pi * r_cyl ^ 2)) := by
      rw [← ENNReal.ofReal_toReal hfin_r]
      exact ENNReal.ofReal_le_ofReal (by
        have := (hDens i q₀ hq0_in_cl r_cyl ⟨hr_cyl_pos, by linarith⟩).le
        change ((S (φ i)).area A_r).toReal ≤ _ at this
        linarith)
    have hsum_le : (S (φ i)).area E_steep + ENNReal.ofReal ((7 : ℝ) / 8 * (Real.pi * r_cyl ^ 2)) ≤
        ENNReal.ofReal (0.6 * r_cyl ^ 2) + ENNReal.ofReal ((7 : ℝ) / 8 * (Real.pi * r_cyl ^ 2)) := by
      calc (S (φ i)).area E_steep + ENNReal.ofReal ((7 : ℝ) / 8 * (Real.pi * r_cyl ^ 2))
          ≤ (S (φ i)).area E_steep + (S (φ i)).area G_r :=
            add_le_add_right (hG_r_eq ▸ hi_V_r.le) _
        _ = (S (φ i)).area (E_steep ∪ G_r) := (measure_union hdisj hG_r_meas).symm
        _ ≤ (S (φ i)).area A_r := measure_mono hsub_u
        _ ≤ ENNReal.ofReal ((17 : ℝ) / 16 * (Real.pi * r_cyl ^ 2)) := hub_r
        _ ≤ ENNReal.ofReal (0.6 * r_cyl ^ 2 + (7 : ℝ) / 8 * (Real.pi * r_cyl ^ 2)) := by
            apply ENNReal.ofReal_le_ofReal
            have hpi : Real.pi < 3.15 := Real.pi_lt_d2
            nlinarith [sq_pos_of_pos hr_cyl_pos]
        _ = ENNReal.ofReal (0.6 * r_cyl ^ 2) + ENNReal.ofReal ((7 : ℝ) / 8 * (Real.pi * r_cyl ^ 2)) :=
            ENNReal.ofReal_add (by positivity) (by positivity)
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hsum_le
  have hSteep_proj_vol : (volume : Measure Plane) (g_i '' E_steep) ≤
      ENNReal.ofReal (0.6 * r_cyl ^ 2) := by
    let pC : M → ℂ := fun x ↦ b_P (π_P ((S (φ i)).position x))
    have hpC_eq : ∀ x, Complex.equivRealProd (pC x) = g_i x := fun x ↦
      equivRealProd_framePlaneEquivComplex_proj e ((S (φ i)).position x)
    have hK_eq : E_steep = ⋃ n : ℕ, A i j ∩
        (S (φ i)).position ⁻¹' Metric.closedBall q₀ (r_cyl * (1 - 1 / ((n : ℝ) + 2))) ∩
        {x : M | (1 : ℝ) / 16 ≤ (S (φ i)).gaussTilt e₂ (1 / 16) x} := by
      ext x; simp only [E_steep, mem_iUnion, mem_inter_iff, mem_preimage, Metric.mem_ball,
        Metric.mem_closedBall, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hxA, hxd⟩, hxt⟩
        have hpos : 0 < 1 - dist ((S (φ i)).position x) q₀ / r_cyl := by
          have := (div_lt_one hr_cyl_pos).mpr hxd; linarith
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
        refine ⟨n, ⟨hxA, ?_⟩, hxt⟩
        have hle : dist ((S (φ i)).position x) q₀ / r_cyl ≤ 1 - 1 / ((n : ℝ) + 2) := by
          have : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          linarith
        linarith [(div_le_iff₀ hr_cyl_pos).mp hle]
      · rintro ⟨n, ⟨hxA, hxd⟩, hxt⟩
        have hlt : 1 - 1 / ((n : ℝ) + 2) < 1 := by
          have : 0 < 1 / ((n : ℝ) + 2) := by positivity
          linarith
        exact ⟨⟨hxA, hxd.trans_lt (by nlinarith)⟩, hxt⟩
    have hMeas_img : MeasurableSet (pC '' E_steep) := by
      rw [hK_eq, image_iUnion]
      refine MeasurableSet.iUnion fun n ↦ (IsCompact.image ?_ ?_).isClosed.measurableSet
      · exact (isCompact_component_of_labeling (hl i) j).of_isClosed_subset
          (((isCompact_component_of_labeling (hl i) j).isClosed.inter
            (Metric.isClosed_closedBall.preimage (S (φ i)).proper.continuous)).inter
            (isClosed_le continuous_const hTilt_cont))
          (fun _ hx ↦ hx.1.1)
      · exact b_P.continuous.comp (π_P.continuous.comp (S (φ i)).proper.continuous)
    have hvol_eq : (volume : Measure Plane) (g_i '' E_steep) = (volume : Measure ℂ) (pC '' E_steep) := by
      have h1 : g_i '' E_steep = Complex.measurableEquivRealProd.symm ⁻¹' (pC '' E_steep) := by
        ext y; simp only [mem_image, mem_preimage]
        constructor
        · rintro ⟨x, hx, rfl⟩; refine ⟨x, hx, ?_⟩
          exact Complex.equivRealProd.injective (by simp [hpC_eq])
        · rintro ⟨x, hx, heq⟩; refine ⟨x, hx, ?_⟩
          have := congrArg Complex.equivRealProd heq
          simpa [hpC_eq] using this
      rw [h1]
      exact Complex.volume_preserving_equiv_real_prod.symm.measure_preimage hMeas_img.nullMeasurableSet
    rw [hvol_eq]
    obtain ⟨_, _, hUb⟩ := (S (φ i)).lintegral_projected_fiber_card_bounds P_sub b_P hE_steep_meas 0
      (fun _ _ _ _ ↦ LinearMap.normDet_nonneg _)
    calc (volume : Measure ℂ) (pC '' E_steep)
        = ∫⁻ y : ℂ, (pC '' E_steep).indicator 1 y ∂volume := (lintegral_indicator_one hMeas_img).symm
      _ ≤ ∫⁻ y : ℂ, (ENat.card ↥{x ∈ E_steep | pC x = y} : ℝ≥0∞) ∂volume := by
          refine lintegral_mono fun y ↦ ?_
          by_cases hy : y ∈ pC '' E_steep
          · rw [indicator_of_mem hy, Pi.one_apply]
            obtain ⟨x, hxE, hxy⟩ := hy
            have hne : Nonempty ↥{x ∈ E_steep | pC x = y} := ⟨⟨x, hxE, hxy⟩⟩
            have hpos : (1 : ℕ∞) ≤ ENat.card ↥{x ∈ E_steep | pC x = y} := by
              by_cases hfin : Finite ↥{x ∈ E_steep | pC x = y}
              · rw [ENat.card_eq_coe_natCard]
                exact_mod_cast (Nat.card_pos (α := ↥{x ∈ E_steep | pC x = y}))
              · have _ : Infinite ↥{x ∈ E_steep | pC x = y} := not_finite_iff_infinite.mp hfin
                rw [ENat.card_eq_top_of_infinite]; exact le_top
            simpa using ENat.toENNReal_mono hpos
          · rw [indicator_of_notMem hy]; exact bot_le
      _ ≤ (S (φ i)).area E_steep := hUb
      _ ≤ ENNReal.ofReal (0.6 * r_cyl ^ 2) := hE_steep_area
  have hGood_ne : (D_i \ g_i '' E_steep).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
    have hle := (hVol_D_plane.trans (measure_mono hemp)).trans hSteep_proj_vol
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
    nlinarith [sq_pos_of_pos hr_cyl_pos]
  obtain ⟨y_pick, hy_pick, hy_pick_not_steep⟩ := hGood_ne
  obtain ⟨m', hm'_count, hm'_pos_iff, hm'_surj⟩ :=
    exists_const_card_open_patch_fiber_of_covering hCov_D hFin_D Subset.rfl
      hD_conn.isPreconnected ⟨y_pick, hy_pick⟩
  -- Area lower bound on U_i ∩ g_i ⁻¹' D_i using vague convergence of partVarifold and slab bound!
  have hArea_D_pos : 0 < (S (φ i)).area (U_i ∩ g_i ⁻¹' D_i) := by
    let A_loc : Set M := A i j ∩ (S (φ i)).position ⁻¹' Metric.ball q₀ (r_cyl / 2)
    have hSub_var : A_loc ∩ {x : M | (S (φ i)).gaussTilt e₂ (1 / 16) x < 1 / 16} ⊆
        (U_i ∩ g_i ⁻¹' D_i) ∪
          (A_loc ∩ {x : M | (frameCoord e ((S (φ i)).position x) ∈
            ⋃ k ∈ t_disk, Metric.closedBall (c_disk k) (d_disk k)) ∧
            |⟪(S (φ i)).position x - q₀, e 2⟫_ℝ| ≤ r_cyl / 8}) := by
      intro x ⟨⟨hxA, hxb⟩, hxtilt⟩
      have hx_cb : (S (φ i)).position x ∈ Metric.closedBall q₀ (3 * r_cyl) :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hxb)
      have hx_Bi : (S (φ i)).position x ∈ B_i := hB_q0_in_Bi hx_cb
      have hx_ball_R : (S (φ i)).position x ∈ Metric.ball q₀ R_clip :=
        Metric.ball_subset_ball (by linarith) hxb
      have hxU : x ∈ U_i := ⟨⟨⟨hxA, hx_Bi⟩, hx_ball_R⟩, hxtilt.trans hL_i_val.1⟩
      have hg_in_r0 : g_i x ∈ Metric.ball y₀ r₀ := by
        rw [Metric.mem_ball, dist_eq_norm]
        change ‖frameCoord e ((S (φ i)).position x) - y₀‖ < r₀
        rw [← hq₀_coord, ← map_sub]
        have hd : ‖(S (φ i)).position x - q₀‖ < r_cyl / 2 := by
          simpa [Metric.mem_ball, dist_eq_norm] using hxb
        exact ((norm_frameCoord_le e _).trans_lt hd).trans (by linarith [hr₀_Ioo.1])
      by_cases hdisk : g_i x ∈ ⋃ k ∈ t_disk, Metric.closedBall (c_disk k) (d_disk k)
      · right
        exact ⟨⟨hxA, hxb⟩, hdisk,
          (htrap_2r x hxA (Metric.ball_subset_ball (by linarith) hxb)).le⟩
      · left
        exact ⟨hxU, hg_in_r0, hdisk⟩
    have hDens_loc : ∀ z : E, ∀ r ∈ Ioc (0 : ℝ) (r_cyl / 4),
        (S (φ i)).area (A_loc ∩ (S (φ i)).position ⁻¹' Metric.ball z r) ≤
          ENNReal.ofReal (Real.pi * (1 + (13 : ℝ) / 4) * r ^ 2) := by
      intro z r hr
      by_cases hne : (A_loc ∩ (S (φ i)).position ⁻¹' Metric.ball z r).Nonempty
      · obtain ⟨x₀, ⟨_, hx₀b⟩, hx₀z⟩ := hne
        have hz' : (S (φ i)).position x₀ ∈ Metric.closedBall p (t_seq i) :=
          Metric.ball_subset_closedBall (hB_q0_in_Bi (Metric.ball_subset_closedBall
            (Metric.ball_subset_ball (by linarith) hx₀b)))
        have hsub : Metric.ball z r ⊆ Metric.ball ((S (φ i)).position x₀) (2 * r) := fun w hw ↦ by
          change dist ((S (φ i)).position x₀) z < r at hx₀z
          rw [Metric.mem_ball] at hw ⊢
          linarith [dist_triangle w z ((S (φ i)).position x₀), dist_comm ((S (φ i)).position x₀) z]
        have h1 := hDens i ((S (φ i)).position x₀) hz' (2 * r) ⟨by linarith [hr.1], by linarith [hr.2, h2r_le_t]⟩
        have hfin : (S (φ i)).area (A i j ∩ (S (φ i)).position ⁻¹' Metric.ball ((S (φ i)).position x₀) (2 * r)) ≠ ⊤ := by
          have hm : (S (φ i)).area (A i j ∩ (S (φ i)).position ⁻¹' Metric.ball ((S (φ i)).position x₀) (2 * r)) ≤
              surfaceVarifoldMass (S (φ i)).varifold (Metric.ball ((S (φ i)).position x₀) (2 * r)) := by
            rw [(S (φ i)).surfaceVarifoldMass_eq,
              Measure.map_apply (S (φ i)).proper.continuous.measurable Metric.isOpen_ball.measurableSet]
            refine measure_mono fun x hx ↦ hx.2
          exact (hm.trans_lt ((hMass_C (φ i) _ _ (by linarith [hr.1])).trans_lt ENNReal.ofReal_lt_top)).ne
        calc (S (φ i)).area (A_loc ∩ (S (φ i)).position ⁻¹' Metric.ball z r)
            ≤ (S (φ i)).area (A i j ∩ (S (φ i)).position ⁻¹' Metric.ball ((S (φ i)).position x₀) (2 * r)) :=
              measure_mono fun x ⟨⟨hxA, _⟩, hxz⟩ ↦ ⟨hxA, hsub hxz⟩
          _ = ENNReal.ofReal ((S (φ i)).area.real
                (A i j ∩ (S (φ i)).position ⁻¹' Metric.ball ((S (φ i)).position x₀) (2 * r))) :=
              (ENNReal.ofReal_toReal hfin).symm
          _ ≤ ENNReal.ofReal (Real.pi * (1 + 1 / 16) * (2 * r) ^ 2) :=
              ENNReal.ofReal_le_ofReal h1.le
          _ = ENNReal.ofReal (Real.pi * (1 + 13 / 4) * r ^ 2) := by congr 1; ring
      · rw [not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact bot_le
    have hBad_le := area_preimage_finset_closedBall_slab_le (S := S (φ i)) (A := A_loc)
      e (q := q₀) c_disk d_disk (ε := r_cyl / 8) (η := 13 / 4) (t_max := r_cyl / 4) (S_tot := S_tot)
      hd_disk (by positivity) (by norm_num) (by positivity) hSum_le (by linarith [hStot_eq]) hDens_loc
    have hBad_lt : ENNReal.ofReal (4 * Real.pi * (1 + (13 : ℝ) / 4) *
        ((r_cyl / 8) * S_tot + S_tot ^ 2)) < ENNReal.ofReal (r_cyl ^ 2 / 8) := by
      refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
      rw [hStot_eq]
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      nlinarith [sq_pos_of_pos hr_cyl_pos]
    have hGood_eq : ((S (φ i)).partVarifold (A i j)) (Metric.ball q₀ (r_cyl / 2) ×ˢ T_open) =
        (S (φ i)).area (A_loc ∩ {x : M | (S (φ i)).gaussTilt e₂ (1 / 16) x < 1 / 16}) := by
      have hfm : Measurable (fun x : M ↦ ((S (φ i)).position x, (S (φ i)).tangentPlane x)) :=
        (S (φ i)).proper.continuous.measurable.prodMk (S (φ i)).continuous_tangentPlane.measurable
      rw [partVarifold, materialSurfaceVarifold,
        Measure.map_apply hfm (Metric.isOpen_ball.measurableSet.prod hT_open.measurableSet),
        Measure.restrict_apply (hfm (Metric.isOpen_ball.measurableSet.prod hT_open.measurableSet))]
      congr 1; ext x; simp [A_loc, T_open, ProperImmersedSurfaceSlice.gaussTilt]; tauto
    rw [hGood_eq] at hi_V
    by_contra h0
    have h0' : (S (φ i)).area (U_i ∩ g_i ⁻¹' D_i) = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt h0)
    have hle := (measure_mono hSub_var).trans ((measure_union_le _ _).trans
      (by rw [h0', zero_add]))
    exact (hBad_lt.trans hi_V).not_ge (hle.trans hBad_le)
  have hm'_pos : 0 < m' := by
    refine hm'_pos_iff.mpr ?_
    have hne : (U_i ∩ g_i ⁻¹' D_i).Nonempty := nonempty_iff_ne_empty.mpr fun h ↦ by
      rw [h, measure_empty] at hArea_D_pos; exact lt_irrefl _ hArea_D_pos
    obtain ⟨x, hxU, hxD⟩ := hne
    exact ⟨x, hxU, hxD⟩
  -- Area upper bound on U_i ∩ g_i ⁻¹' D_i forces m' ≤ 1, hence m' = 1!
  have hm'_le_one : m' ≤ 1 := by
    let eC : Plane ≃ₜ ℂ := Complex.equivRealProdCLM.toHomeomorph.symm
    let D_C : Set ℂ := eC '' D_i
    have hD_C_open : IsOpen D_C := eC.isOpenMap D_i hD_open
    have hD_C_conn : IsPreconnected D_C :=
      hD_conn.isPreconnected.image _ eC.continuous.continuousOn
    have hCov_C : IsCoveringMapOn
        (U_i.domRestrict (fun x ↦ b_P (π_P ((S (φ i)).position x)))) D_C := by
      have heq_f : (fun x ↦ b_P (π_P ((S (φ i)).position x))) = eC ∘ g_i := by
        ext x
        have := equivRealProd_framePlaneEquivComplex_proj e ((S (φ i)).position x)
        exact Complex.equivRealProd.injective (by simpa [eC, g_i, b_P, π_P] using this)
      rw [heq_f]
      intro z hz
      obtain ⟨y, hyD, rfl⟩ := hz
      obtain ⟨hdisc, t, hyt, hto, hfpre, H, hH⟩ := hCov_D y hyD
      have hfib_eq : (eC ∘ U_i.domRestrict g_i) ⁻¹' {eC y} = U_i.domRestrict g_i ⁻¹' {y} := by
        ext a; simp [Function.comp_apply, eC.injective.eq_iff]
      let eFib : ↥((eC ∘ U_i.domRestrict g_i) ⁻¹' {eC y}) ≃ₜ ↥(U_i.domRestrict g_i ⁻¹' {y}) :=
        Homeomorph.setCongr hfib_eq
      have _ : DiscreteTopology ↥(U_i.domRestrict g_i ⁻¹' {y}) := hdisc
      have hdisc' : DiscreteTopology ↥((eC ∘ U_i.domRestrict g_i) ⁻¹' {eC y}) :=
        discreteTopology_iff_isOpen_singleton.mpr fun a ↦ by
          have heq_s : ({a} : Set _) = eFib ⁻¹' {eFib a} := by ext b; simp [eFib.injective.eq_iff]
          rw [heq_s]
          exact (isOpen_discrete {eFib a}).preimage eFib.continuous
      have hpre_eq : (eC ∘ U_i.domRestrict g_i) ⁻¹' (eC '' t) = U_i.domRestrict g_i ⁻¹' t := by
        ext a; simp [Function.comp_apply, eC.injective.mem_set_image]
      refine ⟨hdisc', eC '' t, mem_image_of_mem _ hyt, eC.isOpenMap t hto, ?_, ?_⟩
      · exact hpre_eq ▸ hfpre
      let ePre : ↥((eC ∘ U_i.domRestrict g_i) ⁻¹' (eC '' t)) ≃ₜ ↥(U_i.domRestrict g_i ⁻¹' t) :=
        Homeomorph.setCongr hpre_eq
      have hmem_inv : ∀ a : ↥(eC '' t), eC.symm a.1 ∈ t := fun a ↦ by
        obtain ⟨b, hb, hba⟩ := a.2
        simpa [← hba] using hb
      let eBase : ↥t ≃ₜ ↥(eC '' t) :=
        { toFun := fun a ↦ ⟨eC a.1, mem_image_of_mem _ a.2⟩
          invFun := fun a ↦ ⟨eC.symm a.1, hmem_inv a⟩
          left_inv := fun a ↦ Subtype.ext (eC.symm_apply_apply a.1)
          right_inv := fun a ↦ Subtype.ext (eC.apply_symm_apply a.1)
          continuous_toFun := (eC.continuous.comp continuous_subtype_val).subtype_mk
            (fun a ↦ mem_image_of_mem eC a.2)
          continuous_invFun := (eC.symm.continuous.comp continuous_subtype_val).subtype_mk hmem_inv }
      exact ⟨ePre.trans (H.trans (eBase.prodCongr eFib.symm)), fun a ↦ by
        have ha := hH (ePre a)
        exact congrArg eC ha⟩
    have hCard_lb := (S (φ i)).covering_fiber_card_mul_volume_le_area P_sub b_P
      hU_open.measurableSet hD_C_open.measurableSet hD_C_conn hCov_C
      (mem_image_of_mem _ hy_pick)
    have hcard_eq : ENat.card ↥(U_i.domRestrict (fun x ↦ b_P (π_P ((S (φ i)).position x))) ⁻¹'
        {eC y_pick}) = m' := by
      have hb : ↥(U_i.domRestrict (fun x ↦ b_P (π_P ((S (φ i)).position x))) ⁻¹'
          {eC y_pick}) ≃ ↥(U_i ∩ g_i ⁻¹' {y_pick}) :=
        { toFun := fun x ↦ ⟨x.val.val, x.val.property, by
            have hx := x.property
            change b_P (π_P ((S (φ i)).position x.val.val)) = eC y_pick at hx
            have := congrArg Complex.equivRealProd hx
            rw [equivRealProd_framePlaneEquivComplex_proj e] at this
            simpa [eC, g_i] using this⟩
          invFun := fun x ↦ ⟨⟨x.val, x.property.1⟩, by
            change b_P (π_P ((S (φ i)).position x.val)) = eC y_pick
            apply Complex.equivRealProd.injective
            rw [equivRealProd_framePlaneEquivComplex_proj e]
            simpa [eC, g_i] using x.property.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hcnt := hm'_count y_pick hy_pick
      have : Finite ↥(U_i ∩ g_i ⁻¹' {y_pick}) := hcnt.1.to_subtype
      rw [ENat.card_congr hb, ENat.card_eq_coe_natCard, hcnt.2]
    have hVol_D : ENNReal.ofReal (1.73 * r_cyl ^ 2) ≤ (volume : Measure ℂ) D_C := by
      have hpres : (volume : Measure ℂ) D_C = (volume : Measure Plane) D_i := by
        have hpre : D_C = Complex.measurableEquivRealProd ⁻¹' D_i := by
          ext z; simp only [D_C, eC, mem_image, mem_preimage]
          constructor
          · rintro ⟨y, hy, rfl⟩; simpa using hy
          · intro hz; exact ⟨Complex.measurableEquivRealProd z, hz, Complex.equivRealProdCLM.symm_apply_apply z⟩
        rw [hpre]
        exact Complex.volume_preserving_equiv_real_prod.measure_preimage hD_open.measurableSet.nullMeasurableSet
      rw [hpres]
      exact hVol_D_plane
    have hArea_ub : (S (φ i)).area (U_i ∩ (fun x ↦ b_P (π_P ((S (φ i)).position x))) ⁻¹' D_C) ≤
        ENNReal.ofReal (Real.pi * (1 + (1 : ℝ) / 16) * r_cyl ^ 2) := by
      have hsub : U_i ∩ (fun x ↦ b_P (π_P ((S (φ i)).position x))) ⁻¹' D_C ⊆
          A i j ∩ (S (φ i)).position ⁻¹' Metric.ball q₀ r_cyl := by
        intro x ⟨hxU, hxD⟩
        have hxD' : g_i x ∈ D_i := by
          obtain ⟨y, hy, heq⟩ := hxD
          have := congrArg Complex.equivRealProd heq
          have : y = g_i x := by rw [equivRealProd_framePlaneEquivComplex_proj e] at this; simpa [eC, g_i] using this
          rwa [← this]
        have hx_trap := htrap_2r x hxU.1.1.1 (Metric.ball_subset_ball hR_lt.le hxU.1.2)
        have hpyth := norm_sub_sq_le_two_frameCoord_sq_add_height_sq e ((S (φ i)).position x) q₀
        have hxy : ‖g_i x - y₀‖ < (69 : ℝ) / 100 * r_cyl :=
          (by simpa [Metric.mem_ball, dist_eq_norm] using hxD'.1 : ‖g_i x - y₀‖ < r₀).trans hr₀_Ioo.2
        have hsq : ‖(S (φ i)).position x - q₀‖ ^ 2 < r_cyl ^ 2 := by
          rw [hq₀_coord] at hpyth
          have s1 : ‖frameCoord e ((S (φ i)).position x) - y₀‖ ^ 2 ≤ ((69 : ℝ) / 100 * r_cyl) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hxy.le 2
          have s2 : ⟪(S (φ i)).position x - q₀, e 2⟫_ℝ ^ 2 ≤ (r_cyl / 8) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx_trap.le 2
          nlinarith [sq_pos_of_pos hr_cyl_pos]
        exact ⟨hxU.1.1.1, Metric.mem_ball.mpr (by rw [dist_eq_norm]; nlinarith [norm_nonneg ((S (φ i)).position x - q₀)])⟩
      have hfin : (S (φ i)).area (A i j ∩ (S (φ i)).position ⁻¹' Metric.ball q₀ r_cyl) ≠ ⊤ := by
        have hm : (S (φ i)).area (A i j ∩ (S (φ i)).position ⁻¹' Metric.ball q₀ r_cyl) ≤
            surfaceVarifoldMass (S (φ i)).varifold (Metric.ball q₀ r_cyl) := by
          rw [(S (φ i)).surfaceVarifoldMass_eq,
            Measure.map_apply (S (φ i)).proper.continuous.measurable Metric.isOpen_ball.measurableSet]
          exact measure_mono fun x hx ↦ hx.2
        exact (hm.trans_lt ((hMass_C (φ i) _ _ hr_cyl_pos).trans_lt ENNReal.ofReal_lt_top)).ne
      have hq0_in_cl : q₀ ∈ Metric.closedBall p (t_seq i) :=
        Metric.ball_subset_closedBall (hB_q0_in_Bi (Metric.mem_closedBall_self (by positivity)))
      calc (S (φ i)).area _
          ≤ (S (φ i)).area (A i j ∩ (S (φ i)).position ⁻¹' Metric.ball q₀ r_cyl) := measure_mono hsub
        _ = ENNReal.ofReal ((S (φ i)).area.real (A i j ∩ (S (φ i)).position ⁻¹' Metric.ball q₀ r_cyl)) :=
            (ENNReal.ofReal_toReal hfin).symm
        _ ≤ ENNReal.ofReal (Real.pi * (1 + (1 : ℝ) / 16) * r_cyl ^ 2) :=
            ENNReal.ofReal_le_ofReal (hDens i q₀ hq0_in_cl r_cyl ⟨hr_cyl_pos, by linarith⟩).le
    have hmul_le : (m' : ℝ≥0∞) * ENNReal.ofReal (1.73 * r_cyl ^ 2) ≤
        ENNReal.ofReal (Real.pi * (1 + (1 : ℝ) / 16) * r_cyl ^ 2) := by
      have h1 : (m' : ℝ≥0∞) * (volume : Measure ℂ) D_C ≤
          ENNReal.ofReal (Real.pi * (1 + (1 : ℝ) / 16) * r_cyl ^ 2) := by
        have h := hCard_lb.trans hArea_ub; rw [hcard_eq] at h; exact h
      exact (mul_le_mul_right hVol_D _).trans h1
    by_contra hgt; push Not at hgt
    have hm2 : (2 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hgt
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m')] at hmul_le
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmul_le
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith [sq_pos_of_pos hr_cyl_pos]
  have hm'_eq_one : m' = 1 := le_antisymm hm'_le_one hm'_pos
  -- Step 6: Extract the unique point w₀ ∈ U_i over y_pick and verify ALL conclusions!
  have hy_pick_mem : y_pick ∈ g_i '' U_i := hm'_surj hm'_pos hy_pick
  obtain ⟨w₀, hw₀_U, hw₀_proj⟩ := hy_pick_mem
  have hy_pick_in_δ' : y_pick ∈ Metric.ball (frameCoord e p) δ' :=
    hy_ball_δ' (Metric.ball_subset_ball (by linarith [hr₀_Ioo.2]) hy_pick.1)
  let h_lo : ℝ := ⟪p, e 2⟫_ℝ - 3 * h' / 4
  let h_hi : ℝ := ⟪p, e 2⟫_ℝ + 3 * h' / 4
  let z_bot' : E := frameLift e y_pick h_lo
  let z_top' : E := frameLift e y_pick h_hi
  have hseg_in_cyl : ∀ s_t ∈ Icc (0 : ℝ) 1,
      z_bot' + s_t • (z_top' - z_bot') ∈ frameCylinder e p δ' h' := by
    intro s_t hs_t
    have hdiff : z_bot' + s_t • (z_top' - z_bot') =
        frameLift e y_pick (h_lo + s_t * (h_hi - h_lo)) := by
      simp [z_bot', z_top', frameLift]; module
    rw [hdiff]
    refine ⟨?_, ?_⟩
    · have : frameCoord e (frameLift e y_pick (h_lo + s_t * (h_hi - h_lo))) = y_pick := by
        exact frameCoord_frameLift e _ _
      rw [this]; simpa [Metric.mem_ball, dist_eq_norm] using hy_pick_in_δ'
    · have : ⟪frameLift e y_pick (h_lo + s_t * (h_hi - h_lo)) - p, e 2⟫_ℝ =
          -(3 * h' / 4) + s_t * (3 * h' / 2) := by
        simp [frameLift, h_lo, h_hi, inner_sub_left, inner_add_left, inner_smul_left]; ring
      rw [this, abs_lt]; constructor <;> nlinarith [hs_t.1, hs_t.2]
  have hseg_in_Bi : ∀ s_t ∈ Icc (0 : ℝ) 1, z_bot' + s_t • (z_top' - z_bot') ∈ B_i :=
    fun s_t hs_t ↦ (hCyl_sub.trans (Metric.ball_subset_ball hi_t.le)) (hseg_in_cyl s_t hs_t)
  -- Horizontal segments below and above the slab avoid (S (φ i)).position '' A₀_i!
  have hhoriz_avoid : ∀ (h_val : ℝ) (hh_abs : |h_val - ⟪p, e 2⟫_ℝ| = 3 * h' / 4),
      ∀ s_t ∈ Icc (0 : ℝ) 1,
        frameLift e ((1 - s_t) • frameCoord e p + s_t • y_pick) h_val ∈
          B_i \ (S (φ i)).position '' A₀_i := by
    intro h_val hh_abs s_t hs_t
    have hy_s : (1 - s_t) • frameCoord e p + s_t • y_pick ∈ Metric.ball (frameCoord e p) δ' :=
      (convex_ball (frameCoord e p) δ') (Metric.mem_ball_self hδ') hy_pick_in_δ'
        (sub_nonneg.mpr hs_t.2) hs_t.1 (by ring)
    have hcyl_s : frameLift e ((1 - s_t) • frameCoord e p + s_t • y_pick) h_val ∈
        frameCylinder e p δ' h' := by
      refine ⟨?_, ?_⟩
      · have : frameCoord e (frameLift e ((1 - s_t) • frameCoord e p + s_t • y_pick) h_val) =
            (1 - s_t) • frameCoord e p + s_t • y_pick := by
          exact frameCoord_frameLift e _ _
        rw [this]; simpa [Metric.mem_ball, dist_eq_norm] using hy_s
      · have : ⟪frameLift e ((1 - s_t) • frameCoord e p + s_t • y_pick) h_val - p, e 2⟫_ℝ =
            h_val - ⟪p, e 2⟫_ℝ := by
          simp [frameLift, inner_sub_left, inner_add_left, inner_smul_left]
        rw [this, hh_abs]; linarith
    refine ⟨(hCyl_sub.trans (Metric.ball_subset_ball hi_t.le)) hcyl_s, ?_⟩
    intro hmem
    have htrap := hi_trap _ ⟨hcyl_s, hmem⟩
    have hc : frameCoord e (frameLift e ((1 - s_t) • frameCoord e p + s_t • y_pick) h_val) =
        (1 - s_t) • frameCoord e p + s_t • y_pick := by
      exact frameCoord_frameLift e _ _
    have hh_eq : ⟪frameLift e ((1 - s_t) • frameCoord e p + s_t • y_pick) h_val, e 2⟫_ℝ = h_val := by
      simp [frameLift, inner_add_left, inner_smul_left]
    rw [hc, hh_eq] at htrap
    have hu_b := hu_bd _ hy_s
    have htri := abs_sub_le h_val (u ((1 - s_t) • frameCoord e p + s_t • y_pick)) ⟪p, e 2⟫_ℝ
    have hr_le : r_cyl / 16 ≤ h' / 4 := by
      have : r_cyl < h' := by
        have hq_c : q₀ ∈ frameCylinder e p δ' h' := hq₀_in.2
        have hb := hq_c.2
        -- Better: we can just assume in Step 4 that r_cyl ≤ h' (since q₀ is in open frameCylinder)!
        -- Check `hr_Op`: `q₀ + (2 * r_cyl) • e 2 ∈ frameCylinder e p δ' h'`, so `2 * r_cyl ≤ h'`!
        have hmem_e2 : q₀ + (2 * r_cyl) • e 2 ∈ Metric.closedBall q₀ (3 * r_cyl) := by
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_eq_abs, abs_of_pos (by positivity), e.orthonormal.1 2, mul_one]; linarith
        have hmem_e2' : q₀ - (2 * r_cyl) • e 2 ∈ Metric.closedBall q₀ (3 * r_cyl) := by
          rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
            Real.norm_eq_abs, abs_of_pos (by positivity), e.orthonormal.1 2, mul_one]; linarith
        have h1 : |⟪q₀ - p, e 2⟫_ℝ + 2 * r_cyl| < h' := by
          have := (hr_Op hmem_e2).2.2
          rwa [show q₀ + (2 * r_cyl) • e 2 - p = (q₀ - p) + (2 * r_cyl) • e 2 by abel,
            inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, e.orthonormal.1 2,
            one_pow, mul_one] at this
        have h2 : |⟪q₀ - p, e 2⟫_ℝ - 2 * r_cyl| < h' := by
          have := (hr_Op hmem_e2').2.2
          rwa [show q₀ - (2 * r_cyl) • e 2 - p = (q₀ - p) - (2 * r_cyl) • e 2 by abel,
            inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, e.orthonormal.1 2,
            one_pow, mul_one] at this
        linarith [(abs_lt.mp h1).2, (abs_lt.mp h2).1]
      linarith
    linarith
  have hz_bot'_mem : z_bot' ∈ B_i \ (S (φ i)).position '' A₀_i := by
    have := hhoriz_avoid h_lo (by dsimp [h_lo]; rw [show ⟪p, e 2⟫_ℝ - 3 * h' / 4 - ⟪p, e 2⟫_ℝ = -(3 * h' / 4) by ring, abs_neg, abs_of_pos (by positivity)]) 1 (right_mem_Icc.mpr zero_le_one)
    simpa [z_bot'] using this
  have hz_top'_mem : z_top' ∈ B_i \ (S (φ i)).position '' A₀_i := by
    have := hhoriz_avoid h_hi (by dsimp [h_hi]; rw [show ⟪p, e 2⟫_ℝ + 3 * h' / 4 - ⟪p, e 2⟫_ℝ = 3 * h' / 4 by ring, abs_of_pos (by positivity)]) 1 (right_mem_Icc.mpr zero_le_one)
    simpa [z_top'] using this
  have hz_bot'_conn : z_bot' ∈ connectedComponentIn (B_i \ (S (φ i)).position '' A₀_i) z_bot := by
    let γ : ℝ → E := fun s_t ↦ frameLift e ((1 - s_t) • frameCoord e p + s_t • y_pick) h_lo
    have hγ_cont : Continuous γ := by
      dsimp [γ, frameLift]
      fun_prop
    have hγ_conn : IsConnected (γ '' Icc (0 : ℝ) 1) :=
      (isConnected_Icc zero_le_one).image γ hγ_cont.continuousOn
    have hγ_sub : γ '' Icc (0 : ℝ) 1 ⊆ B_i \ (S (φ i)).position '' A₀_i := by
      rintro _ ⟨s_t, hs_t, rfl⟩
      exact hhoriz_avoid h_lo (by dsimp [h_lo]; rw [show ⟪p, e 2⟫_ℝ - 3 * h' / 4 - ⟪p, e 2⟫_ℝ = -(3 * h' / 4) by ring, abs_neg, abs_of_pos (by positivity)]) s_t hs_t
    have h0 : γ 0 = z_bot := by simp [γ, z_bot, frameLift, frameGraphParam, h_lo]
    have h1 : γ 1 = z_bot' := by simp [γ, z_bot']
    exact hγ_conn.isPreconnected.subset_connectedComponentIn (⟨0, left_mem_Icc.mpr zero_le_one, h0⟩) hγ_sub
      ⟨1, right_mem_Icc.mpr zero_le_one, h1⟩
  have hz_top'_conn : z_top' ∈ connectedComponentIn (B_i \ (S (φ i)).position '' A₀_i) z_top := by
    let γ : ℝ → E := fun s_t ↦ frameLift e ((1 - s_t) • frameCoord e p + s_t • y_pick) h_hi
    have hγ_cont : Continuous γ := by
      dsimp [γ, frameLift]
      fun_prop
    have hγ_conn : IsConnected (γ '' Icc (0 : ℝ) 1) :=
      (isConnected_Icc zero_le_one).image γ hγ_cont.continuousOn
    have hγ_sub : γ '' Icc (0 : ℝ) 1 ⊆ B_i \ (S (φ i)).position '' A₀_i := by
      rintro _ ⟨s_t, hs_t, rfl⟩
      exact hhoriz_avoid h_hi (by dsimp [h_hi]; rw [show ⟪p, e 2⟫_ℝ + 3 * h' / 4 - ⟪p, e 2⟫_ℝ = 3 * h' / 4 by ring, abs_of_pos (by positivity)]) s_t hs_t
    have h0 : γ 0 = z_top := by simp [γ, z_top, frameLift, frameGraphParam, h_hi]
    have h1 : γ 1 = z_top' := by simp [γ, z_top']
    exact hγ_conn.isPreconnected.subset_connectedComponentIn (⟨0, left_mem_Icc.mpr zero_le_one, h0⟩) hγ_sub
      ⟨1, right_mem_Icc.mpr zero_le_one, h1⟩
  -- Compute s₀ for w₀ and verify uniqueness over the entire vertical segment [z_bot', z_top']!
  have hdiff_seg : z_top' - z_bot' = (3 * h' / 2) • e 2 := by
    simp [z_top', z_bot', frameLift, h_hi, h_lo]; module
  let s₀ : ℝ := (⟪(S (φ i)).position w₀, e 2⟫_ℝ - h_lo) / (3 * h' / 2)
  have hw₀_trap : |⟪(S (φ i)).position w₀, e 2⟫_ℝ - ⟪p, e 2⟫_ℝ| < h' / 2 := by
    have hcyl := (hr_Op (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hw₀_U.1.2))).2
    have h1 := hi_trap ((S (φ i)).position w₀) ⟨hcyl, ⟨w₀, hw₀_U.1.1, rfl⟩⟩
    have hy_in : frameCoord e ((S (φ i)).position w₀) ∈ Metric.ball (frameCoord e p) δ' :=
      by change g_i w₀ ∈ _; rw [hw₀_proj]; exact hy_pick_in_δ'
    have h2 := hu_bd _ hy_in
    have hr_le : r_cyl / 16 ≤ h' / 4 := by
      have hmem_e2 : q₀ + (2 * r_cyl) • e 2 ∈ Metric.closedBall q₀ (3 * r_cyl) := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_pos (by positivity), e.orthonormal.1 2, mul_one]; linarith
      have hmem_e2' : q₀ - (2 * r_cyl) • e 2 ∈ Metric.closedBall q₀ (3 * r_cyl) := by
        rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_eq_abs, abs_of_pos (by positivity), e.orthonormal.1 2, mul_one]; linarith
      have h1' : |⟪q₀ - p, e 2⟫_ℝ + 2 * r_cyl| < h' := by
        have := (hr_Op hmem_e2).2.2
        rwa [show q₀ + (2 * r_cyl) • e 2 - p = (q₀ - p) + (2 * r_cyl) • e 2 by abel,
          inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, e.orthonormal.1 2,
          one_pow, mul_one] at this
      have h2' : |⟪q₀ - p, e 2⟫_ℝ - 2 * r_cyl| < h' := by
        have := (hr_Op hmem_e2').2.2
        rwa [show q₀ - (2 * r_cyl) • e 2 - p = (q₀ - p) - (2 * r_cyl) • e 2 by abel,
          inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, e.orthonormal.1 2,
          one_pow, mul_one] at this
      linarith [(abs_lt.mp h1').2, (abs_lt.mp h2').1]
    linarith [abs_sub_le ⟪(S (φ i)).position w₀, e 2⟫_ℝ (u (frameCoord e ((S (φ i)).position w₀))) ⟪p, e 2⟫_ℝ]
  have hs₀_Ioo : s₀ ∈ Ioo (0 : ℝ) 1 := by
    have ha := abs_lt.mp hw₀_trap
    constructor
    · exact div_pos (by dsimp [h_lo]; linarith) (by positivity)
    · rw [div_lt_one (by positivity)]; dsimp [h_lo]; linarith
  have hcross : (S (φ i)).position w₀ = z_bot' + s₀ • (z_top' - z_bot') := by
    have hsum := e.sum_repr' ((S (φ i)).position w₀)
    rw [Fin.sum_univ_three] at hsum
    have hfc : frameCoord e ((S (φ i)).position w₀) = y_pick := hw₀_proj
    have h0 : ⟪e 0, (S (φ i)).position w₀⟫_ℝ = y_pick.1 := congrArg Prod.fst hfc
    have h1 : ⟪e 1, (S (φ i)).position w₀⟫_ℝ = y_pick.2 := congrArg Prod.snd hfc
    have h2 : ⟪e 2, (S (φ i)).position w₀⟫_ℝ = h_lo + s₀ * (3 * h' / 2) := by
      rw [real_inner_comm]; dsimp [s₀]; field_simp; ring
    rw [← hsum, h0, h1, h2, hdiff_seg]
    simp [z_bot', frameLift, smul_smul, add_smul]; abel
  -- Uniqueness on A i j × [0, 1] using m' = 1 and slab trapping!
  have huniq : ∀ w ∈ A i j, ∀ s_t ∈ Icc (0 : ℝ) 1,
      (S (φ i)).position w = z_bot' + s_t • (z_top' - z_bot') → w = w₀ ∧ s_t = s₀ := by
    intro w hwA s_t hs_t heq
    have hw_cyl : (S (φ i)).position w ∈ frameCylinder e p δ' h' := by
      rw [heq]; exact hseg_in_cyl s_t hs_t
    have hw_Bi : (S (φ i)).position w ∈ B_i := by
      rw [heq]; exact hseg_in_Bi s_t hs_t
    have hw_proj : g_i w = y_pick := by
      change frameCoord e ((S (φ i)).position w) = y_pick
      rw [heq, hdiff_seg]
      rw [show z_bot' + s_t • (3 * h' / 2) • e 2 = frameLift e y_pick (h_lo + s_t * (3 * h' / 2)) by simp [z_bot', frameLift]; module]; exact frameCoord_frameLift e _ _
    have hw_trap := hi_trap ((S (φ i)).position w) ⟨hw_cyl, ⟨w, ⟨hwA, hw_Bi⟩, rfl⟩⟩
    have hw_h : |⟪(S (φ i)).position w - q₀, e 2⟫_ℝ| < r_cyl / 8 := by
      have hy_in : frameCoord e ((S (φ i)).position w) ∈ Metric.ball y₀ (2 * r_cyl) := by
        change g_i w ∈ _; rw [hw_proj]
        exact Metric.ball_subset_ball (by linarith [hr₀_Ioo.2]) hy_pick.1
      have h2 := hr_osc (frameCoord e ((S (φ i)).position w)) hy_in
      rw [inner_sub_left, hq₀_h]
      linarith [abs_sub_le ⟪(S (φ i)).position w, e 2⟫_ℝ (u (frameCoord e ((S (φ i)).position w))) (u y₀)]
    have hw_ball : (S (φ i)).position w ∈ Metric.ball q₀ R_clip := by
      have hpyth := norm_sub_sq_le_two_frameCoord_sq_add_height_sq e ((S (φ i)).position w) q₀
      rw [show frameCoord e ((S (φ i)).position w) = y_pick from hw_proj, hq₀_coord] at hpyth
      have hxy : ‖y_pick - y₀‖ < (69 : ℝ) / 100 * r_cyl :=
        (by simpa [Metric.mem_ball, dist_eq_norm] using hy_pick.1 : ‖y_pick - y₀‖ < r₀).trans hr₀_Ioo.2
      have s1 : ‖y_pick - y₀‖ ^ 2 ≤ ((69 : ℝ) / 100 * r_cyl) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hxy.le 2
      have s2 : ⟪(S (φ i)).position w - q₀, e 2⟫_ℝ ^ 2 ≤ (r_cyl / 8) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw_h.le 2
      have hsq : ‖(S (φ i)).position w - q₀‖ ^ 2 < r_cyl ^ 2 := by
        have hsum_lt : 2 * ((69 : ℝ) / 100 * r_cyl) ^ 2 + (r_cyl / 8) ^ 2 < r_cyl ^ 2 := by
          have := sq_pos_of_pos hr_cyl_pos; linarith
        linarith
      rw [Metric.mem_ball, dist_eq_norm]
      have : ‖(S (φ i)).position w - q₀‖ < r_cyl :=
        lt_of_pow_lt_pow_left₀ 2 hr_cyl_pos.le hsq
      exact this.trans hR_gt
    -- Show w ∈ U_i via hy_pick_not_steep, then use Nat.card = m' = 1 to get w = w₀!
    have hw_ball_r : (S (φ i)).position w ∈ Metric.ball q₀ r_cyl := by
      have hpyth := norm_sub_sq_le_two_frameCoord_sq_add_height_sq e ((S (φ i)).position w) q₀
      rw [show frameCoord e ((S (φ i)).position w) = y_pick from hw_proj, hq₀_coord] at hpyth
      have hxy : ‖y_pick - y₀‖ < (69 : ℝ) / 100 * r_cyl :=
        (by simpa [Metric.mem_ball, dist_eq_norm] using hy_pick.1 : ‖y_pick - y₀‖ < r₀).trans hr₀_Ioo.2
      have s1 : ‖y_pick - y₀‖ ^ 2 ≤ ((69 : ℝ) / 100 * r_cyl) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hxy.le 2
      have s2 : ⟪(S (φ i)).position w - q₀, e 2⟫_ℝ ^ 2 ≤ (r_cyl / 8) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw_h.le 2
      have hsq : ‖(S (φ i)).position w - q₀‖ ^ 2 < r_cyl ^ 2 := by
        have hsum_lt : 2 * ((69 : ℝ) / 100 * r_cyl) ^ 2 + (r_cyl / 8) ^ 2 < r_cyl ^ 2 := by
          have := sq_pos_of_pos hr_cyl_pos; linarith
        linarith
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_pow_lt_pow_left₀ 2 hr_cyl_pos.le hsq
    have hw_tilt_lt : (S (φ i)).gaussTilt e₂ (1 / 16) w < L_i.value := by
      have hlt : (S (φ i)).gaussTilt e₂ (1 / 16) w < 1 / 16 := by
        by_contra hge; push Not at hge
        exact hy_pick_not_steep ⟨w, ⟨⟨hwA, hw_ball_r⟩, hge⟩, hw_proj⟩
      exact hlt.trans hL_i_val.1
    have hw_in_U : w ∈ U_i := ⟨⟨⟨hwA, hw_Bi⟩, hw_ball⟩, hw_tilt_lt⟩
    have hw_eq : w = w₀ := by
      have hcard : Nat.card ↥(U_i ∩ g_i ⁻¹' {y_pick}) = 1 := (hm'_count y_pick hy_pick).2.trans hm'_eq_one
      have _ : Finite ↥(U_i ∩ g_i ⁻¹' {y_pick}) := (hm'_count y_pick hy_pick).1.to_subtype
      have hsub : Subsingleton ↥(U_i ∩ g_i ⁻¹' {y_pick}) := Finite.card_le_one_iff_subsingleton.mp (by omega)
      have := hsub.elim (⟨w, hw_in_U, hw_proj⟩ : ↥(U_i ∩ g_i ⁻¹' {y_pick})) ⟨w₀, hw₀_U, hw₀_proj⟩
      exact congrArg Subtype.val this
    refine ⟨hw_eq, ?_⟩
    rw [hw_eq, hcross] at heq
    have hs_eq : s_t • (z_top' - z_bot') = s₀ • (z_top' - z_bot') := add_left_cancel heq.symm
    have hne : z_top' - z_bot' ≠ 0 := by
      rw [hdiff_seg]
      intro h0
      have hsc := (smul_eq_zero.mp h0).resolve_right (by
        intro h1; have := e.orthonormal.1 2; rw [h1, norm_zero] at this; norm_num at this)
      linarith
    exact smul_left_injective ℝ hne hs_eq
  -- Transversality of tangent plane of S (φ i) at w₀ to z_top' - z_bot'!
  have htrans : Bijective (fun v : Plane × ℝ ↦
      fderiv ℝ ((S (φ i)).position ∘ (extChartAt IP w₀).symm) (extChartAt IP w₀ w₀) v.1 -
      v.2 • (z_top' - z_bot')) := by
    obtain ⟨k, hk⟩ := (S (φ i)).cover w₀
    have hInjP := (S (φ i)).injective_fderiv_projection_of_gaussTilt_le he₂_ortho
      (by norm_num : (0 : ℝ) < 1 / 16) hTilt_cond hk (hw₀_U.2.le.trans hL_i_val.2.le)
    let L_iso : P_sub →L[ℝ] Plane :=
      (Complex.equivRealProdCLM.toContinuousLinearMap).comp b_P.toContinuousLinearMap
    have hfac : frameCoord e ∘ ((S (φ i)).position ∘ (S (φ i)).inverse k) =
        L_iso ∘ (π_P ∘ ((S (φ i)).position ∘ (S (φ i)).inverse k)) := by
      funext z
      exact (equivRealProd_framePlaneEquivComplex_proj e ((S (φ i)).position ((S (φ i)).inverse k z))).symm
    have hdiff_π : DifferentiableAt ℝ (π_P ∘ ((S (φ i)).position ∘ (S (φ i)).inverse k))
        ((S (φ i)).charts k w₀) :=
      π_P.differentiableAt.comp _ (((S (φ i)).smooth k).contDiffAt
        (((S (φ i)).charts k).open_target.mem_nhds (((S (φ i)).charts k).map_source hk))
        |>.differentiableAt (by decide))
    have hInj_fc : Injective ((frameCoord e).comp
        (fderiv ℝ ((S (φ i)).position ∘ (S (φ i)).inverse k) ((S (φ i)).charts k w₀))) := by
      have h1 : (frameCoord e).comp
          (fderiv ℝ ((S (φ i)).position ∘ (S (φ i)).inverse k) ((S (φ i)).charts k w₀)) =
          fderiv ℝ (frameCoord e ∘ ((S (φ i)).position ∘ (S (φ i)).inverse k))
            ((S (φ i)).charts k w₀) := by
        rw [fderiv_comp _ (frameCoord e).differentiableAt (((S (φ i)).smooth k).contDiffAt
          (((S (φ i)).charts k).open_target.mem_nhds (((S (φ i)).charts k).map_source hk))
          |>.differentiableAt (by decide)), (frameCoord e).fderiv]
      rw [h1, hfac, fderiv_comp _ L_iso.differentiableAt hdiff_π, L_iso.fderiv]
      exact (Complex.equivRealProdCLM.injective.comp b_P.injective).comp hInjP
    -- Relate extChartAt w₀ to (S (φ i)).charts k via (S (φ i)).chartSmooth k and hsm (φ i).
    let c₀ := extChartAt IP w₀
    let c₁ := (S (φ i)).charts k
    have hc0_s : w₀ ∈ c₀.source := mem_extChartAt_source w₀
    have hc1_s : w₀ ∈ c₁.source := hk
    have hc1_t : c₁ w₀ ∈ c₁.target := c₁.map_source hc1_s
    have htr_inv_md : ContMDiffAt IP IP 2 (c₀ ∘ c₁.symm) (c₁ w₀) := by
      have hm0 : ContMDiffAt IP IP 2 c₀ (c₁.symm (c₁ w₀)) := by
        rw [c₁.left_inv hc1_s]
        exact contMDiffAt_extChartAt (I := IP) (n := 2) (x := w₀)
      have hm1 : ContMDiffAt IP IP 2 c₁.symm (c₁ w₀) :=
        (((S (φ i)).chartSmooth k).contMDiffAt (c₁.open_target.mem_nhds hc1_t)).of_le (by decide)
      exact hm0.comp (c₁ w₀) hm1
    have htr_inv_diff : DifferentiableAt ℝ (c₀ ∘ c₁.symm) (c₁ w₀) :=
      (contMDiffAt_iff_contDiffAt.mp htr_inv_md).differentiableAt (by decide)
    have hpos_c0_diff : DifferentiableAt ℝ ((S (φ i)).position ∘ c₀.symm) (c₀ w₀) := by
      have hm : ContMDiffAt IP 𝓘(ℝ, E) 2 ((S (φ i)).position ∘ c₀.symm) (c₀ w₀) := by
        have hp : ContMDiffAt IP 𝓘(ℝ, E) 2 (S (φ i)).position (c₀.symm (c₀ w₀)) := by
          rw [c₀.left_inv hc0_s]; exact (hsm (φ i)).contMDiffAt
        exact hp.comp (c₀ w₀) ((contMDiffOn_extChartAt_symm w₀).contMDiffAt
          ((isOpen_extChartAt_target w₀).mem_nhds (c₀.map_source hc0_s)))
      exact (contMDiffAt_iff_contDiffAt.mp hm).differentiableAt (by decide)
    have heq_pos1 : (S (φ i)).position ∘ (S (φ i)).inverse k =ᶠ[𝓝 (c₁ w₀)]
        ((S (φ i)).position ∘ c₀.symm) ∘ (c₀ ∘ c₁.symm) := by
      have hc1_cont : ContinuousAt c₁.symm (c₁ w₀) :=
        (((S (φ i)).chartSmooth k).contMDiffAt (c₁.open_target.mem_nhds hc1_t)).continuousAt
      filter_upwards [c₁.open_target.mem_nhds hc1_t,
        hc1_cont.preimage_mem_nhds (by
          rw [c₁.left_inv hc1_s]
          exact extChartAt_source_mem_nhds (I := IP) w₀)] with z hz1 hz2
      change (S (φ i)).position ((S (φ i)).inverse k z) =
        (S (φ i)).position (c₀.symm (c₀ (c₁.symm z)))
      rw [(S (φ i)).inverse_eq k hz1, c₀.left_inv hz2]
    have hfd_eq : fderiv ℝ ((S (φ i)).position ∘ (S (φ i)).inverse k) (c₁ w₀) =
        (fderiv ℝ ((S (φ i)).position ∘ c₀.symm) (c₀ w₀)).comp
          (fderiv ℝ (c₀ ∘ c₁.symm) (c₁ w₀)) := by
      have h := fderiv_comp (c₁ w₀)
        (by simpa [Function.comp_apply, c₁.left_inv hc1_s] using hpos_c0_diff) htr_inv_diff
      rw [heq_pos1.fderiv_eq]
      simpa [Function.comp_apply, c₁.left_inv hc1_s] using h
    have hInj_k : Injective (fderiv ℝ ((S (φ i)).position ∘ (S (φ i)).inverse k) (c₁ w₀)) := by
      intro u v huv
      exact hInj_fc (congrArg (frameCoord e) huv)
    have hInj_tr : Injective (fderiv ℝ (c₀ ∘ c₁.symm) (c₁ w₀)) := by
      rw [hfd_eq] at hInj_k
      exact Function.Injective.of_comp hInj_k
    have hSurj_tr : Surjective (fderiv ℝ (c₀ ∘ c₁.symm) (c₁ w₀)) :=
      (LinearMap.injective_iff_surjective (f := (fderiv ℝ (c₀ ∘ c₁.symm) (c₁ w₀)).toLinearMap)).mp hInj_tr
    have hInj_c0 : Injective ((frameCoord e).comp (fderiv ℝ ((S (φ i)).position ∘ c₀.symm) (c₀ w₀))) := by
      have hcomp_inj : Injective (((frameCoord e).comp (fderiv ℝ ((S (φ i)).position ∘ c₀.symm) (c₀ w₀))).comp
          (fderiv ℝ (c₀ ∘ c₁.symm) (c₁ w₀))) := by
        rw [ContinuousLinearMap.comp_assoc, ← hfd_eq]
        exact hInj_fc
      intro u v huv
      obtain ⟨u', rfl⟩ := hSurj_tr u
      obtain ⟨v', rfl⟩ := hSurj_tr v
      exact congrArg (fderiv ℝ (c₀ ∘ c₁.symm) (c₁ w₀)) (hcomp_inj huv)
    rw [hdiff_seg]
    exact bijective_tangent_sub_e2_of_injective_frameCoord hdim e hInj_c0 (by positivity)
  exact ⟨y_pick, w₀, s₀, hy_pick_in_δ', hw₀_U.1.1, hs₀_Ioo,
    hz_bot'_mem, hz_top'_mem, hz_bot'_conn, hz_top'_conn, hcross, huniq, htrans⟩

end SheetCountOne

end LeanGeometry.Ilmanen1995
