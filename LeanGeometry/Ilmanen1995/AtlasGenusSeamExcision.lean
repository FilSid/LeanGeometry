module

public import LeanGeometry.Ilmanen1995.AtlasGenusBoundaryPush
public import LeanGeometry.Ilmanen1995.EmptyMaterialSurface
public import LeanGeometry.Ilmanen1995.BranchedEndGluing
import all LeanGeometry.Ilmanen1995.AtlasGenusBoundaryPush
import all LeanGeometry.Ilmanen1995.AtlasGenusSingleIndexTransfer
import all LeanGeometry.Ilmanen1995.AtlasGenusNormalRetractionInverse
import all LeanGeometry.Ilmanen1995.AtlasGenusNormalRetractionLift
import all LeanGeometry.Ilmanen1995.AtlasGenusNormalRetractionChart
import all LeanGeometry.Ilmanen1995.AtlasGenusNormalBundleRetraction
import all LeanGeometry.Ilmanen1995.PunctureRemovalInteriorExcision
import all LeanGeometry.Ilmanen1995.PunctureRemovalSubsurfacePush
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 1 Step 4: General Tiny-Closed-Ball Seam Excision & Universe-Polymorphic Puncture-Filling Genus Reduction

This module provides two self-contained building blocks for the unconditional Theorem 1 closure:

1. **General tiny-closed-ball subsurface excision**:
   - `exists_inward_push_halfSpace0_closedBall_any_lt`: smooth half-space inward push off
     `closedBall c ρ` equal to `id` outside `ball c R` for any `0 ≤ ρ < R` (dropping the
     factor-of-16 restriction via coordinate-wise norm monotonicity).
   - `exists_compose_inward_push_halfSpace0_any_list`: composition over any finite list of
     boundary-centered balls (requiring no pairwise disjointness of outer balls).
   - `exists_subsurface_avoiding_closedBalls_on_halfSpace0_list`: pushes a compact smooth
     subsurface strictly off a finite list of boundary-centered closed balls in a boundary chart.
   - `exists_subsurface_excising_interior_closedBalls_list`: simultaneously punctures and
     radially expands a finite pairwise-disjoint list of strictly interior closed balls in
     smooth ambient charts (for any `0 < ρ < R`, dropping the factor-of-4 restriction).
   - `exists_pairwise_disjoint_multiChart_closedBalls_cover`: merges overlapping tiny closed
     balls across a finite family of `m` smooth ambient charts using the non-increasing
     weighted potential `∑ L ^ j * R` (`L ≥ 1` uniform transition Lipschitz constant).
   - `exists_subsurface_avoiding_tiny_interior_balls` &
     `exists_subsurface_avoiding_tiny_seam_balls`: general tiny-closed-ball subsurface excision
     producing `S_p : CompactSmoothSubsurface Y ∞` avoiding all tiny seam balls with
     `S_good.twiceEulerDefect ≤ S_p.twiceEulerDefect`.

2. **Universe-polymorphic & emptiness-safe `PunctureFilling` genus reduction**:
   - `materialEulerCharacteristic_congr_univ`: universe-change invariance of
     `materialEulerCharacteristic` across a homeomorphism `e : A ≃ₜ B` (`A : Type`, `B : Type u`).
   - `countable_of_finite_fibers_in_locally_finite`: `Countable ι` from locally finite `Q` and
     finite fibers `{i : ι | c i = q}`.
   - `materialTwiceCappedGenus_punctureFilling_of_atlas_le_countable` &
     `materialTwiceCappedGenus_punctureFilling_of_atlas_le_of_finite_fibers`: transfers
     `materialTwiceCappedGenus ∞ (univ : Set D.atlas.manifold) ≤ (G : ℕ∞)` to
     `PunctureFilling φ` for `E : Type uE`, `ι : Type uE`, without requiring
     `[Nonempty D.atlas.manifold]`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation:max "Plane" => ℝ × ℝ
local notation:max "IP" => 𝓘(ℝ, Plane)
local notation:max "IC" => 𝓘(ℝ, ℂ)
local notation:max "E2" => EuclideanSpace ℝ (Fin 2)
local notation:max "𝔻" => Set.Elem (Metric.ball (0 : ℂ) 1)
local notation:max "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})

/-! ## Section 1: Strengthened Half-Space Inward Push (Any `0 ≤ ρ < R`) -/

section HalfSpaceAnyLt

/-- Norm monotonicity under a non-negative `e₀`-shift relative to any center `c` with `c 0 = 0`. -/
private theorem norm_sub_le_of_coord0_le_and_coord1_eq
    {c v w : E2} (hc : c 0 = 0) (hv : 0 ≤ v 0) (h0 : v 0 ≤ w 0) (h1 : w 1 = v 1) :
    ‖v - c‖ ≤ ‖w - c‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hc, sub_zero, h1]
  nlinarith

/-- Smooth (`C^∞`) diffeomorphism of `E2` equal to `id` outside `ball c R`, preserving `{0 ≤ v 0}`,
non-decreasing in coordinate `0`, preserving coordinate `1`, and pushing `{0 ≤ v 0}` strictly off
`closedBall c ρ`, for ANY `0 ≤ ρ < R`. -/
public theorem exists_inward_push_halfSpace0_closedBall_any_lt
    (c : E2) (hc : c 0 = 0) {ρ R : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ < R) :
    ∃ g : E2 ≃ₜ E2,
      ContDiff ℝ ∞ g ∧
      ContDiff ℝ ∞ g.symm ∧
      (∀ v : E2, R ≤ ‖v - c‖ → g v = v) ∧
      (∀ v : E2, 0 ≤ v 0 → v 0 ≤ (g v) 0 ∧ (g v) 1 = v 1) ∧
      (∀ v : E2, 0 ≤ v 0 → g v ∉ Metric.closedBall c ρ) := by
  have hR : 0 < R := lt_of_le_of_lt hρ hρR
  let e0 : E2 := EuclideanSpace.single 0 (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he0_0 : e0 0 = 1 := by simp [e0]
  have he0_1 : e0 1 = 0 := by simp [e0]
  let ρ' : ℝ := (ρ + R) / 2
  have hρ'_pos : 0 < ρ' := by dsimp [ρ']; linarith
  have hρ'_lt_R : ρ' < R := by dsimp [ρ']; linarith
  let b : ContDiffBump c :=
    { rIn := ρ'
      rOut := R
      rIn_pos := hρ'_pos
      rIn_lt_rOut := hρ'_lt_R }
  have hb_smooth : ContDiff ℝ ∞ (b : E2 → ℝ) := b.contDiff
  have hbd_cont : Continuous (fun v : E2 ↦ ‖fderiv ℝ (b : E2 → ℝ) v‖) :=
    (hb_smooth.continuous_fderiv (by simp)).norm
  let B_lip : ℝ := sSup ((fun v : E2 ↦ ‖fderiv ℝ (b : E2 → ℝ) v‖) '' Metric.closedBall c R)
  have hB_bdd : BddAbove ((fun v : E2 ↦ ‖fderiv ℝ (b : E2 → ℝ) v‖) '' Metric.closedBall c R) :=
    ((isCompact_closedBall c R).image hbd_cont).bddAbove
  have hB_nn : 0 ≤ B_lip := by
    have hc_mem : ‖fderiv ℝ (b : E2 → ℝ) c‖ ∈
        (fun v : E2 ↦ ‖fderiv ℝ (b : E2 → ℝ) v‖) '' Metric.closedBall c R :=
      ⟨c, Metric.mem_closedBall_self hR.le, rfl⟩
    exact (norm_nonneg _).trans (le_csSup hB_bdd hc_mem)
  have hB_le : ∀ v : E2, ‖fderiv ℝ (b : E2 → ℝ) v‖ ≤ B_lip := by
    intro v
    by_cases hv : v ∈ Metric.closedBall c R
    · exact le_csSup hB_bdd ⟨v, hv, rfl⟩
    · have hzero : fderiv ℝ (b : E2 → ℝ) v = 0 := by
        have hev : (b : E2 → ℝ) =ᶠ[𝓝 v] 0 := by
          filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hv] with w hw
          exact b.zero_of_le_dist (by
            have : R < dist w c := by simpa [Metric.mem_closedBall, not_le] using hw
            exact this.le)
        exact (hev.fderiv_eq).trans (by simp)
      rw [hzero, norm_zero]
      exact hB_nn
  have hstep : ∀ δ : ℝ, 0 < δ → δ * B_lip ≤ 1 / 2 →
      ∃ g : E2 ≃ₜ E2,
        ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ g.symm ∧
        (∀ v : E2, R ≤ ‖v - c‖ → g v = v) ∧
        (∀ v : E2, v 0 ≤ (g v) 0 ∧ (g v) 1 = v 1) ∧
        (∀ v : E2, ‖v - c‖ ≤ ρ' → (g v) 0 = v 0 + δ) := by
    intro δ hδ hδB
    let f : E2 → E2 := fun v ↦ v + (δ * b v) • e0
    have hpert_smooth : ContDiff ℝ ∞ (fun v : E2 ↦ (δ * b v) • e0) :=
      ((contDiff_const (c := δ)).mul hb_smooth).smul contDiff_const
    have hf_smooth : ContDiff ℝ ∞ f := contDiff_id.add hpert_smooth
    have hpert_fderiv : ∀ v : E2, fderiv ℝ (fun w : E2 ↦ (δ * b w) • e0) v =
        (δ • fderiv ℝ (b : E2 → ℝ) v).smulRight e0 := fun v ↦ by
      have hb_d : DifferentiableAt ℝ (b : E2 → ℝ) v := hb_smooth.differentiable (by simp) v
      simpa [smul_eq_mul] using ((hb_d.hasFDerivAt.const_mul δ).smul_const e0).fderiv
    have hpert_norm : ∀ v : E2, ‖fderiv ℝ (fun w : E2 ↦ (δ * b w) • e0) v‖ ≤ 1 / 2 := by
      intro v
      rw [hpert_fderiv v]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u ↦ ?_
      calc ‖(δ * fderiv ℝ (b : E2 → ℝ) v u) • e0‖
          = δ * |fderiv ℝ (b : E2 → ℝ) v u| := by
            rw [norm_smul, he0_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hδ]
        _ ≤ δ * (‖fderiv ℝ (b : E2 → ℝ) v‖ * ‖u‖) := by
            gcongr; exact (fderiv ℝ (b : E2 → ℝ) v).le_opNorm u
        _ ≤ δ * (B_lip * ‖u‖) := by gcongr; exact hB_le v
        _ = (δ * B_lip) * ‖u‖ := by ring
        _ ≤ (1 / 2) * ‖u‖ := mul_le_mul_of_nonneg_right hδB (norm_nonneg u)
    have hpert_lip : LipschitzWith (1 / 2 : ℝ≥0) (fun v : E2 ↦ (δ * b v) • e0) := by
      refine lipschitzWith_of_nnNorm_fderiv_le (hpert_smooth.differentiable (by simp)) fun v ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
      exact hpert_norm v
    have hcontr : ∀ w : E2, ContractingWith (1 / 2 : ℝ≥0) (fun v : E2 ↦ w - (δ * b v) • e0) := by
      intro w
      refine ⟨by norm_num, fun v₁ v₂ ↦ ?_⟩
      have hsub : (w - (δ * b v₁) • e0) - (w - (δ * b v₂) • e0) =
          -((δ * b v₁) • e0 - (δ * b v₂) • e0) := by abel
      have hed : edist (w - (δ * b v₁) • e0) (w - (δ * b v₂) • e0) =
          edist ((δ * b v₁) • e0) ((δ * b v₂) • e0) := by
        rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, hsub, eNorm_neg]
      rw [hed]
      exact hpert_lip v₁ v₂
    let finv : E2 → E2 := fun w ↦ (hcontr w).fixedPoint (fun v : E2 ↦ w - (δ * b v) • e0)
    have hf_finv : ∀ w, f (finv w) = w := by
      intro w
      have hfix : w - (δ * b (finv w)) • e0 = finv w := (hcontr w).fixedPoint_isFixedPt
      change finv w + (δ * b (finv w)) • e0 = w
      have := congrArg (fun u ↦ u + (δ * b (finv w)) • e0) hfix
      simpa [sub_add_cancel] using this.symm
    have hf_inj : Injective f := by
      intro v₁ v₂ h
      have hdist : dist ((δ * b v₁) • e0) ((δ * b v₂) • e0) ≤ (1 / 2 : ℝ) * dist v₁ v₂ := by
        simpa using hpert_lip.dist_le_mul v₁ v₂
      have heq : v₁ - v₂ = (δ * b v₂) • e0 - (δ * b v₁) • e0 := by
        have : v₁ + (δ * b v₁) • e0 = v₂ + (δ * b v₂) • e0 := h
        calc v₁ - v₂ = (v₁ + (δ * b v₁) • e0) - v₂ - (δ * b v₁) • e0 := by abel
          _ = (v₂ + (δ * b v₂) • e0) - v₂ - (δ * b v₁) • e0 := by rw [this]
          _ = (δ * b v₂) • e0 - (δ * b v₁) • e0 := by abel
      have hle : dist v₁ v₂ ≤ (1 / 2 : ℝ) * dist v₁ v₂ := by
        calc dist v₁ v₂ = ‖v₁ - v₂‖ := dist_eq_norm _ _
          _ = ‖(δ * b v₂) • e0 - (δ * b v₁) • e0‖ := by rw [heq]
          _ = dist ((δ * b v₁) • e0) ((δ * b v₂) • e0) := by rw [dist_comm, dist_eq_norm]
          _ ≤ (1 / 2 : ℝ) * dist v₁ v₂ := hdist
      exact dist_eq_zero.mp (by linarith [dist_nonneg (x := v₁) (y := v₂)])
    have hfinv_f : ∀ v, finv (f v) = v := fun v ↦ hf_inj (hf_finv (f v))
    have hfinv_lip : LipschitzWith 2 finv := by
      refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
      have h1 : f (finv w₁) = w₁ := hf_finv w₁
      have h2 : f (finv w₂) = w₂ := hf_finv w₂
      have hd : dist ((δ * b (finv w₁)) • e0) ((δ * b (finv w₂)) • e0) ≤
          (1 / 2 : ℝ) * dist (finv w₁) (finv w₂) := by
        simpa using hpert_lip.dist_le_mul (finv w₁) (finv w₂)
      have htri : dist (finv w₁) (finv w₂) ≤
          dist w₁ w₂ + dist ((δ * b (finv w₁)) • e0) ((δ * b (finv w₂)) • e0) := by
        rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
        have heq : finv w₁ - finv w₂ =
            (w₁ - w₂) - ((δ * b (finv w₁)) • e0 - (δ * b (finv w₂)) • e0) := by
          calc finv w₁ - finv w₂
              = (f (finv w₁) - (δ * b (finv w₁)) • e0) -
                (f (finv w₂) - (δ * b (finv w₂)) • e0) := by simp [f]
            _ = (w₁ - w₂) - ((δ * b (finv w₁)) • e0 - (δ * b (finv w₂)) • e0) := by
                rw [h1, h2]; abel
        rw [heq]
        exact norm_sub_le _ _
      have h2eq : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
      rw [h2eq]
      linarith
    let g : E2 ≃ₜ E2 :=
      { toFun := f
        invFun := finv
        left_inv := hfinv_f
        right_inv := hf_finv
        continuous_toFun := hf_smooth.continuous
        continuous_invFun := hfinv_lip.continuous }
    have hg_inv_smooth : ContDiff ℝ ∞ g.symm := by
      refine contDiff_iff_contDiffAt.mpr fun w ↦ ?_
      let v := g.symm w
      have hfd_inj : Injective (fderiv ℝ f v) := by
        intro u₁ u₂ hu
        have hd : fderiv ℝ f v (u₁ - u₂) = 0 := by rw [map_sub, hu, sub_self]
        have hfd_eq : fderiv ℝ f v =
            ContinuousLinearMap.id ℝ E2 + fderiv ℝ (fun u : E2 ↦ (δ * b u) • e0) v :=
          ((hasFDerivAt_id v).add ((hpert_smooth.differentiable (by simp) v).hasFDerivAt)).fderiv
        have heval : (u₁ - u₂) + fderiv ℝ (fun u : E2 ↦ (δ * b u) • e0) v (u₁ - u₂) = 0 := by
          simpa [hfd_eq] using hd
        have hneg : u₁ - u₂ = -(fderiv ℝ (fun u : E2 ↦ (δ * b u) • e0) v (u₁ - u₂)) :=
          eq_neg_of_add_eq_zero_left heval
        have hle : ‖u₁ - u₂‖ ≤ (1 / 2) * ‖u₁ - u₂‖ := by
          calc ‖u₁ - u₂‖
              = ‖fderiv ℝ (fun u : E2 ↦ (δ * b u) • e0) v (u₁ - u₂)‖ := by
                  conv_lhs => rw [hneg]
                  exact norm_neg _
            _ ≤ ‖fderiv ℝ (fun u : E2 ↦ (δ * b u) • e0) v‖ * ‖u₁ - u₂‖ :=
                  (fderiv ℝ (fun u : E2 ↦ (δ * b u) • e0) v).le_opNorm _
            _ ≤ (1 / 2) * ‖u₁ - u₂‖ := mul_le_mul_of_nonneg_right (hpert_norm v) (norm_nonneg _)
        exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (u₁ - u₂)]))
      let L : E2 ≃L[ℝ] E2 :=
        LinearEquiv.toContinuousLinearEquiv
          (LinearEquiv.ofBijective (fderiv ℝ f v).toLinearMap
            ⟨hfd_inj, LinearMap.injective_iff_surjective.mp hfd_inj⟩)
      have hL_eq : (L : E2 →L[ℝ] E2) = fderiv ℝ f v := by ext u; rfl
      have hfd_at : HasFDerivAt f (L : E2 →L[ℝ] E2) v := by
        rw [hL_eq]; exact (hf_smooth.differentiable (by simp) v).hasFDerivAt
      have hstrict : HasStrictFDerivAt f (L : E2 →L[ℝ] E2) v :=
        (hf_smooth.contDiffAt (x := v)).hasStrictFDerivAt hfd_at (by simp)
      have hloc : ContDiffAt ℝ ∞ (hstrict.localInverse f L v) w := by
        rw [show w = f v from (hf_finv w).symm]
        exact (hf_smooth.contDiffAt (x := v)).to_localInverse (f := f) (f' := L) hfd_at (by simp)
      refine hloc.congr_of_eventuallyEq ?_
      have hmem := hstrict.eventually_left_inverse
      have hg_cont : ContinuousAt g.symm w := g.symm.continuous.continuousAt
      filter_upwards [hg_cont.eventually hmem] with u hu
      have h1 : hstrict.localInverse f L v (f (g.symm u)) = g.symm u := hu
      rw [show f (g.symm u) = u from hf_finv u] at h1
      exact h1.symm
    refine ⟨g, hf_smooth, hg_inv_smooth, ?_, ?_, ?_⟩
    · intro v hv
      have hb0 : b v = 0 := b.zero_of_le_dist (by simpa [dist_eq_norm] using hv)
      simp [g, f, hb0]
    · intro v
      refine ⟨?_, ?_⟩
      · have h0 : (g v) 0 = v 0 + δ * b v := by simp [g, f, he0_0]
        rw [h0]
        linarith [mul_nonneg hδ.le (b.nonneg' v)]
      · simp [g, f, he0_1]
    · intro v hv
      have hb1 : b v = 1 :=
        b.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, dist_eq_norm] using hv)
      simp [g, f, he0_0, hb1]
  let K : ℕ := max 1 (Nat.ceil (2 * ρ' * B_lip))
  have hK_pos : 0 < K := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hK_rpos : 0 < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  let δ : ℝ := ρ' / (K : ℝ)
  have hδ_pos : 0 < δ := by positivity
  have hδB : δ * B_lip ≤ 1 / 2 := by
    have hK_ge : 2 * ρ' * B_lip ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (2 * ρ' * B_lip)))
    dsimp only [δ]
    rw [div_mul_eq_mul_div, div_le_iff₀ hK_rpos]
    linarith
  obtain ⟨g₁, hg₁_s, hg₁_si, hg₁_id, hg₁_coord, hg₁_shift⟩ := hstep δ hδ_pos hδB
  have hpow_smooth : ∀ m : ℕ, ContDiff ℝ ∞ (g₁ ^ m) := by
    intro m; induction m with
    | zero => exact contDiff_id
    | succ m ih => rw [pow_succ']; exact hg₁_s.comp ih
  have hpow_inv_smooth : ∀ m : ℕ, ContDiff ℝ ∞ ((g₁ ^ m).symm) := by
    intro m; induction m with
    | zero => exact contDiff_id
    | succ m ih => rw [pow_succ']; exact ih.comp hg₁_si
  have hpow_id : ∀ m : ℕ, ∀ v : E2, R ≤ ‖v - c‖ → (g₁ ^ m) v = v := by
    intro m v hv; induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ']; change g₁ ((g₁ ^ m) v) = v; rw [ih, hg₁_id v hv]
  have hpow_coord : ∀ m : ℕ, ∀ v : E2, v 0 ≤ ((g₁ ^ m) v) 0 ∧ ((g₁ ^ m) v) 1 = v 1 := by
    intro m v; induction m with
    | zero => exact ⟨le_rfl, rfl⟩
    | succ m ih =>
      rw [pow_succ']
      have h1 := hg₁_coord ((g₁ ^ m) v)
      exact ⟨ih.1.trans h1.1, h1.2.trans ih.2⟩
  have hpow_norm_mono : ∀ (m₁ m₂ : ℕ), m₁ ≤ m₂ → ∀ v : E2, 0 ≤ v 0 →
      ‖(g₁ ^ m₁) v - c‖ ≤ ‖(g₁ ^ m₂) v - c‖ := by
    intro m₁ m₂ hle v hv
    induction m₂ with
    | zero =>
      have hm : m₁ = 0 := Nat.eq_zero_of_le_zero hle
      subst hm; exact le_rfl
    | succ m₂ ih =>
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · have h1 := ih (Nat.le_of_lt_succ hlt)
        have hstep_le : ‖(g₁ ^ m₂) v - c‖ ≤ ‖(g₁ ^ (m₂ + 1)) v - c‖ := by
          rw [pow_succ']
          have hc0 := hg₁_coord ((g₁ ^ m₂) v)
          exact norm_sub_le_of_coord0_le_and_coord1_eq hc (hv.trans (hpow_coord m₂ v).1) hc0.1 hc0.2
        exact h1.trans hstep_le
  refine ⟨g₁ ^ K, hpow_smooth K, hpow_inv_smooth K, hpow_id K,
    fun v _ ↦ hpow_coord K v, ?_⟩
  intro v hv hmem
  rw [Metric.mem_closedBall, dist_eq_norm] at hmem
  have hshift_all : ∀ m : ℕ, m ≤ K → ((g₁ ^ m) v) 0 = v 0 + (m : ℝ) * δ := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hprev_le : ‖(g₁ ^ m) v - c‖ ≤ ρ' :=
        (hpow_norm_mono m K (Nat.le_of_succ_le hm) v hv).trans (hmem.trans (by dsimp [ρ']; linarith))
      rw [pow_succ']
      change (g₁ ((g₁ ^ m) v)) 0 = v 0 + ((m + 1 : ℕ) : ℝ) * δ
      rw [hg₁_shift ((g₁ ^ m) v) hprev_le, ih (Nat.le_of_succ_le hm)]
      push_cast; ring
  have hK0 : ((g₁ ^ K) v) 0 = v 0 + ρ' := by
    calc ((g₁ ^ K) v) 0 = v 0 + (K : ℝ) * δ := hshift_all K le_rfl
      _ = v 0 + (K : ℝ) * (ρ' / (K : ℝ)) := rfl
      _ = v 0 + ρ' := by rw [mul_div_cancel₀ _ hK_rpos.ne']
  have hcoord : |((g₁ ^ K) v) 0 - c 0| ≤ ‖(g₁ ^ K) v - c‖ := by
    simpa [Real.norm_eq_abs, PiLp.sub_apply] using
      PiLp.norm_apply_le ((g₁ ^ K) v - c) (0 : Fin 2)
  rw [hK0, hc, sub_zero, abs_of_nonneg (by linarith)] at hcoord
  dsimp [ρ'] at hcoord
  linarith

/-- **Unconditional finite-list boundary-ball inward push (no disjointness needed)**:
composes `exists_inward_push_halfSpace0_closedBall_any_lt` over any finite list of triples
`(c, ρ, R)` with `c 0 = 0` and `0 ≤ ρ < R`. -/
public theorem exists_compose_inward_push_halfSpace0_any_list
    (l : List (E2 × ℝ × ℝ))
    (hvalid : ∀ t ∈ l, t.1 0 = 0 ∧ 0 ≤ t.2.1 ∧ t.2.1 < t.2.2) :
    ∃ g : E2 ≃ₜ E2,
      ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ g.symm ∧
      (∀ v : E2, (∀ t ∈ l, t.2.2 ≤ ‖v - t.1‖) → g v = v) ∧
      (∀ v : E2, 0 ≤ v 0 → v 0 ≤ (g v) 0 ∧ (g v) 1 = v 1) ∧
      (∀ v : E2, 0 ≤ v 0 → ∀ t ∈ l, t.2.1 < ‖g v - t.1‖) := by
  induction l with
  | nil =>
      exact ⟨Homeomorph.refl E2, contDiff_id, contDiff_id,
        fun _ _ ↦ rfl, fun _ _ ↦ ⟨le_rfl, rfl⟩, fun _ _ _ ht ↦ by cases ht⟩
  | cons head rest ih =>
      rcases head with ⟨c, ρ, R⟩
      have hhead := hvalid (c, ρ, R) List.mem_cons_self
      have hrest_v : ∀ t ∈ rest, t.1 0 = 0 ∧ 0 ≤ t.2.1 ∧ t.2.1 < t.2.2 :=
        fun t ht ↦ hvalid t (List.mem_cons_of_mem _ ht)
      obtain ⟨g₁, hg₁_s, hg₁_si, hg₁_id, hg₁_coord, hg₁_av⟩ :=
        exists_inward_push_halfSpace0_closedBall_any_lt c hhead.1 hhead.2.1 hhead.2.2
      obtain ⟨g₂, hg₂_s, hg₂_si, hg₂_id, hg₂_coord, hg₂_av⟩ := ih hrest_v
      refine ⟨g₂.trans g₁, hg₁_s.comp hg₂_s, hg₂_si.comp hg₁_si, ?_, ?_, ?_⟩
      · intro v hfar
        change g₁ (g₂ v) = v
        rw [hg₂_id v (fun t ht ↦ hfar t (List.mem_cons_of_mem _ ht)),
          hg₁_id v (hfar (c, ρ, R) List.mem_cons_self)]
      · intro v hv
        have h2 := hg₂_coord v hv
        have h1 := hg₁_coord (g₂ v) (hv.trans h2.1)
        exact ⟨h2.1.trans h1.1, h1.2.trans h2.2⟩
      · intro v hv t ht
        rcases List.mem_cons.mp ht with rfl | htr
        · have hnot := hg₁_av (g₂ v) (hv.trans (hg₂_coord v hv).1)
          simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hnot
        · have hw_av : t.2.1 < ‖g₂ v - t.1‖ := hg₂_av v hv t htr
          have h2_nn : 0 ≤ (g₂ v) 0 := hv.trans (hg₂_coord v hv).1
          have h1 := hg₁_coord (g₂ v) h2_nn
          have hmono := norm_sub_le_of_coord0_le_and_coord1_eq (hrest_v t htr).1 h2_nn h1.1 h1.2
          exact hw_av.trans_le hmono

/-- Push a compact smooth subsurface `S` strictly off a finite list of boundary-centered closed
balls `closedBall c ρ` inside a boundary half-space chart `ψ := extChartAt (𝓡∂ 2) ps`, preserving
`twiceEulerDefect` and fixing every point outside `⋃ ball c R`. -/
public theorem exists_subsurface_avoiding_closedBalls_on_halfSpace0_list
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace Plane X]
    (S : CompactSmoothSubsurface X ∞) (ps : S.carrier)
    (l : List (E2 × ℝ × ℝ))
    (hvalid : ∀ t ∈ l, t.1 0 = 0 ∧ 0 ≤ t.2.1 ∧ t.2.1 < t.2.2)
    (hsub_target :
      letI := S.atlas
      ∀ t ∈ l, ∀ v : E2, 0 ≤ v 0 → ‖v - t.1‖ < 2 * t.2.2 → v ∈ (extChartAt (𝓡∂ 2) ps).target) :
    ∃ S₁ : CompactSmoothSubsurface X ∞,
      S₁.carrier ⊆ S.carrier ∧
      (letI := S.atlas
       ∀ x : S.carrier, x ∈ (extChartAt (𝓡∂ 2) ps).source →
         ∀ t ∈ l, ‖extChartAt (𝓡∂ 2) ps x - t.1‖ ≤ t.2.1 → x.val ∉ S₁.carrier) ∧
      (letI := S.atlas
       ∀ x : S.carrier, ¬(x ∈ (extChartAt (𝓡∂ 2) ps).source ∧
         ∃ t ∈ l, ‖extChartAt (𝓡∂ 2) ps x - t.1‖ < t.2.2) → x.val ∈ S₁.carrier) ∧
      S₁.twiceEulerDefect = S.twiceEulerDefect := by
  classical
  let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier := S.atlas
  let _ : IsManifold (𝓡∂ 2) ∞ S.carrier := S.isManifold_carrier
  let ψ := extChartAt (𝓡∂ 2) ps
  have hrange_eq : range (𝓡∂ 2) = {v : E2 | 0 ≤ v 0} := by
    ext v; constructor
    · rintro ⟨y, rfl⟩; exact y.2
    · intro hv; exact ⟨⟨v, hv⟩, rfl⟩
  obtain ⟨g, hg_smooth, _, hg_id, hg_coord, hg_avoid⟩ :=
    exists_compose_inward_push_halfSpace0_any_list l hvalid
  have hg_pres : ∀ v : E2, 0 ≤ v 0 → 0 ≤ (g v) 0 := fun v hv ↦ hv.trans (hg_coord v hv).1
  have hg_union : ∀ v : E2, (∃ t ∈ l, ‖v - t.1‖ < t.2.2) → ∃ t ∈ l, ‖g v - t.1‖ < t.2.2 := by
    intro v hv
    by_contra hnone
    push Not at hnone
    have heq : g (g v) = g v := hg_id (g v) hnone
    have : g v = v := g.injective heq
    obtain ⟨t, ht, hlt⟩ := hv
    exact (hnone t ht).not_gt (by rwa [this])
  have hψ_nonneg : ∀ x ∈ ψ.source, 0 ≤ (ψ x) 0 := fun x hx ↦ by
    have : ψ x ∈ range (𝓡∂ 2) := extChartAt_target_subset_range ps (ψ.map_source hx)
    rwa [hrange_eq] at this
  let hfun : S.carrier → S.carrier := fun x ↦
    if hx : x ∈ ψ.source ∧ ∃ t ∈ l, ‖ψ x - t.1‖ < t.2.2 then ψ.symm (g (ψ x)) else x
  have hhfun_eq_id : ∀ x : S.carrier, ¬ (x ∈ ψ.source ∧ ∃ t ∈ l, ‖ψ x - t.1‖ < t.2.2) →
      hfun x = x := fun x hx ↦ dite_eq_right hx
  have hhfun_gx_mem : ∀ x : S.carrier, x ∈ ψ.source → (∃ t ∈ l, ‖ψ x - t.1‖ < t.2.2) →
      g (ψ x) ∈ ψ.target := by
    intro x hx1 hx2
    obtain ⟨t, ht, hlt⟩ := hg_union (ψ x) hx2
    have hRpos : 0 < t.2.2 := lt_of_le_of_lt (hvalid t ht).2.1 (hvalid t ht).2.2
    exact hsub_target t ht (g (ψ x)) (hg_pres (ψ x) (hψ_nonneg x hx1)) (by linarith)
  have hhfun_avoid : ∀ x y : S.carrier, y ∈ ψ.source → ∀ t ∈ l, ‖ψ y - t.1‖ ≤ t.2.1 →
      hfun x ≠ y := by
    intro x y hy1 t ht hy2 heq
    by_cases hx : x ∈ ψ.source ∧ ∃ t' ∈ l, ‖ψ x - t'.1‖ < t'.2.2
    · simp only [hfun, dite_eq_left hx] at heq
      have hgv_mem := hhfun_gx_mem x hx.1 hx.2
      have hgy : g (ψ x) = ψ y := by
        calc g (ψ x) = ψ (ψ.symm (g (ψ x))) := (ψ.right_inv hgv_mem).symm
          _ = ψ y := congrArg ψ heq
      have hgt := hg_avoid (ψ x) (hψ_nonneg x hx.1) t ht
      rw [hgy] at hgt
      linarith
    · simp only [hfun, dite_eq_right hx] at heq
      subst heq
      exact hx ⟨hy1, t, ht, hy2.trans_lt (hvalid t ht).2.2⟩
  have hhfun_inj : Injective hfun := by
    intro x y hxy
    by_cases hx : x ∈ ψ.source ∧ ∃ t ∈ l, ‖ψ x - t.1‖ < t.2.2
    · by_cases hy : y ∈ ψ.source ∧ ∃ t ∈ l, ‖ψ y - t.1‖ < t.2.2
      · simp only [hfun, dite_eq_left hx, dite_eq_left hy] at hxy
        have hg_eq : g (ψ x) = g (ψ y) := by
          have := congrArg ψ hxy
          rwa [ψ.right_inv (hhfun_gx_mem x hx.1 hx.2),
            ψ.right_inv (hhfun_gx_mem y hy.1 hy.2)] at this
        exact ψ.injOn hx.1 hy.1 (g.injective hg_eq)
      · simp only [hfun, dite_eq_left hx, dite_eq_right hy] at hxy
        have hgx_mem := hhfun_gx_mem x hx.1 hx.2
        have hy_src : y ∈ ψ.source := hxy ▸ ψ.map_target hgx_mem
        have hψy : ψ y = g (ψ x) := by rw [← hxy, ψ.right_inv hgx_mem]
        exact (hy ⟨hy_src, by rw [hψy]; exact hg_union (ψ x) hx.2⟩).elim
    · by_cases hy : y ∈ ψ.source ∧ ∃ t ∈ l, ‖ψ y - t.1‖ < t.2.2
      · simp only [hfun, dite_eq_right hx, dite_eq_left hy] at hxy
        have hgy_mem := hhfun_gx_mem y hy.1 hy.2
        have hx_src : x ∈ ψ.source := hxy.symm ▸ ψ.map_target hgy_mem
        have hψx : ψ x = g (ψ y) := by rw [hxy, ψ.right_inv hgy_mem]
        exact (hx ⟨hx_src, by rw [hψx]; exact hg_union (ψ y) hy.2⟩).elim
      · simpa only [hfun, dite_eq_right hx, dite_eq_right hy] using hxy
  have hhfun_smooth : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ hfun := by
    intro x
    let U_open : Set E2 := ⋃ t ∈ l, Metric.ball t.1 (2 * t.2.2)
    have hU_open : IsOpen U_open := isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
    by_cases hx : x ∈ ψ.source ∧ ψ x ∈ U_open
    · have hopen_ball : IsOpen (ψ.source ∩ ψ ⁻¹' U_open) :=
        (continuousOn_extChartAt ps).isOpen_inter_preimage (isOpen_extChartAt_source ps) hU_open
      have hev : hfun =ᶠ[𝓝 x] fun z ↦ ψ.symm (g (ψ z)) := by
        filter_upwards [hopen_ball.mem_nhds hx] with z ⟨hz1, _⟩
        by_cases hlt : ∃ t ∈ l, ‖ψ z - t.1‖ < t.2.2
        · exact dite_eq_left ⟨hz1, hlt⟩
        · push Not at hlt
          change (if _ : z ∈ ψ.source ∧ ∃ t ∈ l, ‖ψ z - t.1‖ < t.2.2 then ψ.symm (g (ψ z)) else z) =
            ψ.symm (g (ψ z))
          rw [dite_eq_right (by rintro ⟨_, t, ht, h⟩; linarith [hlt t ht]), hg_id (ψ z) hlt,
            ψ.left_inv hz1]
      have hmaps : MapsTo (fun z ↦ g (ψ z)) (ψ.source ∩ ψ ⁻¹' U_open) ψ.target := by
        rintro z ⟨hz1, hz2⟩
        by_cases hlt : ∃ t ∈ l, ‖ψ z - t.1‖ < t.2.2
        · exact hhfun_gx_mem z hz1 hlt
        · push Not at hlt
          dsimp only
          rw [hg_id (ψ z) hlt]
          obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.mp hz2
          exact hsub_target t ht (ψ z) (hψ_nonneg z hz1)
            (by simpa [Metric.mem_ball, dist_eq_norm] using hzt)
      have hψ_smooth : ContMDiffWithinAt (𝓡∂ 2) 𝓘(ℝ, E2) ∞ ψ ψ.source x :=
        (contMDiffOn_extChartAt (I := 𝓡∂ 2) (x := ps) x
          (by simpa [ψ, extChartAt] using hx.1)).mono (by simp [ψ, extChartAt])
      have hψs_smooth : ContMDiffWithinAt 𝓘(ℝ, E2) (𝓡∂ 2) ∞ ψ.symm ψ.target (g (ψ x)) :=
        contMDiffOn_extChartAt_symm (I := 𝓡∂ 2) (x := ps) (g (ψ x)) (hmaps hx)
      have hgψ_smooth : ContMDiffWithinAt (𝓡∂ 2) 𝓘(ℝ, E2) ∞ (fun z ↦ g (ψ z))
          (ψ.source ∩ ψ ⁻¹' U_open) x :=
        hg_smooth.contMDiff.contMDiffAt.comp_contMDiffWithinAt x (hψ_smooth.mono inter_subset_left)
      have hcomp : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (fun z ↦ ψ.symm (g (ψ z))) x :=
        (hψs_smooth.comp x hgψ_smooth hmaps).contMDiffAt (hopen_ball.mem_nhds hx)
      exact hcomp.congr_of_eventuallyEq hev
    · let K_union : Set E2 := ⋃ t ∈ l, Metric.closedBall t.1 t.2.2
      have hclosed : IsClosed (ψ.source ∩ ψ ⁻¹' K_union) := by
        have hK : IsCompact (K_union ∩ range (𝓡∂ 2)) := by
          have hK_c : IsCompact K_union :=
            l.finite_toSet.isCompact_biUnion fun t _ ↦ isCompact_closedBall t.1 t.2.2
          exact hK_c.inter_right (by
            rw [hrange_eq]; exact isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous)
        have hK_sub : K_union ∩ range (𝓡∂ 2) ⊆ ψ.target := by
          rintro v ⟨hv1, hv2⟩
          obtain ⟨t, ht, hvt⟩ := mem_iUnion₂.mp hv1
          have hRpos : 0 < t.2.2 := lt_of_le_of_lt (hvalid t ht).2.1 (hvalid t ht).2.2
          have hle : ‖v - t.1‖ ≤ t.2.2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hvt
          exact hsub_target t ht v (by rwa [hrange_eq] at hv2) (by linarith)
        have hpre : ψ.source ∩ ψ ⁻¹' K_union = ψ.symm '' (K_union ∩ range (𝓡∂ 2)) := by
          ext z; constructor
          · rintro ⟨hz1, hz2⟩
            exact ⟨ψ z, ⟨hz2, extChartAt_target_subset_range ps (ψ.map_source hz1)⟩, ψ.left_inv hz1⟩
          · rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩
            have hvt : v ∈ ψ.target := hK_sub ⟨hv1, hv2⟩
            exact ⟨ψ.map_target hvt, by
              change ψ (ψ.symm v) ∈ K_union; rw [ψ.right_inv hvt]; exact hv1⟩
        rw [hpre]
        exact (hK.image_of_continuousOn ((continuousOn_extChartAt_symm ps).mono hK_sub)).isClosed
      have hx_not : x ∉ ψ.source ∩ ψ ⁻¹' K_union := by
        rintro ⟨hx1, hx2⟩
        obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx2
        have hRpos : 0 < t.2.2 := lt_of_le_of_lt (hvalid t ht).2.1 (hvalid t ht).2.2
        have hle : ‖ψ x - t.1‖ ≤ t.2.2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hxt
        exact hx ⟨hx1, mem_iUnion₂.mpr ⟨t, ht, by
          rw [Metric.mem_ball, dist_eq_norm]; linarith⟩⟩
      have hev : hfun =ᶠ[𝓝 x] id := by
        filter_upwards [hclosed.isOpen_compl.mem_nhds hx_not] with z hz
        apply hhfun_eq_id
        rintro ⟨hz1, t, ht, hz2⟩
        exact hz ⟨hz1, mem_iUnion₂.mpr ⟨t, ht, by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hz2.le⟩⟩
      exact contMDiffAt_id.congr_of_eventuallyEq hev
  let emb : S.carrier → X := fun x ↦ (hfun x).val
  have hemb_inj : Injective emb := Subtype.val_injective.comp hhfun_inj
  have hemb_cont : Continuous emb := continuous_subtype_val.comp hhfun_smooth.continuous
  have _ : CompactSpace S.carrier := isCompact_iff_compactSpace.mp S.isCompact_carrier
  let K₁ : Set X := range emb
  have hK₁_compact : IsCompact K₁ := isCompact_range hemb_cont
  have hK₁_sub : K₁ ⊆ S.carrier := by rintro _ ⟨x, rfl⟩; exact (hfun x).property
  let e_emb : IsClosedEmbedding emb := hemb_cont.isClosedEmbedding hemb_inj
  let e : K₁ ≃ₜ S.carrier := (IsEmbedding.toHomeomorph e_emb.isEmbedding).symm
  let atlas₁ : ChartedSpace (EuclideanHalfSpace 2) K₁ := chartedSpaceOfHomeomorph e S.atlas
  have hMan₁ : @IsManifold ℝ _ E2 _ _ (EuclideanHalfSpace 2) _ (𝓡∂ 2) ∞ K₁ _ atlas₁ :=
    isManifold_of_homeomorph (𝓡∂ 2) ∞ e S.atlas S.isManifold_carrier
  have hSmooth₁ :
      letI := atlas₁
      ContMDiff (𝓡∂ 2) IP ∞ (Subtype.val : K₁ → X) := by
    let _ : ChartedSpace (EuclideanHalfSpace 2) K₁ := atlas₁
    intro y
    have h1 : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (e : K₁ → S.carrier) y := by
      rw [contMDiffAt_iff]
      refine ⟨e.continuous.continuousAt, ?_⟩
      have heq : EqOn (extChartAt (𝓡∂ 2) (e y) ∘ e ∘ (extChartAt (𝓡∂ 2) y).symm) id
          (extChartAt (𝓡∂ 2) y).target := by
        intro z hz
        have hzr : z ∈ range (𝓡∂ 2) := by
          simpa [extChartAt, OpenPartialHomeomorph.extend_target] using hz.1
        have hzt : (𝓡∂ 2).symm z ∈ (S.atlas.chartAt (e y)).target := by
          have hz' : z ∈ ((chartAt (EuclideanHalfSpace 2) y).extend (𝓡∂ 2)).target := hz
          rw [OpenPartialHomeomorph.extend_target] at hz'
          have h1 : (𝓡∂ 2).symm z ∈
              (e.toOpenPartialHomeomorph.trans (S.atlas.chartAt (e y))).target := hz'.1
          simpa [OpenPartialHomeomorph.trans_target] using h1
        change (𝓡∂ 2) ((S.atlas.chartAt (e y))
          (e (e.symm ((S.atlas.chartAt (e y)).symm ((𝓡∂ 2).symm z))))) = z
        rw [e.apply_symm_apply, (S.atlas.chartAt (e y)).right_inv hzt, (𝓡∂ 2).right_inv hzr]
      exact contDiffWithinAt_id.congr_of_eventuallyEq
        (Eventually.mono (extChartAt_target_mem_nhdsWithin y) fun z hz ↦ heq hz)
        (heq (mem_extChartAt_target y))
    have hcomp := (S.smooth_inclusion (hfun (e y))).comp y ((hhfun_smooth (e y)).comp y h1)
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
    change z.val = (hfun (e z)).val
    exact (congrArg Subtype.val (e.symm_apply_apply z)).symm
  have hLC₁ :
      letI := atlas₁
      LocallyConnectedSpace ((𝓡∂ 2).boundary K₁) := by
    let _ := atlas₁
    let hb := boundaryHomeomorph_of_homeomorph e S.atlas
    have : LocallyConnectedSpace ((𝓡∂ 2).boundary S.carrier) := S.locallyConnected_boundary
    exact Topology.IsOpenEmbedding.locallyConnectedSpace (f := hb) hb.isOpenEmbedding
  let S₁ : CompactSmoothSubsurface X ∞ := ⟨K₁, hK₁_compact, atlas₁, hMan₁, hSmooth₁, hLC₁⟩
  refine ⟨S₁, hK₁_sub, ?_, ?_, ?_⟩
  · intro y hy1 t ht hy2 ⟨x, hx⟩
    exact hhfun_avoid x y hy1 t ht hy2 (Subtype.ext hx)
  · intro x hx
    exact ⟨x, congrArg Subtype.val (hhfun_eq_id x hx)⟩
  · exact (twiceEulerDefect_eq_of_homeomorph S S₁ e.symm
      (boundaryHomeomorph_of_homeomorph e S.atlas).symm).symm

end HalfSpaceAnyLt

/-! ## Section 2: Strengthened Interior Closed-Ball Excision (Any `0 < ρ < R`) & Batch Disjoint Excision -/

section InteriorAnyLt

/-- Smooth (`C^∞`) radial `OpenPartialHomeomorph` on `E2` with source `{c}ᶜ`, equal to `id`
outside `ball c R`, and pushing `{r₀ ≤ ‖v - c‖}` strictly outside `closedBall c ρ`, for ANY
`0 < r₀ < ρ < R`. -/
private theorem exists_radial_expansion_openPartialHomeomorph_any_lt
    (c : E2) {r₀ ρ R : ℝ} (hr₀ : 0 < r₀) (hρ : r₀ < ρ) (hρR : ρ < R) :
    ∃ g : OpenPartialHomeomorph E2 E2,
      g.source = {c}ᶜ ∧
      ContDiffOn ℝ ∞ g g.source ∧
      (∀ v : E2, R ≤ ‖v - c‖ → g v = v) ∧
      (∀ v : E2, r₀ ≤ ‖v - c‖ → ρ < ‖g v - c‖) ∧
      (∀ v : E2, v ≠ c → ‖v - c‖ < R → ‖g v - c‖ < R) ∧
      (∀ v : E2, v ≠ c → g v ≠ c) := by
  let A : ℝ := r₀ ^ 2
  let B : ℝ := R ^ 2
  have hρ_pos : 0 < ρ := hr₀.trans hρ
  have hR_pos : 0 < R := hρ_pos.trans hρR
  have hA_pos : 0 < A := sq_pos_of_pos hr₀
  have hB_pos : 0 < B := sq_pos_of_pos hR_pos
  have hρ2_lt_B : ρ ^ 2 < B := by dsimp [B]; nlinarith
  let q : ℝ := ρ ^ 2 / B
  have hq_pos : 0 < q := by positivity
  have hq_lt1 : q < 1 := (div_lt_one hB_pos).mpr hρ2_lt_B
  let α : ℝ := (1 + q) / 2
  have hα_gt_q : q < α := by dsimp [α]; linarith
  have hα_lt1 : α < 1 := by dsimp [α]; linarith
  have hα_pos : 0 < α := hq_pos.trans hα_gt_q
  let ε : ℝ := (α - q) / (2 * α)
  have hε_pos : 0 < ε := div_pos (by linarith) (by positivity)
  have hε_lt_half : ε < 1 / 2 := by
    dsimp [ε]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let b : ContDiffBump (B / 2) :=
    { rIn := (1 - ε) * (B / 2)
      rOut := B / 2
      rIn_pos := mul_pos (by linarith) (half_pos hB_pos)
      rIn_lt_rOut := by nlinarith }
  have hb_smooth : ContDiff ℝ ∞ (b : ℝ → ℝ) := b.contDiff
  have hb_cont : Continuous (b : ℝ → ℝ) := hb_smooth.continuous
  let h : ℝ → ℝ := fun t ↦ t + α * ∫ s in t..B, b s
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (1 - α * b t) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ ↦ ∫ s in B..x, b s) (b t) t :=
      intervalIntegral.integral_hasDerivAt_right (hb_cont.intervalIntegrable _ _)
        (hb_cont.stronglyMeasurableAtFilter _ _) hb_cont.continuousAt
    have h2 : HasDerivAt (fun x : ℝ ↦ ∫ s in x..B, b s) (-b t) t := by
      have heq : (fun x : ℝ ↦ ∫ s in x..B, b s) = fun x : ℝ ↦ -(∫ s in B..x, b s) := by
        ext x; exact intervalIntegral.integral_symm B x
      rw [heq]; exact h1.neg
    have h3 : HasDerivAt (fun x : ℝ ↦ x + α * ∫ s in x..B, b s) (1 + α * (-b t)) t :=
      (hasDerivAt_id t).add (h2.const_mul α)
    have h4 : (1 : ℝ) + α * (-b t) = 1 - α * b t := by ring
    rwa [h4] at h3
  have hh_deriv_eq : deriv h = fun t : ℝ ↦ 1 - α * b t := by
    ext t; exact (hh_deriv t).deriv
  have hh_deriv_pos : ∀ t : ℝ, 1 - α ≤ 1 - α * b t := fun t ↦ by
    nlinarith [b.le_one (x := t)]
  have hh_smooth : ContDiff ℝ ∞ h := by
    refine contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hh_deriv t).differentiableAt, ?_⟩
    rw [hh_deriv_eq]
    exact contDiff_const.sub (contDiff_const.mul hb_smooth)
  have hh_strictMono : StrictMono h :=
    strictMono_of_deriv_pos fun t ↦ by
      rw [hh_deriv_eq]; linarith [hh_deriv_pos t]
  have hh_id : ∀ t : ℝ, B ≤ t → h t = t := by
    intro t ht
    have hz : ∫ s in t..B, b s = 0 := by
      rw [intervalIntegral.integral_symm B t]
      have : ∫ s in B..t, b s = 0 := by
        have heq : EqOn (b : ℝ → ℝ) (fun _ ↦ (0 : ℝ)) (Set.uIcc B t) := by
          intro s hs
          rw [uIcc_of_le ht] at hs
          refine b.zero_of_le_dist ?_
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
          dsimp [b]; linarith [hs.1]
        rw [intervalIntegral.integral_congr heq]; simp
      simp [this]
    simp [h, hz]
  have hh_surj : Surjective h := by
    have hlow : ∀ t : ℝ, t ≤ 0 → h t = t + α * ∫ s in (0 : ℝ)..B, b s := by
      intro t ht
      have hzero : ∫ s in t..(0 : ℝ), b s = 0 := by
        have heq : EqOn (b : ℝ → ℝ) (fun _ ↦ (0 : ℝ)) (Set.uIcc t 0) := by
          intro s hs
          rw [uIcc_of_le ht] at hs
          refine b.zero_of_le_dist ?_
          rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]
          dsimp [b]; linarith [hs.2]
        rw [intervalIntegral.integral_congr heq]; simp
      have hadd : ∫ s in t..B, b s = (∫ s in t..(0 : ℝ), b s) + ∫ s in (0 : ℝ)..B, b s :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hb_cont.intervalIntegrable _ _) (hb_cont.intervalIntegrable _ _)).symm
      simp [h, hadd, hzero]
    intro y
    let C0 : ℝ := α * ∫ s in (0 : ℝ)..B, b s
    let a : ℝ := min 0 (y - C0)
    let d : ℝ := max B y
    have ha : h a ≤ y := by
      rw [hlow a (min_le_left _ _)]
      have hmin : a ≤ y - C0 := min_le_right _ _
      dsimp [C0] at hmin; linarith
    have hd : y ≤ h d := by rw [hh_id d (le_max_left _ _)]; exact le_max_right _ _
    have had : a ≤ d := by
      by_contra hlt; push Not at hlt
      exact not_lt_of_ge (ha.trans hd) (hh_strictMono hlt)
    exact intermediate_value_Icc had hh_smooth.continuous.continuousOn ⟨ha, hd⟩ |>.imp fun _ hx ↦ hx.2
  let hmo : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective h hh_strictMono hh_surj
  let h_inv : ℝ → ℝ := hmo.symm
  have hh_inv_left : ∀ t : ℝ, h_inv (h t) = t := fun t ↦ hmo.symm_apply_apply t
  have hh_inv_right : ∀ s : ℝ, h (h_inv s) = s := fun s ↦ hmo.apply_symm_apply s
  have hh_inv_smooth : ContDiff ℝ ∞ h_inv := by
    rw [contDiff_iff_contDiffAt]
    intro s
    let t := h_inv s
    have hdt : deriv h t ≠ 0 := by rw [hh_deriv_eq]; linarith [hh_deriv_pos t]
    let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv h t) hdt)
    have hhs : HasStrictFDerivAt h (f' : ℝ →L[ℝ] ℝ) t := by
      have hd : HasStrictDerivAt h (deriv h t) t :=
        (hh_smooth.contDiffAt.hasStrictDerivAt (hh_deriv t) (by decide)).congr_deriv
          (hh_deriv t).deriv.symm
      refine hd.hasStrictFDerivAt.congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro x; simp [f']
    have hloc := hh_smooth.contDiffAt.to_localInverse (f' := f') hhs.hasFDerivAt (by decide)
    have hts : h t = s := hh_inv_right s
    have hev : h_inv =ᶠ[𝓝 s] hhs.localInverse h f' t := by
      rw [← hts]
      filter_upwards [hhs.eventually_right_inverse] with y hy
      calc h_inv y = h_inv (h (hhs.localInverse h f' t y)) := by rw [hy]
        _ = hhs.localInverse h f' t y := hh_inv_left _
    exact (hts ▸ hloc).congr_of_eventuallyEq hev
  have hh0_gt_ρ2 : ρ ^ 2 < h 0 := by
    let lo : ℝ := ε * B / 2
    let hi : ℝ := B - ε * B / 2
    have hlo_nn : 0 ≤ lo := by dsimp [lo]; positivity
    have hlo_le_hi : lo ≤ hi := by dsimp [lo, hi]; nlinarith
    have hhi_le_B : hi ≤ B := by dsimp [hi]; nlinarith
    have hmid : ∫ s in lo..hi, b s = (1 - ε) * B := by
      have heq : EqOn (b : ℝ → ℝ) (fun _ ↦ (1 : ℝ)) (Set.uIcc lo hi) := by
        intro s hs
        rw [uIcc_of_le hlo_le_hi] at hs
        refine b.one_of_mem_closedBall ?_
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        dsimp [b, lo, hi] at hs ⊢; constructor <;> nlinarith [hs.1, hs.2]
      rw [intervalIntegral.integral_congr heq]
      simp [lo, hi]; ring
    have hsplit : ∫ s in lo..hi, b s ≤ ∫ s in (0 : ℝ)..B, b s := by
      have h1 : ∫ s in (0 : ℝ)..B, b s = (∫ s in (0 : ℝ)..lo, b s) +
          (∫ s in lo..hi, b s) + (∫ s in hi..B, b s) := by
        rw [intervalIntegral.integral_add_adjacent_intervals
            (hb_cont.intervalIntegrable _ _) (hb_cont.intervalIntegrable _ _),
          intervalIntegral.integral_add_adjacent_intervals
            (hb_cont.intervalIntegrable _ _) (hb_cont.intervalIntegrable _ _)]
      have hnn1 : 0 ≤ ∫ s in (0 : ℝ)..lo, b s :=
        intervalIntegral.integral_nonneg hlo_nn (fun _ _ ↦ b.nonneg)
      have hnn2 : 0 ≤ ∫ s in hi..B, b s :=
        intervalIntegral.integral_nonneg hhi_le_B (fun _ _ ↦ b.nonneg)
      linarith
    have hprod : α * (1 - ε) = (α + q) / 2 := by
      dsimp [ε]; field_simp [hα_pos.ne']; ring
    have hqB : q * B = ρ ^ 2 := div_mul_cancel₀ _ hB_pos.ne'
    dsimp [h]
    have hle1 : α * ((1 - ε) * B) ≤ α * ∫ s in (0 : ℝ)..B, b s := by
      rw [← hmid]; exact mul_le_mul_of_nonneg_left hsplit hα_pos.le
    have heq2 : α * ((1 - ε) * B) = ((α + q) / 2) * B := by rw [← mul_assoc, hprod]
    nlinarith
  have hh0_pos : 0 < h 0 := (sq_pos_of_pos hρ_pos).trans hh0_gt_ρ2
  have hh_at_A : ρ ^ 2 < h A := hh0_gt_ρ2.trans (hh_strictMono hA_pos)
  have hh_pos : ∀ t : ℝ, 0 < t → 0 < h t := fun t ht ↦ hh0_pos.trans (hh_strictMono ht)
  have hh_inv_pos : ∀ s : ℝ, h 0 < s → 0 < h_inv s := by
    intro s hs; by_contra hle; push Not at hle
    have := hh_strictMono.monotone hle; rw [hh_inv_right s] at this; linarith
  let gFun : E2 → E2 := fun v ↦ c + (Real.sqrt (h (‖v - c‖ ^ 2)) / ‖v - c‖) • (v - c)
  let gInv : E2 → E2 := fun w ↦ c + (Real.sqrt (h_inv (‖w - c‖ ^ 2)) / ‖w - c‖) • (w - c)
  have hnorm_g : ∀ v : E2, v ≠ c → ‖gFun v - c‖ = Real.sqrt (h (‖v - c‖ ^ 2)) := by
    intro v hv
    have hn : 0 < ‖v - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
    simp only [gFun, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hn.le)]
    exact div_mul_cancel₀ _ hn.ne'
  have hnorm_ginv : ∀ w : E2, h 0 < ‖w - c‖ ^ 2 → ‖gInv w - c‖ = Real.sqrt (h_inv (‖w - c‖ ^ 2)) := by
    intro w hw
    have hn : 0 < ‖w - c‖ := by nlinarith [norm_nonneg (w - c)]
    simp only [gInv, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hn.le)]
    exact div_mul_cancel₀ _ hn.ne'
  let tgt : Set E2 := {w : E2 | h 0 < ‖w - c‖ ^ 2}
  have htgt_open : IsOpen tgt :=
    isOpen_lt continuous_const (((continuous_id.sub continuous_const).norm).pow 2)
  have hradial_smooth : ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f →
      ∀ (S : Set E2), (∀ v ∈ S, v ≠ c ∧ 0 < f (‖v - c‖ ^ 2)) →
      ContDiffOn ℝ ∞ (fun v : E2 ↦ c + (Real.sqrt (f (‖v - c‖ ^ 2)) / ‖v - c‖) • (v - c)) S := by
    intro f hf S hS v hv
    obtain ⟨hne, hfpos⟩ := hS v hv
    have hn : 0 < ‖v - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hsq_smooth : ContDiffAt ℝ ∞ (fun w : E2 ↦ ‖w - c‖ ^ 2) v := by
      have : (fun w : E2 ↦ ‖w - c‖ ^ 2) = fun w ↦ inner ℝ (w - c) (w - c) := by
        ext w; exact (real_inner_self_eq_norm_sq _).symm
      rw [this]
      exact (contDiffAt_id.sub contDiffAt_const).inner ℝ (contDiffAt_id.sub contDiffAt_const)
    have hnorm_smooth : ContDiffAt ℝ ∞ (fun w : E2 ↦ ‖w - c‖) v := by
      have : (fun w : E2 ↦ ‖w - c‖) = fun w ↦ Real.sqrt (‖w - c‖ ^ 2) := by
        ext w; exact (Real.sqrt_sq (norm_nonneg _)).symm
      rw [this]; exact hsq_smooth.sqrt (sq_pos_of_pos hn).ne'
    have hnum_smooth : ContDiffAt ℝ ∞ (fun w : E2 ↦ Real.sqrt (f (‖w - c‖ ^ 2))) v :=
      (hf.contDiffAt.comp v hsq_smooth).sqrt hfpos.ne'
    exact (contDiffAt_const.add
      ((hnum_smooth.div hnorm_smooth hn.ne').smul
        (contDiffAt_id.sub contDiffAt_const))).contDiffWithinAt
  have hgFun_smooth : ContDiffOn ℝ ∞ gFun {c}ᶜ :=
    hradial_smooth h hh_smooth {c}ᶜ fun v hv ↦
      ⟨hv, hh_pos _ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hv)))⟩
  have hgInv_smooth : ContDiffOn ℝ ∞ gInv tgt :=
    hradial_smooth h_inv hh_inv_smooth tgt fun w hw ↦
      ⟨fun heq ↦ by
        have hw' : h 0 < ‖w - c‖ ^ 2 := hw
        rw [heq, sub_self, norm_zero] at hw'; norm_num at hw'; linarith,
       hh_inv_pos _ hw⟩
  let g : OpenPartialHomeomorph E2 E2 :=
    { toFun := gFun
      invFun := gInv
      source := {c}ᶜ
      target := tgt
      map_source' := fun v hv ↦ by
        have hn : 0 < ‖v - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
        change h 0 < ‖gFun v - c‖ ^ 2
        rw [hnorm_g v hv, Real.sq_sqrt (hh_pos _ (sq_pos_of_pos hn)).le]
        exact hh_strictMono (sq_pos_of_pos hn)
      map_target' := fun w hw ↦ by
        change gInv w ≠ c; intro heq
        have hn := hnorm_ginv w hw; rw [heq, sub_self, norm_zero] at hn
        linarith [Real.sqrt_pos.mpr (hh_inv_pos _ hw)]
      left_inv' := fun v hv ↦ by
        have hn : 0 < ‖v - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
        have hpos : 0 < h (‖v - c‖ ^ 2) := hh_pos _ (sq_pos_of_pos hn)
        have hng := hnorm_g v hv
        have hsq : ‖gFun v - c‖ ^ 2 = h (‖v - c‖ ^ 2) := by rw [hng, Real.sq_sqrt hpos.le]
        have hsm : gFun v - c = (Real.sqrt (h (‖v - c‖ ^ 2)) / ‖v - c‖) • (v - c) := by simp [gFun]
        calc gInv (gFun v)
            = c + (Real.sqrt (h_inv (‖gFun v - c‖ ^ 2)) / ‖gFun v - c‖) • (gFun v - c) := rfl
          _ = c + (‖v - c‖ / Real.sqrt (h (‖v - c‖ ^ 2))) •
                ((Real.sqrt (h (‖v - c‖ ^ 2)) / ‖v - c‖) • (v - c)) := by
              rw [hsq, hh_inv_left, Real.sqrt_sq hn.le, hng, hsm]
          _ = v := by
              rw [smul_smul, div_mul_div_cancel₀ (Real.sqrt_ne_zero'.mpr hpos),
                div_self hn.ne', one_smul, add_sub_cancel]
      right_inv' := fun w hw ↦ by
        have hpos : 0 < h_inv (‖w - c‖ ^ 2) := hh_inv_pos _ hw
        have hn : 0 < ‖w - c‖ := by
          have : 0 < ‖w - c‖ ^ 2 := hh0_pos.trans hw
          nlinarith [norm_nonneg (w - c)]
        have hng := hnorm_ginv w hw
        have hsq : ‖gInv w - c‖ ^ 2 = h_inv (‖w - c‖ ^ 2) := by rw [hng, Real.sq_sqrt hpos.le]
        have hsm : gInv w - c = (Real.sqrt (h_inv (‖w - c‖ ^ 2)) / ‖w - c‖) • (w - c) := by simp [gInv]
        calc gFun (gInv w)
            = c + (Real.sqrt (h (‖gInv w - c‖ ^ 2)) / ‖gInv w - c‖) • (gInv w - c) := rfl
          _ = c + (‖w - c‖ / Real.sqrt (h_inv (‖w - c‖ ^ 2))) •
                ((Real.sqrt (h_inv (‖w - c‖ ^ 2)) / ‖w - c‖) • (w - c)) := by
              rw [hsq, hh_inv_right, Real.sqrt_sq hn.le, hng, hsm]
          _ = w := by
              rw [smul_smul, div_mul_div_cancel₀ (Real.sqrt_ne_zero'.mpr hpos),
                div_self hn.ne', one_smul, add_sub_cancel]
      open_source := isOpen_compl_singleton
      open_target := htgt_open
      continuousOn_toFun := hgFun_smooth.continuousOn
      continuousOn_invFun := hgInv_smooth.continuousOn }
  refine ⟨g, rfl, hgFun_smooth, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have hv_ne : v ≠ c := by intro heq; subst heq; simp at hv; linarith
    have hn : 0 < ‖v - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv_ne)
    have hB_le : B ≤ ‖v - c‖ ^ 2 := by dsimp [B]; nlinarith
    change gFun v = v
    simp only [gFun, hh_id _ hB_le, Real.sqrt_sq hn.le, div_self hn.ne', one_smul, add_sub_cancel]
  · intro v hv
    have hv_ne : v ≠ c := by intro heq; subst heq; simp at hv; linarith
    change ρ < ‖gFun v - c‖
    rw [hnorm_g v hv_ne]
    have hsq : A ≤ ‖v - c‖ ^ 2 := by dsimp [A]; nlinarith
    have hlt : ρ ^ 2 < h (‖v - c‖ ^ 2) := lt_of_lt_of_le hh_at_A (hh_strictMono.monotone hsq)
    calc ρ = Real.sqrt (ρ ^ 2) := (Real.sqrt_sq hρ_pos.le).symm
      _ < Real.sqrt (h (‖v - c‖ ^ 2)) := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  · intro v hv_ne hv_lt
    change ‖gFun v - c‖ < R
    rw [hnorm_g v hv_ne]
    have hsq : ‖v - c‖ ^ 2 < B := by dsimp [B]; nlinarith [norm_nonneg (v - c)]
    have hlt : h (‖v - c‖ ^ 2) < B := by have := hh_strictMono hsq; rwa [hh_id B le_rfl] at this
    calc Real.sqrt (h (‖v - c‖ ^ 2)) < Real.sqrt B :=
          Real.sqrt_lt_sqrt (hh_pos _ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hv_ne)))).le hlt
      _ = R := Real.sqrt_sq hR_pos.le
  · intro v hv_ne hgc
    have hn := hnorm_g v hv_ne
    have hgc' : gFun v = c := hgc
    rw [hgc', sub_self, norm_zero] at hn
    linarith [Real.sqrt_pos.mpr (hh_pos _ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hv_ne))))]

/-- In a `T2Space`, any finite list of pairwise-disjoint compact sets has pairwise-disjoint
open neighborhoods. -/
private theorem exists_pairwise_disjoint_open_nhds_of_compact
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] :
    ∀ (l : List (Set Y)),
      (∀ K ∈ l, IsCompact K) →
      l.Pairwise Disjoint →
      ∃ U : Fin l.length → Set Y,
        (∀ i, IsOpen (U i)) ∧
        (∀ i, l[i] ⊆ U i) ∧
        Pairwise (fun i j ↦ Disjoint (U i) (U j))
  | [], _, _ => ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i⟩
  | K :: rest, hcomp, hpw => by
      obtain ⟨hdisj_K, hpw_rest⟩ := List.pairwise_cons.mp hpw
      have hK_comp : IsCompact K := hcomp K List.mem_cons_self
      have hrest_comp : ∀ L ∈ rest, IsCompact L := fun L hL ↦ hcomp L (List.mem_cons_of_mem _ hL)
      obtain ⟨U_rest, hU_open, hU_sub, hU_pw⟩ :=
        exists_pairwise_disjoint_open_nhds_of_compact rest hrest_comp hpw_rest
      have hpair : ∀ i : Fin rest.length, ∃ V₁ V₂ : Set Y,
          IsOpen V₁ ∧ IsOpen V₂ ∧ K ⊆ V₁ ∧ rest[i] ⊆ V₂ ∧ Disjoint V₁ V₂ := fun i ↦
        SeparatedNhds.of_isCompact_isCompact hK_comp (hrest_comp rest[i] (List.getElem_mem i.isLt))
          (hdisj_K rest[i] (List.getElem_mem i.isLt))
      choose V₁ V₂ hV₁_open hV₂_open hKV₁ hLV₂ hV_disj using hpair
      let U₀ : Set Y := ⋂ i : Fin rest.length, V₁ i
      let U : Fin (rest.length + 1) → Set Y := Fin.cons U₀ (fun i ↦ U_rest i ∩ V₂ i)
      refine ⟨U, ?_, ?_, ?_⟩
      · intro i; refine Fin.cases ?_ ?_ i
        · exact isOpen_iInter_of_finite hV₁_open
        · intro j; exact (hU_open j).inter (hV₂_open j)
      · intro i; refine Fin.cases ?_ ?_ i
        · exact subset_iInter hKV₁
        · intro j; exact subset_inter (hU_sub j) (hLV₂ j)
      · intro i j
        refine Fin.cases ?_ ?_ i
        · refine Fin.cases ?_ ?_ j
          · intro hij; exact (hij rfl).elim
          · intro j' _
            exact (hV_disj j').mono (iInter_subset _ j') inter_subset_right
        · intro i'
          refine Fin.cases ?_ ?_ j
          · intro _
            exact (hV_disj i').symm.mono inter_subset_right (iInter_subset _ i')
          · intro j' hij
            have hne : i' ≠ j' := fun heq ↦ hij (congrArg Fin.succ heq)
            exact (hU_pw hne).mono inter_subset_left inter_subset_left

/-- Excise a finite set of interior points `F : Finset Y` from a compact smooth subsurface `S`
while preserving `twiceEulerDefect`. -/
private theorem exists_subsurface_excising_interior_finset
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace Plane Y] [IsManifold IP ∞ Y]
    (S : CompactSmoothSubsurface Y ∞) :
    ∀ (F : Finset Y),
      (∀ p ∈ F, p ∈ S.carrier \ S.ambientBoundary) →
      ∃ S₁ : CompactSmoothSubsurface Y ∞,
        S₁.carrier ⊆ S.carrier \ (F : Set Y) ∧
        S.twiceEulerDefect = S₁.twiceEulerDefect := by
  classical
  intro F
  induction F using Finset.induction_on generalizing S with
  | empty =>
    intro _
    exact ⟨S, by simp, rfl⟩
  | @insert a s ha ih =>
    intro hmem
    have ha_int : a ∈ S.carrier \ S.ambientBoundary := hmem a (Finset.mem_insert_self a s)
    obtain ⟨S₁, hS₁_sub, hS₁_av, hS₁_def⟩ :=
      exists_subsurface_excising_interior_point S a ha_int s ha
    have hs_int : ∀ p ∈ s, p ∈ S₁.carrier \ S₁.ambientBoundary :=
      fun p hp ↦ hS₁_av p hp (hmem p (Finset.mem_insert_of_mem hp))
    obtain ⟨S₂, hS₂_sub, hS₂_def⟩ := ih S₁ hs_int
    refine ⟨S₂, ?_, hS₁_def.trans hS₂_def⟩
    intro x hx
    have h2 := hS₂_sub hx
    have h1 := hS₁_sub h2.1
    refine ⟨h1.1, ?_⟩
    simp only [Finset.coe_insert, mem_insert_iff, not_or]
    exact ⟨h1.2, h2.2⟩

/-- **Batch interior closed-ball excision (any `0 < ρ < R`)**:
Given a compact smooth subsurface `S : CompactSmoothSubsurface Y ∞`, a finite family of smooth
ambient charts `e : Fin m → OpenPartialHomeomorph Y E2`, and a pairwise-disjoint list of
strictly interior closed balls `balls : List (Fin m × E2 × ℝ)` with `0 < b.2.2`,
`closedBall b.2.1 b.2.2 ⊆ (e b.1).target`, and
`(e b.1).symm '' closedBall b.2.1 b.2.2 ⊆ S.carrier \ S.ambientBoundary`,
there exists `S' : CompactSmoothSubsurface Y ∞` avoiding all those closed balls with
`S'.carrier ⊆ S.carrier` and `S'.twiceEulerDefect = S.twiceEulerDefect`. -/
public theorem exists_subsurface_excising_interior_closedBalls_list
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace Plane Y] [IsManifold IP ∞ Y]
    (S : CompactSmoothSubsurface Y ∞)
    {m : ℕ} (e : Fin m → OpenPartialHomeomorph Y E2)
    (he_smooth : ∀ j, ContMDiffOn IP 𝓘(ℝ, E2) ∞ (e j) (e j).source)
    (he_symm_smooth : ∀ j, ContMDiffOn 𝓘(ℝ, E2) IP ∞ (e j).symm (e j).target)
    (balls : List (Fin m × E2 × ℝ))
    (hpos : ∀ b ∈ balls, 0 < b.2.2)
    (htgt : ∀ b ∈ balls, Metric.closedBall b.2.1 b.2.2 ⊆ (e b.1).target)
    (hint : ∀ b ∈ balls, (e b.1).symm '' Metric.closedBall b.2.1 b.2.2 ⊆
      S.carrier \ S.ambientBoundary)
    (hpw : balls.Pairwise (fun a b ↦
      Disjoint ((e a.1).symm '' Metric.closedBall a.2.1 a.2.2)
               ((e b.1).symm '' Metric.closedBall b.2.1 b.2.2))) :
    ∃ S' : CompactSmoothSubsurface Y ∞,
      S'.carrier ⊆ S.carrier ∧
      (∀ b ∈ balls, Disjoint S'.carrier ((e b.1).symm '' Metric.closedBall b.2.1 b.2.2)) ∧
      S'.twiceEulerDefect = S.twiceEulerDefect := by
  classical
  let N := balls.length
  let j_fn (i : Fin N) : Fin m := balls[i].1
  let c_fn (i : Fin N) : E2 := balls[i].2.1
  let ρ_fn (i : Fin N) : ℝ := balls[i].2.2
  let B_fn (i : Fin N) : Set Y := (e (j_fn i)).symm '' Metric.closedBall (c_fn i) (ρ_fn i)
  have hρ_pos : ∀ i : Fin N, 0 < ρ_fn i := fun i ↦ hpos _ (List.getElem_mem i.isLt)
  have hB_tgt : ∀ i : Fin N, Metric.closedBall (c_fn i) (ρ_fn i) ⊆ (e (j_fn i)).target :=
    fun i ↦ htgt _ (List.getElem_mem i.isLt)
  have hB_int : ∀ i : Fin N, B_fn i ⊆ S.carrier \ S.ambientBoundary :=
    fun i ↦ hint _ (List.getElem_mem i.isLt)
  let K_list : List (Set Y) := balls.map (fun b ↦ (e b.1).symm '' Metric.closedBall b.2.1 b.2.2)
  have hK_comp : ∀ K ∈ K_list, IsCompact K := by
    intro K hK
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hK
    exact (isCompact_closedBall b.2.1 b.2.2).image_of_continuousOn
      ((e b.1).continuousOn_symm.mono (htgt b hb))
  have hK_pw : K_list.Pairwise Disjoint := hpw.map _ (fun _ _ h ↦ h)
  obtain ⟨U_raw, hU_open, hU_sub, hU_pw⟩ :=
    exists_pairwise_disjoint_open_nhds_of_compact K_list hK_comp hK_pw
  have hK_len : K_list.length = N := List.length_map _
  let U_fn (i : Fin N) : Set Y := U_raw (i.cast hK_len.symm) ∩ (S.carrier \ S.ambientBoundary)
  have hU_fn_open : ∀ i, IsOpen (U_fn i) := fun i ↦
    (hU_open _).inter (isOpen_carrier_sdiff_ambientBoundary S)
  have hB_sub_U : ∀ i, B_fn i ⊆ U_fn i := fun i ↦ by
    refine subset_inter ?_ (hB_int i)
    have hget : K_list[(i.cast hK_len.symm).val] = B_fn i := by simp [K_list, B_fn, j_fn, c_fn, ρ_fn]
    rw [← hget]
    exact hU_sub (i.cast hK_len.symm)
  have hU_fn_pw : Pairwise (fun i₁ i₂ : Fin N ↦ Disjoint (U_fn i₁) (U_fn i₂)) := fun i₁ i₂ hne ↦
    (hU_pw (by simpa [Fin.ext_iff] using hne)).mono inter_subset_left inter_subset_left
  have hR_ex : ∀ i : Fin N, ∃ R : ℝ, ρ_fn i < R ∧
      Metric.ball (c_fn i) R ⊆ (e (j_fn i)).target ∧
      (e (j_fn i)).symm '' Metric.ball (c_fn i) R ⊆ U_fn i := by
    intro i
    let O : Set E2 := (e (j_fn i)).target ∩ (e (j_fn i)).symm ⁻¹' U_fn i
    have hO_open : IsOpen O :=
      (e (j_fn i)).continuousOn_symm.isOpen_inter_preimage (e (j_fn i)).open_target (hU_fn_open i)
    have hcb_O : Metric.closedBall (c_fn i) (ρ_fn i) ⊆ O := fun v hv ↦
      ⟨hB_tgt i hv, hB_sub_U i ⟨v, hv, rfl⟩⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
      (isCompact_closedBall (c_fn i) (ρ_fn i)).exists_thickening_subset_open hO_open hcb_O
    have hball_thick : ∀ v ∈ Metric.ball (c_fn i) (ρ_fn i + δ / 2),
        v ∈ Metric.thickening δ (Metric.closedBall (c_fn i) (ρ_fn i)) := by
      intro v hv
      rw [Metric.mem_thickening_iff]
      by_cases hle : dist v (c_fn i) ≤ ρ_fn i
      · exact ⟨v, Metric.mem_closedBall.mpr hle, by simpa using hδ_pos⟩
      · push Not at hle
        have hne : v ≠ c_fn i := fun h ↦ by subst h; simp at hle; linarith [hρ_pos i]
        have hd_pos : 0 < ‖v - c_fn i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        let w : E2 := c_fn i + (ρ_fn i / ‖v - c_fn i‖) • (v - c_fn i)
        refine ⟨w, ?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_eq_norm]
          simp only [w, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (div_nonneg (hρ_pos i).le hd_pos.le),
            div_mul_cancel₀ _ hd_pos.ne']
          exact le_rfl
        · rw [dist_eq_norm]
          have hsub : v - w = (1 - ρ_fn i / ‖v - c_fn i‖) • (v - c_fn i) := by
            dsimp [w]; rw [sub_smul, one_smul]; abel
          have h1ge : 0 ≤ 1 - ρ_fn i / ‖v - c_fn i‖ := by
            rw [sub_nonneg, div_le_one hd_pos]; rw [dist_eq_norm] at hle; exact hle.le
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg h1ge, sub_mul, one_mul,
            div_mul_cancel₀ _ hd_pos.ne']
          have hlt : ‖v - c_fn i‖ < ρ_fn i + δ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hv
          linarith
    exact ⟨ρ_fn i + δ / 2, by linarith,
      fun v hv ↦ (hδ_sub (hball_thick v hv)).1,
      fun _ ⟨v, hv, hve⟩ ↦ hve ▸ (hδ_sub (hball_thick v hv)).2⟩
  choose R_fn hR_gt hR_tgt hR_sub_U using hR_ex
  let p_fn (i : Fin N) : Y := (e (j_fn i)).symm (c_fn i)
  let F_pts : Finset Y := Finset.univ.image p_fn
  have hF_int : ∀ p ∈ F_pts, p ∈ S.carrier \ S.ambientBoundary := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact hB_int i ⟨c_fn i, Metric.mem_closedBall_self (hρ_pos i).le, rfl⟩
  obtain ⟨S₁, hS₁_sub, hS₁_def⟩ := exists_subsurface_excising_interior_finset S F_pts hF_int
  have hg_ex : ∀ i : Fin N,
      ∃ (r₀ R_in : ℝ) (g : OpenPartialHomeomorph E2 E2),
        0 < r₀ ∧ r₀ < ρ_fn i ∧ ρ_fn i < R_in ∧ R_in < R_fn i ∧
        (∀ y ∈ S₁.carrier, y ∈ (e (j_fn i)).source → r₀ ≤ ‖e (j_fn i) y - c_fn i‖) ∧
        g.source = {c_fn i}ᶜ ∧ ContDiffOn ℝ ∞ g g.source ∧
        (∀ v : E2, R_in ≤ ‖v - c_fn i‖ → g v = v) ∧
        (∀ v : E2, r₀ ≤ ‖v - c_fn i‖ → ρ_fn i < ‖g v - c_fn i‖) ∧
        (∀ v : E2, v ≠ c_fn i → ‖v - c_fn i‖ < R_in → ‖g v - c_fn i‖ < R_in) ∧
        (∀ v : E2, v ≠ c_fn i → g v ≠ c_fn i) := by
    intro i
    have hp_not : p_fn i ∉ S₁.carrier := fun hm ↦
      (hS₁_sub hm).2 (Finset.mem_coe.mpr (Finset.mem_image_of_mem p_fn (Finset.mem_univ i)))
    have hc_tgt : c_fn i ∈ (e (j_fn i)).target := hB_tgt i (Metric.mem_closedBall_self (hρ_pos i).le)
    have hnhd : ∀ᶠ v in 𝓝 (c_fn i), v ∈ Metric.ball (c_fn i) (R_fn i) ∧ (e (j_fn i)).symm v ∉ S₁.carrier := by
      have hcont : ContinuousAt (e (j_fn i)).symm (c_fn i) :=
        (e (j_fn i)).continuousOn_symm.continuousAt ((e (j_fn i)).open_target.mem_nhds hc_tgt)
      exact Filter.inter_mem (Metric.ball_mem_nhds (c_fn i) ((hρ_pos i).trans (hR_gt i)))
        (hcont.preimage_mem_nhds (S₁.isCompact_carrier.isClosed.isOpen_compl.mem_nhds hp_not))
    obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.eventually_nhds_iff.mp hnhd
    let r₀ : ℝ := min (ρ_fn i / 2) (δ₀ / 2)
    have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity [hρ_pos i]
    have hr₀_lt : r₀ < ρ_fn i := (min_le_left _ _).trans_lt (by linarith [hρ_pos i])
    let R_in : ℝ := (ρ_fn i + R_fn i) / 2
    have hRin_gt : ρ_fn i < R_in := by dsimp [R_in]; linarith [hR_gt i]
    have hRin_lt : R_in < R_fn i := by dsimp [R_in]; linarith [hR_gt i]
    obtain ⟨g, h1, h2, h3, h4, h5, h6⟩ :=
      exists_radial_expansion_openPartialHomeomorph_any_lt (c_fn i) hr₀_pos hr₀_lt hRin_gt
    refine ⟨r₀, R_in, g, hr₀_pos, hr₀_lt, hRin_gt, hRin_lt, ?_, h1, h2, h3, h4, h5, h6⟩
    intro y hyS₁ hysrc
    by_contra hlt; push Not at hlt
    have hdist : dist (e (j_fn i) y) (c_fn i) < δ₀ := by
      rw [dist_eq_norm]; exact hlt.trans_le ((min_le_right _ _).trans (by linarith))
    have hnot := (hδ₀_sub hdist).2
    rw [(e (j_fn i)).left_inv hysrc] at hnot
    exact hnot hyS₁
  choose r₀_fn R_in_fn g_fn hr₀_pos hr₀_lt hRin_gt hRin_lt hS₁_ge hg_src hg_smooth hg_id hg_push
    hg_ball hg_ne using hg_ex
  let W_in (i : Fin N) : Set Y := (e (j_fn i)).symm '' (Metric.ball (c_fn i) (R_fn i) \ {c_fn i})
  let U_out : Set Y := (⋃ i : Fin N, (e (j_fn i)).symm '' Metric.closedBall (c_fn i) (R_in_fn i))ᶜ
  let V_open : Set Y := (F_pts : Set Y)ᶜ
  have hV_open : IsOpen V_open := F_pts.finite_toSet.isClosed.isOpen_compl
  have hWin_open : ∀ i, IsOpen (W_in i) := fun i ↦ by
    have heq : W_in i = (e (j_fn i)).source ∩ (e (j_fn i)) ⁻¹' (Metric.ball (c_fn i) (R_fn i) \ {c_fn i}) := by
      ext y; constructor
      · rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩
        exact ⟨(e (j_fn i)).map_target (hR_tgt i hv1), by
          change (e (j_fn i)) ((e (j_fn i)).symm v) ∈ Metric.ball (c_fn i) (R_fn i) \ {c_fn i}
          rw [(e (j_fn i)).right_inv (hR_tgt i hv1)]; exact ⟨hv1, hv2⟩⟩
      · rintro ⟨hy1, hy2⟩; exact ⟨e (j_fn i) y, hy2, (e (j_fn i)).left_inv hy1⟩
    rw [heq]
    exact (e (j_fn i)).continuousOn.isOpen_inter_preimage (e (j_fn i)).open_source
      (Metric.isOpen_ball.sdiff isClosed_singleton)
  have hWin_sub_U : ∀ i, W_in i ⊆ U_fn i := fun i _ ⟨v, ⟨hv1, _⟩, hve⟩ ↦
    hve ▸ hR_sub_U i ⟨v, hv1, rfl⟩
  have hWin_pw : Pairwise (fun i₁ i₂ : Fin N ↦ Disjoint (W_in i₁) (W_in i₂)) := fun i₁ i₂ hne ↦
    (hU_fn_pw hne).mono (hWin_sub_U i₁) (hWin_sub_U i₂)
  have hUout_open : IsOpen U_out :=
    (isClosed_iUnion_of_finite fun i ↦
      ((isCompact_closedBall (c_fn i) (R_in_fn i)).image_of_continuousOn
        ((e (j_fn i)).continuousOn_symm.mono
          ((Metric.closedBall_subset_ball (hRin_lt i)).trans (hR_tgt i)))).isClosed).isOpen_compl
  have hWin_sub_V : ∀ i, W_in i ⊆ V_open := by
    rintro i _ ⟨v, ⟨hv1, hvne⟩, rfl⟩ hmem
    obtain ⟨i', _, heq⟩ := Finset.mem_image.mp hmem
    by_cases hii' : i = i'
    · subst hii'
      exact hvne (by
        have := congrArg (e (j_fn i)) heq.symm
        rwa [(e (j_fn i)).right_inv (hR_tgt i hv1),
          (e (j_fn i)).right_inv (hB_tgt i (Metric.mem_closedBall_self (hρ_pos i).le))] at this)
    · have h1 : (e (j_fn i)).symm v ∈ U_fn i := hR_sub_U i ⟨v, hv1, rfl⟩
      have h2 : (e (j_fn i)).symm v ∈ U_fn i' :=
        heq ▸ hB_sub_U i' ⟨c_fn i', Metric.mem_closedBall_self (hρ_pos i').le, rfl⟩
      exact Set.disjoint_left.mp (hU_fn_pw hii') h1 h2
  have hcov : V_open = (⋃ i : Fin N, W_in i) ∪ U_out := by
    ext y; constructor
    · intro hyV
      by_cases hm : y ∈ ⋃ i : Fin N, (e (j_fn i)).symm '' Metric.closedBall (c_fn i) (R_in_fn i)
      · obtain ⟨i, v, hv, rfl⟩ := mem_iUnion.mp hm
        have hvb : v ∈ Metric.ball (c_fn i) (R_fn i) := Metric.closedBall_subset_ball (hRin_lt i) hv
        refine Or.inl (mem_iUnion.mpr ⟨i, v, ⟨hvb, fun heq ↦ hyV ?_⟩, rfl⟩)
        rw [show v = c_fn i from heq]
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem p_fn (Finset.mem_univ i))
      · exact Or.inr hm
    · rintro (hi | ho)
      · obtain ⟨i, hyi⟩ := mem_iUnion.mp hi; exact hWin_sub_V i hyi
      · intro hmem
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
        exact ho (mem_iUnion.mpr ⟨i, c_fn i, Metric.mem_closedBall_self ((hρ_pos i).trans (hRin_gt i)).le, rfl⟩)
  let Φ : Y → Y := fun y ↦
    if h : ∃ i : Fin N, y ∈ W_in i then
      let i := h.choose
      (e (j_fn i)).symm (g_fn i (e (j_fn i) y))
    else y
  have hΦ_in : ∀ i, ∀ y ∈ W_in i, Φ y = (e (j_fn i)).symm (g_fn i (e (j_fn i) y)) := by
    intro i y hy
    have hex : ∃ i' : Fin N, y ∈ W_in i' := ⟨i, hy⟩
    simp only [Φ, dite_eq_left hex]
    have heq_i : hex.choose = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hWin_pw hne) hex.choose_spec hy
    rw [heq_i]
  have hΦ_out : ∀ y ∈ U_out, Φ y = y := by
    intro y hy
    by_cases hex : ∃ i : Fin N, y ∈ W_in i
    · obtain ⟨i, hyi⟩ := hex
      rw [hΦ_in i y hyi]
      obtain ⟨v, ⟨hvb, _⟩, rfl⟩ := hyi
      have hge : R_in_fn i ≤ ‖v - c_fn i‖ := by
        by_contra hlt; push Not at hlt
        exact hy (mem_iUnion.mpr ⟨i, v, Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hlt.le), rfl⟩)
      rw [(e (j_fn i)).right_inv (hR_tgt i hvb), hg_id i v hge]
    · simp [Φ, hex]
  have hΦ_maps : ∀ i, ∀ y ∈ W_in i, g_fn i (e (j_fn i) y) ∈ Metric.ball (c_fn i) (R_fn i) \ {c_fn i} := by
    rintro i _ ⟨v, ⟨hvb, hvne⟩, rfl⟩
    rw [(e (j_fn i)).right_inv (hR_tgt i hvb)]
    refine ⟨?_, hg_ne i v hvne⟩
    by_cases hRle : R_in_fn i ≤ ‖v - c_fn i‖
    · rwa [hg_id i v hRle]
    · push Not at hRle
      exact Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact (hg_ball i v hvne hRle).trans (hRin_lt i))
  have hΦ_smooth : ContMDiffOn IP IP ∞ Φ V_open := by
    intro y hy
    rw [hcov] at hy
    rcases hy with hin | hout
    · obtain ⟨i, hyi⟩ := mem_iUnion.mp hin
      have hhe : Φ =ᶠ[𝓝 y] fun z ↦ (e (j_fn i)).symm (g_fn i (e (j_fn i) z)) := by
        filter_upwards [(hWin_open i).mem_nhds hyi] with z hz; exact hΦ_in i z hz
      obtain ⟨v, ⟨hvb, hvne⟩, rfl⟩ := hyi
      have hsrc := (e (j_fn i)).map_target (hR_tgt i hvb)
      have hge := (e (j_fn i)).right_inv (hR_tgt i hvb)
      have hgv_tgt := hR_tgt i (hΦ_maps i _ ⟨v, ⟨hvb, hvne⟩, rfl⟩).1
      have h1 := (he_smooth (j_fn i)).contMDiffAt ((e (j_fn i)).open_source.mem_nhds hsrc)
      have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (g_fn i) (e (j_fn i) ((e (j_fn i)).symm v)) :=
        ((hg_smooth i).contDiffAt ((g_fn i).open_source.mem_nhds (by rw [hg_src i, hge]; exact hvne))).contMDiffAt
      have h3 := (he_symm_smooth (j_fn i)).contMDiffAt ((e (j_fn i)).open_target.mem_nhds hgv_tgt)
      have h21 : ContMDiffAt IP 𝓘(ℝ, E2) ∞ (fun z ↦ g_fn i (e (j_fn i) z)) ((e (j_fn i)).symm v) :=
        h2.comp ((e (j_fn i)).symm v) h1
      have h321 : ContMDiffAt IP IP ∞ (fun z ↦ (e (j_fn i)).symm (g_fn i (e (j_fn i) z))) ((e (j_fn i)).symm v) :=
        h3.comp ((e (j_fn i)).symm v) h21
      exact (h321.congr_of_eventuallyEq hhe).contMDiffWithinAt
    · have hhe : Φ =ᶠ[𝓝 y] id := by
        filter_upwards [hUout_open.mem_nhds hout] with z hz; exact hΦ_out z hz
      exact (contMDiffAt_id.congr_of_eventuallyEq hhe).contMDiffWithinAt
  have hΦ_inj : InjOn Φ V_open := by
    intro y₁ hy₁ y₂ hy₂ hxy
    have h_in : ∀ i, ∀ y ∈ W_in i, Φ y ∈ W_in i := fun i y hy ↦
      ⟨g_fn i (e (j_fn i) y), hΦ_maps i y hy, (hΦ_in i y hy).symm⟩
    by_cases h1 : ∃ i₁, y₁ ∈ W_in i₁
    · obtain ⟨i₁, hy₁i⟩ := h1
      by_cases h2 : ∃ i₂, y₂ ∈ W_in i₂
      · obtain ⟨i₂, hy₂i⟩ := h2
        have hi_eq : i₁ = i₂ := by
          by_contra hne
          exact Set.disjoint_left.mp (hWin_pw hne) (h_in i₁ y₁ hy₁i) (hxy ▸ h_in i₂ y₂ hy₂i)
        subst hi_eq
        rw [hΦ_in i₁ y₁ hy₁i, hΦ_in i₁ y₂ hy₂i] at hxy
        obtain ⟨v₁, ⟨hv₁b, hv₁ne⟩, rfl⟩ := hy₁i
        obtain ⟨v₂, ⟨hv₂b, hv₂ne⟩, rfl⟩ := hy₂i
        rw [(e (j_fn i₁)).right_inv (hR_tgt i₁ hv₁b), (e (j_fn i₁)).right_inv (hR_tgt i₁ hv₂b)] at hxy
        have hgv₁ : g_fn i₁ v₁ ∈ (e (j_fn i₁)).target := by
          have hm := hΦ_maps i₁ _ ⟨v₁, ⟨hv₁b, hv₁ne⟩, rfl⟩
          rw [(e (j_fn i₁)).right_inv (hR_tgt i₁ hv₁b)] at hm; exact hR_tgt i₁ hm.1
        have hgv₂ : g_fn i₁ v₂ ∈ (e (j_fn i₁)).target := by
          have hm := hΦ_maps i₁ _ ⟨v₂, ⟨hv₂b, hv₂ne⟩, rfl⟩
          rw [(e (j_fn i₁)).right_inv (hR_tgt i₁ hv₂b)] at hm; exact hR_tgt i₁ hm.1
        have hg_eq : g_fn i₁ v₁ = g_fn i₁ v₂ := by
          have := congrArg (e (j_fn i₁)) hxy
          rwa [(e (j_fn i₁)).right_inv hgv₁, (e (j_fn i₁)).right_inv hgv₂] at this
        have hv_eq := (g_fn i₁).injOn (by rw [hg_src i₁]; exact hv₁ne)
          (by rw [hg_src i₁]; exact hv₂ne) hg_eq
        rw [hv_eq]
      · have h2out : y₂ ∈ U_out := (hcov ▸ hy₂).resolve_left (fun hm ↦ h2 (mem_iUnion.mp hm))
        rw [hΦ_out y₂ h2out] at hxy
        exact (h2 ⟨i₁, hxy ▸ h_in i₁ y₁ hy₁i⟩).elim
    · have h1out : y₁ ∈ U_out := (hcov ▸ hy₁).resolve_left (fun hm ↦ h1 (mem_iUnion.mp hm))
      rw [hΦ_out y₁ h1out] at hxy
      by_cases h2 : ∃ i₂, y₂ ∈ W_in i₂
      · obtain ⟨i₂, hy₂i⟩ := h2
        exact (h1 ⟨i₂, hxy.symm ▸ h_in i₂ y₂ hy₂i⟩).elim
      · have h2out : y₂ ∈ U_out := (hcov ▸ hy₂).resolve_left (fun hm ↦ h2 (mem_iUnion.mp hm))
        rwa [hΦ_out y₂ h2out] at hxy
  have hΦ_loc : ∀ y ∈ V_open, ∃ e_y : OpenPartialHomeomorph Y Y,
      y ∈ e_y.source ∧ e_y.source ⊆ V_open ∧ EqOn e_y Φ e_y.source := by
    intro y hy
    rw [hcov] at hy
    rcases hy with hin | hout
    · obtain ⟨i, hyi⟩ := mem_iUnion.mp hin
      let e_loc : OpenPartialHomeomorph Y Y :=
        ((e (j_fn i)).restrOpen ((e (j_fn i)).source ∩ (e (j_fn i)) ⁻¹'
            (Metric.ball (c_fn i) (R_fn i) \ {c_fn i}))
          ((e (j_fn i)).continuousOn.isOpen_inter_preimage (e (j_fn i)).open_source
            (Metric.isOpen_ball.sdiff isClosed_singleton))).trans
          ((g_fn i).trans (e (j_fn i)).symm)
      refine ⟨e_loc, ?_, ?_, ?_⟩
      · obtain ⟨v, ⟨hvb, hvne⟩, rfl⟩ := hyi
        have hsrc := (e (j_fn i)).map_target (hR_tgt i hvb)
        have hge := (e (j_fn i)).right_inv (hR_tgt i hvb)
        refine ⟨⟨hsrc, hsrc, ?_⟩, ?_, ?_⟩
        · change e (j_fn i) ((e (j_fn i)).symm v) ∈ Metric.ball (c_fn i) (R_fn i) \ {c_fn i}
          rw [hge]; exact ⟨hvb, hvne⟩
        · change e (j_fn i) ((e (j_fn i)).symm v) ∈ (g_fn i).source; rw [hge, hg_src i]; exact hvne
        · change g_fn i (e (j_fn i) ((e (j_fn i)).symm v)) ∈ (e (j_fn i)).target
          exact hR_tgt i (hΦ_maps i _ ⟨v, ⟨hvb, hvne⟩, rfl⟩).1
      · intro z hz
        exact hWin_sub_V i ⟨e (j_fn i) z, hz.1.2.2, (e (j_fn i)).left_inv hz.1.1⟩
      · intro z hz
        exact (hΦ_in i z ⟨e (j_fn i) z, hz.1.2.2, (e (j_fn i)).left_inv hz.1.1⟩).symm
    · refine ⟨(OpenPartialHomeomorph.refl Y).restrOpen (V_open ∩ U_out)
        (hV_open.inter hUout_open), ⟨trivial, hcov ▸ Or.inr hout, hout⟩,
        fun _ hz ↦ hz.2.1, fun z hz ↦ (hΦ_out z hz.2.2).symm⟩
  have hS₁_sub_V : S₁.carrier ⊆ V_open := fun y hy ↦ (hS₁_sub hy).2
  by_cases hne : S₁.carrier.Nonempty
  · obtain ⟨e_glob, he_src, he_eq, he_glob_smooth⟩ :=
      exists_smooth_openPartialHomeomorph_of_local_diffeo hV_open (hne.mono hS₁_sub_V)
        hΦ_smooth hΦ_inj hΦ_loc
    obtain ⟨S', hS'_car, hS'_def⟩ :=
      exists_subsurface_of_smooth_openPartialHomeomorph e_glob he_glob_smooth S₁
        (he_src.symm ▸ hS₁_sub_V)
    have hEqOn : ∀ y ∈ S₁.carrier, e_glob y = Φ y := fun y hy ↦ he_eq (hS₁_sub_V hy)
    refine ⟨S', ?_, ?_, hS'_def.symm.trans hS₁_def.symm⟩
    · intro z hz
      rw [hS'_car] at hz
      obtain ⟨y, hyS₁, rfl⟩ := hz
      rw [hEqOn y hyS₁]
      by_cases hex : ∃ i : Fin N, y ∈ W_in i
      · obtain ⟨i, hyi⟩ := hex
        rw [hΦ_in i y hyi]
        exact (hR_sub_U i ⟨g_fn i (e (j_fn i) y), (hΦ_maps i y hyi).1, rfl⟩).2.1
      · have hout : y ∈ U_out := (hcov ▸ hS₁_sub_V hyS₁).resolve_left (fun hm ↦ hex (mem_iUnion.mp hm))
        rw [hΦ_out y hout]
        exact (hS₁_sub hyS₁).1
    · intro b hb
      obtain ⟨k, hk_lt, rfl⟩ := List.getElem_of_mem hb
      let i : Fin N := ⟨k, hk_lt⟩
      rw [Set.disjoint_left]
      intro z hzS' hzB
      rw [hS'_car] at hzS'
      obtain ⟨y, hyS₁, rfl⟩ := hzS'
      rw [hEqOn y hyS₁] at hzB
      by_cases hex : ∃ i' : Fin N, y ∈ W_in i'
      · obtain ⟨i', hyi'⟩ := hex
        rw [hΦ_in i' y hyi'] at hzB
        have hi_eq : i' = i := by
          by_contra hne_i
          have h1 : (e (j_fn i')).symm (g_fn i' (e (j_fn i') y)) ∈ U_fn i' :=
            hR_sub_U i' ⟨g_fn i' (e (j_fn i') y), (hΦ_maps i' y hyi').1, rfl⟩
          have h2 : (e (j_fn i')).symm (g_fn i' (e (j_fn i') y)) ∈ U_fn i := hB_sub_U i hzB
          exact Set.disjoint_left.mp (hU_fn_pw hne_i) h1 h2
        subst hi_eq
        obtain ⟨w, hw, hwe⟩ := hzB
        have hgy_in := hΦ_maps i y hyi'
        have hge : g_fn i (e (j_fn i) y) = w := by
          have := congrArg (e (j_fn i)) hwe.symm
          change e (j_fn i) ((e (j_fn i)).symm (g_fn i (e (j_fn i) y))) =
            e (j_fn i) ((e (j_fn i)).symm w) at this
          rwa [(e (j_fn i)).right_inv (hR_tgt i hgy_in.1),
            (e (j_fn i)).right_inv (hB_tgt i hw)] at this
        have hsrc : y ∈ (e (j_fn i)).source := by
          obtain ⟨v, ⟨hvb, _⟩, rfl⟩ := hyi'; exact (e (j_fn i)).map_target (hR_tgt i hvb)
        have hgt := hg_push i (e (j_fn i) y) (hS₁_ge i y hyS₁ hsrc)
        have hle : ‖w - c_fn i‖ ≤ ρ_fn i := by
          simpa [c_fn, ρ_fn, i, Metric.mem_closedBall, dist_eq_norm] using hw
        rw [hge] at hgt; linarith
      · have hout : y ∈ U_out := (hcov ▸ hS₁_sub_V hyS₁).resolve_left (fun hm ↦ hex (mem_iUnion.mp hm))
        rw [hΦ_out y hout] at hzB
        obtain ⟨w, hw, rfl⟩ := hzB
        exact hout (mem_iUnion.mpr ⟨i, w, Metric.closedBall_subset_closedBall (hRin_gt i).le hw, rfl⟩)
  · rw [not_nonempty_iff_eq_empty] at hne
    refine ⟨S₁, by rw [hne]; exact empty_subset _,
      fun b _ ↦ by rw [hne]; exact empty_disjoint _, hS₁_def.symm⟩

end InteriorAnyLt

/-! ## Section 3: Multi-Chart Merging & General Tiny-Closed-Ball Subsurface Excision -/

section MultiChartExcision

/-- **Multi-chart merging with weighted potential `∑ L ^ j * R`**:
Given `m` smooth ambient charts `e : Fin m → OpenPartialHomeomorph Y E2` and compact subsets
`K : Fin m → Set E2` (`K j ⊆ (e j).target`), there exist `η_merge > 0` and `L ≥ 2` such that
any finite list `balls : List (Fin m × E2 × ℝ)` with `0 ≤ b.2.2`,
`closedBall b.2.1 b.2.2 ⊆ K b.1`, and `(balls.map (fun b ↦ b.2.2)).sum < η_merge`
can be merged into a pairwise-disjoint list `l'` covering the same union in `Y`, with
`∀ b ∈ l', 0 < b.2.2 ∧ (closedBall b.2.1 b.2.2 ∩ K b.1).Nonempty ∧ closedBall b.2.1 b.2.2 ⊆ (e b.1).target`
and `(l'.map (fun b ↦ b.2.2)).sum < L ^ m * η_merge`. -/
public theorem exists_pairwise_disjoint_multiChart_closedBalls_cover
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace Plane Y] [IsManifold IP ∞ Y]
    {m : ℕ} (e : Fin m → OpenPartialHomeomorph Y E2)
    (he_smooth : ∀ j, ContMDiffOn IP 𝓘(ℝ, E2) ∞ (e j) (e j).source)
    (he_symm_smooth : ∀ j, ContMDiffOn 𝓘(ℝ, E2) IP ∞ (e j).symm (e j).target)
    (K : Fin m → Set E2)
    (hK_comp : ∀ j, IsCompact (K j))
    (hK_sub : ∀ j, K j ⊆ (e j).target) :
    ∃ (η_merge L : ℝ), 0 < η_merge ∧ 2 ≤ L ∧
      ∀ (η : ℝ), 0 < η → η ≤ η_merge →
      ∀ (balls : List (Fin m × E2 × ℝ)),
        (∀ b ∈ balls, 0 ≤ b.2.2 ∧ Metric.closedBall b.2.1 b.2.2 ⊆ K b.1) →
        (balls.map (fun b ↦ b.2.2)).sum < η →
        ∃ l' : List (Fin m × E2 × ℝ),
          (∀ b ∈ l', 0 < b.2.2 ∧ (Metric.closedBall b.2.1 b.2.2 ∩ K b.1).Nonempty ∧
            Metric.closedBall b.2.1 b.2.2 ⊆ (e b.1).target) ∧
          l'.Pairwise (fun a b ↦
            Disjoint ((e a.1).symm '' Metric.closedBall a.2.1 a.2.2)
                     ((e b.1).symm '' Metric.closedBall b.2.1 b.2.2)) ∧
          (⋃ b ∈ balls, (e b.1).symm '' Metric.closedBall b.2.1 b.2.2) ⊆
            (⋃ b ∈ l', (e b.1).symm '' Metric.closedBall b.2.1 b.2.2) ∧
          (l'.map (fun b ↦ b.2.2)).sum < L ^ m * η := by
  classical
  have hr_tgt_ex : ∃ r_tgt > 0, ∀ j : Fin m, Metric.cthickening r_tgt (K j) ⊆ (e j).target := by
    have h1 : ∀ j : Fin m, ∃ r > 0, Metric.cthickening r (K j) ⊆ (e j).target := fun j ↦ by
      obtain ⟨δ, hδ, hsub⟩ := (hK_comp j).exists_thickening_subset_open (e j).open_target (hK_sub j)
      exact ⟨δ / 2, half_pos hδ, (Metric.cthickening_subset_thickening' hδ (half_lt_self hδ) _).trans hsub⟩
    choose r_j hr_j hsub_j using h1
    by_cases hm : m = 0
    · subst hm; exact ⟨1, one_pos, fun j ↦ Fin.elim0 j⟩
    · have _ : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
      let r_min : ℝ := (Finset.univ.image r_j).min' (Finset.univ_nonempty.image _)
      have hr_min_pos : 0 < r_min := by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image r_j) _)
        dsimp [r_min]; rw [← hj]; exact hr_j j
      refine ⟨r_min, hr_min_pos, fun j ↦ ?_⟩
      have hle : r_min ≤ r_j j :=
        Finset.min'_le (Finset.univ.image r_j) (r_j j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      exact (Metric.cthickening_mono hle _).trans (hsub_j j)
  obtain ⟨r_tgt, hr_tgt_pos, hr_tgt_sub⟩ := hr_tgt_ex
  let K_pad (j : Fin m) : Set E2 := Metric.cthickening (r_tgt / 2) (K j)
  have hKpad_comp : ∀ j, IsCompact (K_pad j) := fun j ↦ (hK_comp j).cthickening
  have hKpad_sub : ∀ j, K_pad j ⊆ (e j).target := fun j ↦
    (Metric.cthickening_mono (by linarith) _).trans (hr_tgt_sub j)
  have hpair_lip : ∀ (j₁ j₂ : Fin m),
      ∃ (r_ov L_ov : ℝ), 0 < r_ov ∧ 1 ≤ L_ov ∧
        let dom := K_pad j₂ ∩ (e j₂).symm ⁻¹' ((e j₁).symm '' K_pad j₁)
        Metric.cthickening r_ov dom ⊆ (e j₂).target ∩ (e j₂).symm ⁻¹' (e j₁).source ∧
        ∀ v ∈ dom, ∀ w ∈ Metric.closedBall v r_ov,
          ‖e j₁ ((e j₂).symm w) - e j₁ ((e j₂).symm v)‖ ≤ L_ov * ‖w - v‖ := by
    intro j₁ j₂
    let O : Set E2 := (e j₂).target ∩ (e j₂).symm ⁻¹' (e j₁).source
    have hO_open : IsOpen O :=
      (e j₂).continuousOn_symm.isOpen_inter_preimage (e j₂).open_target (e j₁).open_source
    let dom : Set E2 := K_pad j₂ ∩ (e j₂).symm ⁻¹' ((e j₁).symm '' K_pad j₁)
    have hdom_comp : IsCompact dom := by
      have hcl : IsClosed ((e j₁).symm '' K_pad j₁) :=
        ((hKpad_comp j₁).image_of_continuousOn
          ((e j₁).continuousOn_symm.mono (hKpad_sub j₁))).isClosed
      have hpre_cl : IsClosed (K_pad j₂ ∩ (e j₂).symm ⁻¹' ((e j₁).symm '' K_pad j₁)) :=
        ((e j₂).continuousOn_symm.mono (hKpad_sub j₂)).preimage_isClosed_of_isClosed
          (hKpad_comp j₂).isClosed hcl
      exact (hKpad_comp j₂).of_isClosed_subset hpre_cl inter_subset_left
    have hdom_sub : dom ⊆ O := fun v ⟨hv1, hv2⟩ ↦ by
      refine ⟨hKpad_sub j₂ hv1, ?_⟩
      obtain ⟨u, hu, heq⟩ := hv2
      change (e j₂).symm v ∈ (e j₁).source
      rw [← heq]
      exact (e j₁).map_target (hKpad_sub j₁ hu)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := hdom_comp.exists_thickening_subset_open hO_open hdom_sub
    let r_ov : ℝ := δ / 2
    have hrov_pos : 0 < r_ov := half_pos hδ_pos
    have hct_sub : Metric.cthickening r_ov dom ⊆ O :=
      (Metric.cthickening_subset_thickening' hδ_pos (half_lt_self hδ_pos) _).trans hδ_sub
    let Φ : E2 → E2 := fun v ↦ e j₁ ((e j₂).symm v)
    have hΦ_smooth : ContDiffOn ℝ ∞ Φ O := by
      intro v hv
      have h1 : ContMDiffAt 𝓘(ℝ, E2) IP ∞ (e j₂).symm v :=
        (he_symm_smooth j₂).contMDiffAt ((e j₂).open_target.mem_nhds hv.1)
      have h2 : ContMDiffAt IP 𝓘(ℝ, E2) ∞ (e j₁) ((e j₂).symm v) :=
        (he_smooth j₁).contMDiffAt ((e j₁).open_source.mem_nhds hv.2)
      exact (h2.comp v h1).contDiffAt.contDiffWithinAt
    have hΦ_cont_fd : ContinuousOn (fun v ↦ ‖fderiv ℝ Φ v‖) (Metric.cthickening r_ov dom) := by
      intro v hv
      have hdiff := (hΦ_smooth.contDiffAt (hO_open.mem_nhds (hct_sub hv))).continuousAt_fderiv (by simp)
      exact hdiff.norm.continuousWithinAt
    let L_ov : ℝ := max 1 (sSup ((fun v ↦ ‖fderiv ℝ Φ v‖) '' Metric.cthickening r_ov dom))
    have hL_bdd : BddAbove ((fun v ↦ ‖fderiv ℝ Φ v‖) '' Metric.cthickening r_ov dom) :=
      (hdom_comp.cthickening.image_of_continuousOn hΦ_cont_fd).bddAbove
    refine ⟨r_ov, L_ov, hrov_pos, le_max_left _ _, hct_sub, fun v hv w hw ↦ ?_⟩
    have hcb_sub : Metric.closedBall v r_ov ⊆ Metric.cthickening r_ov dom := fun u hu ↦
      Metric.mem_cthickening_of_dist_le u v r_ov dom hv (Metric.mem_closedBall.mp hu)
    have hdiff_on : ∀ u ∈ Metric.closedBall v r_ov, DifferentiableAt ℝ Φ u := fun u hu ↦
      (hΦ_smooth.contDiffAt (hO_open.mem_nhds (hct_sub (hcb_sub hu)))).differentiableAt (by simp)
    have hnorm_le : ∀ u ∈ Metric.closedBall v r_ov, ‖fderiv ℝ Φ u‖ ≤ L_ov := fun u hu ↦
      (le_csSup hL_bdd ⟨u, hcb_sub hu, rfl⟩).trans (le_max_right _ _)
    simpa [Φ] using (convex_closedBall v r_ov).norm_image_sub_le_of_norm_fderiv_le
      hdiff_on hnorm_le (Metric.mem_closedBall_self hrov_pos.le) hw
  choose r_ov L_ov hr_ov_pos hL_ov_ge1 hct_ov hlip_ov using hpair_lip
  have hUnif : ∃ (r_unif L : ℝ), 0 < r_unif ∧ r_unif ≤ r_tgt / 2 ∧ 2 ≤ L ∧
      ∀ j₁ j₂ : Fin m, r_unif ≤ r_ov j₁ j₂ ∧ 2 * L_ov j₁ j₂ ≤ L := by
    by_cases hm : m = 0
    · subst hm; exact ⟨r_tgt / 2, 2, half_pos hr_tgt_pos, le_rfl, le_rfl, fun j₁ ↦ Fin.elim0 j₁⟩
    · have _ : Nonempty (Fin m × Fin m) := ⟨(⟨0, Nat.pos_of_ne_zero hm⟩, ⟨0, Nat.pos_of_ne_zero hm⟩)⟩
      let S_r := Finset.univ.image (fun p : Fin m × Fin m ↦ r_ov p.1 p.2)
      let S_L := Finset.univ.image (fun p : Fin m × Fin m ↦ L_ov p.1 p.2)
      let r_min : ℝ := min (r_tgt / 2) (S_r.min' (Finset.univ_nonempty.image _))
      let L_max : ℝ := max 2 (2 * S_L.max' (Finset.univ_nonempty.image _))
      have hr_min_pos : 0 < r_min := by
        refine lt_min (half_pos hr_tgt_pos) ?_
        obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (Finset.min'_mem S_r _)
        rw [← hp]; exact hr_ov_pos p.1 p.2
      refine ⟨r_min, L_max, hr_min_pos, min_le_left _ _, le_max_left _ _, fun j₁ j₂ ↦ ⟨?_, ?_⟩⟩
      · exact (min_le_right _ _).trans
          (Finset.min'_le S_r _ (Finset.mem_image_of_mem _ (Finset.mem_univ (j₁, j₂))))
      · have hle := Finset.le_max' S_L _ (Finset.mem_image_of_mem _ (Finset.mem_univ (j₁, j₂)))
        exact (mul_le_mul_of_nonneg_left hle (by norm_num)).trans (le_max_right _ _)
  obtain ⟨r_unif, L, hr_unif_pos, hr_unif_le_tgt, hL_ge2, hUnif_prop⟩ := hUnif
  have hL_ge1 : 1 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  let η_merge : ℝ := r_unif / (4 * L ^ m)
  have hη_pos : 0 < η_merge := by positivity
  refine ⟨η_merge, L, hη_pos, hL_ge2, fun η hη_arg_pos hη_le balls hballs hsum ↦ ?_⟩
  let W_sum (l : List (Fin m × E2 × ℝ)) : ℝ := (l.map (fun b ↦ L ^ (b.1 : ℕ) * b.2.2)).sum
  have hmerge : ∀ (l : List (Fin m × E2 × ℝ)),
      (∀ b ∈ l, 0 < b.2.2 ∧ (Metric.closedBall b.2.1 b.2.2 ∩ K b.1).Nonempty) →
      W_sum l < r_unif / 4 →
      ∃ l' : List (Fin m × E2 × ℝ),
        (∀ b ∈ l', 0 < b.2.2 ∧ (Metric.closedBall b.2.1 b.2.2 ∩ K b.1).Nonempty ∧
          Metric.closedBall b.2.1 b.2.2 ⊆ (e b.1).target) ∧
        l'.Pairwise (fun a b ↦
          Disjoint ((e a.1).symm '' Metric.closedBall a.2.1 a.2.2)
                   ((e b.1).symm '' Metric.closedBall b.2.1 b.2.2)) ∧
        (⋃ b ∈ l, (e b.1).symm '' Metric.closedBall b.2.1 b.2.2) ⊆
          (⋃ b ∈ l', (e b.1).symm '' Metric.closedBall b.2.1 b.2.2) ∧
        W_sum l' ≤ W_sum l := by
    intro l
    induction hlen : l.length using Nat.strong_induction_on generalizing l with
    | ind n ih =>
      intro hl_valid hl_W
      have hl_rad_lt : ∀ b ∈ l, b.2.2 < r_unif / 4 := by
        intro b hb
        have h1 : b.2.2 ≤ L ^ (b.1 : ℕ) * b.2.2 :=
          le_mul_of_one_le_left (hl_valid b hb).1.le (one_le_pow₀ hL_ge1)
        have h2 : L ^ (b.1 : ℕ) * b.2.2 ≤ W_sum l := by
          refine List.single_le_sum (fun x hx ↦ ?_) _ (List.mem_map.mpr ⟨b, hb, rfl⟩)
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
          exact mul_nonneg (pow_nonneg hL_pos.le _) (hl_valid a ha).1.le
        linarith
      have hl_sub_pad : ∀ b ∈ l, Metric.closedBall b.2.1 b.2.2 ⊆ K_pad b.1 := by
        intro b hb v hv
        obtain ⟨z, hzB, hzK⟩ := (hl_valid b hb).2
        have hdist : dist v z ≤ r_tgt / 2 := by
          have h1 := Metric.mem_closedBall.mp hv
          have h2 := Metric.mem_closedBall.mp hzB
          have h3 := hl_rad_lt b hb
          have htri := dist_triangle v b.2.1 z
          rw [dist_comm b.2.1 z] at htri
          linarith
        exact Metric.mem_cthickening_of_dist_le v z (r_tgt / 2) (K b.1) hzK hdist
      by_cases hpw_l : l.Pairwise (fun a b ↦
          Disjoint ((e a.1).symm '' Metric.closedBall a.2.1 a.2.2)
                   ((e b.1).symm '' Metric.closedBall b.2.1 b.2.2))
      · exact ⟨l, fun b hb ↦ ⟨(hl_valid b hb).1, (hl_valid b hb).2,
          (hl_sub_pad b hb).trans (hKpad_sub b.1)⟩, hpw_l, Subset.rfl, le_rfl⟩
      · rw [List.pairwise_iff_getElem] at hpw_l
        push Not at hpw_l
        obtain ⟨i, k, hi, hk, hik, hnotdisj⟩ := hpw_l
        rw [Set.not_disjoint_iff_nonempty_inter] at hnotdisj
        let a := l[i]
        let b := l[k]
        have ha_mem : a ∈ l := List.getElem_mem hi
        have hb_mem : b ∈ l := List.getElem_mem hk
        let b₁ : Fin m × E2 × ℝ := if a.1 ≤ b.1 then a else b
        let b₂ : Fin m × E2 × ℝ := if a.1 ≤ b.1 then b else a
        have hb₁_le : (b₁.1 : ℕ) ≤ (b₂.1 : ℕ) := by
          dsimp [b₁, b₂]; split_ifs with h
          · exact h
          · exact Nat.le_of_not_ge h
        have hb₁_mem : b₁ ∈ l := by dsimp [b₁]; split_ifs <;> assumption
        have hb₂_mem : b₂ ∈ l := by dsimp [b₂]; split_ifs <;> assumption
        have hmeet : (((e b₁.1).symm '' Metric.closedBall b₁.2.1 b₁.2.2) ∩
            ((e b₂.1).symm '' Metric.closedBall b₂.2.1 b₂.2.2)).Nonempty := by
          dsimp [b₁, b₂]; split_ifs
          · exact hnotdisj
          · rwa [inter_comm]
        have hnew_ex : ∃ (c_new : E2) (r_new : ℝ),
            0 < r_new ∧
            (Metric.closedBall c_new r_new ∩ K b₁.1).Nonempty ∧
            ((e b₁.1).symm '' Metric.closedBall b₁.2.1 b₁.2.2) ∪
              ((e b₂.1).symm '' Metric.closedBall b₂.2.1 b₂.2.2) ⊆
              (e b₁.1).symm '' Metric.closedBall c_new r_new ∧
            L ^ (b₁.1 : ℕ) * r_new ≤ L ^ (b₁.1 : ℕ) * b₁.2.2 + L ^ (b₂.1 : ℕ) * b₂.2.2 := by
          by_cases hjeq : b₁.1 = b₂.1
          · obtain ⟨y, ⟨v₁, hv₁, hy₁⟩, ⟨v₂, hv₂, hy₂⟩⟩ := hmeet
            have hv_eq : v₁ = v₂ := by
              have h1 := (e b₁.1).right_inv (hKpad_sub b₁.1 (hl_sub_pad b₁ hb₁_mem hv₁))
              have h2 := (e b₁.1).right_inv (hKpad_sub b₁.1 (hjeq ▸ hl_sub_pad b₂ hb₂_mem hv₂))
              have heq_y : (e b₁.1).symm v₁ = (e b₁.1).symm v₂ := hy₁.trans (by rw [hjeq]; exact hy₂.symm)
              have := congrArg (e b₁.1) heq_y
              rwa [h1, h2] at this
            obtain ⟨c_new, hc_sub⟩ := merge_two_closedBalls (hl_valid b₁ hb₁_mem).1.le
              (hl_valid b₂ hb₂_mem).1.le ⟨v₁, hv₁, hv_eq ▸ hv₂⟩
            refine ⟨c_new, b₁.2.2 + b₂.2.2, add_pos (hl_valid b₁ hb₁_mem).1 (hl_valid b₂ hb₂_mem).1,
              ?_, ?_, ?_⟩
            · obtain ⟨z, hz1, hz2⟩ := (hl_valid b₁ hb₁_mem).2
              exact ⟨z, hc_sub (Or.inl hz1), hz2⟩
            · rintro z (hz1 | hz2)
              · obtain ⟨v, hv, rfl⟩ := hz1; exact ⟨v, hc_sub (Or.inl hv), rfl⟩
              · obtain ⟨v, hv, rfl⟩ := hz2; rw [← hjeq]; exact ⟨v, hc_sub (Or.inr hv), rfl⟩
            · rw [hjeq]; linarith
          · have hlt_j : (b₁.1 : ℕ) + 1 ≤ (b₂.1 : ℕ) :=
              Nat.succ_le_of_lt (lt_of_le_of_ne hb₁_le (fun h ↦ hjeq (Fin.ext h)))
            obtain ⟨y, ⟨v₁, hv₁, hy₁⟩, ⟨v₂, hv₂, hy₂⟩⟩ := hmeet
            have hv₂_dom : v₂ ∈ K_pad b₂.1 ∩ (e b₂.1).symm ⁻¹' ((e b₁.1).symm '' K_pad b₁.1) :=
              ⟨hl_sub_pad b₂ hb₂_mem hv₂, Set.mem_preimage.mpr (by
                rw [hy₂, ← hy₁]
                exact ⟨v₁, hl_sub_pad b₁ hb₁_mem hv₁, rfl⟩)⟩
            have hcb₂_sub_v₂ : Metric.closedBall b₂.2.1 b₂.2.2 ⊆ Metric.closedBall v₂ (r_ov b₁.1 b₂.1) := by
              intro w hw
              rw [Metric.mem_closedBall]
              have h1 := Metric.mem_closedBall.mp hw
              have h2 := Metric.mem_closedBall.mp hv₂
              have h3 := hl_rad_lt b₂ hb₂_mem
              have h4 := (hUnif_prop b₁.1 b₂.1).1
              have htri := dist_triangle w b₂.2.1 v₂
              rw [dist_comm b₂.2.1 v₂] at htri
              linarith
            have himg₂ : (e b₂.1).symm '' Metric.closedBall b₂.2.1 b₂.2.2 ⊆
                (e b₁.1).symm '' Metric.closedBall v₁ (L * b₂.2.2) := by
              rintro _ ⟨w, hw, rfl⟩
              have hw_O : w ∈ (e b₂.1).target ∩ (e b₂.1).symm ⁻¹' (e b₁.1).source :=
                hct_ov b₁.1 b₂.1 (Metric.mem_cthickening_of_dist_le w v₂ (r_ov b₁.1 b₂.1) _
                  hv₂_dom (Metric.mem_closedBall.mp (hcb₂_sub_v₂ hw)))
              have hlip := hlip_ov b₁.1 b₂.1 v₂ hv₂_dom w (hcb₂_sub_v₂ hw)
              have hev₂ : e b₁.1 ((e b₂.1).symm v₂) = v₁ := by
                rw [hy₂, ← hy₁, (e b₁.1).right_inv (hKpad_sub b₁.1 (hl_sub_pad b₁ hb₁_mem hv₁))]
              rw [hev₂] at hlip
              refine ⟨e b₁.1 ((e b₂.1).symm w), ?_, (e b₁.1).left_inv hw_O.2⟩
              rw [Metric.mem_closedBall, dist_eq_norm]
              have hwv : ‖w - v₂‖ ≤ 2 * b₂.2.2 := by
                have h1 := Metric.mem_closedBall.mp hw
                have h2 := Metric.mem_closedBall.mp hv₂
                have htri := dist_triangle w b₂.2.1 v₂
                rw [dist_comm b₂.2.1 v₂] at htri
                rw [← dist_eq_norm]
                linarith
              have hLle := (hUnif_prop b₁.1 b₂.1).2
              calc ‖e b₁.1 ((e b₂.1).symm w) - v₁‖ ≤ L_ov b₁.1 b₂.1 * ‖w - v₂‖ := hlip
                _ ≤ L_ov b₁.1 b₂.1 * (2 * b₂.2.2) :=
                    mul_le_mul_of_nonneg_left hwv (by linarith [hL_ov_ge1 b₁.1 b₂.1])
                _ = (2 * L_ov b₁.1 b₂.1) * b₂.2.2 := by ring
                _ ≤ L * b₂.2.2 := mul_le_mul_of_nonneg_right hLle (hl_valid b₂ hb₂_mem).1.le
            obtain ⟨c_new, hc_sub⟩ := merge_two_closedBalls (hl_valid b₁ hb₁_mem).1.le
              (mul_nonneg hL_pos.le (hl_valid b₂ hb₂_mem).1.le)
              ⟨v₁, hv₁, Metric.mem_closedBall_self (mul_nonneg hL_pos.le (hl_valid b₂ hb₂_mem).1.le)⟩
            refine ⟨c_new, b₁.2.2 + L * b₂.2.2,
              add_pos (hl_valid b₁ hb₁_mem).1 (mul_pos hL_pos (hl_valid b₂ hb₂_mem).1), ?_, ?_, ?_⟩
            · obtain ⟨z, hz1, hz2⟩ := (hl_valid b₁ hb₁_mem).2
              exact ⟨z, hc_sub (Or.inl hz1), hz2⟩
            · rintro z (hz1 | hz2)
              · obtain ⟨v, hv, rfl⟩ := hz1; exact ⟨v, hc_sub (Or.inl hv), rfl⟩
              · obtain ⟨v, hv, rfl⟩ := himg₂ hz2; exact ⟨v, hc_sub (Or.inr hv), rfl⟩
            · have hpow_le : L ^ ((b₁.1 : ℕ) + 1) ≤ L ^ (b₂.1 : ℕ) := pow_le_pow_right₀ hL_ge1 hlt_j
              have hb2_nn : 0 ≤ b₂.2.2 := (hl_valid b₂ hb₂_mem).1.le
              calc L ^ (b₁.1 : ℕ) * (b₁.2.2 + L * b₂.2.2)
                  = L ^ (b₁.1 : ℕ) * b₁.2.2 + L ^ ((b₁.1 : ℕ) + 1) * b₂.2.2 := by rw [pow_succ]; ring
                _ ≤ L ^ (b₁.1 : ℕ) * b₁.2.2 + L ^ (b₂.1 : ℕ) * b₂.2.2 := by gcongr
        obtain ⟨c_new, r_new, hr_new_pos, hnew_K, hnew_cov, hnew_W⟩ := hnew_ex
        have hperm_erase : ∀ (xs : List (Fin m × E2 × ℝ)) (idx : ℕ) (hidx : idx < xs.length),
            xs.Perm (xs[idx] :: xs.eraseIdx idx) := by
          intro xs
          induction xs with
          | nil => intro idx hidx; exact (Nat.not_lt_zero idx hidx).elim
          | cons hd tl ih_xs =>
            intro idx hidx
            cases idx with
            | zero => exact List.Perm.refl _
            | succ idx' =>
              have hidx' : idx' < tl.length := Nat.lt_of_succ_lt_succ hidx
              exact ((ih_xs idx' hidx').cons hd).trans (List.Perm.swap tl[idx'] hd (tl.eraseIdx idx'))
        let l1 := l.eraseIdx k
        have hi_l1 : i < l1.length := by rw [List.length_eraseIdx_of_lt hk]; omega
        let l2 := l1.eraseIdx i
        have hperm1 : l.Perm (b :: l1) := hperm_erase l k hk
        have hget_i : l1[i]'hi_l1 = a := List.getElem_eraseIdx_of_lt hi_l1 hik
        have hperm2 : l1.Perm (a :: l2) := by
          have := hperm_erase l1 i hi_l1
          rwa [hget_i] at this
        have hperm : l.Perm (b₁ :: b₂ :: l2) := by
          have h0 : l.Perm (b :: a :: l2) := hperm1.trans (hperm2.cons b)
          dsimp [b₁, b₂]; split_ifs
          · exact h0.trans (List.Perm.swap a b l2)
          · exact h0
        let l_next : List (Fin m × E2 × ℝ) := (b₁.1, c_new, r_new) :: l2
        have hlen_lt : l_next.length < n := by
          have h1 : l.length = l2.length + 2 := by have := hperm.length_eq; simpa using this
          dsimp [l_next]; omega
        have hl_next_valid : ∀ x ∈ l_next, 0 < x.2.2 ∧ (Metric.closedBall x.2.1 x.2.2 ∩ K x.1).Nonempty := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx2
          · exact ⟨hr_new_pos, hnew_K⟩
          · exact hl_valid x (hperm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx2)))
        have hW_split : W_sum l = L ^ (b₁.1 : ℕ) * b₁.2.2 + L ^ (b₂.1 : ℕ) * b₂.2.2 + W_sum l2 := by
          dsimp [W_sum]
          have := (hperm.map (fun x ↦ L ^ (x.1 : ℕ) * x.2.2)).sum_eq
          simp only [List.map_cons, List.sum_cons] at this
          linarith
        have hW_next_le : W_sum l_next ≤ W_sum l := by
          change L ^ (b₁.1 : ℕ) * r_new + W_sum l2 ≤ W_sum l
          linarith
        obtain ⟨l', hl'_val, hl'_pw, hl'_cov, hl'_W⟩ :=
          ih l_next.length hlen_lt l_next rfl hl_next_valid (hW_next_le.trans_lt hl_W)
        refine ⟨l', hl'_val, hl'_pw, ?_, hl'_W.trans hW_next_le⟩
        intro y hy
        apply hl'_cov
        obtain ⟨x, hxl, hyx⟩ := mem_iUnion₂.mp hy
        have hx_in := hperm.mem_iff.mp hxl
        rcases List.mem_cons.mp hx_in with rfl | hx_rest
        · exact mem_iUnion₂.mpr ⟨(b₁.1, c_new, r_new), List.mem_cons_self, hnew_cov (Or.inl hyx)⟩
        · rcases List.mem_cons.mp hx_rest with rfl | hx2
          · exact mem_iUnion₂.mpr ⟨(b₁.1, c_new, r_new), List.mem_cons_self, hnew_cov (Or.inr hyx)⟩
          · exact mem_iUnion₂.mpr ⟨x, List.mem_cons_of_mem _ hx2, hyx⟩
  let δ_inf : ℝ := (η - (balls.map (fun b ↦ b.2.2)).sum) / (2 * ((balls.length : ℝ) + 1))
  have hδ_inf_pos : 0 < δ_inf := div_pos (by linarith) (by positivity)
  let balls_pos : List (Fin m × E2 × ℝ) := balls.map (fun b ↦ (b.1, b.2.1, b.2.2 + δ_inf))
  have hbp_valid : ∀ b ∈ balls_pos, 0 < b.2.2 ∧ (Metric.closedBall b.2.1 b.2.2 ∩ K b.1).Nonempty := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    refine ⟨add_pos_of_nonneg_of_pos (hballs b hb).1 hδ_inf_pos,
      ⟨b.2.1, Metric.mem_closedBall_self (add_nonneg (hballs b hb).1 hδ_inf_pos.le),
        (hballs b hb).2 (Metric.mem_closedBall_self (hballs b hb).1)⟩⟩
  have hbp_sum : (balls_pos.map (fun b ↦ b.2.2)).sum < η := by
    have hsum_eq : (balls_pos.map (fun b ↦ b.2.2)).sum =
        (balls.map (fun b ↦ b.2.2)).sum + (balls.length : ℝ) * δ_inf := by
      suffices ∀ (d : ℝ) (bs : List (Fin m × E2 × ℝ)),
          ((bs.map (fun b ↦ (b.1, b.2.1, b.2.2 + d))).map (fun b ↦ b.2.2)).sum =
            (bs.map (fun b ↦ b.2.2)).sum + (bs.length : ℝ) * d from this δ_inf balls
      intro d bs
      induction bs with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        rw [ih]; ring
    rw [hsum_eq]
    have h1 : (balls.length : ℝ) * δ_inf < (η - (balls.map (fun b ↦ b.2.2)).sum) / 2 := by
      dsimp [δ_inf]
      have hpos_den : 0 < (balls.length : ℝ) + 1 := by positivity
      have hlt : (balls.length : ℝ) / ((balls.length : ℝ) + 1) < 1 := (div_lt_one hpos_den).mpr (by linarith)
      calc (balls.length : ℝ) * ((η - (balls.map (fun b ↦ b.2.2)).sum) / (2 * ((balls.length : ℝ) + 1)))
          = ((balls.length : ℝ) / ((balls.length : ℝ) + 1)) *
              ((η - (balls.map (fun b ↦ b.2.2)).sum) / 2) := by field_simp [hpos_den.ne']
        _ < 1 * ((η - (balls.map (fun b ↦ b.2.2)).sum) / 2) :=
              mul_lt_mul_of_pos_right hlt (by linarith)
        _ = (η - (balls.map (fun b ↦ b.2.2)).sum) / 2 := one_mul _
    linarith
  have hW_le_pow : ∀ l : List (Fin m × E2 × ℝ), (∀ b ∈ l, 0 ≤ b.2.2) →
      W_sum l ≤ L ^ m * (l.map (fun b ↦ b.2.2)).sum := by
    intro l
    induction l with
    | nil => intro _; simp [W_sum]
    | cons a t ih =>
      intro hnn
      simp only [W_sum, List.map_cons, List.sum_cons, mul_add]
      have hpow : L ^ (a.1 : ℕ) ≤ L ^ m := pow_le_pow_right₀ hL_ge1 (Nat.le_of_lt a.1.isLt)
      have ha_nn : 0 ≤ a.2.2 := hnn a List.mem_cons_self
      have ht := ih (fun b hb ↦ hnn b (List.mem_cons_of_mem _ hb))
      linarith [mul_le_mul_of_nonneg_right hpow ha_nn]
  have hbp_W_lt : W_sum balls_pos < L ^ m * η :=
    (hW_le_pow balls_pos fun b hb ↦ (hbp_valid b hb).1.le).trans_lt
      (mul_lt_mul_of_pos_left hbp_sum (pow_pos hL_pos m))
  have hbp_W : W_sum balls_pos < r_unif / 4 := by
    have hη_eq : L ^ m * η_merge = r_unif / 4 := by
      dsimp [η_merge]; field_simp [(pow_pos hL_pos m).ne']
    have hle : L ^ m * η ≤ L ^ m * η_merge := mul_le_mul_of_nonneg_left hη_le (pow_nonneg hL_pos.le m)
    linarith
  obtain ⟨l', hl'_val, hl'_pw, hl'_cov, hl'_W⟩ := hmerge balls_pos hbp_valid hbp_W
  refine ⟨l', hl'_val, hl'_pw, ?_, ?_⟩
  · intro y hy
    apply hl'_cov
    obtain ⟨b, hb, hyb⟩ := mem_iUnion₂.mp hy
    refine mem_iUnion₂.mpr ⟨(b.1, b.2.1, b.2.2 + δ_inf), List.mem_map.mpr ⟨b, hb, rfl⟩, ?_⟩
    obtain ⟨v, hv, rfl⟩ := hyb
    exact ⟨v, Metric.closedBall_subset_closedBall (by linarith) hv, rfl⟩
  · have hsum_le_W : (l'.map (fun b ↦ b.2.2)).sum ≤ W_sum l' := by
      suffices ∀ bs : List (Fin m × E2 × ℝ), (∀ x ∈ bs, 0 < x.2.2) →
          (bs.map (fun b ↦ b.2.2)).sum ≤ W_sum bs from this l' (fun x hx ↦ (hl'_val x hx).1)
      intro bs
      induction bs with
      | nil => intro _; simp [W_sum]
      | cons a t ih =>
        intro hpos
        simp only [W_sum, List.map_cons, List.sum_cons]
        have h1 : a.2.2 ≤ L ^ (a.1 : ℕ) * a.2.2 :=
          le_mul_of_one_le_left (hpos a List.mem_cons_self).le (one_le_pow₀ hL_ge1)
        have h2 := ih (fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx))
        linarith
    linarith

/-- **General tiny interior closed-ball subsurface excision**:
Given `S : CompactSmoothSubsurface Y ∞`, `m` smooth ambient charts `e : Fin m → OpenPartialHomeomorph Y E2`,
and compact subsets `K : Fin m → Set E2` inside `(e j).target` whose images lie in
`S.carrier \ S.ambientBoundary`, there exists `η_int > 0` such that ANY finite list of closed
balls in `(e, K)` with total radius sum `< η_int` can be excised to produce `S_p` avoiding all
those closed balls with `S_p.carrier ⊆ S.carrier` and `S.twiceEulerDefect ≤ S_p.twiceEulerDefect`. -/
public theorem exists_subsurface_avoiding_tiny_interior_balls
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace Plane Y] [IsManifold IP ∞ Y]
    (S : CompactSmoothSubsurface Y ∞)
    {m : ℕ} (e : Fin m → OpenPartialHomeomorph Y E2)
    (he_smooth : ∀ j, ContMDiffOn IP 𝓘(ℝ, E2) ∞ (e j) (e j).source)
    (he_symm_smooth : ∀ j, ContMDiffOn 𝓘(ℝ, E2) IP ∞ (e j).symm (e j).target)
    (K : Fin m → Set E2)
    (hK_comp : ∀ j, IsCompact (K j))
    (hK_sub : ∀ j, K j ⊆ (e j).target)
    (hK_int : ∀ j, (e j).symm '' K j ⊆ S.carrier \ S.ambientBoundary) :
    ∃ η_int > 0, ∀ (balls : List (Fin m × E2 × ℝ)),
      (∀ b ∈ balls, 0 ≤ b.2.2 ∧ Metric.closedBall b.2.1 b.2.2 ⊆ K b.1) →
      (balls.map (fun b ↦ b.2.2)).sum < η_int →
      ∃ S_p : CompactSmoothSubsurface Y ∞,
        S_p.carrier ⊆ S.carrier ∧
        (∀ b ∈ balls, Disjoint S_p.carrier ((e b.1).symm '' Metric.closedBall b.2.1 b.2.2)) ∧
        S.twiceEulerDefect ≤ S_p.twiceEulerDefect := by
  classical
  obtain ⟨η_merge, L, hη_merge_pos, hL_ge2, hmerge⟩ :=
    exists_pairwise_disjoint_multiChart_closedBalls_cover e he_smooth he_symm_smooth K hK_comp hK_sub
  have hr_int_ex : ∃ r_int > 0, ∀ j : Fin m,
      Metric.cthickening r_int (K j) ⊆ (e j).target ∩ (e j).symm ⁻¹' (S.carrier \ S.ambientBoundary) := by
    have h1 : ∀ j : Fin m, ∃ r > 0,
        Metric.cthickening r (K j) ⊆ (e j).target ∩ (e j).symm ⁻¹' (S.carrier \ S.ambientBoundary) := by
      intro j
      have hopen : IsOpen ((e j).target ∩ (e j).symm ⁻¹' (S.carrier \ S.ambientBoundary)) :=
        (e j).continuousOn_symm.isOpen_inter_preimage (e j).open_target
          (isOpen_carrier_sdiff_ambientBoundary S)
      have hsub : K j ⊆ (e j).target ∩ (e j).symm ⁻¹' (S.carrier \ S.ambientBoundary) :=
        fun v hv ↦ ⟨hK_sub j hv, hK_int j ⟨v, hv, rfl⟩⟩
      obtain ⟨δ, hδ, hth⟩ := (hK_comp j).exists_thickening_subset_open hopen hsub
      exact ⟨δ / 2, half_pos hδ, (Metric.cthickening_subset_thickening' hδ (half_lt_self hδ) _).trans hth⟩
    choose r_j hr_j hsub_j using h1
    by_cases hm : m = 0
    · subst hm; exact ⟨1, one_pos, fun j ↦ Fin.elim0 j⟩
    · have _ : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
      let r_min : ℝ := (Finset.univ.image r_j).min' (Finset.univ_nonempty.image _)
      have hr_min_pos : 0 < r_min := by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image r_j) _)
        dsimp [r_min]; rw [← hj]; exact hr_j j
      refine ⟨r_min, hr_min_pos, fun j ↦ ?_⟩
      exact (Metric.cthickening_mono
        (Finset.min'_le (Finset.univ.image r_j) (r_j j)
          (Finset.mem_image_of_mem _ (Finset.mem_univ j))) _).trans (hsub_j j)
  obtain ⟨r_int, hr_int_pos, hr_int_sub⟩ := hr_int_ex
  have hL_pos : 0 < L := by linarith
  let η_int : ℝ := min η_merge (r_int / (4 * L ^ m))
  have hη_int_pos : 0 < η_int := lt_min hη_merge_pos (by positivity)
  refine ⟨η_int, hη_int_pos, fun balls hballs hsum ↦ ?_⟩
  obtain ⟨l', hl'_val, hl'_pw, hl'_cov, hl'_sum⟩ :=
    hmerge η_int hη_int_pos (min_le_left _ _) balls hballs hsum
  have hl'_rad_lt : ∀ b ∈ l', b.2.2 < r_int / 4 := by
    intro b hb
    have h1 : b.2.2 ≤ (l'.map (fun x ↦ x.2.2)).sum :=
      List.single_le_sum (fun x hx ↦ by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; exact (hl'_val a ha).1.le)
        _ (List.mem_map.mpr ⟨b, hb, rfl⟩)
    have h2 : L ^ m * η_int ≤ r_int / 4 := by
      calc L ^ m * η_int ≤ L ^ m * (r_int / (4 * L ^ m)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (pow_nonneg hL_pos.le m)
        _ = r_int / 4 := by field_simp [(pow_pos hL_pos m).ne']
    linarith
  have hl'_int : ∀ b ∈ l', (e b.1).symm '' Metric.closedBall b.2.1 b.2.2 ⊆
      S.carrier \ S.ambientBoundary := by
    rintro b hb _ ⟨v, hv, rfl⟩
    obtain ⟨z, hzB, hzK⟩ := (hl'_val b hb).2.1
    have hdist : dist v z ≤ r_int := by
      have h1 := Metric.mem_closedBall.mp hv
      have h2 := Metric.mem_closedBall.mp hzB
      have h3 := hl'_rad_lt b hb
      have htri := dist_triangle v b.2.1 z
      rw [dist_comm b.2.1 z] at htri
      linarith
    exact (hr_int_sub b.1 (Metric.mem_cthickening_of_dist_le v z r_int (K b.1) hzK hdist)).2
  obtain ⟨S_p, hSp_sub, hSp_disj, hSp_def⟩ :=
    exists_subsurface_excising_interior_closedBalls_list S e he_smooth he_symm_smooth l'
      (fun b hb ↦ (hl'_val b hb).1) (fun b hb ↦ (hl'_val b hb).2.2) hl'_int hl'_pw
  refine ⟨S_p, hSp_sub, fun b hb ↦ ?_, hSp_def.symm.le⟩
  rw [Set.disjoint_left]
  intro y hySp hyb
  have hyl' : y ∈ ⋃ b' ∈ l', (e b'.1).symm '' Metric.closedBall b'.2.1 b'.2.2 :=
    hl'_cov (mem_iUnion₂.mpr ⟨b, hb, hyb⟩)
  obtain ⟨b', hb', hyb'⟩ := mem_iUnion₂.mp hyl'
  exact Set.disjoint_left.mp (hSp_disj b' hb') hySp hyb'

/-- **General tiny-closed-ball subsurface excision theorem**:
Given `S_good : CompactSmoothSubsurface Y ∞`, `m` smooth ambient charts
`e : Fin m → OpenPartialHomeomorph Y E2` with compact cores `K : Fin m → Set E2`
(`K j ⊆ (e j).target`), and a 1-parameter boundary-collar family `S_col : ℝ → CompactSmoothSubsurface Y ∞`
on `Ioo 0 t_max` (`S_col t.carrier ⊆ S_good.carrier`, `S_good.twiceEulerDefect ≤ (S_col t).twiceEulerDefect`)
whose boundary-hit interval for any ball of radius `ρ < r_col` has length `≤ C_col * ρ`:
there exists `η_seam > 0` (depending ONLY on `S_good`, `e`, `K`, and the collar parameters)
such that for ANY finite list `balls : List (Fin m × E2 × ℝ)` with `0 ≤ b.2.2`,
`closedBall b.2.1 b.2.2 ⊆ K b.1`, and `(balls.map (fun b ↦ b.2.2)).sum < η_seam`,
merging overlapping balls, selecting a collar depth `t* ∈ Ioo 0 t_max` via
`AtlasGenusNormalRetractionInverse.exists_avoiding_finset_intervals`, and excising all remaining
strictly interior merged balls yields `S_p : CompactSmoothSubsurface Y ∞` avoiding all
those closed balls with `S_p.carrier ⊆ S_good.carrier` and
`S_good.twiceEulerDefect ≤ S_p.twiceEulerDefect`. -/
public theorem exists_subsurface_avoiding_tiny_seam_balls
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace Plane Y] [IsManifold IP ∞ Y]
    (S_good : CompactSmoothSubsurface Y ∞)
    {m : ℕ} (e : Fin m → OpenPartialHomeomorph Y E2)
    (he_smooth : ∀ j, ContMDiffOn IP 𝓘(ℝ, E2) ∞ (e j) (e j).source)
    (he_symm_smooth : ∀ j, ContMDiffOn 𝓘(ℝ, E2) IP ∞ (e j).symm (e j).target)
    (K : Fin m → Set E2)
    (hK_comp : ∀ j, IsCompact (K j))
    (hK_sub : ∀ j, K j ⊆ (e j).target)
    {t_max r_col C_col : ℝ} (ht_max : 0 < t_max) (hr_col : 0 < r_col) (hC_col : 0 < C_col)
    (S_col : ℝ → CompactSmoothSubsurface Y ∞)
    (hS_col : ∀ t ∈ Ioo (0 : ℝ) t_max,
      (S_col t).carrier ⊆ S_good.carrier ∧ S_good.twiceEulerDefect ≤ (S_col t).twiceEulerDefect)
    (hCol_hit : ∀ (j : Fin m) (c : E2) (ρ : ℝ), 0 < ρ → ρ < r_col →
      Metric.closedBall c ρ ⊆ (e j).target →
      ∃ a b : ℝ, a ≤ b ∧ b - a ≤ C_col * ρ ∧
        ∀ t ∈ Ioo (0 : ℝ) t_max,
          (((S_col t).ambientBoundary) ∩ ((e j).symm '' Metric.closedBall c ρ)).Nonempty →
          t ∈ Icc a b) :
    ∃ η_seam > 0, ∀ (balls : List (Fin m × E2 × ℝ)),
      (∀ b ∈ balls, 0 ≤ b.2.2 ∧ Metric.closedBall b.2.1 b.2.2 ⊆ K b.1) →
      (balls.map (fun b ↦ b.2.2)).sum < η_seam →
      ∃ S_p : CompactSmoothSubsurface Y ∞,
        S_p.carrier ⊆ S_good.carrier ∧
        (∀ b ∈ balls, Disjoint S_p.carrier ((e b.1).symm '' Metric.closedBall b.2.1 b.2.2)) ∧
        S_good.twiceEulerDefect ≤ S_p.twiceEulerDefect := by
  classical
  obtain ⟨η_merge, L, hη_merge_pos, hL_ge2, hmerge⟩ :=
    exists_pairwise_disjoint_multiChart_closedBalls_cover e he_smooth he_symm_smooth K hK_comp hK_sub
  have hL_pos : 0 < L := by linarith
  let η_seam : ℝ := min η_merge (min (r_col / (2 * L ^ m)) (t_max / (2 * C_col * L ^ m)))
  have hη_seam_pos : 0 < η_seam :=
    lt_min hη_merge_pos (lt_min (by positivity) (by positivity))
  refine ⟨η_seam, hη_seam_pos, fun balls hballs hsum ↦ ?_⟩
  -- Step 1: Merge overlapping balls across all `m` charts into pairwise-disjoint `l'`.
  obtain ⟨l', hl'_val, hl'_pw, hl'_cov, hl'_sum⟩ :=
    hmerge η_seam hη_seam_pos (min_le_left _ _) balls hballs hsum
  have hl'_rad_lt : ∀ b ∈ l', b.2.2 < r_col := by
    intro b hb
    have h1 : b.2.2 ≤ (l'.map (fun x ↦ x.2.2)).sum :=
      List.single_le_sum (fun x hx ↦ by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; exact (hl'_val a ha).1.le)
        _ (List.mem_map.mpr ⟨b, hb, rfl⟩)
    have h2 : L ^ m * η_seam ≤ r_col / 2 := by
      calc L ^ m * η_seam ≤ L ^ m * (r_col / (2 * L ^ m)) :=
            mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _))
              (pow_nonneg hL_pos.le m)
        _ = r_col / 2 := by field_simp [(pow_pos hL_pos m).ne']
    linarith
  -- Step 2: Select collar depth `t* ∈ Ioo 0 t_max` avoiding every merged ball's boundary-hit interval.
  have hInt_ex : ∀ i : Fin l'.length, ∃ a b : ℝ, a ≤ b ∧ b - a ≤ C_col * l'[i].2.2 ∧
      ∀ t ∈ Ioo (0 : ℝ) t_max,
        (((S_col t).ambientBoundary) ∩ ((e l'[i].1).symm '' Metric.closedBall l'[i].2.1 l'[i].2.2)).Nonempty →
        t ∈ Icc a b := fun i ↦
    hCol_hit l'[i].1 l'[i].2.1 l'[i].2.2
      (hl'_val _ (List.getElem_mem i.isLt)).1
      (hl'_rad_lt _ (List.getElem_mem i.isLt))
      (hl'_val _ (List.getElem_mem i.isLt)).2.2
  choose a_fn b_fn hab_le hlen_le hhit_sub using hInt_ex
  have hsum_int : ∑ i : Fin l'.length, (b_fn i - a_fn i) < t_max := by
    have h1 : ∑ i : Fin l'.length, (b_fn i - a_fn i) ≤
        C_col * (l'.map (fun x ↦ x.2.2)).sum := by
      calc ∑ i : Fin l'.length, (b_fn i - a_fn i)
          ≤ ∑ i : Fin l'.length, C_col * l'[i].2.2 := Finset.sum_le_sum fun i _ ↦ hlen_le i
        _ = C_col * ∑ i : Fin l'.length, l'[i].2.2 := (Finset.mul_sum _ _ _).symm
        _ = C_col * (l'.map (fun x ↦ x.2.2)).sum := by
            congr 1
            have hfin_sum : ∀ (xs : List (Fin m × E2 × ℝ)),
                ∑ i : Fin xs.length, xs[i].2.2 = (xs.map (fun x ↦ x.2.2)).sum := by
              intro xs
              induction xs with
              | nil => simp
              | cons a t ih =>
                rw [List.map_cons, List.sum_cons, ← ih]
                simp [Fin.sum_univ_succ]
            exact hfin_sum l'
    have h2 : C_col * (L ^ m * η_seam) ≤ t_max / 2 := by
      calc C_col * (L ^ m * η_seam)
          ≤ C_col * (L ^ m * (t_max / (2 * C_col * L ^ m))) := by
            gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
        _ = t_max / 2 := by field_simp [hC_col.ne', (pow_pos hL_pos m).ne']
    have h3 : C_col * (l'.map (fun x ↦ x.2.2)).sum < C_col * (L ^ m * η_seam) :=
      mul_lt_mul_of_pos_left hl'_sum hC_col
    linarith
  obtain ⟨t_star, ht_star, ht_avoid⟩ :=
    exists_avoiding_finset_intervals (Finset.univ : Finset (Fin l'.length)) a_fn b_fn
      ht_max (fun i _ ↦ hab_le i) hsum_int
  let S_t := S_col t_star
  have hSt_bdry_disj : ∀ b ∈ l', Disjoint S_t.ambientBoundary
      ((e b.1).symm '' Metric.closedBall b.2.1 b.2.2) := by
    intro b hb
    obtain ⟨k, hk_lt, rfl⟩ := List.getElem_of_mem hb
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne
    exact ht_avoid ⟨k, hk_lt⟩ (Finset.mem_univ _)
      (hhit_sub ⟨k, hk_lt⟩ t_star ht_star (Set.nonempty_iff_ne_empty.mpr hne))
  -- Step 3: Filter `l'` to merged balls meeting `S_t.carrier`; connectedness forces them strictly interior.
  let l_keep : List (Fin m × E2 × ℝ) :=
    l'.filter (fun b ↦ decide ((((e b.1).symm '' Metric.closedBall b.2.1 b.2.2) ∩ S_t.carrier).Nonempty))
  have hl_keep_sub : ∀ b ∈ l_keep, b ∈ l' := fun b hb ↦ (List.mem_filter.mp hb).1
  have hl_keep_int : ∀ b ∈ l_keep, (e b.1).symm '' Metric.closedBall b.2.1 b.2.2 ⊆
      S_t.carrier \ S_t.ambientBoundary := by
    intro b hb
    have hb' : b ∈ l' := hl_keep_sub b hb
    have hmeet : (((e b.1).symm '' Metric.closedBall b.2.1 b.2.2) ∩ S_t.carrier).Nonempty :=
      of_decide_eq_true (List.mem_filter.mp hb).2
    have hdisj_bdry := hSt_bdry_disj b hb'
    have hconn : IsPreconnected ((e b.1).symm '' Metric.closedBall b.2.1 b.2.2) :=
      (convex_closedBall b.2.1 b.2.2).isPreconnected.image _
        ((e b.1).continuousOn_symm.mono (hl'_val b hb').2.2)
    have hU1_open : IsOpen (S_t.carrier \ S_t.ambientBoundary) :=
      isOpen_carrier_sdiff_ambientBoundary S_t
    have hU2_open : IsOpen (S_t.carrierᶜ) := S_t.isCompact_carrier.isClosed.isOpen_compl
    intro y hy
    by_contra hy_not
    have hyU2 : y ∈ S_t.carrierᶜ := fun hyS ↦
      hy_not ⟨hyS, fun hyB ↦ Set.disjoint_left.mp hdisj_bdry hyB hy⟩
    obtain ⟨z, hzB, hzS⟩ := hmeet
    have hzU1 : z ∈ S_t.carrier \ S_t.ambientBoundary :=
      ⟨hzS, fun hzBdry ↦ Set.disjoint_left.mp hdisj_bdry hzBdry hzB⟩
    have hcov_U : (e b.1).symm '' Metric.closedBall b.2.1 b.2.2 ⊆
        (S_t.carrier \ S_t.ambientBoundary) ∪ S_t.carrierᶜ := by
      intro w hw
      by_cases hwS : w ∈ S_t.carrier
      · exact Or.inl ⟨hwS, fun hwB ↦ Set.disjoint_left.mp hdisj_bdry hwB hw⟩
      · exact Or.inr hwS
    obtain ⟨w, _, hw1, hw2⟩ := hconn _ _ hU1_open hU2_open hcov_U ⟨z, hzB, hzU1⟩ ⟨y, hy, hyU2⟩
    exact hw2 hw1.1
  -- Step 4: Excise all kept strictly interior balls simultaneously.
  obtain ⟨S_p, hSp_sub, hSp_disj, hSp_def⟩ :=
    exists_subsurface_excising_interior_closedBalls_list S_t e he_smooth he_symm_smooth l_keep
      (fun b hb ↦ (hl'_val b (hl_keep_sub b hb)).1)
      (fun b hb ↦ (hl'_val b (hl_keep_sub b hb)).2.2)
      hl_keep_int
      (hl'_pw.sublist (List.filter_sublist))
  refine ⟨S_p, hSp_sub.trans (hS_col t_star ht_star).1, fun b hb ↦ ?_,
    (hS_col t_star ht_star).2.trans hSp_def.symm.le⟩
  rw [Set.disjoint_left]
  intro y hySp hyb
  have hyl' : y ∈ ⋃ b' ∈ l', (e b'.1).symm '' Metric.closedBall b'.2.1 b'.2.2 :=
    hl'_cov (mem_iUnion₂.mpr ⟨b, hb, hyb⟩)
  obtain ⟨b', hb', hyb'⟩ := mem_iUnion₂.mp hyl'
  have hb'_keep : b' ∈ l_keep :=
    List.mem_filter.mpr ⟨hb', decide_eq_true ⟨y, hyb', hSp_sub hySp⟩⟩
  exact Set.disjoint_left.mp (hSp_disj b' hb'_keep) hySp hyb'

end MultiChartExcision

/-! ## Section 3B: Local-Window Seam Excision (No Global 2D Sum Required) -/

section LocalWindowExcision

open scoped Classical

set_option maxHeartbeats 800000 in
/-- **Single-chart local-window ball merge (`R_win / 1000` bootstrap)**:
Given `R_win > 0` and any finite list `balls : List (E2 × ℝ)` with non-negative radii whose
local-window radius sum in every closed ball of radius `R_win` is `< R_win / 1000`, merging
overlapping closed balls while tracking constituent index subsets produces a pairwise-disjoint
list `l'` covering `⋃ b ∈ balls, closedBall b.1 b.2` such that every merged ball has radius
`< R_win / 1000` AND every window of radius `R_win / 2` has merged-ball radius sum
`< R_win / 1000`. -/
public theorem exists_pairwise_disjoint_locally_tiny_closedBalls_cover
    {R_win : ℝ} (hR : 0 < R_win)
    (balls : List (E2 × ℝ))
    (hnn : ∀ b ∈ balls, 0 ≤ b.2)
    (hloc : ∀ w : E2,
      (∑ i ∈ Finset.univ.filter (fun i : Fin balls.length ↦ dist balls[i].1 w ≤ R_win),
        balls[i].2) < R_win / 1000) :
    ∃ l' : List (E2 × ℝ),
      (∀ b ∈ l', 0 < b.2 ∧ b.2 < R_win / 1000) ∧
      l'.Pairwise (fun a b ↦ Disjoint (Metric.closedBall a.1 a.2) (Metric.closedBall b.1 b.2)) ∧
      (⋃ b ∈ balls, Metric.closedBall b.1 b.2) ⊆ (⋃ b ∈ l', Metric.closedBall b.1 b.2) ∧
      (∀ w : E2,
        ((l'.filter (fun b ↦ decide ((Metric.closedBall b.1 b.2 ∩
          Metric.closedBall w (R_win / 2)).Nonempty))).map Prod.snd).sum < R_win / 1000) := by
  classical
  let N : ℕ := balls.length
  let r_orig (i : Fin N) : ℝ := balls[i].2
  have hr_nn : ∀ i : Fin N, 0 ≤ r_orig i := fun i ↦ hnn _ (List.getElem_mem i.isLt)
  -- Strictly positive inflation `δ > 0` preserving `< R_win / 1000` on every `s ∈ F_ok`.
  let F_ok : Finset (Finset (Fin N)) :=
    Finset.univ.filter (fun s ↦ ∑ i ∈ s, r_orig i < R_win / 1000)
  have hF_ne : F_ok.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; positivity⟩⟩
  let S_sums : Finset ℝ := F_ok.image (fun s ↦ ∑ i ∈ s, r_orig i)
  let M_sum : ℝ := S_sums.max' (hF_ne.image _)
  have hM_lt : M_sum < R_win / 1000 := by
    obtain ⟨s, hs, hseq⟩ := Finset.mem_image.mp (Finset.max'_mem S_sums (hF_ne.image _))
    dsimp [M_sum]; rw [← hseq]; exact (Finset.mem_filter.mp hs).2
  let δ : ℝ := (R_win / 1000 - M_sum) / (2 * ((N : ℝ) + 1))
  have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
  let r_pos (i : Fin N) : ℝ := r_orig i + δ
  have hr_pos : ∀ i : Fin N, 0 < r_pos i := fun i ↦ add_pos_of_nonneg_of_pos (hr_nn i) hδ_pos
  have hok_pos : ∀ s : Finset (Fin N), s ∈ F_ok → ∑ i ∈ s, r_pos i < R_win / 1000 := by
    intro s hs
    have hs_le : ∑ i ∈ s, r_orig i ≤ M_sum :=
      Finset.le_max' S_sums _ (Finset.mem_image_of_mem _ hs)
    have hcard_le : (s.card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (s.card_le_univ.trans (by simp [N]))
    have hpos_den : 0 < (N : ℝ) + 1 := by positivity
    have hlt_one : (N : ℝ) / ((N : ℝ) + 1) < 1 := (div_lt_one hpos_den).mpr (by linarith)
    have hNδ : (N : ℝ) * δ < (R_win / 1000 - M_sum) / 2 := by
      dsimp [δ]
      calc (N : ℝ) * ((R_win / 1000 - M_sum) / (2 * ((N : ℝ) + 1)))
          = ((N : ℝ) / ((N : ℝ) + 1)) * ((R_win / 1000 - M_sum) / 2) := by
              field_simp [hpos_den.ne']
        _ < 1 * ((R_win / 1000 - M_sum) / 2) :=
              mul_lt_mul_of_pos_right hlt_one (by linarith)
        _ = (R_win / 1000 - M_sum) / 2 := one_mul _
    have hsum_eq : ∑ i ∈ s, r_pos i = (∑ i ∈ s, r_orig i) + (s.card : ℝ) * δ := by
      simp [r_pos, Finset.sum_add_distrib]
    rw [hsum_eq]
    nlinarith
  have hok_sub : ∀ {s t : Finset (Fin N)}, s ⊆ t → t ∈ F_ok → s ∈ F_ok := fun hst ht ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.sum_le_sum_of_subset_of_nonneg hst fun i _ _ ↦ hr_nn i).trans_lt
        (Finset.mem_filter.mp ht).2⟩
  -- Strong induction on list length merging overlapping clusters with constituent tracking.
  let GoodCluster (x : E2 × ℝ × Finset (Fin N)) : Prop :=
    0 < x.2.1 ∧ x.2.1 < R_win / 1000 ∧ x.2.2.Nonempty ∧
    x.2.1 = ∑ i ∈ x.2.2, r_pos i ∧
    ∀ i ∈ x.2.2, Metric.closedBall balls[i].1 (r_pos i) ⊆ Metric.closedBall x.1 x.2.1
  have hmerge : ∀ (l : List (E2 × ℝ × Finset (Fin N))),
      (∀ x ∈ l, GoodCluster x) →
      l.Pairwise (fun a b ↦ Disjoint a.2.2 b.2.2) →
      ∃ l_out : List (E2 × ℝ × Finset (Fin N)),
        (∀ x ∈ l_out, GoodCluster x) ∧
        l_out.Pairwise (fun a b ↦ Disjoint a.2.2 b.2.2) ∧
        l_out.Pairwise (fun a b ↦ Disjoint (Metric.closedBall a.1 a.2.1) (Metric.closedBall b.1 b.2.1)) ∧
        (⋃ x ∈ l, Metric.closedBall x.1 x.2.1) ⊆ (⋃ x ∈ l_out, Metric.closedBall x.1 x.2.1) := by
    intro l_start
    suffices ∀ (n : ℕ) (l : List (E2 × ℝ × Finset (Fin N))), l.length = n →
        (∀ x ∈ l, GoodCluster x) →
        l.Pairwise (fun a b ↦ Disjoint a.2.2 b.2.2) →
        ∃ l_out : List (E2 × ℝ × Finset (Fin N)),
          (∀ x ∈ l_out, GoodCluster x) ∧
          l_out.Pairwise (fun a b ↦ Disjoint a.2.2 b.2.2) ∧
          l_out.Pairwise (fun a b ↦ Disjoint (Metric.closedBall a.1 a.2.1) (Metric.closedBall b.1 b.2.1)) ∧
          (⋃ x ∈ l, Metric.closedBall x.1 x.2.1) ⊆ (⋃ x ∈ l_out, Metric.closedBall x.1 x.2.1) from
      fun hg hpw ↦ this l_start.length l_start rfl hg hpw
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro l hlen hgood hpwJ
      by_cases hpwB : l.Pairwise (fun a b ↦ Disjoint (Metric.closedBall a.1 a.2.1) (Metric.closedBall b.1 b.2.1))
      · exact ⟨l, hgood, hpwJ, hpwB, subset_rfl⟩
      · have hnot_idx : ¬ ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), i < j →
            Disjoint (Metric.closedBall l[i].1 l[i].2.1) (Metric.closedBall l[j].1 l[j].2.1) := by
          intro hall; exact hpwB (List.pairwise_iff_getElem.mpr hall)
        push Not at hnot_idx
        obtain ⟨i, k, hi, hk, hik, hndisj⟩ := hnot_idx
        have hmeet : (Metric.closedBall l[i].1 l[i].2.1 ∩ Metric.closedBall l[k].1 l[k].2.1).Nonempty := by
          rw [Set.nonempty_iff_ne_empty]
          intro hem; exact hndisj (Set.disjoint_iff_inter_eq_empty.mpr hem)
        let a := l[i]
        let b := l[k]
        have ha_mem : a ∈ l := List.getElem_mem hi
        have hb_mem : b ∈ l := List.getElem_mem hk
        have ha_g := hgood a ha_mem
        have hb_g := hgood b hb_mem
        have hdisj_ab : Disjoint a.2.2 b.2.2 := (List.pairwise_iff_getElem.mp hpwJ) i k hi hk hik
        obtain ⟨c_new, hc_sub⟩ := merge_two_closedBalls ha_g.1.le hb_g.1.le hmeet
        let ρ_new : ℝ := a.2.1 + b.2.1
        let J_new : Finset (Fin N) := a.2.2 ∪ b.2.2
        have hρ_eq : ρ_new = ∑ idx ∈ J_new, r_pos idx := by
          dsimp [ρ_new, J_new]
          rw [Finset.sum_union hdisj_ab, ← ha_g.2.2.2.1, ← hb_g.2.2.2.1]
        have hcov_new : ∀ idx ∈ J_new, Metric.closedBall balls[idx].1 (r_pos idx) ⊆ Metric.closedBall c_new ρ_new := by
          intro idx hidx
          rcases Finset.mem_union.mp hidx with h1 | h2
          · exact (ha_g.2.2.2.2 idx h1).trans (subset_union_left.trans hc_sub)
          · exact (hb_g.2.2.2.2 idx h2).trans (subset_union_right.trans hc_sub)
        -- Bootstrap: candidate `ρ_new < R_win / 500`, so all `idx ∈ J_new` lie within `R_win` of `i₀`,
        -- forcing `ρ_new < R_win / 1000`!
        have hρ_lt : ρ_new < R_win / 1000 := by
          obtain ⟨i₀, hi₀⟩ := ha_g.2.2.1
          have hi₀_in : balls[i₀].1 ∈ Metric.closedBall c_new ρ_new :=
            hcov_new i₀ (Finset.mem_union_left _ hi₀) (Metric.mem_closedBall_self (hr_pos i₀).le)
          have hJ_sub : J_new ⊆ Finset.univ.filter (fun idx : Fin N ↦ dist balls[idx].1 balls[i₀].1 ≤ R_win) := by
            intro idx hidx
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hidx_in : balls[idx].1 ∈ Metric.closedBall c_new ρ_new :=
              hcov_new idx hidx (Metric.mem_closedBall_self (hr_pos idx).le)
            have h1 := Metric.mem_closedBall.mp hidx_in
            have h2 := Metric.mem_closedBall.mp hi₀_in
            have htri := dist_triangle balls[idx].1 c_new balls[i₀].1
            rw [dist_comm c_new balls[i₀].1] at htri
            linarith [ha_g.2.1, hb_g.2.1]
          have hsum_orig_lt : ∑ idx ∈ J_new, r_orig idx < R_win / 1000 := by
            have hlt := hloc balls[i₀].1
            have hle : ∑ idx ∈ J_new, r_orig idx ≤
                ∑ i ∈ Finset.univ.filter (fun i : Fin balls.length ↦ dist balls[i].1 balls[i₀].1 ≤ R_win),
                  balls[i].2 := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ ↦ hr_nn i)
              intro idx hidx
              have hmem := hJ_sub hidx
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmem).2⟩
            exact hle.trans_lt hlt
          rw [hρ_eq]
          exact hok_pos J_new (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum_orig_lt⟩)
        have hnew_good : GoodCluster (c_new, ρ_new, J_new) :=
          ⟨add_pos ha_g.1 hb_g.1, hρ_lt, ha_g.2.2.1.mono Finset.subset_union_left, hρ_eq, hcov_new⟩
        have hperm_erase : ∀ (xs : List (E2 × ℝ × Finset (Fin N))) (idx : ℕ) (hidx : idx < xs.length),
            xs.Perm (xs[idx] :: xs.eraseIdx idx) := by
          intro xs
          induction xs with
          | nil => intro idx hidx; exact (Nat.not_lt_zero idx hidx).elim
          | cons hd tl ih_xs =>
            intro idx hidx
            cases idx with
            | zero => exact List.Perm.refl _
            | succ idx' =>
              have hidx' : idx' < tl.length := Nat.lt_of_succ_lt_succ hidx
              exact ((ih_xs idx' hidx').cons hd).trans (List.Perm.swap tl[idx'] hd (tl.eraseIdx idx'))
        let l1 := l.eraseIdx k
        have hi_l1 : i < l1.length := by rw [List.length_eraseIdx_of_lt hk]; omega
        let l2 := l1.eraseIdx i
        have hperm1 : l.Perm (b :: l1) := hperm_erase l k hk
        have hget_i : l1[i]'hi_l1 = a := List.getElem_eraseIdx_of_lt hi_l1 hik
        have hperm2 : l1.Perm (a :: l2) := by
          have := hperm_erase l1 i hi_l1; rwa [hget_i] at this
        have hperm : l.Perm (b :: a :: l2) := hperm1.trans (hperm2.cons b)
        let l_next : List (E2 × ℝ × Finset (Fin N)) := (c_new, ρ_new, J_new) :: l2
        have hlen_lt : l_next.length < n := by
          have h1 : l.length = l2.length + 2 := by have := hperm.length_eq; simpa using this
          dsimp [l_next]; omega
        have hl_next_good : ∀ x ∈ l_next, GoodCluster x := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx2
          · exact hnew_good
          · exact hgood x (hperm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx2)))
        have hpwJ_perm : (b :: a :: l2).Pairwise (fun x y ↦ Disjoint x.2.2 y.2.2) :=
          (List.Perm.pairwise_iff (fun {_ _} h ↦ h.symm) hperm).mp hpwJ
        have hl_next_pwJ : l_next.Pairwise (fun x y ↦ Disjoint x.2.2 y.2.2) := by
          obtain ⟨hb_disj, ha_rest⟩ := List.pairwise_cons.mp hpwJ_perm
          obtain ⟨ha_disj, hl2_pw⟩ := List.pairwise_cons.mp ha_rest
          refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, hl2_pw⟩
          exact Finset.disjoint_union_left.mpr
            ⟨ha_disj x hx, hb_disj x (List.mem_cons_of_mem _ hx)⟩
        obtain ⟨l_out, hout_g, hout_pwJ, hout_pwB, hout_cov⟩ :=
          ih l_next.length hlen_lt l_next rfl hl_next_good hl_next_pwJ
        refine ⟨l_out, hout_g, hout_pwJ, hout_pwB, ?_⟩
        intro y hy
        apply hout_cov
        obtain ⟨x, hxl, hyx⟩ := mem_iUnion₂.mp hy
        have hx_in := hperm.mem_iff.mp hxl
        rcases List.mem_cons.mp hx_in with rfl | hx_rest
        · exact mem_iUnion₂.mpr ⟨(c_new, ρ_new, J_new), List.mem_cons_self, hc_sub (Or.inr hyx)⟩
        · rcases List.mem_cons.mp hx_rest with rfl | hx2
          · exact mem_iUnion₂.mpr ⟨(c_new, ρ_new, J_new), List.mem_cons_self, hc_sub (Or.inl hyx)⟩
          · exact mem_iUnion₂.mpr ⟨x, List.mem_cons_of_mem _ hx2, hyx⟩
  let l_init : List (E2 × ℝ × Finset (Fin N)) :=
    (List.finRange N).map (fun i ↦ (balls[i].1, r_pos i, {i}))
  have hl_init_good : ∀ x ∈ l_init, GoodCluster x := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    have hfilt_ok : Finset.univ.filter (fun idx : Fin N ↦ dist balls[idx].1 balls[i].1 ≤ R_win) ∈ F_ok :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hloc balls[i].1⟩
    have hsing_sub : ({i} : Finset (Fin N)) ⊆
        Finset.univ.filter (fun idx : Fin N ↦ dist balls[idx].1 balls[i].1 ≤ R_win) := by
      intro idx hidx
      rw [Finset.mem_singleton.mp hidx]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hR.le]⟩
    refine ⟨hr_pos i, ?_, Finset.singleton_nonempty i, by simp, fun idx hidx ↦ ?_⟩
    · simpa using hok_pos {i} (hok_sub hsing_sub hfilt_ok)
    · rw [Finset.mem_singleton.mp hidx]
  have hl_init_pwJ : l_init.Pairwise (fun a b ↦ Disjoint a.2.2 b.2.2) := by
    have hnd : (List.finRange N).Nodup := List.nodup_finRange N
    exact hnd.pairwise_of_forall_ne (fun _ _ _ _ hne ↦ Finset.disjoint_singleton.mpr hne) |>.map _
      (fun _ _ h ↦ h)
  obtain ⟨l_out, hout_g, hout_pwJ, hout_pwB, hout_cov⟩ := hmerge l_init hl_init_good hl_init_pwJ
  refine ⟨l_out.map (fun x ↦ (x.1, x.2.1)), ?_, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    exact ⟨(hout_g x hx).1, (hout_g x hx).2.1⟩
  · exact hout_pwB.map _ (fun _ _ h ↦ h)
  · intro y hy
    obtain ⟨b, hb, hyb⟩ := mem_iUnion₂.mp hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
    have hy_init : y ∈ ⋃ x ∈ l_init, Metric.closedBall x.1 x.2.1 := by
      refine mem_iUnion₂.mpr ⟨(balls[k].1, r_pos ⟨k, hk⟩, {⟨k, hk⟩}),
        List.mem_map.mpr ⟨⟨k, hk⟩, List.mem_finRange _, rfl⟩,
        Metric.closedBall_subset_closedBall (by dsimp [r_pos, r_orig]; linarith) hyb⟩
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp (hout_cov hy_init)
    exact mem_iUnion₂.mpr ⟨(x.1, x.2.1), List.mem_map.mpr ⟨x, hx, rfl⟩, hyx⟩
  · intro w
    let l_hit := l_out.filter (fun x ↦ decide ((Metric.closedBall x.1 x.2.1 ∩
      Metric.closedBall w (R_win / 2)).Nonempty))
    have hmap_eq : ((l_out.map (fun x ↦ (x.1, x.2.1))).filter (fun b ↦ decide ((Metric.closedBall b.1 b.2 ∩
        Metric.closedBall w (R_win / 2)).Nonempty))).map Prod.snd = l_hit.map (fun x ↦ x.2.1) := by
      dsimp [l_hit]
      rw [List.filter_map, List.map_map]
      rfl
    rw [hmap_eq]
    let S_w : Finset (Fin N) := Finset.univ.filter (fun idx : Fin N ↦ dist balls[idx].1 w ≤ R_win)
    have hSw_ok : S_w ∈ F_ok := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hloc w⟩
    have hhit_sub : ∀ x ∈ l_hit, x.2.2 ⊆ S_w := by
      intro x hx idx hidx
      have hx_out : x ∈ l_out := (List.mem_filter.mp hx).1
      have hmeet : (Metric.closedBall x.1 x.2.1 ∩ Metric.closedBall w (R_win / 2)).Nonempty :=
        of_decide_eq_true (List.mem_filter.mp hx).2
      obtain ⟨z, hzx, hzw⟩ := hmeet
      have hidx_in : balls[idx].1 ∈ Metric.closedBall x.1 x.2.1 :=
        (hout_g x hx_out).2.2.2.2 idx hidx (Metric.mem_closedBall_self (hr_pos idx).le)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h1 := Metric.mem_closedBall.mp hidx_in
      have h2 := Metric.mem_closedBall.mp hzx
      have h3 := Metric.mem_closedBall.mp hzw
      have htri1 := dist_triangle balls[idx].1 x.1 z
      rw [dist_comm x.1 z] at htri1
      have htri2 := dist_triangle balls[idx].1 z w
      linarith [(hout_g x hx_out).2.1]
    have hsum_le : ∀ (xs : List (E2 × ℝ × Finset (Fin N))),
        (∀ x ∈ xs, x.2.1 = ∑ i ∈ x.2.2, r_pos i ∧ x.2.2 ⊆ S_w) →
        xs.Pairwise (fun a b ↦ Disjoint a.2.2 b.2.2) →
        (xs.map (fun x ↦ x.2.1)).sum ≤ ∑ i ∈ S_w, r_pos i := by
      intro xs hxs hpw
      have hdisj_sum : ∀ (ys : List (E2 × ℝ × Finset (Fin N))),
          (∀ x ∈ ys, x.2.1 = ∑ i ∈ x.2.2, r_pos i) →
          ys.Pairwise (fun a b ↦ Disjoint a.2.2 b.2.2) →
          (ys.map (fun x ↦ x.2.1)).sum =
            ∑ i ∈ ys.foldr (fun x acc ↦ x.2.2 ∪ acc) ∅, r_pos i := by
        intro ys
        induction ys with
        | nil => intro _ _; simp
        | cons hd tl ih_y =>
          intro h1 h2
          obtain ⟨hd_disj, tl_pw⟩ := List.pairwise_cons.mp h2
          simp only [List.map_cons, List.sum_cons, List.foldr_cons]
          have hdisj_fold : Disjoint hd.2.2 (tl.foldr (fun x acc ↦ x.2.2 ∪ acc) ∅) := by
            rw [Finset.disjoint_left]
            intro i hi hfold
            have hmem_fold : ∀ (zs : List (E2 × ℝ × Finset (Fin N))),
                i ∈ zs.foldr (fun x acc ↦ x.2.2 ∪ acc) ∅ → ∃ z ∈ zs, i ∈ z.2.2 := by
              intro zs; induction zs with
              | nil => intro h; exact (Finset.notMem_empty i h).elim
              | cons a t iht =>
                intro h
                rcases Finset.mem_union.mp h with ha | ht
                · exact ⟨a, List.mem_cons_self, ha⟩
                · obtain ⟨z, hz, hiz⟩ := iht ht; exact ⟨z, List.mem_cons_of_mem _ hz, hiz⟩
            obtain ⟨z, hz, hiz⟩ := hmem_fold tl hfold
            exact Finset.disjoint_left.mp (hd_disj z hz) hi hiz
          rw [Finset.sum_union hdisj_fold, ← h1 hd List.mem_cons_self,
            ← ih_y (fun x hx ↦ h1 x (List.mem_cons_of_mem _ hx)) tl_pw]
      rw [hdisj_sum xs (fun x hx ↦ (hxs x hx).1) hpw]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ ↦ (hr_pos i).le)
      intro i hi
      have hmem_fold : ∀ (zs : List (E2 × ℝ × Finset (Fin N))),
          i ∈ zs.foldr (fun x acc ↦ x.2.2 ∪ acc) ∅ → ∃ z ∈ zs, i ∈ z.2.2 := by
        intro zs; induction zs with
        | nil => intro h; exact (Finset.notMem_empty i h).elim
        | cons a t iht =>
          intro h
          rcases Finset.mem_union.mp h with ha | ht
          · exact ⟨a, List.mem_cons_self, ha⟩
          · obtain ⟨z, hz, hiz⟩ := iht ht; exact ⟨z, List.mem_cons_of_mem _ hz, hiz⟩
      obtain ⟨z, hz, hiz⟩ := hmem_fold xs hi
      exact (hxs z hz).2 hiz
    have hle := hsum_le l_hit (fun x hx ↦ ⟨(hout_g x (List.mem_filter.mp hx).1).2.2.2.1, hhit_sub x hx⟩)
      (hout_pwJ.sublist List.filter_sublist)
    exact hle.trans_lt (hok_pos S_w hSw_ok)

/-- **Clean-shell half-space boundary push**:
Given `R_win > 0`, a finite list `bad : List (E2 × ℝ)` of closed balls, and a finite list
`centers : List E2` of boundary points (`p 0 = 0`) such that for every `p ∈ centers`, the total
radius of balls in `bad` meeting `closedBall p (R_win / 50)` is `< R_win / 1000`:
selecting a clean annular shell `R_p - δ_p ≤ ‖v - p‖ ≤ R_p + δ_p` (`R_p ∈ Ioo (R_win / 200) (R_win / 100)`)
via `exists_avoiding_finset_intervals` and composing `exists_inward_push_halfSpace0_closedBall_any_lt`
yields a smooth diffeomorphism `g : E2 ≃ₜ E2` equal to `id` outside `⋃ p ∈ centers, ball p (R_win / 100)`,
preserving `{0 ≤ v 0}`, such that:
1. EVERY moved point `g v ≠ v` (`0 ≤ v 0`) lands strictly outside `⋃ b ∈ bad, closedBall b.1 b.2`;
2. EVERY point `v` (`0 ≤ v 0`) within `R_win / 200` of any `p ∈ centers` maps strictly outside
   `⋃ b ∈ bad, closedBall b.1 b.2`. -/
public theorem exists_clean_shell_halfSpace0_push
    {R_win : ℝ} (hR : 0 < R_win)
    (bad : List (E2 × ℝ))
    (hbad_nn : ∀ b ∈ bad, 0 ≤ b.2)
    (centers : List E2)
    (hc0 : ∀ p ∈ centers, p 0 = 0)
    (hloc : ∀ p ∈ centers,
      ((bad.filter (fun b ↦ decide ((Metric.closedBall b.1 b.2 ∩
        Metric.closedBall p (R_win / 50)).Nonempty))).map Prod.snd).sum < R_win / 1000) :
    ∃ g : E2 ≃ₜ E2,
      ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ g.symm ∧
      (∀ v : E2, (∀ p ∈ centers, R_win / 100 ≤ ‖v - p‖) → g v = v) ∧
      (∀ v : E2, 0 ≤ v 0 → v 0 ≤ (g v) 0 ∧ (g v) 1 = v 1) ∧
      (∀ v : E2, 0 ≤ v 0 → g v ≠ v → g v ∉ ⋃ b ∈ bad, Metric.closedBall b.1 b.2) ∧
      (∀ v : E2, 0 ≤ v 0 → (∃ p ∈ centers, ‖v - p‖ ≤ R_win / 200) →
        g v ∉ ⋃ b ∈ bad, Metric.closedBall b.1 b.2) := by
  classical
  -- Single-center clean-shell selection.
  have hsingle : ∀ p ∈ centers, ∃ R_p δ_p : ℝ,
      0 < δ_p ∧ R_win / 200 < R_p - δ_p ∧ R_p + δ_p < R_win / 100 ∧
      ∀ v : E2, R_p - δ_p ≤ ‖v - p‖ → ‖v - p‖ ≤ R_p + δ_p →
        v ∉ ⋃ b ∈ bad, Metric.closedBall b.1 b.2 := by
    intro p hp
    let bad_p := bad.filter (fun b ↦ decide ((Metric.closedBall b.1 b.2 ∩
      Metric.closedBall p (R_win / 50)).Nonempty))
    let a_fn (i : Fin bad_p.length) : ℝ := ‖bad_p[i].1 - p‖ - bad_p[i].2 - R_win / 200
    let b_fn (i : Fin bad_p.length) : ℝ := ‖bad_p[i].1 - p‖ + bad_p[i].2 - R_win / 200
    have hab : ∀ i : Fin bad_p.length, a_fn i ≤ b_fn i := fun i ↦ by
      have hnn := hbad_nn _ (List.mem_filter.mp (List.getElem_mem i.isLt)).1
      dsimp [a_fn, b_fn]; linarith
    have hsum : ∑ i : Fin bad_p.length, (b_fn i - a_fn i) < R_win / 200 := by
      have hfin_sum : ∀ (xs : List (E2 × ℝ)),
          ∑ i : Fin xs.length, xs[i].2 = (xs.map Prod.snd).sum := by
        intro xs; induction xs with
        | nil => simp
        | cons a t ih => rw [List.map_cons, List.sum_cons, ← ih]; simp [Fin.sum_univ_succ]
      have heq : ∑ i : Fin bad_p.length, (b_fn i - a_fn i) = 2 * (bad_p.map Prod.snd).sum := by
        calc ∑ i : Fin bad_p.length, (b_fn i - a_fn i)
            = ∑ i : Fin bad_p.length, 2 * bad_p[i].2 := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp [a_fn, b_fn]; ring
          _ = 2 * ∑ i : Fin bad_p.length, bad_p[i].2 := (Finset.mul_sum _ _ _).symm
          _ = 2 * (bad_p.map Prod.snd).sum := by rw [hfin_sum bad_p]
      rw [heq]; linarith [hloc p hp]
    obtain ⟨s, hs, hs_av⟩ := exists_avoiding_finset_intervals
      (Finset.univ : Finset (Fin bad_p.length)) a_fn b_fn (by positivity) (fun i _ ↦ hab i) hsum
    let R_p : ℝ := R_win / 200 + s
    have hRp_lo : R_win / 200 < R_p := by dsimp [R_p]; linarith [hs.1]
    have hRp_hi : R_p < R_win / 100 := by dsimp [R_p]; linarith [hs.2]
    have hgap : ∃ δ_p > 0, δ_p < R_p - R_win / 200 ∧ δ_p < R_win / 100 - R_p ∧
        ∀ i : Fin bad_p.length, Disjoint (Icc (R_p - δ_p) (R_p + δ_p))
          (Icc (‖bad_p[i].1 - p‖ - bad_p[i].2) (‖bad_p[i].1 - p‖ + bad_p[i].2)) := by
      let U : Set ℝ := (⋃ i : Fin bad_p.length,
        Icc (‖bad_p[i].1 - p‖ - bad_p[i].2) (‖bad_p[i].1 - p‖ + bad_p[i].2))ᶜ
      have hU_open : IsOpen U :=
        (isClosed_iUnion_of_finite fun _ ↦ isClosed_Icc).isOpen_compl
      have hRp_U : R_p ∈ U := by
        simp only [U, mem_compl_iff, mem_iUnion, not_exists]
        intro i hi
        exact hs_av i (Finset.mem_univ _) ⟨by dsimp [a_fn, R_p] at hi ⊢; linarith [hi.1],
          by dsimp [b_fn, R_p] at hi ⊢; linarith [hi.2]⟩
      obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.mp hU_open R_p hRp_U
      let δ_p : ℝ := min (ε / 2) (min ((R_p - R_win / 200) / 2) ((R_win / 100 - R_p) / 2))
      have hδp_pos : 0 < δ_p := lt_min (half_pos hε) (lt_min (by linarith) (by linarith))
      refine ⟨δ_p, hδp_pos,
        lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith),
        lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith), fun i ↦ ?_⟩
      rw [Set.disjoint_left]
      intro t ht1 ht2
      have ht_ball : t ∈ Metric.ball R_p ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have h1 : δ_p ≤ ε / 2 := min_le_left _ _
        constructor <;> linarith [ht1.1, ht1.2]
      have ht_U := hε_sub ht_ball
      exact ht_U (mem_iUnion.mpr ⟨i, ht2⟩)
    obtain ⟨δ_p, hδp_pos, hδ_lo, hδ_hi, hδ_disj⟩ := hgap
    refine ⟨R_p, δ_p, hδp_pos, by linarith, by linarith, fun v hv_lo hv_hi hmem ↦ ?_⟩
    obtain ⟨b, hb, hvb⟩ := mem_iUnion₂.mp hmem
    have hv_p : v ∈ Metric.closedBall p (R_win / 50) := by
      rw [Metric.mem_closedBall, dist_eq_norm]; linarith
    have hb_in : b ∈ bad_p := List.mem_filter.mpr ⟨hb, decide_eq_true ⟨v, hvb, hv_p⟩⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb_in
    have hnorm_in : ‖v - p‖ ∈ Icc (‖bad_p[k].1 - p‖ - bad_p[k].2) (‖bad_p[k].1 - p‖ + bad_p[k].2) := by
      have h1 : ‖v - bad_p[k].1‖ ≤ bad_p[k].2 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hvb
      have htri1 : ‖v - p‖ ≤ ‖v - bad_p[k].1‖ + ‖bad_p[k].1 - p‖ := by
        have := dist_triangle v bad_p[k].1 p; simpa [dist_eq_norm] using this
      have htri2 : ‖bad_p[k].1 - p‖ ≤ ‖bad_p[k].1 - v‖ + ‖v - p‖ := by
        have := dist_triangle bad_p[k].1 v p; simpa [dist_eq_norm] using this
      rw [norm_sub_rev bad_p[k].1 v] at htri2
      exact ⟨by linarith, by linarith⟩
    exact Set.disjoint_left.mp (hδ_disj ⟨k, hk⟩) ⟨hv_lo, hv_hi⟩ hnorm_in
  -- Structural induction composing the clean-shell pushes over `centers`.
  induction centers with
  | nil =>
      exact ⟨Homeomorph.refl E2, contDiff_id, contDiff_id,
        fun _ _ ↦ rfl, fun _ _ ↦ ⟨le_rfl, rfl⟩,
        fun _ _ hne ↦ (hne rfl).elim, fun _ _ ⟨_, hp, _⟩ ↦ by cases hp⟩
  | cons p rest ih =>
      have hp0 : p 0 = 0 := hc0 p List.mem_cons_self
      obtain ⟨R_p, δ_p, hδp_pos, hlo_p, hhi_p, hshell_p⟩ := hsingle p List.mem_cons_self
      obtain ⟨g₁, hg₁_s, hg₁_si, hg₁_id, hg₁_coord, hg₁_av⟩ :=
        exists_inward_push_halfSpace0_closedBall_any_lt p hp0 (by linarith) (by linarith : R_p - δ_p < R_p + δ_p)
      obtain ⟨g₂, hg₂_s, hg₂_si, hg₂_id, hg₂_coord, hg₂_clean, hg₂_cov⟩ :=
        ih (fun q hq ↦ hc0 q (List.mem_cons_of_mem _ hq))
          (fun q hq ↦ hloc q (List.mem_cons_of_mem _ hq))
          (fun q hq ↦ hsingle q (List.mem_cons_of_mem _ hq))
      have hg₁_shell : ∀ w : E2, 0 ≤ w 0 → g₁ w ≠ w → g₁ w ∉ ⋃ b ∈ bad, Metric.closedBall b.1 b.2 := by
        intro w hw hne
        have hw_in : ‖w - p‖ < R_p + δ_p := by
          by_contra hge; push Not at hge; exact hne (hg₁_id w hge)
        have hgw_lt : ‖g₁ w - p‖ < R_p + δ_p := by
          by_contra hge; push Not at hge
          have : g₁ (g₁ w) = g₁ w := hg₁_id (g₁ w) hge
          exact hne (g₁.injective this)
        have hgw_gt : R_p - δ_p < ‖g₁ w - p‖ := by
          simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hg₁_av w hw
        exact hshell_p (g₁ w) hgw_gt.le hgw_lt.le
      refine ⟨g₂.trans g₁, hg₁_s.comp hg₂_s, hg₂_si.comp hg₁_si, ?_, ?_, ?_, ?_⟩
      · intro v hfar
        change g₁ (g₂ v) = v
        rw [hg₂_id v (fun q hq ↦ hfar q (List.mem_cons_of_mem _ hq)),
          hg₁_id v (le_trans hhi_p.le (hfar p List.mem_cons_self))]
      · intro v hv
        have h2 := hg₂_coord v hv
        have h1 := hg₁_coord (g₂ v) (hv.trans h2.1)
        exact ⟨h2.1.trans h1.1, h1.2.trans h2.2⟩
      · intro v hv hne
        change g₁ (g₂ v) ∉ _
        have h2_nn : 0 ≤ (g₂ v) 0 := hv.trans (hg₂_coord v hv).1
        by_cases h1 : g₁ (g₂ v) = g₂ v
        · rw [h1]; exact hg₂_clean v hv (fun h2 ↦ hne (by change g₁ (g₂ v) = v; rw [h1, h2]))
        · exact hg₁_shell (g₂ v) h2_nn h1
      · intro v hv ⟨q, hq, hqv⟩
        change g₁ (g₂ v) ∉ _
        have h2_nn : 0 ≤ (g₂ v) 0 := hv.trans (hg₂_coord v hv).1
        by_cases h1 : g₁ (g₂ v) = g₂ v
        · rw [h1]
          rcases List.mem_cons.mp hq with rfl | hqr
          · have h2_ne : g₂ v ≠ v := by
              intro h2_eq
              have hgt : R_p - δ_p < ‖g₁ v - q‖ := by
                simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hg₁_av v hv
              rw [h2_eq] at h1; rw [h1] at hgt; linarith
            exact hg₂_clean v hv h2_ne
          · exact hg₂_cov v hv ⟨q, hqr, hqv⟩
        · exact hg₁_shell (g₂ v) h2_nn h1

/-- Push a compact smooth subsurface `S` forward along a smooth injective self-map
`H : S.carrier → S.carrier`, preserving `twiceEulerDefect` and sending `S.boundary`
onto `S₁.ambientBoundary`. -/
private theorem exists_subsurface_pushforward_of_smooth_injective
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace Plane X]
    (S : CompactSmoothSubsurface X ∞)
    (H : S.carrier → S.carrier)
    (hH_inj : Function.Injective H)
    (hH_smooth : letI := S.atlas; ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ H) :
    ∃ S₁ : CompactSmoothSubsurface X ∞,
      S₁.carrier = Subtype.val '' range H ∧
      S₁.carrier ⊆ S.carrier ∧
      S₁.ambientBoundary = Subtype.val '' (H '' S.boundary) ∧
      S₁.twiceEulerDefect = S.twiceEulerDefect := by
  let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier := S.atlas
  let _ : IsManifold (𝓡∂ 2) ∞ S.carrier := S.isManifold_carrier
  have _ : CompactSpace S.carrier := isCompact_iff_compactSpace.mp S.isCompact_carrier
  let K₁ : Set X := Subtype.val '' range H
  have hK₁_sub : K₁ ⊆ S.carrier := by rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact (H x).2
  have hK₁_comp : IsCompact K₁ := by
    simpa [K₁, Set.image_univ] using
      (isCompact_univ.image hH_smooth.continuous).image continuous_subtype_val
  let f_H : S.carrier → K₁ := fun x ↦ ⟨(H x).val, ⟨H x, ⟨x, rfl⟩, rfl⟩⟩
  have hf_inj : Function.Injective f_H := fun x y hxy ↦
    hH_inj (Subtype.ext (congrArg (fun z : K₁ ↦ z.val) hxy))
  let e_H : S.carrier ≃ₜ K₁ :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f_H ⟨hf_inj, fun ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩⟩ ↦ ⟨x, rfl⟩⟩)
      ((continuous_subtype_val.comp hH_smooth.continuous).subtype_mk _)
  let atlas₁ : ChartedSpace (EuclideanHalfSpace 2) K₁ :=
    chartedSpaceOfHomeomorph e_H.symm S.atlas
  have hMan₁ : @IsManifold ℝ _ E2 _ _ (EuclideanHalfSpace 2) _ (𝓡∂ 2) ∞ K₁ _ atlas₁ :=
    isManifold_of_homeomorph (𝓡∂ 2) ∞ e_H.symm S.atlas S.isManifold_carrier
  have hSmooth₁ : letI := atlas₁; ContMDiff (𝓡∂ 2) IP ∞ (Subtype.val : K₁ → X) := by
    let _ : ChartedSpace (EuclideanHalfSpace 2) K₁ := atlas₁
    let _ : IsManifold (𝓡∂ 2) ∞ K₁ := hMan₁
    intro y
    have heS_smooth : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (e_H.symm : K₁ → S.carrier) y := by
      rw [contMDiffAt_iff]
      refine ⟨e_H.symm.continuous.continuousAt, ?_⟩
      have heq : EqOn (extChartAt (𝓡∂ 2) (e_H.symm y) ∘ e_H.symm ∘ (extChartAt (𝓡∂ 2) y).symm) id
          (extChartAt (𝓡∂ 2) y).target := by
        intro z hz
        have hzr : z ∈ range (𝓡∂ 2) := by
          simpa [extChartAt, OpenPartialHomeomorph.extend_target] using hz.1
        have hzt : (𝓡∂ 2).symm z ∈ (S.atlas.chartAt (e_H.symm y)).target := by
          have hz' : z ∈ ((chartAt (EuclideanHalfSpace 2) y).extend (𝓡∂ 2)).target := hz
          rw [OpenPartialHomeomorph.extend_target] at hz'
          have h1 : (𝓡∂ 2).symm z ∈
              (e_H.symm.toOpenPartialHomeomorph.trans (S.atlas.chartAt (e_H.symm y))).target := hz'.1
          simpa [OpenPartialHomeomorph.trans_target] using h1
        change (𝓡∂ 2) ((S.atlas.chartAt (e_H.symm y))
          (e_H.symm (e_H ((S.atlas.chartAt (e_H.symm y)).symm ((𝓡∂ 2).symm z))))) = z
        rw [e_H.symm_apply_apply, (S.atlas.chartAt (e_H.symm y)).right_inv hzt, (𝓡∂ 2).right_inv hzr]
      exact contDiffWithinAt_id.congr_of_eventuallyEq
        (Eventually.mono (extChartAt_target_mem_nhdsWithin y) fun z hz ↦ heq hz)
        (heq (mem_extChartAt_target y))
    have hcomp := (S.smooth_inclusion (H (e_H.symm y))).comp y
      ((hH_smooth (e_H.symm y)).comp y heS_smooth)
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
    have hz : e_H (e_H.symm z) = z := e_H.apply_symm_apply z
    exact congrArg Subtype.val hz.symm
  have hLC₁ : letI := atlas₁; LocallyConnectedSpace ((𝓡∂ 2).boundary K₁) := by
    let _ := atlas₁
    let hb := boundaryHomeomorph_of_homeomorph e_H.symm S.atlas
    have _ : LocallyConnectedSpace ((𝓡∂ 2).boundary S.carrier) := S.locallyConnected_boundary
    exact Topology.IsOpenEmbedding.locallyConnectedSpace (f := hb) hb.isOpenEmbedding
  let S₁ : CompactSmoothSubsurface X ∞ := ⟨K₁, hK₁_comp, atlas₁, hMan₁, hSmooth₁, hLC₁⟩
  have hbdry_eq : S₁.ambientBoundary = Subtype.val '' (H '' S.boundary) := by
    ext x; constructor
    · rintro ⟨y, hyB, rfl⟩
      let hb := boundaryHomeomorph_of_homeomorph e_H.symm S.atlas
      have hy_orig : e_H.symm y ∈ S.boundary := (hb ⟨y, hyB⟩).2
      refine ⟨H (e_H.symm y), ⟨e_H.symm y, hy_orig, rfl⟩, ?_⟩
      exact congrArg Subtype.val (e_H.apply_symm_apply y)
    · rintro ⟨_, ⟨z, hzB, rfl⟩, rfl⟩
      let hb := boundaryHomeomorph_of_homeomorph e_H.symm S.atlas
      exact ⟨e_H z, (hb.symm ⟨z, hzB⟩).2, rfl⟩
  have hdef : S₁.twiceEulerDefect = S.twiceEulerDefect := by
    let hb := boundaryHomeomorph_of_homeomorph e_H.symm S.atlas
    have hC : Nat.card (ConnectedComponents S₁.carrier) = Nat.card (ConnectedComponents S.carrier) :=
      Nat.card_congr (connectedComponentsHomeomorph e_H.symm).toEquiv
    have hB : Nat.card (ConnectedComponents S₁.boundary) = Nat.card (ConnectedComponents S.boundary) :=
      Nat.card_congr (connectedComponentsHomeomorph hb).toEquiv
    have hχ : materialEulerCharacteristic S₁.carrier = materialEulerCharacteristic S.carrier :=
      materialEulerCharacteristic_congr e_H.symm
    unfold CompactSmoothSubsurface.twiceEulerDefect
    rw [hC, hB, hχ]
  exact ⟨S₁, rfl, hK₁_sub, hbdry_eq, hdef⟩

set_option maxHeartbeats 1600000 in
/-- **Multi-chart local-window ball merge**:
Given `m` smooth ambient charts `e : Fin m → OpenPartialHomeomorph Y E2` with compact cores
`K : Fin m → Set E2` (`IsCompact (K j)`, `K j ⊆ (e j).target`), there exist `R_max > 0` and
`L ≥ 2` (depending ONLY on `e, K`) such that for ANY `R_win ∈ Ioc 0 R_max`, ANY
`η ∈ Ioc 0 (R_win / (1000 * L ^ (m + 1)))`, and ANY finite list `balls : List (Fin m × E2 × ℝ)`
whose local-window radius sum in every `(e j).symm '' closedBall w R_win` (`w ∈ K j`) is `< η`,
merging overlapping balls produces a pairwise-disjoint list `l'` covering `balls` where every
merged ball has `0 < b'.2.2 < L ^ m * η` AND every `(e j).symm '' closedBall w (R_win / 2)`
(`w ∈ K j`) has merged-ball radius sum `< L ^ m * η`. -/
public theorem exists_pairwise_disjoint_locally_tiny_multiChart_closedBalls_cover
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace Plane Y] [IsManifold IP ∞ Y]
    {m : ℕ} (e : Fin m → OpenPartialHomeomorph Y E2)
    (he_smooth : ∀ j, ContMDiffOn IP 𝓘(ℝ, E2) ∞ (e j) (e j).source)
    (he_symm_smooth : ∀ j, ContMDiffOn 𝓘(ℝ, E2) IP ∞ (e j).symm (e j).target)
    (K : Fin m → Set E2)
    (hK_comp : ∀ j, IsCompact (K j))
    (hK_sub : ∀ j, K j ⊆ (e j).target) :
    ∃ (R_max L : ℝ), 0 < R_max ∧ 2 ≤ L ∧
      (∀ j : Fin m, Metric.cthickening (2 * R_max) (K j) ⊆ (e j).target) ∧
      ∀ (R_win η : ℝ), 0 < R_win → R_win ≤ R_max →
        0 < η → η ≤ R_win / (1000 * L ^ (m + 1)) →
        ∀ (balls : List (Fin m × E2 × ℝ)),
          (∀ b ∈ balls, 0 ≤ b.2.2 ∧ Metric.closedBall b.2.1 b.2.2 ⊆ K b.1) →
          (∀ (j : Fin m) (w : E2), w ∈ K j →
            (∑ i ∈ Finset.univ.filter (fun i : Fin balls.length ↦
              (((e balls[i].1).symm '' Metric.closedBall balls[i].2.1 balls[i].2.2) ∩
                ((e j).symm '' Metric.closedBall w R_win)).Nonempty),
              balls[i].2.2) < η) →
          ∃ l' : List (Fin m × E2 × ℝ),
            (∀ b ∈ l', 0 < b.2.2 ∧ b.2.2 < L ^ m * η ∧
              (Metric.closedBall b.2.1 b.2.2 ∩ K b.1).Nonempty ∧
              Metric.closedBall b.2.1 b.2.2 ⊆ (e b.1).target) ∧
            l'.Pairwise (fun a b ↦ Disjoint
              ((e a.1).symm '' Metric.closedBall a.2.1 a.2.2)
              ((e b.1).symm '' Metric.closedBall b.2.1 b.2.2)) ∧
            (⋃ b ∈ balls, (e b.1).symm '' Metric.closedBall b.2.1 b.2.2) ⊆
              (⋃ b ∈ l', (e b.1).symm '' Metric.closedBall b.2.1 b.2.2) ∧
            (∀ (j : Fin m) (w : E2), w ∈ K j →
              ((l'.filter (fun b ↦ decide ((((e b.1).symm '' Metric.closedBall b.2.1 b.2.2) ∩
                ((e j).symm '' Metric.closedBall w (R_win / 2))).Nonempty))).map
                (fun b ↦ b.2.2)).sum < L ^ m * η) := by
  classical
  -- Step 1: Uniform target padding `r_tgt` and overlap Lipschitz constant `L` across `Fin m`.
  have hr_tgt_ex : ∃ r_tgt > 0, ∀ j : Fin m, Metric.cthickening r_tgt (K j) ⊆ (e j).target := by
    have h1 : ∀ j : Fin m, ∃ r > 0, Metric.cthickening r (K j) ⊆ (e j).target := fun j ↦ by
      obtain ⟨δ, hδ, hsub⟩ := (hK_comp j).exists_thickening_subset_open (e j).open_target (hK_sub j)
      exact ⟨δ / 2, half_pos hδ, (Metric.cthickening_subset_thickening' hδ (half_lt_self hδ) _).trans hsub⟩
    choose r_j hr_j hsub_j using h1
    by_cases hm : m = 0
    · subst hm; exact ⟨1, one_pos, fun j ↦ Fin.elim0 j⟩
    · have _ : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
      let S_r := Finset.univ.image r_j
      let r_min : ℝ := S_r.min' (Finset.univ_nonempty.image _)
      have hr_min_pos : 0 < r_min := by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem S_r _)
        dsimp [r_min]; rw [← hj]; exact hr_j j
      refine ⟨r_min, hr_min_pos, fun j ↦ ?_⟩
      exact (Metric.cthickening_mono
        (Finset.min'_le S_r (r_j j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))) _).trans (hsub_j j)
  obtain ⟨r_tgt, hr_tgt_pos, hr_tgt_sub⟩ := hr_tgt_ex
  let K_pad (j : Fin m) : Set E2 := Metric.cthickening (r_tgt / 2) (K j)
  have hKpad_comp : ∀ j, IsCompact (K_pad j) := fun j ↦ (hK_comp j).cthickening
  have hKpad_sub : ∀ j, K_pad j ⊆ (e j).target := fun j ↦
    (Metric.cthickening_mono (by linarith) _).trans (hr_tgt_sub j)
  have hpair_lip : ∀ (j₁ j₂ : Fin m),
      ∃ (r_ov L_ov : ℝ), 0 < r_ov ∧ 1 ≤ L_ov ∧
        let dom := K_pad j₂ ∩ (e j₂).symm ⁻¹' ((e j₁).symm '' K_pad j₁)
        Metric.cthickening r_ov dom ⊆ (e j₂).target ∩ (e j₂).symm ⁻¹' (e j₁).source ∧
        ∀ v ∈ dom, ∀ w ∈ Metric.closedBall v r_ov,
          ‖e j₁ ((e j₂).symm w) - e j₁ ((e j₂).symm v)‖ ≤ L_ov * ‖w - v‖ := by
    intro j₁ j₂
    let O : Set E2 := (e j₂).target ∩ (e j₂).symm ⁻¹' (e j₁).source
    have hO_open : IsOpen O :=
      (e j₂).continuousOn_symm.isOpen_inter_preimage (e j₂).open_target (e j₁).open_source
    let dom : Set E2 := K_pad j₂ ∩ (e j₂).symm ⁻¹' ((e j₁).symm '' K_pad j₁)
    have hdom_comp : IsCompact dom := by
      have hcl : IsClosed ((e j₁).symm '' K_pad j₁) :=
        ((hKpad_comp j₁).image_of_continuousOn
          ((e j₁).continuousOn_symm.mono (hKpad_sub j₁))).isClosed
      have hpre_cl : IsClosed (K_pad j₂ ∩ (e j₂).symm ⁻¹' ((e j₁).symm '' K_pad j₁)) :=
        ((e j₂).continuousOn_symm.mono (hKpad_sub j₂)).preimage_isClosed_of_isClosed
          (hKpad_comp j₂).isClosed hcl
      exact (hKpad_comp j₂).of_isClosed_subset hpre_cl inter_subset_left
    have hdom_sub : dom ⊆ O := fun v ⟨hv1, hv2⟩ ↦ by
      refine ⟨hKpad_sub j₂ hv1, ?_⟩
      obtain ⟨u, hu, heq⟩ := hv2
      change (e j₂).symm v ∈ (e j₁).source
      rw [← heq]
      exact (e j₁).map_target (hKpad_sub j₁ hu)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := hdom_comp.exists_thickening_subset_open hO_open hdom_sub
    let r_ov : ℝ := δ / 2
    have hrov_pos : 0 < r_ov := half_pos hδ_pos
    have hct_sub : Metric.cthickening r_ov dom ⊆ O :=
      (Metric.cthickening_subset_thickening' hδ_pos (half_lt_self hδ_pos) _).trans hδ_sub
    let Φ : E2 → E2 := fun v ↦ e j₁ ((e j₂).symm v)
    have hΦ_smooth : ContDiffOn ℝ ∞ Φ O := by
      intro v hv
      have h1 : ContMDiffAt 𝓘(ℝ, E2) IP ∞ (e j₂).symm v :=
        (he_symm_smooth j₂).contMDiffAt ((e j₂).open_target.mem_nhds hv.1)
      have h2 : ContMDiffAt IP 𝓘(ℝ, E2) ∞ (e j₁) ((e j₂).symm v) :=
        (he_smooth j₁).contMDiffAt ((e j₁).open_source.mem_nhds hv.2)
      exact (h2.comp v h1).contDiffAt.contDiffWithinAt
    have hΦ_cont_fd : ContinuousOn (fun v ↦ ‖fderiv ℝ Φ v‖) (Metric.cthickening r_ov dom) := by
      intro v hv
      have hcd : ContDiffAt ℝ ∞ Φ v := hΦ_smooth.contDiffAt (hO_open.mem_nhds (hct_sub hv))
      exact (hcd.continuousAt_fderiv (by simp)).norm.continuousWithinAt
    obtain ⟨B_fd, hB_fd⟩ :=
      (hdom_comp.cthickening.image_of_continuousOn hΦ_cont_fd).isBounded.subset_closedBall (0 : ℝ)
    let L_ov : ℝ := max 1 (|B_fd| + 1)
    refine ⟨r_ov, L_ov, hrov_pos, le_max_left _ _, hct_sub, fun v hv w hw ↦ ?_⟩
    have hcb_sub : Metric.closedBall v r_ov ⊆ Metric.cthickening r_ov dom := fun u hu ↦
      Metric.mem_cthickening_of_dist_le u v r_ov dom hv (Metric.mem_closedBall.mp hu)
    have hhas : ∀ u ∈ Metric.closedBall v r_ov,
        HasFDerivWithinAt Φ (fderiv ℝ Φ u) (Metric.closedBall v r_ov) u :=
      fun u hu ↦ ((hΦ_smooth.contDiffAt (hO_open.mem_nhds (hct_sub (hcb_sub hu)))).differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt
    have hbound : ∀ u ∈ Metric.closedBall v r_ov, ‖fderiv ℝ Φ u‖ ≤ L_ov := by
      intro u hu
      have hmem := hB_fd ⟨u, hcb_sub hu, rfl⟩
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
      exact ((le_abs_self _).trans hmem).trans
        ((le_abs_self _).trans ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)))
    have hlip := (convex_closedBall v r_ov).norm_image_sub_le_of_norm_hasFDerivWithin_le hhas hbound
      (Metric.mem_closedBall_self hrov_pos.le) hw
    simpa [Φ] using hlip
  choose r_ov L_ov hr_ov_pos hL_ov_ge1 hct_ov hlip_ov using hpair_lip
  have hUnif : ∃ (r_unif L : ℝ), 0 < r_unif ∧ r_unif ≤ r_tgt / 2 ∧ 2 ≤ L ∧
      ∀ j₁ j₂ : Fin m, r_unif ≤ r_ov j₁ j₂ ∧ 2 * L_ov j₁ j₂ ≤ L := by
    by_cases hm : m = 0
    · subst hm; exact ⟨r_tgt / 2, 2, half_pos hr_tgt_pos, le_rfl, le_rfl, fun j₁ ↦ Fin.elim0 j₁⟩
    · have _ : Nonempty (Fin m × Fin m) := ⟨(⟨0, Nat.pos_of_ne_zero hm⟩, ⟨0, Nat.pos_of_ne_zero hm⟩)⟩
      let S_r := Finset.univ.image (fun p : Fin m × Fin m ↦ r_ov p.1 p.2)
      let S_L := Finset.univ.image (fun p : Fin m × Fin m ↦ L_ov p.1 p.2)
      let r_min : ℝ := min (r_tgt / 2) (S_r.min' (Finset.univ_nonempty.image _))
      let L_max : ℝ := max 2 (2 * S_L.max' (Finset.univ_nonempty.image _))
      have hr_min_pos : 0 < r_min := by
        refine lt_min (half_pos hr_tgt_pos) ?_
        obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (Finset.min'_mem S_r _)
        rw [← hp]; exact hr_ov_pos p.1 p.2
      refine ⟨r_min, L_max, hr_min_pos, min_le_left _ _, le_max_left _ _, fun j₁ j₂ ↦ ⟨?_, ?_⟩⟩
      · exact (min_le_right _ _).trans
          (Finset.min'_le S_r _ (Finset.mem_image_of_mem _ (Finset.mem_univ (j₁, j₂))))
      · have hle := Finset.le_max' S_L _ (Finset.mem_image_of_mem _ (Finset.mem_univ (j₁, j₂)))
        exact (mul_le_mul_of_nonneg_left hle (by norm_num)).trans (le_max_right _ _)
  obtain ⟨r_unif, L, hr_unif_pos, hr_unif_le_tgt, hL_ge2, hUnif_prop⟩ := hUnif
  have hL_ge1 : 1 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  let R_max : ℝ := r_unif / 4
  have hRmax_pos : 0 < R_max := by positivity
  refine ⟨R_max, L, hRmax_pos, hL_ge2, fun j ↦ ?_, fun R_win η hRwin_pos hRwin_le hη_pos hη_le balls hballs hloc ↦ ?_⟩
  · exact (Metric.cthickening_mono (by dsimp [R_max]; linarith) _).trans (hr_tgt_sub j)
  -- Step 2: Positive inflation preserving `< η` on every subset `s ∈ F_ok`.
  let N : ℕ := balls.length
  let B_orig (i : Fin N) : Set Y :=
    (e balls[i].1).symm '' Metric.closedBall balls[i].2.1 balls[i].2.2
  let r_orig (i : Fin N) : ℝ := balls[i].2.2
  have hr_nn : ∀ i : Fin N, 0 ≤ r_orig i := fun i ↦ (hballs _ (List.getElem_mem i.isLt)).1
  let F_ok : Finset (Finset (Fin N)) := Finset.univ.filter (fun s ↦ ∑ i ∈ s, r_orig i < η)
  have hF_ne : F_ok.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hη_pos]⟩⟩
  let S_sums : Finset ℝ := F_ok.image (fun s ↦ ∑ i ∈ s, r_orig i)
  let M_sum : ℝ := S_sums.max' (hF_ne.image _)
  have hM_lt : M_sum < η := by
    obtain ⟨s, hs, hseq⟩ := Finset.mem_image.mp (Finset.max'_mem S_sums (hF_ne.image _))
    dsimp [M_sum]; rw [← hseq]; exact (Finset.mem_filter.mp hs).2
  let δ : ℝ := (η - M_sum) / (2 * ((N : ℝ) + 1))
  have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
  let r_pos (i : Fin N) : ℝ := r_orig i + δ
  have hr_pos : ∀ i : Fin N, 0 < r_pos i := fun i ↦ add_pos_of_nonneg_of_pos (hr_nn i) hδ_pos
  have hok_pos : ∀ s : Finset (Fin N), s ∈ F_ok → ∑ i ∈ s, r_pos i < η := by
    intro s hs
    have hs_le : ∑ i ∈ s, r_orig i ≤ M_sum :=
      Finset.le_max' S_sums _ (Finset.mem_image_of_mem _ hs)
    have hcard_le : (s.card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (s.card_le_univ.trans (by simp [N]))
    have hpos_den : 0 < (N : ℝ) + 1 := by positivity
    have hlt_one : (N : ℝ) / ((N : ℝ) + 1) < 1 := (div_lt_one hpos_den).mpr (by linarith)
    have hNδ : (N : ℝ) * δ < (η - M_sum) / 2 := by
      dsimp [δ]
      calc (N : ℝ) * ((η - M_sum) / (2 * ((N : ℝ) + 1)))
          = ((N : ℝ) / ((N : ℝ) + 1)) * ((η - M_sum) / 2) := by field_simp [hpos_den.ne']
        _ < 1 * ((η - M_sum) / 2) := mul_lt_mul_of_pos_right hlt_one (by linarith)
        _ = (η - M_sum) / 2 := one_mul _
    have hsum_eq : ∑ i ∈ s, r_pos i = (∑ i ∈ s, r_orig i) + (s.card : ℝ) * δ := by
      simp [r_pos, Finset.sum_add_distrib]
    rw [hsum_eq]; nlinarith
  have hok_sub : ∀ {s t : Finset (Fin N)}, s ⊆ t → t ∈ F_ok → s ∈ F_ok := fun hst ht ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.sum_le_sum_of_subset_of_nonneg hst fun i _ _ ↦ hr_nn i).trans_lt
        (Finset.mem_filter.mp ht).2⟩
  have hLmη_le : L ^ m * η ≤ R_win / (1000 * L) := by
    calc L ^ m * η ≤ L ^ m * (R_win / (1000 * L ^ (m + 1))) :=
          mul_le_mul_of_nonneg_left hη_le (pow_nonneg hL_pos.le m)
      _ = R_win / (1000 * L) := by rw [pow_succ]; field_simp [(pow_pos hL_pos m).ne', hL_pos.ne']
  -- Step 3: Constituent-tracked multi-chart merge with `< L ^ m * η` bootstrap.
  let GoodCl (x : Fin m × E2 × ℝ × Finset (Fin N)) : Prop :=
    0 < x.2.2.1 ∧ x.2.2.1 < L ^ m * η ∧
    (Metric.closedBall x.2.1 x.2.2.1 ∩ K x.1).Nonempty ∧
    L ^ (x.1 : ℕ) * x.2.2.1 ≤ ∑ i ∈ x.2.2.2, L ^ (balls[i].1 : ℕ) * r_pos i ∧
    ∀ i ∈ x.2.2.2, B_orig i ⊆ (e x.1).symm '' Metric.closedBall x.2.1 x.2.2.1
  have hcl_sub_pad : ∀ x : Fin m × E2 × ℝ × Finset (Fin N), GoodCl x →
      Metric.closedBall x.2.1 x.2.2.1 ⊆ K_pad x.1 := by
    intro x hx v hv
    obtain ⟨z, hzB, hzK⟩ := hx.2.2.1
    refine Metric.mem_cthickening_of_dist_le v z (r_tgt / 2) (K x.1) hzK ?_
    have h1 := Metric.mem_closedBall.mp hv
    have h2 := Metric.mem_closedBall.mp hzB
    have htri := dist_triangle v x.2.1 z
    rw [dist_comm x.2.1 z] at htri
    have hlt : x.2.2.1 < R_win / 1000 := by
      have : R_win / (1000 * L) ≤ R_win / 1000 := by
        apply div_le_div_of_nonneg_left hRwin_pos.le (by norm_num) (by linarith)
      linarith [hx.2.1, hLmη_le]
    dsimp [R_max] at hRwin_le
    linarith
  have hmerge : ∀ (l : List (Fin m × E2 × ℝ × Finset (Fin N))),
      (∀ x ∈ l, GoodCl x) →
      l.Pairwise (fun a b ↦ Disjoint a.2.2.2 b.2.2.2) →
      ∃ l_out : List (Fin m × E2 × ℝ × Finset (Fin N)),
        (∀ x ∈ l_out, GoodCl x) ∧
        l_out.Pairwise (fun a b ↦ Disjoint a.2.2.2 b.2.2.2) ∧
        l_out.Pairwise (fun a b ↦ Disjoint
          ((e a.1).symm '' Metric.closedBall a.2.1 a.2.2.1)
          ((e b.1).symm '' Metric.closedBall b.2.1 b.2.2.1)) ∧
        (⋃ x ∈ l, (e x.1).symm '' Metric.closedBall x.2.1 x.2.2.1) ⊆
          (⋃ x ∈ l_out, (e x.1).symm '' Metric.closedBall x.2.1 x.2.2.1) := by
    intro l_start
    suffices ∀ (n : ℕ) (l : List (Fin m × E2 × ℝ × Finset (Fin N))), l.length = n →
        (∀ x ∈ l, GoodCl x) →
        l.Pairwise (fun a b ↦ Disjoint a.2.2.2 b.2.2.2) →
        ∃ l_out : List (Fin m × E2 × ℝ × Finset (Fin N)),
          (∀ x ∈ l_out, GoodCl x) ∧
          l_out.Pairwise (fun a b ↦ Disjoint a.2.2.2 b.2.2.2) ∧
          l_out.Pairwise (fun a b ↦ Disjoint
            ((e a.1).symm '' Metric.closedBall a.2.1 a.2.2.1)
            ((e b.1).symm '' Metric.closedBall b.2.1 b.2.2.1)) ∧
          (⋃ x ∈ l, (e x.1).symm '' Metric.closedBall x.2.1 x.2.2.1) ⊆
            (⋃ x ∈ l_out, (e x.1).symm '' Metric.closedBall x.2.1 x.2.2.1) from
      fun hg hpw ↦ this l_start.length l_start rfl hg hpw
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro l hlen hgood hpwJ
      by_cases hpwB : l.Pairwise (fun a b ↦ Disjoint
          ((e a.1).symm '' Metric.closedBall a.2.1 a.2.2.1)
          ((e b.1).symm '' Metric.closedBall b.2.1 b.2.2.1))
      · exact ⟨l, hgood, hpwJ, hpwB, subset_rfl⟩
      · have hnot_idx : ¬ ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), i < j →
            Disjoint ((e l[i].1).symm '' Metric.closedBall l[i].2.1 l[i].2.2.1)
              ((e l[j].1).symm '' Metric.closedBall l[j].2.1 l[j].2.2.1) := by
          intro hall; exact hpwB (List.pairwise_iff_getElem.mpr hall)
        push Not at hnot_idx
        obtain ⟨i, k, hi, hk, hik, hndisj⟩ := hnot_idx
        let a := l[i]; let b := l[k]
        let b₁ := if (a.1 : ℕ) ≤ (b.1 : ℕ) then a else b
        let b₂ := if (a.1 : ℕ) ≤ (b.1 : ℕ) then b else a
        have hb₁_mem : b₁ ∈ l := by dsimp [b₁]; split_ifs <;> exact List.getElem_mem _
        have hb₂_mem : b₂ ∈ l := by dsimp [b₂]; split_ifs <;> exact List.getElem_mem _
        have hb₁_le : (b₁.1 : ℕ) ≤ (b₂.1 : ℕ) := by dsimp [b₁, b₂]; split_ifs <;> omega
        have hdisj_12 : Disjoint b₁.2.2.2 b₂.2.2.2 := by
          have hab := (List.pairwise_iff_getElem.mp hpwJ) i k hi hk hik
          dsimp [b₁, b₂]; split_ifs
          · exact hab
          · exact hab.symm
        have hmeet : (((e b₁.1).symm '' Metric.closedBall b₁.2.1 b₁.2.2.1) ∩
            ((e b₂.1).symm '' Metric.closedBall b₂.2.1 b₂.2.2.1)).Nonempty := by
          rw [Set.nonempty_iff_ne_empty]
          intro hem
          apply hndisj
          rw [Set.disjoint_iff_inter_eq_empty]
          dsimp [b₁, b₂] at hem
          split_ifs at hem
          · exact hem
          · rw [Set.inter_comm]; exact hem
        have hg₁ := hgood b₁ hb₁_mem
        have hg₂ := hgood b₂ hb₂_mem
        -- Merge `b₁` and `b₂` into chart `b₁.1`.
        have hnew_ex : ∃ (c_new : E2) (r_new : ℝ),
            0 < r_new ∧ r_new ≤ b₁.2.2.1 + L * b₂.2.2.1 ∧
            (Metric.closedBall c_new r_new ∩ K b₁.1).Nonempty ∧
            (((e b₁.1).symm '' Metric.closedBall b₁.2.1 b₁.2.2.1) ∪
              ((e b₂.1).symm '' Metric.closedBall b₂.2.1 b₂.2.2.1)) ⊆
                ((e b₁.1).symm '' Metric.closedBall c_new r_new) ∧
            L ^ (b₁.1 : ℕ) * r_new ≤ L ^ (b₁.1 : ℕ) * b₁.2.2.1 + L ^ (b₂.1 : ℕ) * b₂.2.2.1 := by
          by_cases hjeq : b₁.1 = b₂.1
          · have hmeet_e : (Metric.closedBall b₁.2.1 b₁.2.2.1 ∩ Metric.closedBall b₂.2.1 b₂.2.2.1).Nonempty := by
              obtain ⟨y, ⟨v₁, hv₁, hy₁⟩, ⟨v₂, hv₂, hy₂⟩⟩ := hmeet
              have hv_eq : v₁ = v₂ := by
                have h1 := congrArg (e b₁.1) (hy₁.trans hy₂.symm)
                rw [(e b₁.1).right_inv (hKpad_sub b₁.1 (hcl_sub_pad b₁ hg₁ hv₁)),
                  hjeq, (e b₂.1).right_inv (hKpad_sub b₂.1 (hcl_sub_pad b₂ hg₂ hv₂))] at h1
                exact h1
              exact ⟨v₁, hv₁, hv_eq ▸ hv₂⟩
            obtain ⟨c_new, hc_sub⟩ := merge_two_closedBalls hg₁.1.le hg₂.1.le hmeet_e
            refine ⟨c_new, b₁.2.2.1 + b₂.2.2.1, add_pos hg₁.1 hg₂.1, by nlinarith [hg₂.1], ?_, ?_, ?_⟩
            · obtain ⟨z, hz1, hz2⟩ := hg₁.2.2.1; exact ⟨z, hc_sub (Or.inl hz1), hz2⟩
            · rintro z (hz1 | hz2)
              · obtain ⟨v, hv, rfl⟩ := hz1; exact ⟨v, hc_sub (Or.inl hv), rfl⟩
              · obtain ⟨v, hv, rfl⟩ := hz2; rw [← hjeq]; exact ⟨v, hc_sub (Or.inr hv), rfl⟩
            · rw [hjeq]; linarith
          · have hlt_j : (b₁.1 : ℕ) + 1 ≤ (b₂.1 : ℕ) :=
              Nat.succ_le_of_lt (lt_of_le_of_ne hb₁_le (fun h ↦ hjeq (Fin.ext h)))
            obtain ⟨y, ⟨v₁, hv₁, hy₁⟩, ⟨v₂, hv₂, hy₂⟩⟩ := hmeet
            have hv₂_dom : v₂ ∈ K_pad b₂.1 ∩ (e b₂.1).symm ⁻¹' ((e b₁.1).symm '' K_pad b₁.1) :=
              ⟨hcl_sub_pad b₂ hg₂ hv₂, Set.mem_preimage.mpr (by
                rw [hy₂, ← hy₁]; exact ⟨v₁, hcl_sub_pad b₁ hg₁ hv₁, rfl⟩)⟩
            have hcb₂_sub_v₂ : Metric.closedBall b₂.2.1 b₂.2.2.1 ⊆ Metric.closedBall v₂ (r_ov b₁.1 b₂.1) := by
              intro w hw
              rw [Metric.mem_closedBall]
              have h1 := Metric.mem_closedBall.mp hw
              have h2 := Metric.mem_closedBall.mp hv₂
              have htri := dist_triangle w b₂.2.1 v₂
              rw [dist_comm b₂.2.1 v₂] at htri
              have hlt2 : b₂.2.2.1 < R_win / 1000 := by
                have : R_win / (1000 * L) ≤ R_win / 1000 :=
                  div_le_div_of_nonneg_left hRwin_pos.le (by norm_num) (by linarith)
                linarith [hg₂.2.1, hLmη_le]
              dsimp [R_max] at hRwin_le
              linarith [(hUnif_prop b₁.1 b₂.1).1]
            have himg₂ : (e b₂.1).symm '' Metric.closedBall b₂.2.1 b₂.2.2.1 ⊆
                (e b₁.1).symm '' Metric.closedBall v₁ (L * b₂.2.2.1) := by
              rintro _ ⟨w, hw, rfl⟩
              have hw_O : w ∈ (e b₂.1).target ∩ (e b₂.1).symm ⁻¹' (e b₁.1).source :=
                hct_ov b₁.1 b₂.1 (Metric.mem_cthickening_of_dist_le w v₂ (r_ov b₁.1 b₂.1) _
                  hv₂_dom (Metric.mem_closedBall.mp (hcb₂_sub_v₂ hw)))
              have hlip := hlip_ov b₁.1 b₂.1 v₂ hv₂_dom w (hcb₂_sub_v₂ hw)
              have hev₂ : e b₁.1 ((e b₂.1).symm v₂) = v₁ := by
                rw [hy₂, ← hy₁, (e b₁.1).right_inv (hKpad_sub b₁.1 (hcl_sub_pad b₁ hg₁ hv₁))]
              rw [hev₂] at hlip
              refine ⟨e b₁.1 ((e b₂.1).symm w), ?_, (e b₁.1).left_inv hw_O.2⟩
              rw [Metric.mem_closedBall, dist_eq_norm]
              have hwv : ‖w - v₂‖ ≤ 2 * b₂.2.2.1 := by
                have h1 := Metric.mem_closedBall.mp hw
                have h2 := Metric.mem_closedBall.mp hv₂
                have htri := dist_triangle w b₂.2.1 v₂
                rw [dist_comm b₂.2.1 v₂] at htri; rw [← dist_eq_norm]; linarith
              calc ‖e b₁.1 ((e b₂.1).symm w) - v₁‖ ≤ L_ov b₁.1 b₂.1 * ‖w - v₂‖ := hlip
                _ ≤ L_ov b₁.1 b₂.1 * (2 * b₂.2.2.1) :=
                    mul_le_mul_of_nonneg_left hwv (by linarith [hL_ov_ge1 b₁.1 b₂.1])
                _ = (2 * L_ov b₁.1 b₂.1) * b₂.2.2.1 := by ring
                _ ≤ L * b₂.2.2.1 := mul_le_mul_of_nonneg_right (hUnif_prop b₁.1 b₂.1).2 hg₂.1.le
            obtain ⟨c_new, hc_sub⟩ := merge_two_closedBalls hg₁.1.le (mul_nonneg hL_pos.le hg₂.1.le)
              ⟨v₁, hv₁, Metric.mem_closedBall_self (mul_nonneg hL_pos.le hg₂.1.le)⟩
            refine ⟨c_new, b₁.2.2.1 + L * b₂.2.2.1, add_pos hg₁.1 (mul_pos hL_pos hg₂.1), le_rfl, ?_, ?_, ?_⟩
            · obtain ⟨z, hz1, hz2⟩ := hg₁.2.2.1; exact ⟨z, hc_sub (Or.inl hz1), hz2⟩
            · rintro z (hz1 | hz2)
              · obtain ⟨v, hv, rfl⟩ := hz1; exact ⟨v, hc_sub (Or.inl hv), rfl⟩
              · obtain ⟨v, hv, rfl⟩ := himg₂ hz2; exact ⟨v, hc_sub (Or.inr hv), rfl⟩
            · have hpow_le : L ^ ((b₁.1 : ℕ) + 1) ≤ L ^ (b₂.1 : ℕ) := pow_le_pow_right₀ hL_ge1 hlt_j
              have hb2_nn : 0 ≤ b₂.2.2.1 := hg₂.1.le
              calc L ^ (b₁.1 : ℕ) * (b₁.2.2.1 + L * b₂.2.2.1)
                  = L ^ (b₁.1 : ℕ) * b₁.2.2.1 + L ^ ((b₁.1 : ℕ) + 1) * b₂.2.2.1 := by rw [pow_succ]; ring
                _ ≤ L ^ (b₁.1 : ℕ) * b₁.2.2.1 + L ^ (b₂.1 : ℕ) * b₂.2.2.1 := by gcongr
        obtain ⟨c_new, r_new, hr_new_pos, hr_new_cand, hnew_K, hnew_cov, hnew_W⟩ := hnew_ex
        let J_new : Finset (Fin N) := b₁.2.2.2 ∪ b₂.2.2.2
        have hW_J : L ^ (b₁.1 : ℕ) * r_new ≤ ∑ idx ∈ J_new, L ^ (balls[idx].1 : ℕ) * r_pos idx := by
          rw [Finset.sum_union hdisj_12]
          linarith [hg₁.2.2.2.1, hg₂.2.2.2.1]
        have hcov_J : ∀ idx ∈ J_new, B_orig idx ⊆ (e b₁.1).symm '' Metric.closedBall c_new r_new := by
          intro idx hidx
          rcases Finset.mem_union.mp hidx with h1 | h2
          · exact (hg₁.2.2.2.2 idx h1).trans (subset_union_left.trans hnew_cov)
          · exact (hg₂.2.2.2.2 idx h2).trans (subset_union_right.trans hnew_cov)
        -- Bootstrap `r_new < L ^ m * η`!
        have hr_new_lt : r_new < L ^ m * η := by
          obtain ⟨z₀, hz₀B, hz₀K⟩ := hnew_K
          have hr_cand_lt : 2 * r_new ≤ R_win := by
            have h1 : b₁.2.2.1 + L * b₂.2.2.1 < (1 + L) * (R_win / (1000 * L)) := by
              nlinarith [hg₁.2.1, hg₂.2.1, hLmη_le]
            have h2 : (1 + L) * (R_win / (1000 * L)) ≤ R_win / 500 := by
              have : (1 + L) / (1000 * L) ≤ 1 / 500 := by
                rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
              calc (1 + L) * (R_win / (1000 * L)) = ((1 + L) / (1000 * L)) * R_win := by ring
                _ ≤ (1 / 500) * R_win := mul_le_mul_of_nonneg_right this hRwin_pos.le
                _ = R_win / 500 := by ring
            linarith
          have hJ_sub : J_new ⊆ Finset.univ.filter (fun idx : Fin N ↦
              (B_orig idx ∩ ((e b₁.1).symm '' Metric.closedBall z₀ R_win)).Nonempty) := by
            intro idx hidx
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hy_mem : (e balls[idx].1).symm balls[idx].2.1 ∈ B_orig idx :=
              ⟨balls[idx].2.1, Metric.mem_closedBall_self (hr_nn idx), rfl⟩
            obtain ⟨v, hv, hveq⟩ := hcov_J idx hidx hy_mem
            refine ⟨(e b₁.1).symm v, hveq ▸ hy_mem, ⟨v, ?_, rfl⟩⟩
            rw [Metric.mem_closedBall]
            have h1 := Metric.mem_closedBall.mp hv
            have h2 := Metric.mem_closedBall.mp hz₀B
            have htri := dist_triangle v c_new z₀
            rw [dist_comm c_new z₀] at htri
            linarith
          have hsum_orig_lt : ∑ idx ∈ J_new, r_orig idx < η := by
            have hlt := hloc b₁.1 z₀ hz₀K
            have hle : ∑ idx ∈ J_new, r_orig idx ≤
                ∑ i ∈ Finset.univ.filter (fun i : Fin balls.length ↦
                  (((e balls[i].1).symm '' Metric.closedBall balls[i].2.1 balls[i].2.2) ∩
                    ((e b₁.1).symm '' Metric.closedBall z₀ R_win)).Nonempty), balls[i].2.2 := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ ↦ hr_nn i)
              intro idx hidx
              have hmem := hJ_sub hidx
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmem).2⟩
            exact hle.trans_lt hlt
          have hsum_pos_lt : ∑ idx ∈ J_new, r_pos idx < η :=
            hok_pos J_new (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum_orig_lt⟩)
          have hle1 : r_new ≤ L ^ (b₁.1 : ℕ) * r_new :=
            le_mul_of_one_le_left hr_new_pos.le (one_le_pow₀ hL_ge1)
          have hle2 : ∑ idx ∈ J_new, L ^ (balls[idx].1 : ℕ) * r_pos idx ≤
              L ^ m * ∑ idx ∈ J_new, r_pos idx := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun idx _ ↦ ?_
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ hL_ge1 (Nat.le_of_lt balls[idx].1.isLt)) (hr_pos idx).le
          have hlt3 : L ^ m * ∑ idx ∈ J_new, r_pos idx < L ^ m * η :=
            mul_lt_mul_of_pos_left hsum_pos_lt (pow_pos hL_pos m)
          linarith
        have hnew_good : GoodCl (b₁.1, c_new, r_new, J_new) :=
          ⟨hr_new_pos, hr_new_lt, hnew_K, hW_J, hcov_J⟩
        have hperm_erase : ∀ (xs : List (Fin m × E2 × ℝ × Finset (Fin N))) (idx : ℕ) (hidx : idx < xs.length),
            xs.Perm (xs[idx] :: xs.eraseIdx idx) := by
          intro xs
          induction xs with
          | nil => intro idx hidx; exact (Nat.not_lt_zero idx hidx).elim
          | cons hd tl ih_xs =>
            intro idx hidx
            cases idx with
            | zero => exact List.Perm.refl _
            | succ idx' =>
              have hidx' : idx' < tl.length := Nat.lt_of_succ_lt_succ hidx
              exact ((ih_xs idx' hidx').cons hd).trans (List.Perm.swap tl[idx'] hd (tl.eraseIdx idx'))
        let l1 := l.eraseIdx k
        have hi_l1 : i < l1.length := by rw [List.length_eraseIdx_of_lt hk]; omega
        let l2 := l1.eraseIdx i
        have hperm1 : l.Perm (b :: l1) := hperm_erase l k hk
        have hget_i : l1[i]'hi_l1 = a := List.getElem_eraseIdx_of_lt hi_l1 hik
        have hperm2 : l1.Perm (a :: l2) := by
          have := hperm_erase l1 i hi_l1; rwa [hget_i] at this
        have hperm : l.Perm (b₁ :: b₂ :: l2) := by
          have h0 : l.Perm (b :: a :: l2) := hperm1.trans (hperm2.cons b)
          dsimp [b₁, b₂]; split_ifs
          · exact h0.trans (List.Perm.swap a b l2)
          · exact h0
        let l_next : List (Fin m × E2 × ℝ × Finset (Fin N)) := (b₁.1, c_new, r_new, J_new) :: l2
        have hlen_lt : l_next.length < n := by
          have h1 : l.length = l2.length + 2 := by have := hperm.length_eq; simpa using this
          dsimp [l_next]; omega
        have hl_next_good : ∀ x ∈ l_next, GoodCl x := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx2
          · exact hnew_good
          · exact hgood x (hperm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx2)))
        have hpwJ_perm : (b₁ :: b₂ :: l2).Pairwise (fun x y ↦ Disjoint x.2.2.2 y.2.2.2) :=
          (List.Perm.pairwise_iff (fun {_ _} h ↦ h.symm) hperm).mp hpwJ
        have hl_next_pwJ : l_next.Pairwise (fun x y ↦ Disjoint x.2.2.2 y.2.2.2) := by
          obtain ⟨hb1_disj, hb2_rest⟩ := List.pairwise_cons.mp hpwJ_perm
          obtain ⟨hb2_disj, hl2_pw⟩ := List.pairwise_cons.mp hb2_rest
          refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, hl2_pw⟩
          exact Finset.disjoint_union_left.mpr
            ⟨hb1_disj x (List.mem_cons_of_mem _ hx), hb2_disj x hx⟩
        obtain ⟨l_out, hout_g, hout_pwJ, hout_pwB, hout_cov⟩ :=
          ih l_next.length hlen_lt l_next rfl hl_next_good hl_next_pwJ
        refine ⟨l_out, hout_g, hout_pwJ, hout_pwB, ?_⟩
        intro y hy
        apply hout_cov
        obtain ⟨x, hxl, hyx⟩ := mem_iUnion₂.mp hy
        have hx_in := hperm.mem_iff.mp hxl
        rcases List.mem_cons.mp hx_in with rfl | hx_rest
        · exact mem_iUnion₂.mpr ⟨(b₁.1, c_new, r_new, J_new), List.mem_cons_self, hnew_cov (Or.inl hyx)⟩
        · rcases List.mem_cons.mp hx_rest with rfl | hx2
          · exact mem_iUnion₂.mpr ⟨(b₁.1, c_new, r_new, J_new), List.mem_cons_self, hnew_cov (Or.inr hyx)⟩
          · exact mem_iUnion₂.mpr ⟨x, List.mem_cons_of_mem _ hx2, hyx⟩
  let l_init : List (Fin m × E2 × ℝ × Finset (Fin N)) :=
    (List.finRange N).map (fun i ↦ (balls[i].1, balls[i].2.1, r_pos i, {i}))
  have hl_init_good : ∀ x ∈ l_init, GoodCl x := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    have hci_K : balls[i].2.1 ∈ K balls[i].1 :=
      (hballs _ (List.getElem_mem i.isLt)).2 (Metric.mem_closedBall_self (hr_nn i))
    have hfilt_ok : Finset.univ.filter (fun idx : Fin N ↦
        (B_orig idx ∩ ((e balls[i].1).symm '' Metric.closedBall balls[i].2.1 R_win)).Nonempty) ∈ F_ok :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hloc balls[i].1 balls[i].2.1 hci_K⟩
    have hsing_sub : ({i} : Finset (Fin N)) ⊆ Finset.univ.filter (fun idx : Fin N ↦
        (B_orig idx ∩ ((e balls[i].1).symm '' Metric.closedBall balls[i].2.1 R_win)).Nonempty) := by
      intro idx hidx
      rw [Finset.mem_singleton.mp hidx]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨(e balls[i].1).symm balls[i].2.1,
          ⟨balls[i].2.1, Metric.mem_closedBall_self (hr_nn i), rfl⟩,
          ⟨balls[i].2.1, Metric.mem_closedBall_self hRwin_pos.le, rfl⟩⟩⟩
    have hri_lt : r_pos i < η := by simpa using hok_pos {i} (hok_sub hsing_sub hfilt_ok)
    refine ⟨hr_pos i, hri_lt.trans_le (le_mul_of_one_le_left hη_pos.le (one_le_pow₀ hL_ge1)),
      ⟨balls[i].2.1, Metric.mem_closedBall_self (hr_pos i).le, hci_K⟩, by simp, fun idx hidx ↦ ?_⟩
    rw [Finset.mem_singleton.mp hidx]
    exact Set.image_mono (Metric.closedBall_subset_closedBall (by dsimp [r_pos, r_orig]; linarith))
  have hl_init_pwJ : l_init.Pairwise (fun a b ↦ Disjoint a.2.2.2 b.2.2.2) := by
    have hnd : (List.finRange N).Nodup := List.nodup_finRange N
    exact hnd.pairwise_of_forall_ne (fun _ _ _ _ hne ↦ Finset.disjoint_singleton.mpr hne) |>.map _
      (fun _ _ h ↦ h)
  obtain ⟨l_out, hout_g, hout_pwJ, hout_pwB, hout_cov⟩ := hmerge l_init hl_init_good hl_init_pwJ
  refine ⟨l_out.map (fun x ↦ (x.1, x.2.1, x.2.2.1)), ?_, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    exact ⟨(hout_g x hx).1, (hout_g x hx).2.1, (hout_g x hx).2.2.1,
      (hcl_sub_pad x (hout_g x hx)).trans (hKpad_sub x.1)⟩
  · exact hout_pwB.map _ (fun _ _ h ↦ h)
  · intro y hy
    obtain ⟨b, hb, hyb⟩ := mem_iUnion₂.mp hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
    have hy_init : y ∈ ⋃ x ∈ l_init, (e x.1).symm '' Metric.closedBall x.2.1 x.2.2.1 := by
      refine mem_iUnion₂.mpr ⟨(balls[k].1, balls[k].2.1, r_pos ⟨k, hk⟩, {⟨k, hk⟩}),
        List.mem_map.mpr ⟨⟨k, hk⟩, List.mem_finRange _, rfl⟩, ?_⟩
      obtain ⟨v, hv, rfl⟩ := hyb
      exact ⟨v, Metric.closedBall_subset_closedBall (by dsimp [r_pos, r_orig]; linarith) hv, rfl⟩
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp (hout_cov hy_init)
    exact mem_iUnion₂.mpr ⟨(x.1, x.2.1, x.2.2.1), List.mem_map.mpr ⟨x, hx, rfl⟩, hyx⟩
  · intro j w hwK
    let l_hit := l_out.filter (fun x ↦ decide ((((e x.1).symm '' Metric.closedBall x.2.1 x.2.2.1) ∩
      ((e j).symm '' Metric.closedBall w (R_win / 2))).Nonempty))
    have hmap_eq : ((l_out.map (fun x ↦ (x.1, x.2.1, x.2.2.1))).filter (fun b ↦ decide
        ((((e b.1).symm '' Metric.closedBall b.2.1 b.2.2) ∩
          ((e j).symm '' Metric.closedBall w (R_win / 2))).Nonempty))).map (fun b ↦ b.2.2) =
        l_hit.map (fun x ↦ x.2.2.1) := by
      dsimp [l_hit]; rw [List.filter_map, List.map_map]; rfl
    rw [hmap_eq]
    let S_w : Finset (Fin N) := Finset.univ.filter (fun idx : Fin N ↦
      (B_orig idx ∩ ((e j).symm '' Metric.closedBall w R_win)).Nonempty)
    have hSw_ok : S_w ∈ F_ok := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hlt := hloc j w hwK
      have heq : ∑ idx ∈ S_w, r_orig idx =
          ∑ i ∈ Finset.univ.filter (fun i : Fin balls.length ↦
            (((e balls[i].1).symm '' Metric.closedBall balls[i].2.1 balls[i].2.2) ∩
              ((e j).symm '' Metric.closedBall w R_win)).Nonempty), balls[i].2.2 :=
        Finset.sum_congr (by ext i; simp [S_w, B_orig]) (fun _ _ ↦ rfl)
      rw [heq]; exact hlt
    have hhit_sub : ∀ x ∈ l_hit, x.2.2.2 ⊆ S_w := by
      intro x hx idx hidx
      have hx_out : x ∈ l_out := (List.mem_filter.mp hx).1
      have hxg := hout_g x hx_out
      have hmeet : (((e x.1).symm '' Metric.closedBall x.2.1 x.2.2.1) ∩
          ((e j).symm '' Metric.closedBall w (R_win / 2))).Nonempty :=
        of_decide_eq_true (List.mem_filter.mp hx).2
      obtain ⟨y, ⟨vx, hvx, hyx⟩, ⟨vj, hvj, hyj⟩⟩ := hmeet
      have hvj_pad : vj ∈ K_pad j := Metric.mem_cthickening_of_dist_le vj w (r_tgt / 2) (K j) hwK (by
        have h1 := Metric.mem_closedBall.mp hvj; dsimp [R_max] at hRwin_le; linarith)
      have hvx_dom : vx ∈ K_pad x.1 ∩ (e x.1).symm ⁻¹' ((e j).symm '' K_pad j) :=
        ⟨hcl_sub_pad x hxg hvx, Set.mem_preimage.mpr (by rw [hyx, ← hyj]; exact ⟨vj, hvj_pad, rfl⟩)⟩
      have hcb_sub_vx : Metric.closedBall x.2.1 x.2.2.1 ⊆ Metric.closedBall vx (r_ov j x.1) := by
        intro u hu
        rw [Metric.mem_closedBall]
        have h1 := Metric.mem_closedBall.mp hu
        have h2 := Metric.mem_closedBall.mp hvx
        have htri := dist_triangle u x.2.1 vx
        rw [dist_comm x.2.1 vx] at htri
        have hlt : x.2.2.1 < R_win / 1000 := by
          have : R_win / (1000 * L) ≤ R_win / 1000 :=
            div_le_div_of_nonneg_left hRwin_pos.le (by norm_num) (by linarith)
          linarith [hxg.2.1, hLmη_le]
        dsimp [R_max] at hRwin_le
        linarith [(hUnif_prop j x.1).1]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hy_orig : (e balls[idx].1).symm balls[idx].2.1 ∈ B_orig idx :=
        ⟨balls[idx].2.1, Metric.mem_closedBall_self (hr_nn idx), rfl⟩
      obtain ⟨u, hu, hueq⟩ := hxg.2.2.2.2 idx hidx hy_orig
      have hu_O : u ∈ (e x.1).target ∩ (e x.1).symm ⁻¹' (e j).source :=
        hct_ov j x.1 (Metric.mem_cthickening_of_dist_le u vx (r_ov j x.1) _
          hvx_dom (Metric.mem_closedBall.mp (hcb_sub_vx hu)))
      have hlip := hlip_ov j x.1 vx hvx_dom u (hcb_sub_vx hu)
      have hevx : e j ((e x.1).symm vx) = vj := by
        rw [hyx, ← hyj, (e j).right_inv (hKpad_sub j hvj_pad)]
      rw [hevx] at hlip
      refine ⟨(e x.1).symm u, hueq ▸ hy_orig, ⟨e j ((e x.1).symm u), ?_, (e j).left_inv hu_O.2⟩⟩
      rw [Metric.mem_closedBall]
      have huv : ‖u - vx‖ ≤ 2 * x.2.2.1 := by
        have h1 := Metric.mem_closedBall.mp hu
        have h2 := Metric.mem_closedBall.mp hvx
        have htri := dist_triangle u x.2.1 vx
        rw [dist_comm x.2.1 vx] at htri; rw [← dist_eq_norm]; linarith
      have hdv : dist (e j ((e x.1).symm u)) vj ≤ L * x.2.2.1 := by
        rw [dist_eq_norm]
        calc ‖e j ((e x.1).symm u) - vj‖ ≤ L_ov j x.1 * ‖u - vx‖ := hlip
          _ ≤ L_ov j x.1 * (2 * x.2.2.1) :=
              mul_le_mul_of_nonneg_left huv (by linarith [hL_ov_ge1 j x.1])
          _ = (2 * L_ov j x.1) * x.2.2.1 := by ring
          _ ≤ L * x.2.2.1 := mul_le_mul_of_nonneg_right (hUnif_prop j x.1).2 hxg.1.le
      have htri := dist_triangle (e j ((e x.1).symm u)) vj w
      have h1 := Metric.mem_closedBall.mp hvj
      have hLlt : L * x.2.2.1 < R_win / 1000 := by
        have h1' : L * x.2.2.1 < L * (L ^ m * η) := mul_lt_mul_of_pos_left hxg.2.1 hL_pos
        have h2' : L * (L ^ m * η) ≤ R_win / 1000 := by
          calc L * (L ^ m * η) ≤ L * (R_win / (1000 * L)) :=
                mul_le_mul_of_nonneg_left hLmη_le hL_pos.le
            _ = R_win / 1000 := by field_simp [hL_pos.ne']
        linarith
      linarith
    have hsum_le : ∀ (xs : List (Fin m × E2 × ℝ × Finset (Fin N))),
        (∀ x ∈ xs, 0 < x.2.2.1 ∧
          L ^ (x.1 : ℕ) * x.2.2.1 ≤ ∑ i ∈ x.2.2.2, L ^ (balls[i].1 : ℕ) * r_pos i ∧ x.2.2.2 ⊆ S_w) →
        xs.Pairwise (fun a b ↦ Disjoint a.2.2.2 b.2.2.2) →
        (xs.map (fun x ↦ x.2.2.1)).sum ≤ ∑ i ∈ S_w, L ^ (balls[i].1 : ℕ) * r_pos i := by
      intro xs hxs hpw
      have hdisj_le : ∀ (ys : List (Fin m × E2 × ℝ × Finset (Fin N))),
          (∀ x ∈ ys, 0 < x.2.2.1 ∧
            L ^ (x.1 : ℕ) * x.2.2.1 ≤ ∑ i ∈ x.2.2.2, L ^ (balls[i].1 : ℕ) * r_pos i) →
          ys.Pairwise (fun a b ↦ Disjoint a.2.2.2 b.2.2.2) →
          (ys.map (fun x ↦ x.2.2.1)).sum ≤
            ∑ i ∈ ys.foldr (fun x acc ↦ x.2.2.2 ∪ acc) ∅, L ^ (balls[i].1 : ℕ) * r_pos i := by
        intro ys
        induction ys with
        | nil => intro _ _; simp
        | cons hd tl ih_y =>
          intro h1 h2
          obtain ⟨hd_disj, tl_pw⟩ := List.pairwise_cons.mp h2
          simp only [List.map_cons, List.sum_cons, List.foldr_cons]
          have hdisj_fold : Disjoint hd.2.2.2 (tl.foldr (fun x acc ↦ x.2.2.2 ∪ acc) ∅) := by
            rw [Finset.disjoint_left]
            intro i hi hfold
            have hmem_fold : ∀ (zs : List (Fin m × E2 × ℝ × Finset (Fin N))),
                i ∈ zs.foldr (fun x acc ↦ x.2.2.2 ∪ acc) ∅ → ∃ z ∈ zs, i ∈ z.2.2.2 := by
              intro zs; induction zs with
              | nil => intro h; exact (Finset.notMem_empty i h).elim
              | cons a t iht =>
                intro h
                rcases Finset.mem_union.mp h with ha | ht
                · exact ⟨a, List.mem_cons_self, ha⟩
                · obtain ⟨z, hz, hiz⟩ := iht ht; exact ⟨z, List.mem_cons_of_mem _ hz, hiz⟩
            obtain ⟨z, hz, hiz⟩ := hmem_fold tl hfold
            exact Finset.disjoint_left.mp (hd_disj z hz) hi hiz
          rw [Finset.sum_union hdisj_fold]
          have hhd := h1 hd List.mem_cons_self
          have hhd_le : hd.2.2.1 ≤ L ^ (hd.1 : ℕ) * hd.2.2.1 :=
            le_mul_of_one_le_left hhd.1.le (one_le_pow₀ hL_ge1)
          have htl := ih_y (fun x hx ↦ h1 x (List.mem_cons_of_mem _ hx)) tl_pw
          linarith [hhd.2]
      refine (hdisj_le xs (fun x hx ↦ ⟨(hxs x hx).1, (hxs x hx).2.1⟩) hpw).trans ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun i _ _ ↦ mul_nonneg (pow_nonneg hL_pos.le _) (hr_pos i).le)
      intro i hi
      have hmem_fold : ∀ (zs : List (Fin m × E2 × ℝ × Finset (Fin N))),
          i ∈ zs.foldr (fun x acc ↦ x.2.2.2 ∪ acc) ∅ → ∃ z ∈ zs, i ∈ z.2.2.2 := by
        intro zs; induction zs with
        | nil => intro h; exact (Finset.notMem_empty i h).elim
        | cons a t iht =>
          intro h
          rcases Finset.mem_union.mp h with ha | ht
          · exact ⟨a, List.mem_cons_self, ha⟩
          · obtain ⟨z, hz, hiz⟩ := iht ht; exact ⟨z, List.mem_cons_of_mem _ hz, hiz⟩
      obtain ⟨z, hz, hiz⟩ := hmem_fold xs hi
      exact (hxs z hz).2.2 hiz
    have hle1 := hsum_le l_hit (fun x hx ↦
      ⟨(hout_g x (List.mem_filter.mp hx).1).1,
        (hout_g x (List.mem_filter.mp hx).1).2.2.2.1, hhit_sub x hx⟩)
      (hout_pwJ.sublist List.filter_sublist)
    have hle2 : ∑ i ∈ S_w, L ^ (balls[i].1 : ℕ) * r_pos i ≤ L ^ m * ∑ i ∈ S_w, r_pos i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hL_ge1 (Nat.le_of_lt balls[i].1.isLt)) (hr_pos i).le
    have hlt3 : L ^ m * ∑ i ∈ S_w, r_pos i < L ^ m * η :=
      mul_lt_mul_of_pos_left (hok_pos S_w hSw_ok) (pow_pos hL_pos m)
    linarith

set_option maxHeartbeats 800000 in
/-- **Local-Window Seam Excision Theorem** (no global 2D radius-sum assumption):
Given `S_good : CompactSmoothSubsurface Y ∞`, `m` smooth ambient charts
`e : Fin m → OpenPartialHomeomorph Y E2` with compact cores `K : Fin m → Set E2`
(`IsCompact (K j)`, `K j ⊆ (e j).target`), and local Lipschitz boundary chart comparison
`hBdry_lip` at `S_good.ambientBoundary`:
there exist a window scale `R_win > 0` and a local density budget `η_loc > 0` (depending ONLY
on `S_good`, `e`, `K`, and `hBdry_lip`) such that for ANY finite list
`balls : List (Fin m × E2 × ℝ)` with `0 ≤ b.2.2`, `closedBall b.2.1 b.2.2 ⊆ K b.1`, and
local-window radius sum `< η_loc` in every `(e j).symm '' closedBall w R_win` (`w ∈ K j`),
local-window merging, clean-shell half-space boundary pushing across a finite boundary chart
cover of `S_good.ambientBoundary`, and batch interior excision yield
`S_p : CompactSmoothSubsurface Y ∞` with:
- `S_p.carrier ⊆ S_good.carrier`,
- `∀ b ∈ balls, Disjoint S_p.carrier ((e b.1).symm '' Metric.closedBall b.2.1 b.2.2)`,
- `S_good.twiceEulerDefect ≤ S_p.twiceEulerDefect`. -/
public theorem exists_subsurface_avoiding_locally_tiny_seam_balls
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace Plane Y] [IsManifold IP ∞ Y]
    (S_good : CompactSmoothSubsurface Y ∞)
    {m : ℕ} (e : Fin m → OpenPartialHomeomorph Y E2)
    (he_smooth : ∀ j, ContMDiffOn IP 𝓘(ℝ, E2) ∞ (e j) (e j).source)
    (he_symm_smooth : ∀ j, ContMDiffOn 𝓘(ℝ, E2) IP ∞ (e j).symm (e j).target)
    (K : Fin m → Set E2)
    (hK_comp : ∀ j, IsCompact (K j))
    (hK_sub : ∀ j, K j ⊆ (e j).target)
    (hBdry_lip :
      letI := S_good.atlas
      ∀ (x : S_good.carrier), x ∈ S_good.boundary →
        ∀ j : Fin m, x.val ∈ (e j).source →
          ∃ r_x > 0, ∃ L_x ≥ (1 : ℝ),
            ∀ y₁ y₂ : S_good.carrier,
              y₁.val ∈ (e j).source → y₂.val ∈ (e j).source →
              ‖e j y₁.val - e j x.val‖ < r_x → ‖e j y₂.val - e j x.val‖ < r_x →
              y₁ ∈ (extChartAt (𝓡∂ 2) x).source ∧ y₂ ∈ (extChartAt (𝓡∂ 2) x).source ∧
              ‖extChartAt (𝓡∂ 2) x y₁ - extChartAt (𝓡∂ 2) x y₂‖ ≤ L_x * ‖e j y₁.val - e j y₂.val‖) :
    ∃ (R_win η_loc : ℝ), 0 < R_win ∧ 0 < η_loc ∧
      ∀ (balls : List (Fin m × E2 × ℝ)),
        (∀ b ∈ balls, 0 ≤ b.2.2 ∧ Metric.closedBall b.2.1 b.2.2 ⊆ K b.1) →
        (∀ (j : Fin m) (w : E2), w ∈ K j →
          (∑ i ∈ Finset.univ.filter (fun i : Fin balls.length ↦
            (((e balls[i].1).symm '' Metric.closedBall balls[i].2.1 balls[i].2.2) ∩
              ((e j).symm '' Metric.closedBall w R_win)).Nonempty),
            balls[i].2.2) < η_loc) →
        ∃ S_p : CompactSmoothSubsurface Y ∞,
          S_p.carrier ⊆ S_good.carrier ∧
          (∀ b ∈ balls, Disjoint S_p.carrier ((e b.1).symm '' Metric.closedBall b.2.1 b.2.2)) ∧
          S_good.twiceEulerDefect ≤ S_p.twiceEulerDefect := by
  classical
  let _ : ChartedSpace (EuclideanHalfSpace 2) S_good.carrier := S_good.atlas
  let _ : IsManifold (𝓡∂ 2) ∞ S_good.carrier := S_good.isManifold_carrier
  have hrange_eq : range (𝓡∂ 2) = {v : E2 | 0 ≤ v 0} := by
    ext v; constructor
    · rintro ⟨y, rfl⟩; exact y.2
    · intro hv; exact ⟨⟨v, hv⟩, rfl⟩
  -- Step 1: Multi-chart local-window merge constants `R_max > 0`, `L ≥ 2`.
  obtain ⟨R_max, L, hRmax_pos, hL_ge2, hRmax_tgt, hmerge_loc⟩ :=
    exists_pairwise_disjoint_locally_tiny_multiChart_closedBalls_cover e he_smooth he_symm_smooth
      K hK_comp hK_sub
  have hL_pos : 0 < L := by linarith
  let R_win : ℝ := R_max
  have hRwin_pos : 0 < R_win := hRmax_pos
  -- Step 2: Finite boundary half-space chart cover of `S_good.boundary` with uniform `r_b, L_b`.
  let K_pad (j : Fin m) : Set E2 := Metric.cthickening R_win (K j)
  have hKpad_comp : ∀ j, IsCompact (K_pad j) := fun j ↦ (hK_comp j).cthickening
  have hKpad_sub : ∀ j, K_pad j ⊆ (e j).target := fun j ↦
    (Metric.cthickening_mono (by dsimp [R_win]; linarith) _).trans (hRmax_tgt j)
  have hKpad_closed : ∀ j, IsClosed ((e j).symm '' K_pad j) := fun j ↦
    ((hKpad_comp j).image_of_continuousOn ((e j).continuousOn_symm.mono (hKpad_sub j))).isClosed
  have hlocal_bdry : ∀ x : S_good.carrier, x ∈ S_good.boundary →
      ∃ r_x > 0, ∃ L_x ≥ (1 : ℝ),
        (∀ v : E2, 0 ≤ v 0 → ‖v - extChartAt (𝓡∂ 2) x x‖ < 4 * r_x →
          v ∈ (extChartAt (𝓡∂ 2) x).target) ∧
        (∀ j : Fin m,
          Disjoint (Subtype.val '' ((extChartAt (𝓡∂ 2) x).symm ''
              (Metric.closedBall (extChartAt (𝓡∂ 2) x x) (3 * r_x) ∩ {v : E2 | 0 ≤ v 0})))
            ((e j).symm '' K_pad j) ∨
          (∃ r_amb > 0, x.val ∈ (e j).source ∧
            (∀ v : E2, 0 ≤ v 0 → ‖v - extChartAt (𝓡∂ 2) x x‖ ≤ 3 * r_x →
              ((extChartAt (𝓡∂ 2) x).symm v).val ∈ (e j).source ∧
              ‖e j ((extChartAt (𝓡∂ 2) x).symm v).val - e j x.val‖ < r_amb / 2) ∧
            (∀ y₁ y₂ : S_good.carrier, y₁.val ∈ (e j).source → y₂.val ∈ (e j).source →
              ‖e j y₁.val - e j x.val‖ < r_amb → ‖e j y₂.val - e j x.val‖ < r_amb →
              y₁ ∈ (extChartAt (𝓡∂ 2) x).source ∧ y₂ ∈ (extChartAt (𝓡∂ 2) x).source ∧
              ‖extChartAt (𝓡∂ 2) x y₁ - extChartAt (𝓡∂ 2) x y₂‖ ≤ L_x * ‖e j y₁.val - e j y₂.val‖))) := by
    intro x hxB
    let ψ := extChartAt (𝓡∂ 2) x
    have htgt_nhds : ψ.target ∈ 𝓝[range (𝓡∂ 2)] (ψ x) := extChartAt_target_mem_nhdsWithin x
    rw [Metric.mem_nhdsWithin_iff] at htgt_nhds
    obtain ⟨δ₀, hδ₀, hδ₀_sub⟩ := htgt_nhds
    have hper_j : ∀ j : Fin m, ∃ r_j > 0, ∃ L_j ≥ (1 : ℝ),
        (Disjoint (Subtype.val '' (ψ.symm '' (Metric.closedBall (ψ x) (3 * r_j) ∩ {v : E2 | 0 ≤ v 0})))
          ((e j).symm '' K_pad j)) ∨
        (∃ r_amb > 0, x.val ∈ (e j).source ∧
          (∀ v : E2, 0 ≤ v 0 → ‖v - ψ x‖ ≤ 3 * r_j →
            (ψ.symm v).val ∈ (e j).source ∧ ‖e j (ψ.symm v).val - e j x.val‖ < r_amb / 2) ∧
          (∀ y₁ y₂ : S_good.carrier, y₁.val ∈ (e j).source → y₂.val ∈ (e j).source →
            ‖e j y₁.val - e j x.val‖ < r_amb → ‖e j y₂.val - e j x.val‖ < r_amb →
            y₁ ∈ ψ.source ∧ y₂ ∈ ψ.source ∧ ‖ψ y₁ - ψ y₂‖ ≤ L_j * ‖e j y₁.val - e j y₂.val‖)) := by
      intro j
      by_cases hxj : x.val ∈ (e j).symm '' K_pad j
      · have hx_src : x.val ∈ (e j).source := by
          obtain ⟨u, hu, heq⟩ := hxj; rw [← heq]; exact (e j).map_target (hKpad_sub j hu)
        obtain ⟨r_amb, hr_amb, L_j, hLj, hlip⟩ := hBdry_lip x hxB j hx_src
        have hopen_Y : IsOpen ((e j).source ∩ (e j) ⁻¹' Metric.ball (e j x.val) (r_amb / 2)) :=
          (e j).continuousOn.isOpen_inter_preimage (e j).open_source Metric.isOpen_ball
        have hcont : ContinuousWithinAt (fun v ↦ (ψ.symm v).val) (range (𝓡∂ 2)) (ψ x) :=
          continuous_subtype_val.continuousAt.comp_continuousWithinAt
            ((continuousOn_extChartAt_symm x (ψ x) (mem_extChartAt_target x)).mono_of_mem_nhdsWithin
              (extChartAt_target_mem_nhdsWithin x))
        have hx_in : (ψ.symm (ψ x)).val ∈ (e j).source ∩ (e j) ⁻¹' Metric.ball (e j x.val) (r_amb / 2) := by
          rw [ψ.left_inv (mem_extChartAt_source x)]
          exact ⟨hx_src, Metric.mem_ball_self (half_pos hr_amb)⟩
        have hpre := hcont.preimage_mem_nhdsWithin (hopen_Y.mem_nhds hx_in)
        rw [Metric.mem_nhdsWithin_iff] at hpre
        obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := hpre
        refine ⟨min (δ₀ / 8) (δ₁ / 8), lt_min (by positivity) (by positivity), L_j, hLj,
          Or.inr ⟨r_amb, hr_amb, hx_src, fun v hv0 hvn ↦ ?_, hlip⟩⟩
        have hv_ball : v ∈ Metric.ball (ψ x) δ₁ ∩ range (𝓡∂ 2) := by
          refine ⟨Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith [min_le_right (δ₀ / 8) (δ₁ / 8)]),
            hrange_eq ▸ hv0⟩
        have hv_mem := hδ₁_sub hv_ball
        exact ⟨hv_mem.1, by simpa [Metric.mem_ball, dist_eq_norm] using hv_mem.2⟩
      · have hopen_Y : IsOpen ((e j).symm '' K_pad j)ᶜ := (hKpad_closed j).isOpen_compl
        have hcont : ContinuousWithinAt (fun v ↦ (ψ.symm v).val) (range (𝓡∂ 2)) (ψ x) :=
          continuous_subtype_val.continuousAt.comp_continuousWithinAt
            ((continuousOn_extChartAt_symm x (ψ x) (mem_extChartAt_target x)).mono_of_mem_nhdsWithin
              (extChartAt_target_mem_nhdsWithin x))
        have hx_in : (ψ.symm (ψ x)).val ∈ ((e j).symm '' K_pad j)ᶜ := by
          rw [ψ.left_inv (mem_extChartAt_source x)]; exact hxj
        have hpre := hcont.preimage_mem_nhdsWithin (hopen_Y.mem_nhds hx_in)
        rw [Metric.mem_nhdsWithin_iff] at hpre
        obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := hpre
        refine ⟨min (δ₀ / 8) (δ₁ / 8), lt_min (by positivity) (by positivity), 1, le_rfl, Or.inl ?_⟩
        rw [Set.disjoint_left]
        rintro _ ⟨_, ⟨v, ⟨hvn, hv0⟩, rfl⟩, rfl⟩ hmem
        have hv_ball : v ∈ Metric.ball (ψ x) δ₁ ∩ range (𝓡∂ 2) := by
          refine ⟨Metric.mem_ball.mpr (by
            have h1 := Metric.mem_closedBall.mp hvn; linarith [min_le_right (δ₀ / 8) (δ₁ / 8)]),
            hrange_eq ▸ hv0⟩
        exact hδ₁_sub hv_ball hmem
    choose r_j hr_j L_j hLj hcase_j using hper_j
    let r_x : ℝ := if hm : m = 0 then δ₀ / 8
      else min (δ₀ / 8) ((Finset.univ.image r_j).min'
        (by have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩; exact Finset.univ_nonempty.image _))
    let L_x : ℝ := if hm : m = 0 then 1
      else (Finset.univ.image L_j).max'
        (by have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩; exact Finset.univ_nonempty.image _)
    have hr_x_pos : 0 < r_x := by
      dsimp [r_x]; split_ifs with hm
      · positivity
      · refine lt_min (by positivity) ?_
        have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image r_j) _)
        rw [← hj]; exact hr_j j
    have hr_x_le_δ : r_x ≤ δ₀ / 8 := by
      dsimp [r_x]; split_ifs
      · exact le_rfl
      · exact min_le_left _ _
    have hr_x_le_j : ∀ j : Fin m, r_x ≤ r_j j := fun j ↦ by
      have hm : m ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)
      dsimp [r_x]; rw [dite_eq_right hm]
      exact (min_le_right _ _).trans
        (Finset.min'_le (Finset.univ.image r_j) (r_j j) (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    have hL_x_ge1 : 1 ≤ L_x := by
      dsimp [L_x]; split_ifs with hm
      · exact le_rfl
      · have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
        exact (hLj ⟨0, Nat.pos_of_ne_zero hm⟩).trans
          (Finset.le_max' (Finset.univ.image L_j) _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have hL_x_ge_j : ∀ j : Fin m, L_j j ≤ L_x := fun j ↦ by
      have hm : m ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)
      dsimp [L_x]; rw [dite_eq_right hm]
      exact Finset.le_max' (Finset.univ.image L_j) (L_j j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    refine ⟨r_x, hr_x_pos, L_x, hL_x_ge1, fun v hv0 hvn ↦ ?_, fun j ↦ ?_⟩
    · exact hδ₀_sub ⟨Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith), hrange_eq ▸ hv0⟩
    · rcases hcase_j j with hdisj | ⟨r_amb, hr_amb, hx_src, hmap, hlip⟩
      · left
        refine hdisj.mono_left (Set.image_mono (Set.image_mono (Set.inter_subset_inter_left _ ?_)))
        exact Metric.closedBall_subset_closedBall (by linarith [hr_x_le_j j])
      · right
        refine ⟨r_amb, hr_amb, hx_src,
          fun v hv0 hvn ↦ hmap v hv0 (by linarith [hr_x_le_j j]),
          fun y₁ y₂ h1 h2 h3 h4 ↦ ?_⟩
        obtain ⟨s1, s2, hle⟩ := hlip y₁ y₂ h1 h2 h3 h4
        exact ⟨s1, s2, hle.trans (mul_le_mul_of_nonneg_right (hL_x_ge_j j) (norm_nonneg _))⟩
  -- Extract a finite boundary cover `F_bdry : Finset S_good.carrier` by compactness of `S_good.boundary`.
  have _ : CompactSpace S_good.carrier := isCompact_iff_compactSpace.mp S_good.isCompact_carrier
  have hB_comp : IsCompact S_good.boundary := S_good.isCompact_boundary (by decide)
  have hcov_open : ∀ x : S_good.carrier, x ∈ S_good.boundary →
      ∃ r_x > 0, ∃ L_x ≥ (1 : ℝ),
        (∀ v : E2, 0 ≤ v 0 → ‖v - extChartAt (𝓡∂ 2) x x‖ < 4 * r_x →
          v ∈ (extChartAt (𝓡∂ 2) x).target) ∧
        (∀ j : Fin m,
          Disjoint (Subtype.val '' ((extChartAt (𝓡∂ 2) x).symm ''
              (Metric.closedBall (extChartAt (𝓡∂ 2) x x) (3 * r_x) ∩ {v : E2 | 0 ≤ v 0})))
            ((e j).symm '' K_pad j) ∨
          (∃ r_amb > 0, x.val ∈ (e j).source ∧
            (∀ v : E2, 0 ≤ v 0 → ‖v - extChartAt (𝓡∂ 2) x x‖ ≤ 3 * r_x →
              ((extChartAt (𝓡∂ 2) x).symm v).val ∈ (e j).source ∧
              ‖e j ((extChartAt (𝓡∂ 2) x).symm v).val - e j x.val‖ < r_amb / 2) ∧
            (∀ y₁ y₂ : S_good.carrier, y₁.val ∈ (e j).source → y₂.val ∈ (e j).source →
              ‖e j y₁.val - e j x.val‖ < r_amb → ‖e j y₂.val - e j x.val‖ < r_amb →
              y₁ ∈ (extChartAt (𝓡∂ 2) x).source ∧ y₂ ∈ (extChartAt (𝓡∂ 2) x).source ∧
              ‖extChartAt (𝓡∂ 2) x y₁ - extChartAt (𝓡∂ 2) x y₂‖ ≤ L_x * ‖e j y₁.val - e j y₂.val‖))) :=
    hlocal_bdry
  let r_pt (x : S_good.carrier) : ℝ :=
    if hx : x ∈ S_good.boundary then (hcov_open x hx).choose else 1
  let L_pt (x : S_good.carrier) : ℝ :=
    if hx : x ∈ S_good.boundary then (hcov_open x hx).choose_spec.2.choose else 1
  let U_pt (x : S_good.carrier) : Set S_good.carrier :=
    (extChartAt (𝓡∂ 2) x).source ∩ (extChartAt (𝓡∂ 2) x) ⁻¹' Metric.ball (extChartAt (𝓡∂ 2) x x) (r_pt x)
  have hU_open : ∀ x : S_good.carrier, IsOpen (U_pt x) := fun x ↦
    (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) Metric.isOpen_ball
  have hB_sub_U : S_good.boundary ⊆ ⋃ x ∈ S_good.boundary, U_pt x := by
    intro x hx
    refine mem_iUnion₂.mpr ⟨x, hx, mem_extChartAt_source x, ?_⟩
    have hr : 0 < r_pt x := by dsimp [r_pt]; rw [dite_eq_left hx]; exact (hcov_open x hx).choose_spec.1
    exact Metric.mem_ball_self hr
  obtain ⟨F_bdry_set, hF_sub_set, hF_fin, hF_cov_set⟩ :=
    hB_comp.elim_finite_subcover_image (fun x _ ↦ hU_open x) hB_sub_U
  let F_bdry : Finset S_good.carrier := hF_fin.toFinset
  have hF_sub : ∀ x ∈ F_bdry, x ∈ S_good.boundary := fun x hx ↦
    hF_sub_set (hF_fin.mem_toFinset.mp hx)
  have hF_cov : S_good.boundary ⊆ ⋃ x ∈ F_bdry, U_pt x := fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hF_cov_set hx)
    exact mem_iUnion₂.mpr ⟨y, hF_fin.mem_toFinset.mpr hy, hxy⟩
  let cover_list : List S_good.carrier := F_bdry.toList
  have hcover_mem : ∀ ps ∈ cover_list, ps ∈ S_good.boundary := fun ps hps ↦
    hF_sub ps (Finset.mem_toList.mp hps)
  -- Uniform boundary scale `R_b > 0` and Lipschitz constant `L_b ≥ 1` across `cover_list`.
  have hUnif_bdry : ∃ (R_b L_b : ℝ), 0 < R_b ∧ 1 ≤ L_b ∧
      ∀ ps ∈ cover_list,
        R_b ≤ r_pt ps ∧ L_pt ps ≤ L_b ∧
        (∀ v : E2, 0 ≤ v 0 → ‖v - extChartAt (𝓡∂ 2) ps ps‖ < 4 * r_pt ps →
          v ∈ (extChartAt (𝓡∂ 2) ps).target) ∧
        (∀ j : Fin m,
          Disjoint (Subtype.val '' ((extChartAt (𝓡∂ 2) ps).symm ''
              (Metric.closedBall (extChartAt (𝓡∂ 2) ps ps) (3 * r_pt ps) ∩ {v : E2 | 0 ≤ v 0})))
            ((e j).symm '' K_pad j) ∨
          (∃ r_amb > 0, ps.val ∈ (e j).source ∧
            (∀ v : E2, 0 ≤ v 0 → ‖v - extChartAt (𝓡∂ 2) ps ps‖ ≤ 3 * r_pt ps →
              ((extChartAt (𝓡∂ 2) ps).symm v).val ∈ (e j).source ∧
              ‖e j ((extChartAt (𝓡∂ 2) ps).symm v).val - e j ps.val‖ < r_amb / 2) ∧
            (∀ v₁ v₂ : E2, 0 ≤ v₁ 0 → 0 ≤ v₂ 0 →
              ‖v₁ - extChartAt (𝓡∂ 2) ps ps‖ ≤ 2 * r_pt ps →
              ‖v₂ - extChartAt (𝓡∂ 2) ps ps‖ ≤ 2 * r_pt ps →
              ‖v₁ - v₂‖ ≤ R_b / 50 →
              ‖e j ((extChartAt (𝓡∂ 2) ps).symm v₁).val - e j ((extChartAt (𝓡∂ 2) ps).symm v₂).val‖ ≤ R_win / 10) ∧
            (∀ y₁ y₂ : S_good.carrier, y₁.val ∈ (e j).source → y₂.val ∈ (e j).source →
              ‖e j y₁.val - e j ps.val‖ < r_amb → ‖e j y₂.val - e j ps.val‖ < r_amb →
              y₁ ∈ (extChartAt (𝓡∂ 2) ps).source ∧ y₂ ∈ (extChartAt (𝓡∂ 2) ps).source ∧
              ‖extChartAt (𝓡∂ 2) ps y₁ - extChartAt (𝓡∂ 2) ps y₂‖ ≤ L_b * ‖e j y₁.val - e j y₂.val‖))) := by
    -- Extract a uniform small radius `δ_ps > 0` for each `ps ∈ F_bdry` by uniform continuity on compact `K_ps`.
    have hps_ex : ∀ ps ∈ F_bdry, ∃ δ_ps > 0, δ_ps ≤ r_pt ps ∧
        ∀ j : Fin m,
          Disjoint (Subtype.val '' ((extChartAt (𝓡∂ 2) ps).symm ''
              (Metric.closedBall (extChartAt (𝓡∂ 2) ps ps) (3 * r_pt ps) ∩ {v : E2 | 0 ≤ v 0})))
            ((e j).symm '' K_pad j) ∨
          (∃ r_amb > 0, ps.val ∈ (e j).source ∧
            (∀ v : E2, 0 ≤ v 0 → ‖v - extChartAt (𝓡∂ 2) ps ps‖ ≤ 3 * r_pt ps →
              ((extChartAt (𝓡∂ 2) ps).symm v).val ∈ (e j).source ∧
              ‖e j ((extChartAt (𝓡∂ 2) ps).symm v).val - e j ps.val‖ < r_amb / 2) ∧
            (∀ v₁ v₂ : E2, 0 ≤ v₁ 0 → 0 ≤ v₂ 0 →
              ‖v₁ - extChartAt (𝓡∂ 2) ps ps‖ ≤ 2 * r_pt ps →
              ‖v₂ - extChartAt (𝓡∂ 2) ps ps‖ ≤ 2 * r_pt ps →
              ‖v₁ - v₂‖ ≤ δ_ps / 50 →
              ‖e j ((extChartAt (𝓡∂ 2) ps).symm v₁).val - e j ((extChartAt (𝓡∂ 2) ps).symm v₂).val‖ ≤ R_win / 10) ∧
            (∀ y₁ y₂ : S_good.carrier, y₁.val ∈ (e j).source → y₂.val ∈ (e j).source →
              ‖e j y₁.val - e j ps.val‖ < r_amb → ‖e j y₂.val - e j ps.val‖ < r_amb →
              y₁ ∈ (extChartAt (𝓡∂ 2) ps).source ∧ y₂ ∈ (extChartAt (𝓡∂ 2) ps).source ∧
              ‖extChartAt (𝓡∂ 2) ps y₁ - extChartAt (𝓡∂ 2) ps y₂‖ ≤ L_pt ps * ‖e j y₁.val - e j y₂.val‖)) := by
      intro ps hps
      have hpsB : ps ∈ S_good.boundary := hF_sub ps hps
      have hspec := (hcov_open ps hpsB).choose_spec
      have hr_eq : r_pt ps = (hcov_open ps hpsB).choose := dite_eq_left hpsB
      have hL_eq : L_pt ps = (hcov_open ps hpsB).choose_spec.2.choose := dite_eq_left hpsB
      have hr_pos : 0 < r_pt ps := hr_eq ▸ hspec.1
      have hspec2 := hspec.2.choose_spec
      have htgt_ps : ∀ v : E2, 0 ≤ v 0 → ‖v - extChartAt (𝓡∂ 2) ps ps‖ < 4 * r_pt ps →
          v ∈ (extChartAt (𝓡∂ 2) ps).target := hr_eq ▸ hspec2.2.1
      have hcase_ps := hspec2.2.2
      let K_ps : Set E2 := Metric.closedBall (extChartAt (𝓡∂ 2) ps ps) (2 * r_pt ps) ∩ {v : E2 | 0 ≤ v 0}
      have hKps_comp : IsCompact K_ps :=
        (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0))
      have hKps_sub_tgt : K_ps ⊆ (extChartAt (𝓡∂ 2) ps).target := fun v ⟨hvn, hv0⟩ ↦
        htgt_ps v hv0 (by have h1 := Metric.mem_closedBall.mp hvn; rw [dist_eq_norm] at h1; linarith)
      have hper_j : ∀ j : Fin m, ∃ δ_j > 0,
          Disjoint (Subtype.val '' ((extChartAt (𝓡∂ 2) ps).symm ''
              (Metric.closedBall (extChartAt (𝓡∂ 2) ps ps) (3 * r_pt ps) ∩ {v : E2 | 0 ≤ v 0})))
            ((e j).symm '' K_pad j) ∨
          (∃ r_amb > 0, ps.val ∈ (e j).source ∧
            (∀ v : E2, 0 ≤ v 0 → ‖v - extChartAt (𝓡∂ 2) ps ps‖ ≤ 3 * r_pt ps →
              ((extChartAt (𝓡∂ 2) ps).symm v).val ∈ (e j).source ∧
              ‖e j ((extChartAt (𝓡∂ 2) ps).symm v).val - e j ps.val‖ < r_amb / 2) ∧
            (∀ v₁ v₂ : E2, 0 ≤ v₁ 0 → 0 ≤ v₂ 0 →
              ‖v₁ - extChartAt (𝓡∂ 2) ps ps‖ ≤ 2 * r_pt ps →
              ‖v₂ - extChartAt (𝓡∂ 2) ps ps‖ ≤ 2 * r_pt ps →
              ‖v₁ - v₂‖ ≤ δ_j / 50 →
              ‖e j ((extChartAt (𝓡∂ 2) ps).symm v₁).val - e j ((extChartAt (𝓡∂ 2) ps).symm v₂).val‖ ≤ R_win / 10) ∧
            (∀ y₁ y₂ : S_good.carrier, y₁.val ∈ (e j).source → y₂.val ∈ (e j).source →
              ‖e j y₁.val - e j ps.val‖ < r_amb → ‖e j y₂.val - e j ps.val‖ < r_amb →
              y₁ ∈ (extChartAt (𝓡∂ 2) ps).source ∧ y₂ ∈ (extChartAt (𝓡∂ 2) ps).source ∧
              ‖extChartAt (𝓡∂ 2) ps y₁ - extChartAt (𝓡∂ 2) ps y₂‖ ≤ L_pt ps * ‖e j y₁.val - e j y₂.val‖)) := by
        intro j
        rcases hcase_ps j with hdisj | ⟨r_amb, hr_amb, hx_src, hmap, hlip⟩
        · exact ⟨1, one_pos, Or.inl (hr_eq ▸ hdisj)⟩
        · rw [← hr_eq] at hmap
          rw [← hL_eq] at hlip
          have hcont : ContinuousOn (fun v ↦ e j ((extChartAt (𝓡∂ 2) ps).symm v).val) K_ps := by
            have h1 : ContinuousOn (fun v ↦ ((extChartAt (𝓡∂ 2) ps).symm v).val) K_ps :=
              continuous_subtype_val.comp_continuousOn ((continuousOn_extChartAt_symm ps).mono hKps_sub_tgt)
            refine (e j).continuousOn.comp h1 (fun v ⟨hvn, hv0⟩ ↦ (hmap v hv0 (by
              have h1' := Metric.mem_closedBall.mp hvn; rw [dist_eq_norm] at h1'; linarith)).1)
          have huc := hKps_comp.uniformContinuousOn_of_continuous hcont
          obtain ⟨δ_u, hδu_pos, hδu⟩ := Metric.uniformContinuousOn_iff.mp huc (R_win / 10) (by positivity)
          refine ⟨25 * δ_u, by positivity, Or.inr ⟨r_amb, hr_amb, hx_src, hmap, fun v₁ v₂ h01 h02 hn1 hn2 hd ↦ ?_, hlip⟩⟩
          have hv1 : v₁ ∈ K_ps := ⟨Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hn1), h01⟩
          have hv2 : v₂ ∈ K_ps := ⟨Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hn2), h02⟩
          have hlt := hδu v₁ hv1 v₂ hv2 (by rw [dist_eq_norm]; linarith)
          rw [dist_eq_norm] at hlt; exact hlt.le
      choose δ_j hδj_pos hcase_j using hper_j
      let δ_ps : ℝ := if hm : m = 0 then r_pt ps
        else min (r_pt ps) ((Finset.univ.image δ_j).min'
          (by have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩; exact Finset.univ_nonempty.image _))
      have hδps_pos : 0 < δ_ps := by
        dsimp [δ_ps]; split_ifs with hm
        · exact hr_pos
        · refine lt_min hr_pos ?_
          have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image δ_j) _)
          rw [← hj]; exact hδj_pos j
      have hδps_le : δ_ps ≤ r_pt ps := by
        dsimp [δ_ps]; split_ifs
        · exact le_rfl
        · exact min_le_left _ _
      refine ⟨δ_ps, hδps_pos, hδps_le, fun j ↦ ?_⟩
      rcases hcase_j j with hdisj | ⟨r_amb, hr_amb, hx_src, hmap, huc_j, hlip⟩
      · exact Or.inl hdisj
      · have hδ_le_j : δ_ps ≤ δ_j j := by
          have hm : m ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)
          dsimp [δ_ps]; rw [dite_eq_right hm]
          exact (min_le_right _ _).trans
            (Finset.min'_le (Finset.univ.image δ_j) (δ_j j) (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
        exact Or.inr ⟨r_amb, hr_amb, hx_src, hmap,
          fun v₁ v₂ h01 h02 hn1 hn2 hd ↦ huc_j v₁ v₂ h01 h02 hn1 hn2 (by linarith), hlip⟩
    by_cases hF_emp : F_bdry = ∅
    · refine ⟨1, 1, one_pos, le_rfl, fun ps hps ↦ ?_⟩
      have : ps ∈ F_bdry := Finset.mem_toList.mp hps
      rw [hF_emp] at this; exact (Finset.notMem_empty _ this).elim
    · have hF_ne : F_bdry.Nonempty := Finset.nonempty_iff_ne_empty.mpr hF_emp
      let δ_fn (ps : S_good.carrier) : ℝ := if h : ps ∈ F_bdry then (hps_ex ps h).choose else 1
      let S_δ := F_bdry.image δ_fn
      let S_Lb := F_bdry.image L_pt
      let R_b : ℝ := S_δ.min' (hF_ne.image _)
      let L_b : ℝ := max 1 (S_Lb.max' (hF_ne.image _))
      have hRb_pos : 0 < R_b := by
        obtain ⟨ps, hps, hpeq⟩ := Finset.mem_image.mp (Finset.min'_mem S_δ (hF_ne.image _))
        dsimp [R_b]; rw [← hpeq]; dsimp [δ_fn]; rw [dite_eq_left hps]; exact (hps_ex ps hps).choose_spec.1
      refine ⟨R_b, L_b, hRb_pos, le_max_left _ _, fun ps hps_l ↦ ?_⟩
      have hps : ps ∈ F_bdry := Finset.mem_toList.mp hps_l
      have hpsB : ps ∈ S_good.boundary := hF_sub ps hps
      have hRb_le : R_b ≤ δ_fn ps := Finset.min'_le S_δ _ (Finset.mem_image_of_mem _ hps)
      have hLb_ge : L_pt ps ≤ L_b := (Finset.le_max' S_Lb _ (Finset.mem_image_of_mem _ hps)).trans (le_max_right _ _)
      have hsp := (hps_ex ps hps).choose_spec
      have hδ_eq : δ_fn ps = (hps_ex ps hps).choose := by dsimp [δ_fn]; rw [dite_eq_left hps]
      refine ⟨hRb_le.trans (hδ_eq ▸ hsp.2.1), hLb_ge, ?_, fun j ↦ ?_⟩
      · dsimp [r_pt]; rw [dite_eq_left hpsB]; exact (hcov_open ps hpsB).choose_spec.2.choose_spec.2.1
      · rcases hsp.2.2 j with hdisj | ⟨r_amb, hr_amb, hx_src, hmap, huc_j, hlip⟩
        · exact Or.inl hdisj
        · refine Or.inr ⟨r_amb, hr_amb, hx_src, hmap,
            fun v₁ v₂ h01 h02 hn1 hn2 hd ↦ huc_j v₁ v₂ h01 h02 hn1 hn2 (by linarith [hδ_eq ▸ hRb_le]),
            fun y₁ y₂ h1 h2 h3 h4 ↦ ?_⟩
          obtain ⟨s1, s2, hle⟩ := hlip y₁ y₂ h1 h2 h3 h4
          exact ⟨s1, s2, hle.trans (mul_le_mul_of_nonneg_right hLb_ge (norm_nonneg _))⟩
  obtain ⟨R_b, L_b, hRb_pos, hLb_ge1, hcover_prop⟩ := hUnif_bdry
  -- Also collect a uniform minimum `r_amb_min > 0` over the non-disjoint `(ps, j)` pairs so every merged
  -- ball touching `K_ps` stays strictly inside `ball (e j ps.val) r_amb`.
  have hr_amb_unif : ∃ r_a > 0, ∀ ps ∈ cover_list, ∀ j : Fin m,
      Disjoint (Subtype.val '' ((extChartAt (𝓡∂ 2) ps).symm ''
          (Metric.closedBall (extChartAt (𝓡∂ 2) ps ps) (3 * r_pt ps) ∩ {v : E2 | 0 ≤ v 0})))
        ((e j).symm '' K_pad j) ∨
      (ps.val ∈ (e j).source ∧
        (∀ v : E2, 0 ≤ v 0 → ‖v - extChartAt (𝓡∂ 2) ps ps‖ ≤ 3 * r_pt ps →
          ((extChartAt (𝓡∂ 2) ps).symm v).val ∈ (e j).source) ∧
        (∀ v₁ v₂ : E2, 0 ≤ v₁ 0 → 0 ≤ v₂ 0 →
          ‖v₁ - extChartAt (𝓡∂ 2) ps ps‖ ≤ 2 * r_pt ps →
          ‖v₂ - extChartAt (𝓡∂ 2) ps ps‖ ≤ 2 * r_pt ps →
          ‖v₁ - v₂‖ ≤ R_b / 50 →
          ‖e j ((extChartAt (𝓡∂ 2) ps).symm v₁).val - e j ((extChartAt (𝓡∂ 2) ps).symm v₂).val‖ ≤ R_win / 10) ∧
        (∀ y₁ y₂ : S_good.carrier,
          (∃ v : E2, 0 ≤ v 0 ∧ ‖v - extChartAt (𝓡∂ 2) ps ps‖ ≤ 3 * r_pt ps ∧ y₁ = (extChartAt (𝓡∂ 2) ps).symm v) →
          y₂.val ∈ (e j).source → ‖e j y₂.val - e j y₁.val‖ < r_a →
          y₁ ∈ (extChartAt (𝓡∂ 2) ps).source ∧ y₂ ∈ (extChartAt (𝓡∂ 2) ps).source ∧
          ‖extChartAt (𝓡∂ 2) ps y₁ - extChartAt (𝓡∂ 2) ps y₂‖ ≤ L_b * ‖e j y₁.val - e j y₂.val‖)) := by
    let P_nd (ps : S_good.carrier) (j : Fin m) : Prop :=
      ∃ r_amb > 0, ps.val ∈ (e j).source ∧
        (∀ v : E2, 0 ≤ v 0 → ‖v - extChartAt (𝓡∂ 2) ps ps‖ ≤ 3 * r_pt ps →
          ((extChartAt (𝓡∂ 2) ps).symm v).val ∈ (e j).source ∧
          ‖e j ((extChartAt (𝓡∂ 2) ps).symm v).val - e j ps.val‖ < r_amb / 2) ∧
        (∀ y₁ y₂ : S_good.carrier, y₁.val ∈ (e j).source → y₂.val ∈ (e j).source →
          ‖e j y₁.val - e j ps.val‖ < r_amb → ‖e j y₂.val - e j ps.val‖ < r_amb →
          y₁ ∈ (extChartAt (𝓡∂ 2) ps).source ∧ y₂ ∈ (extChartAt (𝓡∂ 2) ps).source ∧
          ‖extChartAt (𝓡∂ 2) ps y₁ - extChartAt (𝓡∂ 2) ps y₂‖ ≤ L_b * ‖e j y₁.val - e j y₂.val‖)
    let r_pair (p : S_good.carrier × Fin m) : ℝ :=
      if hnd : P_nd p.1 p.2 then hnd.choose / 2 else 1
    let pairs : Finset (S_good.carrier × Fin m) := F_bdry ×ˢ Finset.univ
    by_cases hpe : pairs = ∅
    · refine ⟨1, one_pos, fun ps hps j ↦ ?_⟩
      have : (ps, j) ∈ pairs := Finset.mem_product.mpr ⟨Finset.mem_toList.mp hps, Finset.mem_univ j⟩
      rw [hpe] at this; exact (Finset.notMem_empty _ this).elim
    · have hpne : pairs.Nonempty := Finset.nonempty_iff_ne_empty.mpr hpe
      let S_ra := pairs.image r_pair
      let r_a : ℝ := S_ra.min' (hpne.image _)
      have hra_pos : 0 < r_a := by
        obtain ⟨p, _, hpeq⟩ := Finset.mem_image.mp (Finset.min'_mem S_ra (hpne.image _))
        dsimp [r_a]; rw [← hpeq]; dsimp only [r_pair]
        by_cases hnd : P_nd p.1 p.2
        · rw [dite_eq_left hnd]; exact half_pos hnd.choose_spec.1
        · rw [dite_eq_right hnd]; exact one_pos
      refine ⟨r_a, hra_pos, fun ps hps j ↦ ?_⟩
      rcases (hcover_prop ps hps).2.2.2 j with hdisj | ⟨r_amb, hr_amb, hx_src, hmap, huc_j, hlip⟩
      · exact Or.inl hdisj
      · refine Or.inr ⟨hx_src, fun v hv0 hvn ↦ (hmap v hv0 hvn).1, huc_j,
          fun y₁ y₂ ⟨v, hv0, hvn, hy1_eq⟩ hy2_src hdist ↦ ?_⟩
        have hnd : P_nd ps j := ⟨r_amb, hr_amb, hx_src, hmap, hlip⟩
        have hra_le : r_a ≤ hnd.choose / 2 := by
          have hmem_p : (ps, j) ∈ pairs := Finset.mem_product.mpr ⟨Finset.mem_toList.mp hps, Finset.mem_univ j⟩
          have h1 : r_a ≤ r_pair (ps, j) := Finset.min'_le S_ra (r_pair (ps, j)) (Finset.mem_image_of_mem _ hmem_p)
          have h2 : r_pair (ps, j) = hnd.choose / 2 := dite_eq_left hnd
          exact h1.trans_eq h2
        have hsp := hnd.choose_spec
        have hy1_info := hsp.2.2.1 v hv0 hvn
        rw [← hy1_eq] at hy1_info
        have hy1_lt : ‖e j y₁.val - e j ps.val‖ < hnd.choose := by linarith [hy1_info.2, hsp.1]
        have hy2_lt : ‖e j y₂.val - e j ps.val‖ < hnd.choose := by
          have htri := dist_triangle (e j y₂.val) (e j y₁.val) (e j ps.val)
          rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at htri
          linarith [hy1_info.2, hdist, hra_le]
        exact hsp.2.2.2 y₁ y₂ hy1_info.1 hy2_src hy1_lt hy2_lt
  obtain ⟨r_a, hra_pos, hcover_amb⟩ := hr_amb_unif
  -- Step 3: Set `η_loc > 0` small enough for BOTH multi-chart local-window merge AND clean-shell push.
  let η_loc : ℝ := min (R_win / (1000 * L ^ (m + 1)))
    (min (r_a / (4 * L ^ m)) (R_b / (4000 * L_b * L ^ (m + 1))))
  have hη_loc_pos : 0 < η_loc :=
    lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨R_win, η_loc, hRwin_pos, hη_loc_pos, fun balls hballs hloc ↦ ?_⟩
  -- Step 4: Multi-chart local-window merge of `balls` into pairwise-disjoint `l'`.
  obtain ⟨l', hl'_val, hl'_pw, hl'_cov, hl'_loc⟩ :=
    hmerge_loc R_win η_loc hRwin_pos le_rfl hη_loc_pos (min_le_left _ _) balls hballs hloc
  let U_bad : Set Y := ⋃ b ∈ l', (e b.1).symm '' Metric.closedBall b.2.1 b.2.2
  have hl'_rad_ra : ∀ b ∈ l', 2 * b.2.2 < r_a := by
    intro b hb
    have h1 : L ^ m * η_loc ≤ r_a / 4 := by
      calc L ^ m * η_loc ≤ L ^ m * (r_a / (4 * L ^ m)) :=
            mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _))
              (pow_nonneg hL_pos.le m)
        _ = r_a / 4 := by field_simp [(pow_pos hL_pos m).ne']
    linarith [(hl'_val b hb).2.1]
  have hl'_rad_Rb : L ^ m * η_loc ≤ R_b / (4000 * L_b * L) := by
    calc L ^ m * η_loc ≤ L ^ m * (R_b / (4000 * L_b * L ^ (m + 1))) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
            (pow_nonneg hL_pos.le m)
      _ = R_b / (4000 * L_b * L) := by rw [pow_succ]; field_simp [(pow_pos hL_pos m).ne', hL_pos.ne', (by linarith : L_b ≠ 0)]
  have hl'_sub_pad : ∀ b ∈ l', Metric.closedBall b.2.1 b.2.2 ⊆ K_pad b.1 := by
    intro b hb v hv
    obtain ⟨z, hzB, hzK⟩ := (hl'_val b hb).2.2.1
    refine Metric.mem_cthickening_of_dist_le v z R_win (K b.1) hzK ?_
    have h1 := Metric.mem_closedBall.mp hv
    have h2 := Metric.mem_closedBall.mp hzB
    have htri := dist_triangle v b.2.1 z
    rw [dist_comm b.2.1 z] at htri
    have h3 : L ^ m * η_loc ≤ R_win / 1000 := by
      calc L ^ m * η_loc ≤ L ^ m * (R_win / (1000 * L ^ (m + 1))) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (pow_nonneg hL_pos.le m)
        _ = R_win / (1000 * L) := by rw [pow_succ]; field_simp [(pow_pos hL_pos m).ne', hL_pos.ne']
        _ ≤ R_win / 1000 := div_le_div_of_nonneg_left hRwin_pos.le (by norm_num) (by linarith)
    linarith [(hl'_val b hb).2.1]
  -- Step 5: Single boundary-chart clean-shell self-map `h_ps : S_good.carrier → S_good.carrier`.
  have hstep_bdry : ∀ ps ∈ cover_list,
      ∃ h_ps : S_good.carrier → S_good.carrier,
        Function.Injective h_ps ∧
        ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ h_ps ∧
        (∀ x : S_good.carrier, h_ps x ≠ x → (h_ps x).val ∉ U_bad) ∧
        (∀ x : S_good.carrier, x ∈ S_good.boundary → x ∈ U_pt ps → (h_ps x).val ∉ U_bad) := by
    intro ps hps
    let ψ := extChartAt (𝓡∂ 2) ps
    have hps_p := hcover_prop ps hps
    have hRb_le_r : R_b ≤ r_pt ps := hps_p.1
    have htgt_ps := hps_p.2.2.1
    let K_ps : Set E2 := Metric.closedBall (ψ ps) (2 * r_pt ps) ∩ {v : E2 | 0 ≤ v 0}
    let B_ps : Set E2 := Metric.closedBall (ψ ps) (r_pt ps) ∩ {v : E2 | v 0 = 0}
    -- Pull back every `b ∈ l'` meeting `ψ.symm '' K_ps` to a closed ball in `ψ`.
    let l'_near := l'.filter (fun b ↦ decide ((Subtype.val '' (ψ.symm '' K_ps) ∩
      ((e b.1).symm '' Metric.closedBall b.2.1 b.2.2)).Nonempty))
    have hnear_ex : ∀ b ∈ l'_near,
        ∃ v_b : E2, v_b ∈ K_ps ∧ (ψ.symm v_b).val ∈ (e b.1).symm '' Metric.closedBall b.2.1 b.2.2 ∧
        ∀ x : S_good.carrier, x.val ∈ (e b.1).symm '' Metric.closedBall b.2.1 b.2.2 →
          x ∈ ψ.source ∧ ‖ψ x - v_b‖ ≤ 2 * L_b * b.2.2 := by
      intro b hb
      have hb' : b ∈ l' := (List.mem_filter.mp hb).1
      have hmeet : (Subtype.val '' (ψ.symm '' K_ps) ∩
          ((e b.1).symm '' Metric.closedBall b.2.1 b.2.2)).Nonempty :=
        of_decide_eq_true (List.mem_filter.mp hb).2
      obtain ⟨_, ⟨_, ⟨v_b, hv_K, rfl⟩, rfl⟩, hvb_B⟩ := hmeet
      refine ⟨v_b, hv_K, hvb_B, fun x hxB ↦ ?_⟩
      have hcase := hcover_amb ps hps b.1
      rcases hcase with hdisj | ⟨_, hsrc_v, _, hlip_v⟩
      · exfalso
        have hvb_3 : v_b ∈ Metric.closedBall (ψ ps) (3 * r_pt ps) ∩ {v : E2 | 0 ≤ v 0} :=
          ⟨Metric.closedBall_subset_closedBall (by linarith) hv_K.1, hv_K.2⟩
        have hvb_pad : (ψ.symm v_b).val ∈ (e b.1).symm '' K_pad b.1 := by
          obtain ⟨u, hu, heq⟩ := hvb_B; exact ⟨u, hl'_sub_pad b hb' hu, heq⟩
        exact Set.disjoint_left.mp hdisj ⟨ψ.symm v_b, ⟨v_b, hvb_3, rfl⟩, rfl⟩ hvb_pad
      · obtain ⟨u₁, hu₁, heq₁⟩ := hvb_B
        obtain ⟨u₂, hu₂, heq₂⟩ := hxB
        have hx_src : x.val ∈ (e b.1).source := heq₂ ▸ (e b.1).map_target ((hl'_val b hb').2.2.2 hu₂)
        have he1 : e b.1 (ψ.symm v_b).val = u₁ := by
          rw [← heq₁, (e b.1).right_inv ((hl'_val b hb').2.2.2 hu₁)]
        have he2 : e b.1 x.val = u₂ := by
          rw [← heq₂, (e b.1).right_inv ((hl'_val b hb').2.2.2 hu₂)]
        have hdu : ‖e b.1 x.val - e b.1 (ψ.symm v_b).val‖ ≤ 2 * b.2.2 := by
          rw [he1, he2]
          have h1 := Metric.mem_closedBall.mp hu₁
          have h2 := Metric.mem_closedBall.mp hu₂
          have htri := dist_triangle u₂ b.2.1 u₁
          rw [dist_comm b.2.1 u₁] at htri; rw [← dist_eq_norm]; linarith
        have hdist_lt : ‖e b.1 x.val - e b.1 (ψ.symm v_b).val‖ < r_a :=
          hdu.trans_lt (hl'_rad_ra b hb')
        have hv_le3 : ‖v_b - ψ ps‖ ≤ 3 * r_pt ps := by
          have h1 := Metric.mem_closedBall.mp hv_K.1; rw [dist_eq_norm] at h1; linarith
        obtain ⟨_, hx_ψ, hlip_x⟩ := hlip_v (ψ.symm v_b) x ⟨v_b, hv_K.2, hv_le3, rfl⟩ hx_src hdist_lt
        have hψv : ψ (ψ.symm v_b) = v_b := ψ.right_inv (htgt_ps v_b hv_K.2 (by linarith))
        rw [hψv] at hlip_x
        rw [norm_sub_rev v_b (ψ x)] at hlip_x
        rw [norm_sub_rev (e b.1 (ψ.symm v_b).val) (e b.1 x.val)] at hlip_x
        exact ⟨hx_ψ, hlip_x.trans (by nlinarith [hLb_ge1])⟩
    let v_fn (b : Fin m × E2 × ℝ) : E2 :=
      if h : b ∈ l'_near then (hnear_ex b h).choose else 0
    let bad_ps : List (E2 × ℝ) := l'_near.map (fun b ↦ (v_fn b, 2 * L_b * b.2.2))
    -- Pick a boundary center `p ∈ B_ps` for each `b ∈ l'_near` touching `B_ps`.
    let l'_bdry := l'_near.filter (fun b ↦ decide ((Subtype.val '' (ψ.symm '' B_ps) ∩
      ((e b.1).symm '' Metric.closedBall b.2.1 b.2.2)).Nonempty))
    let p_fn (b : Fin m × E2 × ℝ) : E2 :=
      if h : (Subtype.val '' (ψ.symm '' B_ps) ∩
          ((e b.1).symm '' Metric.closedBall b.2.1 b.2.2)).Nonempty then
        (h.choose_spec.1.choose_spec.1.choose)
      else 0
    let centers_ps : List E2 := l'_bdry.map p_fn
    have hcenters_B : ∀ p ∈ centers_ps, p ∈ B_ps := by
      intro p hp
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
      have hne : (Subtype.val '' (ψ.symm '' B_ps) ∩
          ((e b.1).symm '' Metric.closedBall b.2.1 b.2.2)).Nonempty :=
        of_decide_eq_true (List.mem_filter.mp hb).2
      dsimp [p_fn]; rw [dite_eq_left hne]
      exact hne.choose_spec.1.choose_spec.1.choose_spec.1
    have hcenters_0 : ∀ p ∈ centers_ps, p 0 = 0 := fun p hp ↦ (hcenters_B p hp).2
    -- Local-window bound for `bad_ps` around every `p ∈ centers_ps`.
    have hbad_loc : ∀ p ∈ centers_ps,
        ((bad_ps.filter (fun q ↦ decide ((Metric.closedBall q.1 q.2 ∩
          Metric.closedBall p (R_b / 50)).Nonempty))).map Prod.snd).sum < R_b / 1000 := by
      intro p hp
      have hpB : p ∈ B_ps := hcenters_B p hp
      have hp_2r : ‖p - ψ ps‖ ≤ 2 * r_pt ps := by
        have h1 := Metric.mem_closedBall.mp hpB.1; rw [dist_eq_norm] at h1; linarith
      let l'_hit := l'_near.filter (fun b ↦ decide ((Metric.closedBall (v_fn b) (2 * L_b * b.2.2) ∩
        Metric.closedBall p (R_b / 50)).Nonempty))
      have hmap_eq : ((bad_ps.filter (fun q ↦ decide ((Metric.closedBall q.1 q.2 ∩
          Metric.closedBall p (R_b / 50)).Nonempty))).map Prod.snd).sum =
          2 * L_b * (l'_hit.map (fun b ↦ b.2.2)).sum := by
        dsimp [bad_ps, l'_hit]
        rw [List.filter_map, List.map_map]
        have hmul : ∀ (xs : List (Fin m × E2 × ℝ)),
            (xs.map (fun b ↦ 2 * L_b * b.2.2)).sum = 2 * L_b * (xs.map (fun b ↦ b.2.2)).sum := by
          intro xs; induction xs with
          | nil => simp
          | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring
        exact hmul _
      rw [hmap_eq]
      -- If `l'_hit = []`, the sum is `0 < R_b / 1000`.
      by_cases hhit_emp : l'_hit = []
      · rw [hhit_emp]; simp; positivity
      · -- Otherwise pick `b₀ ∈ l'_hit`; `b₀` gives an anchor `w₀ ∈ K b₀.1` with ALL `b ∈ l'_hit`
        -- meeting `(e b₀.1).symm '' closedBall w₀ (R_win / 2)`!
        obtain ⟨b₀, hb₀_hit⟩ := List.exists_mem_of_ne_nil l'_hit hhit_emp
        have hb₀_near : b₀ ∈ l'_near := (List.mem_filter.mp hb₀_hit).1
        have hb₀' : b₀ ∈ l' := (List.mem_filter.mp hb₀_near).1
        obtain ⟨w₀, hw₀B, hw₀K⟩ := (hl'_val b₀ hb₀').2.2.1
        have hcase₀ := hcover_amb ps hps b₀.1
        have hnd₀ : ps.val ∈ (e b₀.1).source ∧
            (∀ v : E2, 0 ≤ v 0 → ‖v - ψ ps‖ ≤ 3 * r_pt ps → (ψ.symm v).val ∈ (e b₀.1).source) ∧
            (∀ v₁ v₂ : E2, 0 ≤ v₁ 0 → 0 ≤ v₂ 0 → ‖v₁ - ψ ps‖ ≤ 2 * r_pt ps → ‖v₂ - ψ ps‖ ≤ 2 * r_pt ps →
              ‖v₁ - v₂‖ ≤ R_b / 50 →
              ‖e b₀.1 (ψ.symm v₁).val - e b₀.1 (ψ.symm v₂).val‖ ≤ R_win / 10) := by
          rcases hcase₀ with hdisj | ⟨h1, h2, h3, _⟩
          · exfalso
            have hv0 := (hnear_ex b₀ hb₀_near).choose_spec
            have hvb_3 : (hnear_ex b₀ hb₀_near).choose ∈
                Metric.closedBall (ψ ps) (3 * r_pt ps) ∩ {v : E2 | 0 ≤ v 0} :=
              ⟨Metric.closedBall_subset_closedBall (by linarith) hv0.1.1, hv0.1.2⟩
            obtain ⟨u, hu, heq⟩ := hv0.2.1
            exact Set.disjoint_left.mp hdisj ⟨ψ.symm _, ⟨_, hvb_3, rfl⟩, rfl⟩
              ⟨u, hl'_sub_pad b₀ hb₀' hu, heq⟩
          · exact ⟨h1, h2, h3⟩
        -- Every `b ∈ l'_hit` meets `(e b₀.1).symm '' closedBall w₀ (R_win / 2)`.
        have hhit_sub_loc : ∀ b ∈ l'_hit,
            (((e b.1).symm '' Metric.closedBall b.2.1 b.2.2) ∩
              ((e b₀.1).symm '' Metric.closedBall w₀ (R_win / 2))).Nonempty := by
          intro b hb_hit
          have hb_near : b ∈ l'_near := (List.mem_filter.mp hb_hit).1
          have hb' : b ∈ l' := (List.mem_filter.mp hb_near).1
          have hvb_spec := (hnear_ex b hb_near).choose_spec
          have hvb_eq : v_fn b = (hnear_ex b hb_near).choose := by dsimp [v_fn]; rw [dite_eq_left hb_near]
          have hmeet_p : (Metric.closedBall (v_fn b) (2 * L_b * b.2.2) ∩
              Metric.closedBall p (R_b / 50)).Nonempty :=
            of_decide_eq_true (List.mem_filter.mp hb_hit).2
          obtain ⟨q_pt, hq1, hq2⟩ := hmeet_p
          -- Split `v_fn b - p` into 2 steps of length `≤ R_b / 50` via midpoint.
          have hp0 : p 0 = 0 := hpB.2
          let mid_b : E2 := (1 / 2 : ℝ) • (v_fn b + p)
          have hv_mid_0 : 0 ≤ mid_b 0 := by
            have h1 : 0 ≤ (v_fn b) 0 := hvb_eq ▸ hvb_spec.1.2
            have h2 : 0 ≤ p 0 := by linarith [hp0]
            simp only [mid_b, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; linarith
          have hv_b_2r : ‖v_fn b - ψ ps‖ ≤ 2 * r_pt ps := by
            have h1 := Metric.mem_closedBall.mp (hvb_eq ▸ hvb_spec.1.1); rw [dist_eq_norm] at h1; exact h1
          have hv_mid_2r : ‖mid_b - ψ ps‖ ≤ 2 * r_pt ps := by
            have h1 : mid_b - ψ ps = (1 / 2 : ℝ) • (v_fn b - ψ ps) + (1 / 2 : ℝ) • (p - ψ ps) := by
              ext i; simp [mid_b]; ring
            rw [h1]
            calc ‖(1 / 2 : ℝ) • (v_fn b - ψ ps) + (1 / 2 : ℝ) • (p - ψ ps)‖
                ≤ ‖(1 / 2 : ℝ) • (v_fn b - ψ ps)‖ + ‖(1 / 2 : ℝ) • (p - ψ ps)‖ := norm_add_le _ _
              _ = (1 / 2 : ℝ) * ‖v_fn b - ψ ps‖ + (1 / 2 : ℝ) * ‖p - ψ ps‖ := by
                  simp [norm_smul]
              _ ≤ 2 * r_pt ps := by linarith
          have hdist_vp : ‖v_fn b - p‖ ≤ R_b / 25 := by
            have h1 := Metric.mem_closedBall.mp hq1
            have h2 := Metric.mem_closedBall.mp hq2
            have htri := dist_triangle (v_fn b) q_pt p
            rw [dist_comm (v_fn b) q_pt] at htri
            have hrad : 2 * L_b * b.2.2 < R_b / 2000 := by
              have h1' : b.2.2 < L ^ m * η_loc := (hl'_val b hb').2.1
              have h2' : 2 * L_b * (L ^ m * η_loc) ≤ R_b / 2000 := by
                calc 2 * L_b * (L ^ m * η_loc)
                    ≤ 2 * L_b * (R_b / (4000 * L_b * L)) :=
                      mul_le_mul_of_nonneg_left hl'_rad_Rb (by linarith)
                  _ = R_b / (2000 * L) := by field_simp [(by linarith : L_b ≠ 0), hL_pos.ne']; ring
                  _ ≤ R_b / 2000 := div_le_div_of_nonneg_left hRb_pos.le (by norm_num) (by linarith)
              nlinarith
            rw [← dist_eq_norm]; linarith
          have hstep1 : ‖v_fn b - mid_b‖ ≤ R_b / 50 := by
            have : v_fn b - mid_b = (1 / 2 : ℝ) • (v_fn b - p) := by ext i; simp [mid_b]; ring
            rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
          have hstep2 : ‖mid_b - p‖ ≤ R_b / 50 := by
            have : mid_b - p = (1 / 2 : ℝ) • (v_fn b - p) := by ext i; simp [mid_b]; ring
            rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
          -- Same 2-step bound for `v_fn b₀` to `p`!
          have hvb₀_spec := (hnear_ex b₀ hb₀_near).choose_spec
          have hvb₀_eq : v_fn b₀ = (hnear_ex b₀ hb₀_near).choose := by dsimp [v_fn]; rw [dite_eq_left hb₀_near]
          have hmeet_p₀ : (Metric.closedBall (v_fn b₀) (2 * L_b * b₀.2.2) ∩
              Metric.closedBall p (R_b / 50)).Nonempty :=
            of_decide_eq_true (List.mem_filter.mp hb₀_hit).2
          obtain ⟨q₀, hq₀1, hq₀2⟩ := hmeet_p₀
          let mid_b₀ : E2 := (1 / 2 : ℝ) • (v_fn b₀ + p)
          have hv₀_mid_0 : 0 ≤ mid_b₀ 0 := by
            have h1 : 0 ≤ (v_fn b₀) 0 := hvb₀_eq ▸ hvb₀_spec.1.2
            have h2 : 0 ≤ p 0 := by linarith [hp0]
            simp only [mid_b₀, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; linarith
          have hv₀_2r : ‖v_fn b₀ - ψ ps‖ ≤ 2 * r_pt ps := by
            have h1 := Metric.mem_closedBall.mp (hvb₀_eq ▸ hvb₀_spec.1.1); rw [dist_eq_norm] at h1; exact h1
          have hv₀_mid_2r : ‖mid_b₀ - ψ ps‖ ≤ 2 * r_pt ps := by
            have h1 : mid_b₀ - ψ ps = (1 / 2 : ℝ) • (v_fn b₀ - ψ ps) + (1 / 2 : ℝ) • (p - ψ ps) := by
              ext i; simp [mid_b₀]; ring
            rw [h1]
            calc ‖(1 / 2 : ℝ) • (v_fn b₀ - ψ ps) + (1 / 2 : ℝ) • (p - ψ ps)‖
                ≤ ‖(1 / 2 : ℝ) • (v_fn b₀ - ψ ps)‖ + ‖(1 / 2 : ℝ) • (p - ψ ps)‖ := norm_add_le _ _
              _ = (1 / 2 : ℝ) * ‖v_fn b₀ - ψ ps‖ + (1 / 2 : ℝ) * ‖p - ψ ps‖ := by
                  simp [norm_smul]
              _ ≤ 2 * r_pt ps := by linarith
          have hdist_vp₀ : ‖v_fn b₀ - p‖ ≤ R_b / 25 := by
            have h1 := Metric.mem_closedBall.mp hq₀1
            have h2 := Metric.mem_closedBall.mp hq₀2
            have htri := dist_triangle (v_fn b₀) q₀ p
            rw [dist_comm (v_fn b₀) q₀] at htri
            have hrad : 2 * L_b * b₀.2.2 < R_b / 2000 := by
              have h1' : b₀.2.2 < L ^ m * η_loc := (hl'_val b₀ hb₀').2.1
              have h2' : 2 * L_b * (L ^ m * η_loc) ≤ R_b / 2000 := by
                calc 2 * L_b * (L ^ m * η_loc)
                    ≤ 2 * L_b * (R_b / (4000 * L_b * L)) :=
                      mul_le_mul_of_nonneg_left hl'_rad_Rb (by linarith)
                  _ = R_b / (2000 * L) := by field_simp [(by linarith : L_b ≠ 0), hL_pos.ne']; ring
                  _ ≤ R_b / 2000 := div_le_div_of_nonneg_left hRb_pos.le (by norm_num) (by linarith)
              nlinarith
            rw [← dist_eq_norm]; linarith
          have hstep1₀ : ‖v_fn b₀ - mid_b₀‖ ≤ R_b / 50 := by
            have : v_fn b₀ - mid_b₀ = (1 / 2 : ℝ) • (v_fn b₀ - p) := by ext i; simp [mid_b₀]; ring
            rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
          have hstep2₀ : ‖mid_b₀ - p‖ ≤ R_b / 50 := by
            have : mid_b₀ - p = (1 / 2 : ℝ) • (v_fn b₀ - p) := by ext i; simp [mid_b₀]; ring
            rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
          have hd1 := hnd₀.2.2 (v_fn b) mid_b (hvb_eq ▸ hvb_spec.1.2) hv_mid_0 hv_b_2r hv_mid_2r hstep1
          have hd2 := hnd₀.2.2 mid_b p hv_mid_0 (by linarith [hp0]) hv_mid_2r hp_2r hstep2
          have hd3 := hnd₀.2.2 p mid_b₀ (by linarith [hp0]) hv₀_mid_0 hp_2r hv₀_mid_2r
            (by rw [norm_sub_rev]; exact hstep2₀)
          have hd4 := hnd₀.2.2 mid_b₀ (v_fn b₀) hv₀_mid_0 (hvb₀_eq ▸ hvb₀_spec.1.2) hv₀_mid_2r hv₀_2r
            (by rw [norm_sub_rev]; exact hstep1₀)
          have hvb₀_w₀ : ‖e b₀.1 (ψ.symm (v_fn b₀)).val - w₀‖ ≤ 2 * b₀.2.2 := by
            obtain ⟨u₀, hu₀, heq₀⟩ := hvb₀_eq ▸ hvb₀_spec.2.1
            have he0 : e b₀.1 (ψ.symm (v_fn b₀)).val = u₀ := by
              rw [← heq₀, (e b₀.1).right_inv ((hl'_val b₀ hb₀').2.2.2 hu₀)]
            rw [he0]
            have h1 := Metric.mem_closedBall.mp hu₀
            have h2 := Metric.mem_closedBall.mp hw₀B
            have htri := dist_triangle u₀ b₀.2.1 w₀
            rw [dist_comm b₀.2.1 w₀] at htri; rw [← dist_eq_norm]; linarith
          have hvb_src : (ψ.symm (v_fn b)).val ∈ (e b₀.1).source :=
            hnd₀.2.1 (v_fn b) (hvb_eq ▸ hvb_spec.1.2) (by linarith)
          refine ⟨(ψ.symm (v_fn b)).val, hvb_eq ▸ hvb_spec.2.1,
            ⟨e b₀.1 (ψ.symm (v_fn b)).val, ?_, (e b₀.1).left_inv hvb_src⟩⟩
          rw [Metric.mem_closedBall, dist_eq_norm]
          have htri_all : ‖e b₀.1 (ψ.symm (v_fn b)).val - w₀‖ ≤
              ‖e b₀.1 (ψ.symm (v_fn b)).val - e b₀.1 (ψ.symm mid_b).val‖ +
              ‖e b₀.1 (ψ.symm mid_b).val - e b₀.1 (ψ.symm p).val‖ +
              ‖e b₀.1 (ψ.symm p).val - e b₀.1 (ψ.symm mid_b₀).val‖ +
              ‖e b₀.1 (ψ.symm mid_b₀).val - e b₀.1 (ψ.symm (v_fn b₀)).val‖ +
              ‖e b₀.1 (ψ.symm (v_fn b₀)).val - w₀‖ := by
            have t1 := norm_sub_le_norm_sub_add_norm_sub (e b₀.1 (ψ.symm (v_fn b)).val)
              (e b₀.1 (ψ.symm mid_b).val) w₀
            have t2 := norm_sub_le_norm_sub_add_norm_sub (e b₀.1 (ψ.symm mid_b).val)
              (e b₀.1 (ψ.symm p).val) w₀
            have t3 := norm_sub_le_norm_sub_add_norm_sub (e b₀.1 (ψ.symm p).val)
              (e b₀.1 (ψ.symm mid_b₀).val) w₀
            have t4 := norm_sub_le_norm_sub_add_norm_sub (e b₀.1 (ψ.symm mid_b₀).val)
              (e b₀.1 (ψ.symm (v_fn b₀)).val) w₀
            linarith
          have hb₀_tiny : 2 * b₀.2.2 < R_win / 100 := by
            have h1 : L ^ m * η_loc ≤ R_win / 1000 := by
              calc L ^ m * η_loc ≤ L ^ m * (R_win / (1000 * L ^ (m + 1))) :=
                    mul_le_mul_of_nonneg_left (min_le_left _ _) (pow_nonneg hL_pos.le m)
                _ = R_win / (1000 * L) := by rw [pow_succ]; field_simp [(pow_pos hL_pos m).ne', hL_pos.ne']
                _ ≤ R_win / 1000 := div_le_div_of_nonneg_left hRwin_pos.le (by norm_num) (by linarith)
            linarith [(hl'_val b₀ hb₀').2.1]
          linarith
        -- Now `l'_hit` is a sublist of `l'.filter (meets (e b₀.1).symm '' closedBall w₀ (R_win / 2))`!
        let l'_loc := l'.filter (fun b ↦ decide ((((e b.1).symm '' Metric.closedBall b.2.1 b.2.2) ∩
          ((e b₀.1).symm '' Metric.closedBall w₀ (R_win / 2))).Nonempty))
        have hsum_le_loc : (l'_hit.map (fun b ↦ b.2.2)).sum ≤ (l'_loc.map (fun b ↦ b.2.2)).sum := by
          have hsub_filt : ∀ (xs : List (Fin m × E2 × ℝ)) (P Q : (Fin m × E2 × ℝ) → Bool),
              (∀ x ∈ xs, 0 ≤ x.2.2) → (∀ x ∈ xs, P x = true → Q x = true) →
              ((xs.filter P).map (fun x ↦ x.2.2)).sum ≤ ((xs.filter Q).map (fun x ↦ x.2.2)).sum := by
            intro xs P Q
            induction xs with
            | nil => intro _ _; simp
            | cons a t ih =>
              intro hnn hPQ
              simp only [List.filter_cons]
              have ht := ih (fun x hx ↦ hnn x (List.mem_cons_of_mem _ hx))
                (fun x hx ↦ hPQ x (List.mem_cons_of_mem _ hx))
              by_cases hPa : P a = true
              · rw [hPa, hPQ a List.mem_cons_self hPa]
                simp only [ite_true, List.map_cons, List.sum_cons]; linarith
              · have hPf : P a = false := Bool.eq_false_iff.mpr hPa
                rw [hPf]; simp only [Bool.false_eq_true, ite_false]
                by_cases hQa : Q a = true
                · rw [hQa]; simp only [ite_true, List.map_cons, List.sum_cons]
                  linarith [hnn a List.mem_cons_self]
                · rw [Bool.eq_false_iff.mpr hQa]; simp only [Bool.false_eq_true, ite_false]; exact ht
          have hhit_eq : l'_hit = l'.filter (fun b ↦
              decide ((Subtype.val '' (ψ.symm '' K_ps) ∩ ((e b.1).symm '' Metric.closedBall b.2.1 b.2.2)).Nonempty) &&
              decide ((Metric.closedBall (v_fn b) (2 * L_b * b.2.2) ∩ Metric.closedBall p (R_b / 50)).Nonempty)) := by
            dsimp [l'_hit, l'_near]
            rw [List.filter_filter]
            refine List.filter_congr fun b _ ↦ ?_
            exact Bool.and_comm _ _
          rw [hhit_eq]
          refine hsub_filt l' _ _ (fun b hb ↦ (hl'_val b hb).1.le) fun b hb hP ↦ ?_
          have hb_hit : b ∈ l'_hit := by rw [hhit_eq]; exact List.mem_filter.mpr ⟨hb, hP⟩
          exact decide_eq_true (hhit_sub_loc b hb_hit)
        have hloc_lt := hl'_loc b₀.1 w₀ hw₀K
        have h2Lb : 2 * L_b * (L ^ m * η_loc) ≤ R_b / 2000 := by
          calc 2 * L_b * (L ^ m * η_loc)
              ≤ 2 * L_b * (R_b / (4000 * L_b * L)) := mul_le_mul_of_nonneg_left hl'_rad_Rb (by linarith)
            _ = R_b / (2000 * L) := by field_simp [(by linarith : L_b ≠ 0), hL_pos.ne']; ring
            _ ≤ R_b / 2000 := div_le_div_of_nonneg_left hRb_pos.le (by norm_num) (by linarith)
        have hlt_prod : 2 * L_b * (l'_loc.map (fun b ↦ b.2.2)).sum < 2 * L_b * (L ^ m * η_loc) :=
          mul_lt_mul_of_pos_left hloc_lt (by linarith)
        nlinarith [hLb_ge1]
    -- Apply clean-shell half-space push `exists_clean_shell_halfSpace0_push` with `R_b`!
    obtain ⟨g, hg_s, _, hg_id, hg_coord, hg_clean, hg_cov⟩ :=
      exists_clean_shell_halfSpace0_push hRb_pos bad_ps
        (fun q hq ↦ by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
          exact mul_nonneg (by linarith) (hl'_val b (List.mem_filter.mp hb).1).1.le)
        centers_ps hcenters_0 hbad_loc
    -- Lift `g` to a smooth injective self-map `h_ps : S_good.carrier → S_good.carrier`.
    have hg_pres : ∀ v : E2, 0 ≤ v 0 → 0 ≤ (g v) 0 := fun v hv ↦ hv.trans (hg_coord v hv).1
    have hg_union : ∀ v : E2, (∃ p ∈ centers_ps, ‖v - p‖ < R_b / 100) →
        ∃ p ∈ centers_ps, ‖g v - p‖ < R_b / 100 := by
      intro v hv
      by_contra hnone; push Not at hnone
      have heq : g (g v) = g v := hg_id (g v) hnone
      have hgv : g v = v := g.injective heq
      obtain ⟨p, hp, hlt⟩ := hv
      exact (hnone p hp).not_gt (by rwa [hgv])
    have hψ_nn : ∀ x ∈ ψ.source, 0 ≤ (ψ x) 0 := fun x hx ↦ by
      have : ψ x ∈ range (𝓡∂ 2) := extChartAt_target_subset_range ps (ψ.map_source hx)
      rwa [hrange_eq] at this
    have hball_tgt : ∀ p ∈ centers_ps, ∀ v : E2, 0 ≤ v 0 → ‖v - p‖ < R_b / 50 → v ∈ ψ.target := by
      intro p hp v hv0 hvn
      have hp_r : ‖p - ψ ps‖ ≤ r_pt ps := by
        have h1 := Metric.mem_closedBall.mp (hcenters_B p hp).1; rw [dist_eq_norm] at h1; exact h1
      have htri := dist_triangle v p (ψ ps)
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at htri
      exact htgt_ps v hv0 (by linarith)
    let h_ps : S_good.carrier → S_good.carrier := fun x ↦
      if hx : x ∈ ψ.source ∧ ∃ p ∈ centers_ps, ‖ψ x - p‖ < R_b / 100 then ψ.symm (g (ψ x)) else x
    have hh_gx_mem : ∀ x : S_good.carrier, x ∈ ψ.source → (∃ p ∈ centers_ps, ‖ψ x - p‖ < R_b / 100) →
        g (ψ x) ∈ ψ.target := by
      intro x hx1 hx2
      obtain ⟨p, hp, hlt⟩ := hg_union (ψ x) hx2
      exact hball_tgt p hp (g (ψ x)) (hg_pres (ψ x) (hψ_nn x hx1)) (by linarith)
    have hh_inj : Function.Injective h_ps := by
      intro x y hxy
      by_cases hx : x ∈ ψ.source ∧ ∃ p ∈ centers_ps, ‖ψ x - p‖ < R_b / 100
      · by_cases hy : y ∈ ψ.source ∧ ∃ p ∈ centers_ps, ‖ψ y - p‖ < R_b / 100
        · simp only [h_ps, dite_eq_left hx, dite_eq_left hy] at hxy
          have hg_eq : g (ψ x) = g (ψ y) := by
            have := congrArg ψ hxy
            rwa [ψ.right_inv (hh_gx_mem x hx.1 hx.2), ψ.right_inv (hh_gx_mem y hy.1 hy.2)] at this
          exact ψ.injOn hx.1 hy.1 (g.injective hg_eq)
        · simp only [h_ps, dite_eq_left hx, dite_eq_right hy] at hxy
          have hgx_mem := hh_gx_mem x hx.1 hx.2
          have hy_src : y ∈ ψ.source := hxy ▸ ψ.map_target hgx_mem
          have hψy : ψ y = g (ψ x) := by rw [← hxy, ψ.right_inv hgx_mem]
          exact (hy ⟨hy_src, by rw [hψy]; exact hg_union (ψ x) hx.2⟩).elim
      · by_cases hy : y ∈ ψ.source ∧ ∃ p ∈ centers_ps, ‖ψ y - p‖ < R_b / 100
        · simp only [h_ps, dite_eq_right hx, dite_eq_left hy] at hxy
          have hgy_mem := hh_gx_mem y hy.1 hy.2
          have hx_src : x ∈ ψ.source := hxy.symm ▸ ψ.map_target hgy_mem
          have hψx : ψ x = g (ψ y) := by rw [hxy, ψ.right_inv hgy_mem]
          exact (hx ⟨hx_src, by rw [hψx]; exact hg_union (ψ y) hy.2⟩).elim
        · simpa only [h_ps, dite_eq_right hx, dite_eq_right hy] using hxy
    have hh_smooth : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ h_ps := by
      intro x
      let U_open : Set E2 := ⋃ p ∈ centers_ps, Metric.ball p (R_b / 50)
      have hU_open : IsOpen U_open := isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
      by_cases hx : x ∈ ψ.source ∧ ψ x ∈ U_open
      · have hopen_ball : IsOpen (ψ.source ∩ ψ ⁻¹' U_open) :=
          (continuousOn_extChartAt ps).isOpen_inter_preimage (isOpen_extChartAt_source ps) hU_open
        have hev : h_ps =ᶠ[𝓝 x] fun z ↦ ψ.symm (g (ψ z)) := by
          filter_upwards [hopen_ball.mem_nhds hx] with z ⟨hz1, _⟩
          by_cases hlt : ∃ p ∈ centers_ps, ‖ψ z - p‖ < R_b / 100
          · exact dite_eq_left ⟨hz1, hlt⟩
          · push Not at hlt
            change (if _ : z ∈ ψ.source ∧ ∃ p ∈ centers_ps, ‖ψ z - p‖ < R_b / 100 then ψ.symm (g (ψ z)) else z) =
              ψ.symm (g (ψ z))
            rw [dite_eq_right (by rintro ⟨_, p, hp, h⟩; linarith [hlt p hp]), hg_id (ψ z) hlt, ψ.left_inv hz1]
        have hmaps : MapsTo (fun z ↦ g (ψ z)) (ψ.source ∩ ψ ⁻¹' U_open) ψ.target := by
          rintro z ⟨hz1, hz2⟩
          by_cases hlt : ∃ p ∈ centers_ps, ‖ψ z - p‖ < R_b / 100
          · exact hh_gx_mem z hz1 hlt
          · push Not at hlt; dsimp only; rw [hg_id (ψ z) hlt]
            obtain ⟨p, hp, hzt⟩ := mem_iUnion₂.mp hz2
            exact hball_tgt p hp (ψ z) (hψ_nn z hz1) (by simpa [Metric.mem_ball, dist_eq_norm] using hzt)
        have hψ_smooth : ContMDiffWithinAt (𝓡∂ 2) 𝓘(ℝ, E2) ∞ ψ ψ.source x :=
          (contMDiffOn_extChartAt (I := 𝓡∂ 2) (x := ps) x
            (by simpa [ψ, extChartAt] using hx.1)).mono (by simp [ψ, extChartAt])
        have hψs_smooth : ContMDiffWithinAt 𝓘(ℝ, E2) (𝓡∂ 2) ∞ ψ.symm ψ.target (g (ψ x)) :=
          contMDiffOn_extChartAt_symm (I := 𝓡∂ 2) (x := ps) (g (ψ x)) (hmaps hx)
        have hgψ_smooth : ContMDiffWithinAt (𝓡∂ 2) 𝓘(ℝ, E2) ∞ (fun z ↦ g (ψ z))
            (ψ.source ∩ ψ ⁻¹' U_open) x :=
          hg_s.contDiffAt.contMDiffAt.comp_contMDiffWithinAt x (hψ_smooth.mono inter_subset_left)
        exact ((hψs_smooth.comp x hgψ_smooth hmaps).contMDiffAt (hopen_ball.mem_nhds hx)).congr_of_eventuallyEq hev
      · let C_cl : Set S_good.carrier :=
          Subtype.val ⁻¹' (Subtype.val '' (ψ.symm '' (⋃ p ∈ centers_ps, Metric.closedBall p (R_b / 100) ∩ range (𝓡∂ 2))))
        have hK_c : IsCompact (⋃ p ∈ centers_ps, Metric.closedBall p (R_b / 100) ∩ range (𝓡∂ 2)) := by
          have : (⋃ p ∈ centers_ps, Metric.closedBall p (R_b / 100) ∩ range (𝓡∂ 2)) =
              ⋃ p : Fin centers_ps.length, Metric.closedBall centers_ps[p] (R_b / 100) ∩ range (𝓡∂ 2) := by
            ext v; simp only [mem_iUnion]; constructor
            · rintro ⟨p, hp, hv⟩; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp; exact ⟨⟨k, hk⟩, hv⟩
            · rintro ⟨k, hv⟩; exact ⟨centers_ps[k], List.getElem_mem k.isLt, hv⟩
          rw [this]
          refine isCompact_iUnion fun k ↦ (isCompact_closedBall _ _).inter_right ?_
          rw [hrange_eq]; exact isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)
        have hK_sub : (⋃ p ∈ centers_ps, Metric.closedBall p (R_b / 100) ∩ range (𝓡∂ 2)) ⊆ ψ.target := by
          intro v hv; obtain ⟨p, hp, hv1, hv2⟩ := mem_iUnion₂.mp hv
          rw [hrange_eq] at hv2
          exact hball_tgt p hp v hv2 (by have h1 := Metric.mem_closedBall.mp hv1; rw [dist_eq_norm] at h1; linarith)
        have hC_cl : IsClosed C_cl :=
          ((hK_c.image_of_continuousOn ((continuousOn_extChartAt_symm ps).mono hK_sub)).image
            continuous_subtype_val).isClosed.preimage continuous_subtype_val
        have hx_notC : x ∉ C_cl := by
          rintro ⟨_, ⟨v, hv, rfl⟩, heq⟩
          have hx_eq : x = ψ.symm v := Subtype.ext heq.symm
          obtain ⟨p, hp, hv1, hv2⟩ := mem_iUnion₂.mp hv
          have hv_tgt := hK_sub (mem_iUnion₂.mpr ⟨p, hp, hv1, hv2⟩)
          have hx_src : x ∈ ψ.source := hx_eq ▸ ψ.map_target hv_tgt
          have hψx : ψ x = v := by rw [hx_eq, ψ.right_inv hv_tgt]
          refine hx ⟨hx_src, mem_iUnion₂.mpr ⟨p, hp, Metric.mem_ball.mpr ?_⟩⟩
          rw [hψx]; have h1 := Metric.mem_closedBall.mp hv1; linarith
        have hev : h_ps =ᶠ[𝓝 x] id := by
          filter_upwards [hC_cl.isOpen_compl.mem_nhds hx_notC] with z hz
          apply dite_eq_right
          rintro ⟨hz1, p, hp, hlt⟩
          refine hz ⟨z, ⟨ψ z, mem_iUnion₂.mpr ⟨p, hp,
            Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hlt.le),
            extChartAt_target_subset_range ps (ψ.map_source hz1)⟩, ψ.left_inv hz1⟩, rfl⟩
        exact contMDiffAt_id.congr_of_eventuallyEq hev
    -- Helper: if `w ∈ K_ps` and `w ∉ ⋃ q ∈ bad_ps, closedBall q.1 q.2`, then `(ψ.symm w).val ∉ U_bad`!
    have hnot_bad_of_not_bad_ps : ∀ w : E2, w ∈ K_ps →
        w ∉ ⋃ q ∈ bad_ps, Metric.closedBall q.1 q.2 → (ψ.symm w).val ∉ U_bad := by
      intro w hwK hw_not hmem
      obtain ⟨b, hb', hwb⟩ := mem_iUnion₂.mp hmem
      have hb_near : b ∈ l'_near :=
        List.mem_filter.mpr ⟨hb', decide_eq_true ⟨(ψ.symm w).val, ⟨ψ.symm w, ⟨w, hwK, rfl⟩, rfl⟩, hwb⟩⟩
      have hspec := (hnear_ex b hb_near).choose_spec
      have hv_eq : v_fn b = (hnear_ex b hb_near).choose := by dsimp [v_fn]; rw [dite_eq_left hb_near]
      have hψw : ψ (ψ.symm w) = w :=
        ψ.right_inv (htgt_ps w hwK.2 (by have h1 := Metric.mem_closedBall.mp hwK.1; rw [dist_eq_norm] at h1; linarith))
      have hdist := (hspec.2.2 (ψ.symm w) hwb).2
      rw [hψw, ← hv_eq] at hdist
      exact hw_not (mem_iUnion₂.mpr ⟨(v_fn b, 2 * L_b * b.2.2),
        List.mem_map.mpr ⟨b, hb_near, rfl⟩, Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hdist)⟩)
    refine ⟨h_ps, hh_inj, hh_smooth, ?_, ?_⟩
    · intro x hne
      by_cases hx : x ∈ ψ.source ∧ ∃ p ∈ centers_ps, ‖ψ x - p‖ < R_b / 100
      · simp only [h_ps, dite_eq_left hx] at hne ⊢
        have hg_ne : g (ψ x) ≠ ψ x := fun heq ↦ hne (by rw [heq, ψ.left_inv hx.1])
        have hgx_not := hg_clean (ψ x) (hψ_nn x hx.1) hg_ne
        obtain ⟨p, hp, hlt⟩ := hg_union (ψ x) hx.2
        have hgx_K : g (ψ x) ∈ K_ps := by
          refine ⟨Metric.mem_closedBall.mpr ?_, hg_pres (ψ x) (hψ_nn x hx.1)⟩
          have hp_r := Metric.mem_closedBall.mp (hcenters_B p hp).1
          have htri := dist_triangle (g (ψ x)) p (ψ ps)
          rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at htri
          rw [dist_eq_norm] at hp_r
          rw [dist_eq_norm]; linarith
        exact hnot_bad_of_not_bad_ps (g (ψ x)) hgx_K hgx_not
      · exact (hne (dite_eq_right hx)).elim
    · intro x hxB hxU
      by_cases hbadx : x.val ∈ U_bad
      · obtain ⟨b, hb', hxb⟩ := mem_iUnion₂.mp hbadx
        have hx_src : x ∈ ψ.source := hxU.1
        have hx_0 : (ψ x) 0 = 0 := by
          have hx_csrc : x ∈ (chartAt (EuclideanHalfSpace 2) ps).source := by
            simpa [ψ, extChartAt_source] using hx_src
          have hfr : ψ x ∈ frontier (range (𝓡∂ 2)) :=
            ((chartAt (EuclideanHalfSpace 2) ps).isBoundaryPoint_iff_mem_frontier_range
              (I := 𝓡∂ 2) hx_csrc).mp hxB
          have hcl : IsClosed {v : E2 | 0 ≤ v 0} :=
            isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)
          rw [hrange_eq, hcl.frontier_eq, Set.mem_sdiff] at hfr
          have hge : 0 ≤ (ψ x) 0 := hfr.1
          have hnot_gt : ¬ (0 < (ψ x) 0) := by
            intro hgt
            have hopen : IsOpen {v : E2 | 0 < v 0} :=
              isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
            have hsub : {v : E2 | 0 < v 0} ⊆ {v : E2 | 0 ≤ v 0} := fun v hv ↦ show 0 ≤ v 0 from le_of_lt hv
            exact hfr.2 (interior_maximal hsub hopen hgt)
          exact le_antisymm (le_of_not_gt hnot_gt) hge
        have hx_r : ‖ψ x - ψ ps‖ < r_pt ps := by
          simpa [U_pt, ψ, Metric.mem_ball, dist_eq_norm] using hxU.2
        have hx_Bps : ψ x ∈ B_ps := ⟨Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hx_r.le), hx_0⟩
        have hx_Kps : ψ x ∈ K_ps :=
          ⟨Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith), show 0 ≤ (ψ x) 0 by linarith [hx_0]⟩
        have hb_near : b ∈ l'_near := List.mem_filter.mpr ⟨hb',
          decide_eq_true ⟨x.val, ⟨x, ⟨ψ x, hx_Kps, ψ.left_inv hx_src⟩, rfl⟩, hxb⟩⟩
        have hb_bdry : b ∈ l'_bdry := List.mem_filter.mpr ⟨hb_near,
          decide_eq_true ⟨x.val, ⟨x, ⟨ψ x, hx_Bps, ψ.left_inv hx_src⟩, rfl⟩, hxb⟩⟩
        let p_b : E2 := p_fn b
        have hpb_mem : p_b ∈ centers_ps := List.mem_map.mpr ⟨b, hb_bdry, rfl⟩
        -- Both `x` and `ψ.symm p_b` lie in `B(b)`, so `‖ψ x - p_b‖ ≤ 4 * L_b * b.2.2 < R_b / 200`!
        have hdist_xp : ‖ψ x - p_b‖ ≤ R_b / 200 := by
          have hne_b : (Subtype.val '' (ψ.symm '' B_ps) ∩
              ((e b.1).symm '' Metric.closedBall b.2.1 b.2.2)).Nonempty :=
            of_decide_eq_true (List.mem_filter.mp hb_bdry).2
          have hpb_eq : p_b = hne_b.choose_spec.1.choose_spec.1.choose := by dsimp [p_b, p_fn]; rw [dite_eq_left hne_b]
          have hpb_inB : (ψ.symm p_b).val ∈ (e b.1).symm '' Metric.closedBall b.2.1 b.2.2 := by
            have h1 := hne_b.choose_spec.1.choose_spec.1.choose_spec.2
            have h2 := hne_b.choose_spec.1.choose_spec.2
            have h3 := hne_b.choose_spec.2
            rw [hpb_eq, h1, h2]; exact h3
          have hpb0 : p_b 0 = 0 := (hcenters_B p_b hpb_mem).2
          have hpb_tgt : p_b ∈ ψ.target := htgt_ps p_b (by linarith [hpb0]) (by
            have h1 := Metric.mem_closedBall.mp (hcenters_B p_b hpb_mem).1; rw [dist_eq_norm] at h1; linarith)
          have hsp := (hnear_ex b hb_near).choose_spec
          have hx_d := (hsp.2.2 x hxb).2
          have hp_d := (hsp.2.2 (ψ.symm p_b) hpb_inB).2
          rw [ψ.right_inv hpb_tgt] at hp_d
          have htri := dist_triangle (ψ x) (hnear_ex b hb_near).choose p_b
          rw [dist_comm (hnear_ex b hb_near).choose p_b, dist_eq_norm, dist_eq_norm, dist_eq_norm] at htri
          have hrad : 2 * L_b * b.2.2 < R_b / 2000 := by
            have h1' : b.2.2 < L ^ m * η_loc := (hl'_val b hb').2.1
            have h2' : 2 * L_b * (L ^ m * η_loc) ≤ R_b / 2000 := by
              calc 2 * L_b * (L ^ m * η_loc) ≤ 2 * L_b * (R_b / (4000 * L_b * L)) :=
                    mul_le_mul_of_nonneg_left hl'_rad_Rb (by linarith)
                _ = R_b / (2000 * L) := by field_simp [(by linarith : L_b ≠ 0), hL_pos.ne']; ring
                _ ≤ R_b / 2000 := div_le_div_of_nonneg_left hRb_pos.le (by norm_num) (by linarith)
            nlinarith
          linarith
        have hx_in : x ∈ ψ.source ∧ ∃ p ∈ centers_ps, ‖ψ x - p‖ < R_b / 100 :=
          ⟨hx_src, p_b, hpb_mem, by linarith⟩
        simp only [h_ps, dite_eq_left hx_in]
        have hgx_not := hg_cov (ψ x) (hψ_nn x hx_src) ⟨p_b, hpb_mem, hdist_xp⟩
        obtain ⟨p', hp', hlt'⟩ := hg_union (ψ x) hx_in.2
        have hgx_K : g (ψ x) ∈ K_ps := by
          refine ⟨Metric.mem_closedBall.mpr ?_, hg_pres (ψ x) (hψ_nn x hx_src)⟩
          have hp_r := Metric.mem_closedBall.mp (hcenters_B p' hp').1
          have htri := dist_triangle (g (ψ x)) p' (ψ ps)
          rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at htri
          rw [dist_eq_norm] at hp_r
          rw [dist_eq_norm]; linarith
        exact hnot_bad_of_not_bad_ps (g (ψ x)) hgx_K hgx_not
      · by_cases hne : h_ps x = x
        · rw [hne]; exact hbadx
        · by_cases hx : x ∈ ψ.source ∧ ∃ p ∈ centers_ps, ‖ψ x - p‖ < R_b / 100
          · simp only [h_ps, dite_eq_left hx] at hne ⊢
            have hg_ne : g (ψ x) ≠ ψ x := fun heq ↦ hne (by rw [heq, ψ.left_inv hx.1])
            have hgx_not := hg_clean (ψ x) (hψ_nn x hx.1) hg_ne
            obtain ⟨p, hp, hlt⟩ := hg_union (ψ x) hx.2
            have hgx_K : g (ψ x) ∈ K_ps := by
              refine ⟨Metric.mem_closedBall.mpr ?_, hg_pres (ψ x) (hψ_nn x hx.1)⟩
              have hp_r := Metric.mem_closedBall.mp (hcenters_B p hp).1
              have htri := dist_triangle (g (ψ x)) p (ψ ps)
              rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at htri
              rw [dist_eq_norm] at hp_r
              rw [dist_eq_norm]; linarith
            exact hnot_bad_of_not_bad_ps (g (ψ x)) hgx_K hgx_not
          · exact (hne (dite_eq_right hx)).elim
  -- Step 6: Compose `h_ps` over `cover_list` so EVERY boundary point lands outside `U_bad`.
  have hcomp_list : ∀ (cs : List S_good.carrier), (∀ ps ∈ cs, ps ∈ cover_list) →
      ∃ H : S_good.carrier → S_good.carrier,
        Function.Injective H ∧
        ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ H ∧
        (∀ x : S_good.carrier, H x ≠ x → (H x).val ∉ U_bad) ∧
        (∀ x : S_good.carrier, x ∈ S_good.boundary → (∃ ps ∈ cs, x ∈ U_pt ps) → (H x).val ∉ U_bad) := by
    intro cs
    induction cs with
    | nil =>
      intro _
      exact ⟨id, Function.injective_id, contMDiff_id, fun _ hne ↦ (hne rfl).elim,
        fun _ _ h ↦ by rcases h with ⟨_, hp, _⟩; simp at hp⟩
    | cons ps rest ih =>
      intro hsub
      obtain ⟨h1, hh1_inj, hh1_sm, hh1_move, hh1_cov⟩ := hstep_bdry ps (hsub ps List.mem_cons_self)
      obtain ⟨h2, hh2_inj, hh2_sm, hh2_move, hh2_cov⟩ :=
        ih (fun q hq ↦ hsub q (List.mem_cons_of_mem _ hq))
      refine ⟨h1 ∘ h2, hh1_inj.comp hh2_inj, hh1_sm.comp hh2_sm, ?_, ?_⟩
      · intro x hne
        by_cases hm : h1 (h2 x) = h2 x
        · change (h1 (h2 x)).val ∉ U_bad; rw [hm]
          exact hh2_move x (fun h2eq ↦ hne (by change h1 (h2 x) = x; rw [hm, h2eq]))
        · exact hh1_move (h2 x) hm
      · intro x hxB ⟨q, hq, hxq⟩
        by_cases hm : h1 (h2 x) = h2 x
        · change (h1 (h2 x)).val ∉ U_bad; rw [hm]
          rcases List.mem_cons.mp hq with rfl | hqr
          · by_cases h2eq : h2 x = x
            · rw [← h2eq] at hxq; rw [← hm]; rw [h2eq] at hxq ⊢; exact hh1_cov x hxB hxq
            · exact hh2_move x h2eq
          · exact hh2_cov x hxB ⟨q, hqr, hxq⟩
        · exact hh1_move (h2 x) hm
  obtain ⟨H, hH_inj, hH_sm, _, hH_bdry⟩ := hcomp_list cover_list (fun _ h ↦ h)
  -- Step 7: Push `S_good` forward by `H` to obtain `S_clean` with `Disjoint S_clean.ambientBoundary U_bad`.
  obtain ⟨S_clean, _, hSc_sub, hSc_bdry, hSc_def⟩ :=
    exists_subsurface_pushforward_of_smooth_injective S_good H hH_inj hH_sm
  have hSc_bdry_disj : ∀ b ∈ l', Disjoint S_clean.ambientBoundary
      ((e b.1).symm '' Metric.closedBall b.2.1 b.2.2) := by
    intro b hb
    rw [Set.disjoint_left]
    intro y hyB hyb
    rw [hSc_bdry] at hyB
    obtain ⟨_, ⟨x, hxB, rfl⟩, rfl⟩ := hyB
    have hxU : ∃ ps ∈ cover_list, x ∈ U_pt ps := by
      obtain ⟨ps, hpsF, hxps⟩ := mem_iUnion₂.mp (hF_cov hxB)
      exact ⟨ps, Finset.mem_toList.mpr hpsF, hxps⟩
    exact hH_bdry x hxB hxU (mem_iUnion₂.mpr ⟨b, hb, hyb⟩)
  -- Step 8: Filter `l'` to merged balls meeting `S_clean.carrier`; connectedness forces them strictly interior.
  let l_keep : List (Fin m × E2 × ℝ) :=
    l'.filter (fun b ↦ decide ((((e b.1).symm '' Metric.closedBall b.2.1 b.2.2) ∩ S_clean.carrier).Nonempty))
  have hl_keep_sub : ∀ b ∈ l_keep, b ∈ l' := fun b hb ↦ (List.mem_filter.mp hb).1
  have hl_keep_int : ∀ b ∈ l_keep, (e b.1).symm '' Metric.closedBall b.2.1 b.2.2 ⊆
      S_clean.carrier \ S_clean.ambientBoundary := by
    intro b hb
    have hb' : b ∈ l' := hl_keep_sub b hb
    have hmeet : (((e b.1).symm '' Metric.closedBall b.2.1 b.2.2) ∩ S_clean.carrier).Nonempty :=
      of_decide_eq_true (List.mem_filter.mp hb).2
    have hdisj_bdry := hSc_bdry_disj b hb'
    have hconn : IsPreconnected ((e b.1).symm '' Metric.closedBall b.2.1 b.2.2) :=
      (convex_closedBall b.2.1 b.2.2).isPreconnected.image _
        ((e b.1).continuousOn_symm.mono (hl'_val b hb').2.2.2)
    have hU1_open : IsOpen (S_clean.carrier \ S_clean.ambientBoundary) :=
      isOpen_carrier_sdiff_ambientBoundary S_clean
    have hU2_open : IsOpen (S_clean.carrierᶜ) := S_clean.isCompact_carrier.isClosed.isOpen_compl
    intro y hy
    by_contra hy_not
    have hyU2 : y ∈ S_clean.carrierᶜ := fun hyS ↦
      hy_not ⟨hyS, fun hyB ↦ Set.disjoint_left.mp hdisj_bdry hyB hy⟩
    obtain ⟨z, hzB, hzS⟩ := hmeet
    have hzU1 : z ∈ S_clean.carrier \ S_clean.ambientBoundary :=
      ⟨hzS, fun hzBdry ↦ Set.disjoint_left.mp hdisj_bdry hzBdry hzB⟩
    have hcov_U : (e b.1).symm '' Metric.closedBall b.2.1 b.2.2 ⊆
        (S_clean.carrier \ S_clean.ambientBoundary) ∪ S_clean.carrierᶜ := by
      intro w hw
      by_cases hwS : w ∈ S_clean.carrier
      · exact Or.inl ⟨hwS, fun hwB ↦ Set.disjoint_left.mp hdisj_bdry hwB hw⟩
      · exact Or.inr hwS
    obtain ⟨w, _, hw1, hw2⟩ := hconn _ _ hU1_open hU2_open hcov_U ⟨z, hzB, hzU1⟩ ⟨y, hy, hyU2⟩
    exact hw2 hw1.1
  -- Step 9: Batch interior excision of `l_keep` from `S_clean`.
  obtain ⟨S_p, hSp_sub, hSp_disj, hSp_def⟩ :=
    exists_subsurface_excising_interior_closedBalls_list S_clean e he_smooth he_symm_smooth l_keep
      (fun b hb ↦ (hl'_val b (hl_keep_sub b hb)).1)
      (fun b hb ↦ (hl'_val b (hl_keep_sub b hb)).2.2.2)
      hl_keep_int
      (hl'_pw.sublist List.filter_sublist)
  refine ⟨S_p, hSp_sub.trans hSc_sub, fun b hb ↦ ?_, (hSc_def.symm.trans hSp_def.symm).le⟩
  rw [Set.disjoint_left]
  intro y hySp hyb
  have hyl' : y ∈ ⋃ b' ∈ l', (e b'.1).symm '' Metric.closedBall b'.2.1 b'.2.2 :=
    hl'_cov (mem_iUnion₂.mpr ⟨b, hb, hyb⟩)
  obtain ⟨b', hb', hyb'⟩ := mem_iUnion₂.mp hyl'
  have hb'_keep : b' ∈ l_keep :=
    List.mem_filter.mpr ⟨hb', decide_eq_true ⟨y, hyb', hSp_sub hySp⟩⟩
  exact Set.disjoint_left.mp (hSp_disj b' hb'_keep) hySp hyb'

end LocalWindowExcision

/-! ## Section 4: Universe-Polymorphic & Emptiness-Safe `PunctureFilling` Genus Reduction -/

section UniversePolymorphicPunctureFillingGenus

section EulerUniv

open AlgebraicTopology CategoryTheory CategoryTheory.Limits
open scoped DirectSum Simplicial

/-- Universe-change invariance of `materialEulerCharacteristic` across a homeomorphism
`e : A ≃ₜ B` where `A : Type` and `B : Type u`. -/
public theorem materialEulerCharacteristic_congr_univ.{u}
    {A : Type} {B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) :
    materialEulerCharacteristic A = materialEulerCharacteristic B := by
  classical
  let k0 := ULift.{0} (ZMod 2)
  let ku := ULift.{u} (ZMod 2)
  let r_iso : k0 ≃+* ku :=
    { toFun := fun x ↦ ⟨x.down⟩
      invFun := fun x ↦ ⟨x.down⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have : RingHomInvPair r_iso.toRingHom r_iso.symm.toRingHom :=
    ⟨RingHom.ext r_iso.left_inv, RingHom.ext r_iso.right_inv⟩
  have : RingHomInvPair r_iso.symm.toRingHom r_iso.toRingHom :=
    ⟨RingHom.ext r_iso.right_inv, RingHom.ext r_iso.left_inv⟩
  let F : ModuleCat.{0} k0 ⥤ ModuleCat.{u} ku :=
    ModuleCat.uliftFunctor.{u, 0} k0 ⋙
      (ModuleCat.restrictScalarsEquivalenceOfRingEquiv r_iso.symm).functor
  have hfinrank_F : ∀ M : ModuleCat.{0} k0,
      Module.finrank ku (F.obj M) = Module.finrank k0 M := by
    intro M
    let eM : M ≃ₛₗ[r_iso.toRingHom] F.obj M :=
      { toFun := fun x ↦ ULift.up x
        invFun := fun y ↦ ULift.down y
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let b0 := Module.Basis.ofVectorSpace k0 M
    let ιB := Module.Basis.ofVectorSpaceIndex k0 M
    have hli : LinearIndependent ku (fun i : ιB ↦ eM (b0 i)) := by
      rw [linearIndependent_iff']
      intro s g hsum i hi
      have h0 : eM (∑ j ∈ s, r_iso.symm (g j) • b0 j) = 0 := by
        rw [map_sum]
        convert hsum using 2 with j _
        rw [map_smulₛₗ]
        simp
      have h1 : ∑ j ∈ s, r_iso.symm (g j) • b0 j = 0 :=
        eM.injective (h0.trans (map_zero eM).symm)
      have h2 := linearIndependent_iff'.mp b0.linearIndependent s (fun j ↦ r_iso.symm (g j)) h1 i hi
      exact r_iso.symm.injective (h2.trans (map_zero r_iso.symm).symm)
    have hsp : ⊤ ≤ Submodule.span ku (range (fun i : ιB ↦ eM (b0 i))) := by
      intro y _
      have hy : eM.symm y ∈ Submodule.span k0 (range b0) := by
        rw [b0.span_eq]; exact Submodule.mem_top
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy ⊢
      obtain ⟨c, hc⟩ := hy
      refine ⟨c.mapRange r_iso (map_zero r_iso), ?_⟩
      rw [Finsupp.sum_mapRange_index (by intro i; exact zero_smul ku (eM (b0 i)))]
      calc c.sum (fun i a ↦ r_iso a • eM (b0 i))
          = c.sum (fun i a ↦ eM (a • b0 i)) := by
              refine Finsupp.sum_congr fun i _ ↦ (map_smulₛₗ eM _ _).symm
        _ = eM (c.sum (fun i a ↦ a • b0 i)) := (map_finsuppSum eM c _).symm
        _ = eM (eM.symm y) := congrArg eM hc
        _ = y := eM.apply_symm_apply y
    let bu : Module.Basis ιB ku (F.obj M) := Module.Basis.mk hli hsp
    rw [Module.finrank_eq_nat_card_basis bu, Module.finrank_eq_nat_card_basis b0]
  let R0 : ModuleCat.{0} k0 := ModuleCat.of k0 k0
  let Ru : ModuleCat.{u} ku := ModuleCat.of ku ku
  let SA : SSet.{0} := TopCat.toSSet.{0}.obj (TopCat.of A)
  let SB : SSet.{u} := TopCat.toSSet.{u}.obj (TopCat.of B)
  let CA : ChainComplex (ModuleCat.{0} k0) ℕ := SA.chainComplex R0
  let CB : ChainComplex (ModuleCat.{u} ku) ℕ := SB.chainComplex Ru
  let σ (n : ℕ) : SA _⦋n⦌ ≃ SB _⦋n⦌ :=
    (TopCat.toSSetObjEquiv (TopCat.of A) (.op ⦋n⦌)).trans
      ((Homeomorph.continuousMapCongr (.refl _) e).trans
        (TopCat.toSSetObjEquiv (TopCat.of B) (.op ⦋n⦌)).symm)
  have hσ_δ : ∀ (n : ℕ) (i : Fin (n + 2)) (s : SA _⦋n + 1⦌),
      σ n (SA.δ i s) = SB.δ i (σ (n + 1) s) := by
    intro n i s
    apply (TopCat.toSSetObjEquiv (TopCat.of B) (.op ⦋n⦌)).injective
    ext x
    rfl
  let eR_lin : F.obj R0 ≃ₗ[ku] Ru :=
    { toFun := fun x ↦ r_iso x.down
      invFun := fun y ↦ ULift.up (r_iso.symm y)
      left_inv := fun x ↦ by cases x; rfl
      right_inv := fun y ↦ by cases y; rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let eR : F.obj R0 ≅ Ru := eR_lin.toModuleIso
  have hcolim_F (n : ℕ) : IsColimit (F.mapCocone (SA.chainComplexXCofan R0 n)) := by
    let isoFS : CA.X n ≅ ModuleCat.of k0 (SA _⦋n⦌ →₀ k0) :=
      (coproductIsCoproduct (fun (_ : SA _⦋n⦌) ↦ R0)).coconePointUniqueUpToIso
        (ModuleCat.finsuppCoconeIsColimit k0 k0 (SA _⦋n⦌))
    have hisoFS_ι : ∀ i : SA _⦋n⦌,
        SA.ιChainComplex i ≫ isoFS.hom =
          ModuleCat.ofHom (Finsupp.lsingle i (R := k0) (M := k0)) := fun i ↦ by
      simpa [isoFS, SSet.ιChainComplex, ModuleCat.finsuppCocone] using
        (coproductIsCoproduct (fun (_ : SA _⦋n⦌) ↦ R0)).comp_coconePointUniqueUpToIso_hom
          (ModuleCat.finsuppCoconeIsColimit k0 k0 (SA _⦋n⦌)) ⟨i⟩
    let MFS : ModuleCat.{u} ku := F.obj (ModuleCat.of k0 (SA _⦋n⦌ →₀ k0))
    let descFun (s : Cocone ((Discrete.functor fun (_ : SA _⦋n⦌) ↦ R0) ⋙ F)) :
        MFS ⟶ s.pt :=
      ModuleCat.ofHom (R := ku) (X := MFS) (Y := s.pt)
        { toFun := fun x ↦ x.down.sum fun i r ↦ (s.ι.app ⟨i⟩) (ULift.up r)
          map_add' := fun x y ↦ by
            change (x.down + y.down).sum _ = _
            exact Finsupp.sum_add_index'
              (fun i ↦ by change (s.ι.app ⟨i⟩) (0 : F.obj R0) = 0; exact map_zero _)
              (fun i a b ↦ by
                change (s.ι.app ⟨i⟩) (ULift.up a + ULift.up b) = _
                exact map_add _ _ _)
          map_smul' := fun r x ↦ by
            change (r_iso.symm r • x.down).sum _ = r • x.down.sum _
            rw [Finsupp.sum_smul_index' (fun i ↦ by
              change (s.ι.app ⟨i⟩) (0 : F.obj R0) = 0; exact map_zero _), Finsupp.smul_sum]
            refine Finsupp.sum_congr fun i _ ↦ ?_
            change (s.ι.app ⟨i⟩) (r • ULift.up (x.down i)) = r • (s.ι.app ⟨i⟩) (ULift.up (x.down i))
            exact map_smul _ _ _ }
    refine
      { desc := fun s ↦ (F.map isoFS.hom) ≫ descFun s
        fac := fun s ⟨i⟩ ↦ by
          dsimp [SSet.chainComplexXCofan]
          rw [← Category.assoc, ← F.map_comp, hisoFS_ι i]
          ext ⟨r⟩
          change (Finsupp.single i r).sum (fun j a ↦ (s.ι.app ⟨j⟩) (ULift.up a)) =
            (s.ι.app ⟨i⟩) (ULift.up r)
          rw [Finsupp.sum_single_index]
          change (s.ι.app ⟨i⟩) (0 : F.obj R0) = 0
          exact map_zero _
        uniq := fun s m hm ↦ by
          let m' : F.obj (CA.X n) ⟶ s.pt := m
          change m' = _
          apply (Iso.cancel_iso_hom_left (F.mapIso isoFS.symm) _ _).mp
          have hrhs : (F.mapIso isoFS.symm).hom ≫ F.map isoFS.hom ≫ descFun s = descFun s := by
            dsimp [Functor.mapIso]
            rw [← Category.assoc, ← F.map_comp, isoFS.inv_hom_id, F.map_id, Category.id_comp]
          refine Eq.trans ?_ hrhs.symm
          ext ⟨x⟩
          induction x using Finsupp.induction_linear with
          | zero =>
            change m'.hom ((F.map isoFS.inv).hom (0 : MFS)) =
              ((0 : SA _⦋n⦌ →₀ k0).sum fun j a ↦ (s.ι.app ⟨j⟩) (ULift.up a))
            rw [map_zero, map_zero, Finsupp.sum_zero_index]
          | single i r =>
            have hmi := congrArg (fun f ↦ f (ULift.up r)) (hm ⟨i⟩)
            have hinv : F.map isoFS.inv (ULift.up (Finsupp.single i r)) =
                F.map (SA.ιChainComplex i) (ULift.up r) := by
              have h1 := congrArg (fun f ↦ (F.map f ≫ F.map isoFS.inv) (ULift.up r)) (hisoFS_ι i)
              rw [← F.map_comp, Category.assoc, isoFS.hom_inv_id, Category.comp_id] at h1
              exact h1.symm
            change m' (F.map isoFS.inv (ULift.up (Finsupp.single i r))) =
              (Finsupp.single i r).sum (fun j a ↦ (s.ι.app ⟨j⟩) (ULift.up a))
            rw [hinv, Finsupp.sum_single_index (by change (s.ι.app ⟨i⟩) (0 : F.obj R0) = 0; exact map_zero _)]
            exact hmi
          | add x y hx hy =>
            have h1 := map_add ((F.mapIso isoFS.symm).hom ≫ m').hom (ULift.up x) (ULift.up y)
            have h2 := map_add (descFun s).hom (ULift.up x) (ULift.up y)
            exact h1.trans ((congrArg₂ (· + ·) hx hy).trans h2.symm) }
  -- Degreewise isomorphism `isoX n : F.obj (CA.X n) ≅ CB.X n`.
  let coconeX (n : ℕ) : Cocone ((Discrete.functor fun (_ : SA _⦋n⦌) ↦ R0) ⋙ F) :=
    { pt := CB.X n
      ι := Discrete.natTrans fun s ↦ eR.hom ≫ SB.ιChainComplex (σ n s.as) }
  let homX (n : ℕ) : F.obj (CA.X n) ⟶ CB.X n := (hcolim_F n).desc (coconeX n)
  let isoX (n : ℕ) : F.obj (CA.X n) ≅ CB.X n :=
    { hom := homX n
      inv := Sigma.desc fun t ↦ eR.inv ≫ F.map (SA.ιChainComplex ((σ n).symm t))
      hom_inv_id := by
        apply (hcolim_F n).hom_ext
        intro ⟨s⟩
        dsimp [SSet.chainComplexXCofan]
        rw [← Category.assoc]
        have hfac : F.map (SA.ιChainComplex s) ≫ homX n =
            eR.hom ≫ SB.ιChainComplex (σ n s) :=
          (hcolim_F n).fac (coconeX n) ⟨s⟩
        rw [hfac, Category.assoc]
        change eR.hom ≫ Sigma.ι (fun _ ↦ Ru) (σ n s) ≫
            Sigma.desc (fun t ↦ eR.inv ≫ F.map (SA.ιChainComplex ((σ n).symm t))) = _
        rw [Sigma.ι_comp_desc, Equiv.symm_apply_apply, eR.hom_inv_id_assoc, Category.comp_id]
      inv_hom_id := by
        apply Sigma.hom_ext
        intro t
        rw [Sigma.ι_comp_desc_assoc]
        have hfac : F.map (SA.ιChainComplex ((σ n).symm t)) ≫ homX n =
            eR.hom ≫ SB.ιChainComplex (σ n ((σ n).symm t)) :=
          (hcolim_F n).fac (coconeX n) ⟨(σ n).symm t⟩
        rw [Category.assoc, hfac, Equiv.apply_symm_apply, eR.inv_hom_id_assoc]
        simp [SSet.ιChainComplex]
        exact (Category.comp_id _).symm }
  have hisoX_ι (n : ℕ) (s : SA _⦋n⦌) :
      F.map (SA.ιChainComplex s) ≫ (isoX n).hom = eR.hom ≫ SB.ιChainComplex (σ n s) :=
    (hcolim_F n).fac (coconeX n) ⟨s⟩
  let isoC : (F.mapHomologicalComplex _).obj CA ≅ CB :=
    HomologicalComplex.Hom.isoOfComponents isoX fun i j hij ↦ by
      have hi : i = j + 1 := hij.symm
      subst hi
      apply (hcolim_F (j + 1)).hom_ext
      intro ⟨s⟩
      dsimp [SSet.chainComplexXCofan]
      rw [← F.map_comp_assoc, SSet.ιChainComplex_d, F.map_sum, Preadditive.sum_comp]
      rw [← Category.assoc, hisoX_ι (j + 1) s, Category.assoc, SSet.ιChainComplex_d,
        Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [F.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
        hisoX_ι j (SA.δ k s), hσ_δ j k s]
  -- Exactness of `F` yields `F.obj (CA.homology k) ≅ CB.homology k` for all `k`.
  have _ : F.PreservesHomology := inferInstance
  unfold materialEulerCharacteristic GradedObject.eulerChar
  refine finsum_congr fun k ↦ ?_
  have hisoH : F.obj (CA.homology k) ≅ CB.homology k :=
    ((CA.sc k).mapHomologyIso F).symm ≪≫ (HomologicalComplex.homologyFunctor _ _ k).mapIso isoC
  have hfr : Module.finrank k0 (CA.homology k) = Module.finrank ku (CB.homology k) := by
    rw [← hfinrank_F (CA.homology k)]
    exact hisoH.toLinearEquiv.finrank_eq
  change ComplexShape.χ (ComplexShape.down ℕ) k * (Module.finrank k0 (CA.homology k) : ℤ) =
    ComplexShape.χ (ComplexShape.down ℕ) k * (Module.finrank ku (CB.homology k) : ℤ)
  rw [hfr]

end EulerUniv

/-- Locally finite `Q ⊆ E` with finite fibers `{i : ι | c i = q}` implies `Countable ι`. -/
public theorem countable_of_finite_fibers_in_locally_finite.{uE}
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type uE} {c : ι → E} {Q : Set E}
    (hcQ : ∀ i, c i ∈ Q)
    (hc_fin : ∀ q ∈ Q, {i : ι | c i = q}.Finite)
    (hQ_fin : ∀ R : ℝ, 0 ≤ R → (Q ∩ Metric.closedBall (0 : E) R).Finite) :
    Countable ι := by
  have hQ_cnt : Q.Countable := countable_of_finite_inter_closedBall hQ_fin
  have huniv : (univ : Set ι) = ⋃ q ∈ Q, {i : ι | c i = q} := by
    ext i
    simp only [mem_univ, mem_iUnion, mem_ofPred_eq, true_iff]
    exact ⟨c i, hcQ i, rfl⟩
  have hcnt_univ : (univ : Set ι).Countable := by
    rw [huniv]
    exact hQ_cnt.biUnion fun q hq ↦ (hc_fin q hq).countable
  exact Set.countable_univ_iff.mp hcnt_univ

/-- **Universe-polymorphic & emptiness-safe `PunctureFilling` genus reduction**:
Transfers `materialTwiceCappedGenus ∞ (univ : Set D.atlas.manifold) ≤ (G : ℕ∞)` to
`PunctureFilling φ` for `M : Type`, `E : Type uE`, `ι : Type uE` with `[Countable ι]`,
without requiring `[Nonempty D.atlas.manifold]`. -/
public theorem materialTwiceCappedGenus_punctureFilling_of_atlas_le_countable.{uE}
    {M : Type} {E : Type uE}
    [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    {ι : Type uE} [Countable ι] {φ : ι → 𝔻* → D.atlas.manifold}
    (hφ_emb : ∀ i, IsOpenEmbedding (φ i))
    (hφ_atlas :
      letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
      ∀ i, PunctureFilling.puncturedDiscChart (hφ_emb i) ∈
        IsManifold.maximalAtlas IC ∞ D.atlas.manifold)
    (hT2_X :
      letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
      T2Space (PunctureFilling φ))
    {G : ℕ}
    (hAtlas_genus : materialTwiceCappedGenus ∞ (univ : Set D.atlas.manifold) ≤ (G : ℕ∞)) :
    letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
    let X := PunctureFilling φ
    let cX : ChartedSpace ℂ X := PunctureFilling.chartedSpace hφ_emb
    let pX : ChartedSpace Plane X := @chartedSpacePlaneOfComplex X _ cX
    @materialTwiceCappedGenus X _ pX ∞ (univ : Set X) ≤ (G : ℕ∞) := by
  let _ : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
  let _ : IsManifold IC ∞ D.atlas.manifold := atlasIsManifoldComplex D.atlas
  let _ : T2Space (PunctureFilling φ) := hT2_X
  by_cases hne : Nonempty D.atlas.manifold
  · have _ : Nonempty D.atlas.manifold := hne
    let ι₀ : Type := Shrink.{0} ι
    let e_ι : ι ≃ ι₀ := equivShrink.{0} ι
    let φ₀ : ι₀ → 𝔻* → D.atlas.manifold := fun j ↦ φ (e_ι.symm j)
    have hφ₀_emb : ∀ j, IsOpenEmbedding (φ₀ j) := fun j ↦ hφ_emb (e_ι.symm j)
    have hφ₀_atlas : ∀ j, PunctureFilling.puncturedDiscChart (hφ₀_emb j) ∈
        IsManifold.maximalAtlas IC ∞ D.atlas.manifold := fun j ↦ by
      have heqs : OpenPartialHomeomorph.EqOnSource
          (PunctureFilling.puncturedDiscChart (hφ₀_emb j))
          (PunctureFilling.puncturedDiscChart (hφ_emb (e_ι.symm j))) := by
        refine ⟨?_, ?_⟩
        · rw [PunctureFilling.puncturedDiscChart_source, PunctureFilling.puncturedDiscChart_source]
        · intro y hy
          rw [PunctureFilling.puncturedDiscChart_source] at hy
          obtain ⟨z, rfl⟩ := hy
          change (PunctureFilling.puncturedDiscChart (hφ₀_emb j)) (φ₀ j z) =
            (PunctureFilling.puncturedDiscChart (hφ_emb (e_ι.symm j))) (φ (e_ι.symm j) z)
          rw [PunctureFilling.puncturedDiscChart_apply, PunctureFilling.puncturedDiscChart_apply]
      intro e' he'
      have hcomp := hφ_atlas (e_ι.symm j) e' he'
      refine ⟨(contDiffGroupoid ∞ IC).mem_of_eqOnSource hcomp.1
          (heqs.symm'.trans' ⟨rfl, fun _ _ ↦ rfl⟩),
        (contDiffGroupoid ∞ IC).mem_of_eqOnSource hcomp.2
          (OpenPartialHomeomorph.EqOnSource.trans' ⟨rfl, fun _ _ ↦ rfl⟩ heqs)⟩
    let e_X : PunctureFilling φ ≃ₜ PunctureFilling φ₀ :=
      PunctureFilling.congr
        (fun i ↦ (hφ_emb i).continuous)
        (fun j ↦ (hφ₀_emb j).continuous)
        (Homeomorph.refl D.atlas.manifold) e_ι
        (fun i ↦ by simp [φ₀])
    have hT2_X₀ : T2Space (PunctureFilling φ₀) := e_X.symm.isEmbedding.t2Space
    have hX₀_genus :
        let X₀ := PunctureFilling φ₀
        let cX₀ : ChartedSpace ℂ X₀ := PunctureFilling.chartedSpace hφ₀_emb
        let pX₀ : ChartedSpace Plane X₀ := @chartedSpacePlaneOfComplex X₀ _ cX₀
        @materialTwiceCappedGenus X₀ _ pX₀ ∞ (univ : Set X₀) ≤ (G : ℕ∞) :=
      materialTwiceCappedGenus_punctureFilling_of_atlas_le D hφ₀_emb hφ₀_atlas hT2_X₀ hAtlas_genus
    let cX : ChartedSpace ℂ (PunctureFilling φ) := PunctureFilling.chartedSpace hφ_emb
    let pX : ChartedSpace Plane (PunctureFilling φ) := @chartedSpacePlaneOfComplex _ _ cX
    let cX₀ : ChartedSpace ℂ (PunctureFilling φ₀) := PunctureFilling.chartedSpace hφ₀_emb
    let pX₀ : ChartedSpace Plane (PunctureFilling φ₀) := @chartedSpacePlaneOfComplex _ _ cX₀
    have heX_smooth :
        letI : ChartedSpace Plane (PunctureFilling φ) := pX
        letI : ChartedSpace Plane (PunctureFilling φ₀) := pX₀
        ContMDiff IP IP ∞ e_X := by
      let _ : ChartedSpace Plane (PunctureFilling φ) := pX
      let _ : ChartedSpace Plane (PunctureFilling φ₀) := pX₀
      intro x
      rw [contMDiffAt_iff]
      refine ⟨e_X.continuous.continuousAt, ?_⟩
      induction x using PunctureFilling.induction with
      | incl y =>
        let cy := chartAt ℂ y
        have hopen : IsOpen (complexToPlaneCLE.symm ⁻¹' cy.target : Set Plane) :=
          cy.open_target.preimage complexToPlaneCLE.symm.continuous
        have hy_mem : complexToPlaneCLE (cy y) ∈ complexToPlaneCLE.symm ⁻¹' cy.target := by
          simp [cy.map_source (mem_chart_source ℂ y)]
        have heq_on : ∀ z ∈ complexToPlaneCLE.symm ⁻¹' cy.target,
            (extChartAt IP (e_X (PunctureFilling.incl φ y)) ∘ e_X ∘
              (extChartAt IP (PunctureFilling.incl φ y)).symm) z = z := by
          intro z hz
          have hz_t : complexToPlaneCLE.symm z ∈ cy.target := hz
          simp only [Function.comp_apply, extChartAt_coe, extChartAt_coe_symm,
            modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_eq]
          rw [PunctureFilling.congr_apply_incl, Homeomorph.refl_apply]
          change complexToPlaneCLE
            ((@chartAt ℂ _ _ _ cX₀ (PunctureFilling.incl φ₀ y))
              (e_X ((@chartAt ℂ _ _ _ cX (PunctureFilling.incl φ y)).symm (complexToPlaneCLE.symm z)))) = z
          rw [PunctureFilling.chartAt_incl_symm_apply, PunctureFilling.congr_apply_incl,
            Homeomorph.refl_apply, PunctureFilling.chartAt_incl_apply_incl,
            id_eq, cy.right_inv hz_t, complexToPlaneCLE.apply_symm_apply]
        have hval : extChartAt IP (PunctureFilling.incl φ y) (PunctureFilling.incl φ y) =
            complexToPlaneCLE (cy y) := by
          change complexToPlaneCLE ((@chartAt ℂ _ _ _ cX (PunctureFilling.incl φ y))
            (PunctureFilling.incl φ y)) = complexToPlaneCLE (cy y)
          rw [PunctureFilling.chartAt_incl_apply_incl]
        rw [hval]
        refine contDiffWithinAt_id.congr_of_eventuallyEq
          (Eventually.filter_mono nhdsWithin_le_nhds
            (Filter.eventually_of_mem (hopen.mem_nhds hy_mem) heq_on))
          (heq_on _ hy_mem)
      | center i =>
        have hopen : IsOpen (complexToPlaneCLE.symm ⁻¹' Metric.ball (0 : ℂ) 1 : Set Plane) :=
          Metric.isOpen_ball.preimage complexToPlaneCLE.symm.continuous
        have h0_mem : complexToPlaneCLE (0 : ℂ) ∈
            complexToPlaneCLE.symm ⁻¹' Metric.ball (0 : ℂ) 1 := by
          simp
        have heq_on : ∀ z ∈ complexToPlaneCLE.symm ⁻¹' Metric.ball (0 : ℂ) 1,
            (extChartAt IP (e_X (PunctureFilling.center φ i)) ∘ e_X ∘
              (extChartAt IP (PunctureFilling.center φ i)).symm) z = z := by
          intro z hz
          let w : 𝔻 := ⟨complexToPlaneCLE.symm z, hz⟩
          simp only [Function.comp_apply, extChartAt_coe, extChartAt_coe_symm,
            modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_eq]
          rw [PunctureFilling.congr_apply_center]
          change complexToPlaneCLE
            ((@chartAt ℂ _ _ _ cX₀ (PunctureFilling.center φ₀ (e_ι i)))
              (e_X ((@chartAt ℂ _ _ _ cX (PunctureFilling.center φ i)).symm (w : ℂ)))) = z
          rw [PunctureFilling.chartAt_center_symm_apply]
          have hdisc : e_X (PunctureFilling.disc φ i w) = PunctureFilling.disc φ₀ (e_ι i) w := by
            by_cases hw0 : w = 0
            · rw [hw0, PunctureFilling.disc_zero, PunctureFilling.disc_zero,
                PunctureFilling.congr_apply_center]
            · have hw_ne : (w : ℂ) ≠ 0 := fun h ↦ hw0 (Subtype.ext h)
              let w' : 𝔻* := ⟨w.1, w.2, hw_ne⟩
              have hw_eq : w = Set.inclusion Set.sdiff_subset w' := rfl
              rw [hw_eq, PunctureFilling.disc_inclusion, PunctureFilling.disc_inclusion,
                PunctureFilling.congr_apply_incl]
              simp [φ₀]
          rw [hdisc, PunctureFilling.chartAt_center_apply_disc]
          exact complexToPlaneCLE.apply_symm_apply z
        have hval : extChartAt IP (PunctureFilling.center φ i) (PunctureFilling.center φ i) =
            complexToPlaneCLE (0 : ℂ) := by
          change complexToPlaneCLE ((@chartAt ℂ _ _ _ cX (PunctureFilling.center φ i))
            (PunctureFilling.center φ i)) = complexToPlaneCLE (0 : ℂ)
          rw [PunctureFilling.chartAt_center_apply_center]
        rw [hval]
        refine contDiffWithinAt_id.congr_of_eventuallyEq
          (Eventually.filter_mono nhdsWithin_le_nhds
            (Filter.eventually_of_mem (hopen.mem_nhds h0_mem) heq_on))
          (heq_on _ h0_mem)
    let _ : ChartedSpace Plane (PunctureFilling φ) := pX
    let _ : ChartedSpace Plane (PunctureFilling φ₀) := pX₀
    rw [materialTwiceCappedGenus_le_nat_iff] at hX₀_genus ⊢
    intro S_X _
    let K₀ : Set (PunctureFilling φ₀) := e_X '' S_X.carrier
    have hK₀_comp : IsCompact K₀ := S_X.isCompact_carrier.image e_X.continuous
    let eS : K₀ ≃ₜ S_X.carrier :=
      { toFun := fun y ↦ ⟨e_X.symm y.val, by
          obtain ⟨x, hx, hxy⟩ := y.2; rwa [← hxy, e_X.symm_apply_apply]⟩
        invFun := fun x ↦ ⟨e_X x.val, x.val, x.2, rfl⟩
        left_inv := fun y ↦ Subtype.ext (e_X.apply_symm_apply y.val)
        right_inv := fun x ↦ Subtype.ext (e_X.symm_apply_apply x.val)
        continuous_toFun := (e_X.symm.continuous.comp continuous_subtype_val).subtype_mk (fun y ↦ by
          obtain ⟨x, hx, hxy⟩ := y.2; change e_X.symm y.val ∈ S_X.carrier; rwa [← hxy, e_X.symm_apply_apply])
        continuous_invFun := (e_X.continuous.comp continuous_subtype_val).subtype_mk (fun x ↦
          ⟨x.val, x.2, rfl⟩) }
    let atlas₀ : ChartedSpace (EuclideanHalfSpace 2) K₀ := chartedSpaceOfHomeomorph eS S_X.atlas
    have hMan₀ : @IsManifold ℝ _ E2 _ _ (EuclideanHalfSpace 2) _ (𝓡∂ 2) ∞ K₀ _ atlas₀ :=
      isManifold_of_homeomorph (𝓡∂ 2) ∞ eS S_X.atlas S_X.isManifold_carrier
    have hSmooth₀ :
        letI := atlas₀
        ContMDiff (𝓡∂ 2) IP ∞ (Subtype.val : K₀ → PunctureFilling φ₀) := by
      let _ : ChartedSpace (EuclideanHalfSpace 2) K₀ := atlas₀
      let _ : IsManifold (𝓡∂ 2) ∞ K₀ := hMan₀
      let _ : ChartedSpace (EuclideanHalfSpace 2) S_X.carrier := S_X.atlas
      let _ : IsManifold (𝓡∂ 2) ∞ S_X.carrier := S_X.isManifold_carrier
      intro y
      have heS_smooth : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (eS : K₀ → S_X.carrier) y := by
        rw [contMDiffAt_iff]
        refine ⟨eS.continuous.continuousAt, ?_⟩
        have heq : EqOn (extChartAt (𝓡∂ 2) (eS y) ∘ eS ∘ (extChartAt (𝓡∂ 2) y).symm) id
            (extChartAt (𝓡∂ 2) y).target := by
          intro z hz
          have hzr : z ∈ range (𝓡∂ 2) := by
            simpa [extChartAt, OpenPartialHomeomorph.extend_target] using hz.1
          have hzt : (𝓡∂ 2).symm z ∈ (S_X.atlas.chartAt (eS y)).target := by
            have hz' : z ∈ ((chartAt (EuclideanHalfSpace 2) y).extend (𝓡∂ 2)).target := hz
            rw [OpenPartialHomeomorph.extend_target] at hz'
            have h1 : (𝓡∂ 2).symm z ∈
                (eS.toOpenPartialHomeomorph.trans (S_X.atlas.chartAt (eS y))).target := hz'.1
            simpa [OpenPartialHomeomorph.trans_target] using h1
          change (𝓡∂ 2) ((S_X.atlas.chartAt (eS y))
            (eS (eS.symm ((S_X.atlas.chartAt (eS y)).symm ((𝓡∂ 2).symm z))))) = z
          rw [eS.apply_symm_apply, (S_X.atlas.chartAt (eS y)).right_inv hzt, (𝓡∂ 2).right_inv hzr]
        exact contDiffWithinAt_id.congr_of_eventuallyEq
          (Eventually.mono (extChartAt_target_mem_nhdsWithin y) fun z hz ↦ heq hz)
          (heq (mem_extChartAt_target y))
      have hcomp := (heX_smooth (eS y).val).comp y ((S_X.smooth_inclusion (eS y)).comp y heS_smooth)
      refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
      change z.val = e_X (e_X.symm z.val)
      exact (e_X.apply_symm_apply z.val).symm
    have hLC₀ :
        letI := atlas₀
        LocallyConnectedSpace ((𝓡∂ 2).boundary K₀) := by
      let _ := atlas₀
      let hb := boundaryHomeomorph_of_homeomorph eS S_X.atlas
      let _ : ChartedSpace (EuclideanHalfSpace 2) S_X.carrier := S_X.atlas
      have _ : LocallyConnectedSpace ((𝓡∂ 2).boundary S_X.carrier) := S_X.locallyConnected_boundary
      exact Topology.IsOpenEmbedding.locallyConnectedSpace (f := hb) hb.isOpenEmbedding
    let S₀ : CompactSmoothSubsurface (PunctureFilling φ₀) ∞ :=
      ⟨K₀, hK₀_comp, atlas₀, hMan₀, hSmooth₀, hLC₀⟩
    have hcc_equiv : ∀ {α : Type uE} {β : Type} [TopologicalSpace α] [TopologicalSpace β]
        (h : α ≃ₜ β), ConnectedComponents α ≃ ConnectedComponents β := fun {α β} _ _ h ↦ by
      have hmap_to : ∀ (x y : α), (connectedComponentSetoid α).r x y →
          ConnectedComponents.mk (h x) = ConnectedComponents.mk (h y) := by
        intro x y hxy
        apply Quotient.sound
        have hconn : IsConnected (h '' connectedComponent x) :=
          isConnected_connectedComponent.image h h.continuous.continuousOn
        have hsub : h '' connectedComponent x ⊆ connectedComponent (h x) :=
          hconn.isPreconnected.subset_connectedComponent ⟨x, mem_connectedComponent, rfl⟩
        exact connectedComponent_eq (hsub ⟨y, hxy ▸ mem_connectedComponent, rfl⟩)
      have hmap_inv : ∀ (x y : β), (connectedComponentSetoid β).r x y →
          ConnectedComponents.mk (h.symm x) = ConnectedComponents.mk (h.symm y) := by
        intro x y hxy
        apply Quotient.sound
        have hconn : IsConnected (h.symm '' connectedComponent x) :=
          isConnected_connectedComponent.image h.symm h.symm.continuous.continuousOn
        have hsub : h.symm '' connectedComponent x ⊆ connectedComponent (h.symm x) :=
          hconn.isPreconnected.subset_connectedComponent ⟨x, mem_connectedComponent, rfl⟩
        exact connectedComponent_eq (hsub ⟨y, hxy ▸ mem_connectedComponent, rfl⟩)
      exact
        { toFun := Quotient.lift (s := connectedComponentSetoid α) (ConnectedComponents.mk ∘ h)
            hmap_to
          invFun := Quotient.lift (s := connectedComponentSetoid β) (ConnectedComponents.mk ∘ h.symm)
            hmap_inv
          left_inv := fun c ↦ Quotient.inductionOn' c fun x ↦ by
            change ConnectedComponents.mk (h.symm (h x)) = ConnectedComponents.mk x; simp
          right_inv := fun c ↦ Quotient.inductionOn' c fun y ↦ by
            change ConnectedComponents.mk (h (h.symm y)) = ConnectedComponents.mk y; simp }
    have hC : Nat.card (ConnectedComponents S_X.carrier) =
        Nat.card (ConnectedComponents S₀.carrier) :=
      Nat.card_congr (hcc_equiv eS.symm)
    have hB : Nat.card (ConnectedComponents S_X.boundary) =
        Nat.card (ConnectedComponents S₀.boundary) :=
      Nat.card_congr (hcc_equiv (boundaryHomeomorph_of_homeomorph eS S_X.atlas).symm)
    have hχ : materialEulerCharacteristic S_X.carrier = materialEulerCharacteristic S₀.carrier :=
      (materialEulerCharacteristic_congr_univ eS).symm
    have hdef : S_X.twiceEulerDefect = S₀.twiceEulerDefect := by
      unfold CompactSmoothSubsurface.twiceEulerDefect
      rw [hC, hB, hχ]
    rw [hdef]
    exact hX₀_genus S₀ (subset_univ _)
  · have hY_empty : IsEmpty D.atlas.manifold := not_nonempty_iff.mp hne
    have hι_empty : IsEmpty ι := ⟨fun i ↦
      hY_empty.false (φ i ⟨(1 / 2 : ℂ), by norm_num [Metric.mem_ball, dist_zero_right]⟩)⟩
    have hX_empty : IsEmpty (PunctureFilling φ) := ⟨fun x ↦ by
      induction x using PunctureFilling.induction with
      | incl y => exact hY_empty.false y
      | center i => exact hι_empty.false i⟩
    let cX : ChartedSpace ℂ (PunctureFilling φ) := PunctureFilling.chartedSpace hφ_emb
    let pX : ChartedSpace Plane (PunctureFilling φ) := @chartedSpacePlaneOfComplex _ _ cX
    dsimp only
    rw [@materialTwiceCappedGenus_of_isEmpty _ _ pX hX_empty ∞ (univ : Set (PunctureFilling φ))]
    exact bot_le

/-- **Direct wrapper of `materialTwiceCappedGenus_punctureFilling_of_atlas_le_countable`**
discharging `[Countable ι]` automatically from locally finite `Q` and finite fibers
`{i : ι | c i = q}`. -/
public theorem materialTwiceCappedGenus_punctureFilling_of_atlas_le_of_finite_fibers.{uE}
    {M : Type} {E : Type uE}
    [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    {ι : Type uE} {φ : ι → 𝔻* → D.atlas.manifold} {c : ι → E}
    (hφ_emb : ∀ i, IsOpenEmbedding (φ i))
    (hφ_atlas :
      letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
      ∀ i, PunctureFilling.puncturedDiscChart (hφ_emb i) ∈
        IsManifold.maximalAtlas IC ∞ D.atlas.manifold)
    (hT2_X :
      letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
      T2Space (PunctureFilling φ))
    (hcQ : ∀ i, c i ∈ Q)
    (hc_fin : ∀ q ∈ Q, {i : ι | c i = q}.Finite)
    (hQ_fin : ∀ R : ℝ, 0 ≤ R → (Q ∩ Metric.closedBall (0 : E) R).Finite)
    {G : ℕ}
    (hAtlas_genus : materialTwiceCappedGenus ∞ (univ : Set D.atlas.manifold) ≤ (G : ℕ∞)) :
    letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
    let X := PunctureFilling φ
    let cX : ChartedSpace ℂ X := PunctureFilling.chartedSpace hφ_emb
    let pX : ChartedSpace Plane X := @chartedSpacePlaneOfComplex X _ cX
    @materialTwiceCappedGenus X _ pX ∞ (univ : Set X) ≤ (G : ℕ∞) := by
  have _ : Countable ι := countable_of_finite_fibers_in_locally_finite hcQ hc_fin hQ_fin
  exact materialTwiceCappedGenus_punctureFilling_of_atlas_le_countable
    D hφ_emb hφ_atlas hT2_X hAtlas_genus

end UniversePolymorphicPunctureFillingGenus

end LeanGeometry.Ilmanen1995
