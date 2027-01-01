module

public import LeanGeometry.Ilmanen1995.SmoothCircleDiskExtension
public import LeanGeometry.Ilmanen1995.SmoothRiemannianDiskDouble
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import TauCeti.Analysis.Complex.Beltrami.Chart
public import TauCeti.Analysis.PDE.Regularity.Smooth
public import TauCeti.Geometry.Manifold.Morse.Deformation.Normalized
public import TauCeti.Geometry.Manifold.Morse.EulerCharacteristic
public import TauCeti.Geometry.Manifold.Morse.Lemma
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Measure
public import TauCeti.Geometry.Manifold.Sard.EqualDimension

/-! # Smooth Riemannian disk recognition

Building on `SmoothRiemannianDiskDouble`, given a `CollaredRegion.{u} M` with
`eulerChar ↥C.SigmaBar = 1` and a `τ`-invariant smooth Riemannian metric `g` on
`DoubleE2 C` that is flat Euclidean `|dz|²` on unit closed coordinate balls around antipodal
poles `xPos, xNeg = swap xPos`:

* **Section 0**: Radial cutoff, Euclidean harmonicity of `log ‖z‖`, smooth bump functions,
  positivity of Riemannian volume integrals on nonempty open sets, and `laplaceBeltrami` locality.
* **Section 1 (Step A)**: Construct the antisymmetric logarithmic singular potential `u₀`
  and its smooth antisymmetric Laplacian RHS `f₀` (vanishing identically near `xPos, xNeg`
  and outside `VPos ∪ VNeg`), with `∫ f₀ dV = 0`.
* **Section 2 (Step B)**: Solve `-Δ_g w = f₀` weakly via `SobolevH1.existsUnique_dirichletForm_eq`,
  deduce `w ∘ swap = -w` by uniqueness and isometry invariance, upgrade `w` to a global `C^∞`
  function via `SobolevH1.exists_continuousLinearMap_w1p_extChartAt` and
  `TauCeti.PDE.UniformlyEllipticOn.exists_contDiffOn_ae_eq_of_contDiffOn`, and form the
  antisymmetric harmonic Green potential `u := u₀ + w`.
-/

@[expose] public section

namespace LeanGeometry.Ilmanen1995

open Set Function Filter Topology Metric MeasureTheory Bundle
open TopologicalSpace (Opens)
open scoped Manifold ContDiff RealInnerProductSpace ComplexConjugate ENNReal NNReal Gradient
open scoped Laplacian Matrix Distributions

universe u

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓘(ℝ, E2)

/-! ## Section 0: Small utility lemmas (cutoff, `Δ log ‖z‖ = 0`, bumps, volume positivity) -/

section Helpers

/-- Smooth radial cutoff `χ : ℝ → ℝ` equal to `1` on `(-∞, 1 / 4]` and `0` on `[3 / 4, ∞)`. -/
noncomputable def diskPoleCutoff (r : ℝ) : ℝ :=
  1 - Real.smoothTransition ((r - 1 / 4) / (1 / 2))

theorem contDiff_diskPoleCutoff : ContDiff ℝ ∞ diskPoleCutoff := by
  unfold diskPoleCutoff
  exact contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))

theorem diskPoleCutoff_eq_one {r : ℝ} (hr : r ≤ 1 / 4) : diskPoleCutoff r = 1 := by
  unfold diskPoleCutoff
  have hle : (r - 1 / 4) / (1 / 2) ≤ 0 := by linarith
  rw [Real.smoothTransition.zero_of_nonpos hle, sub_zero]

theorem diskPoleCutoff_eq_zero {r : ℝ} (hr : 3 / 4 ≤ r) : diskPoleCutoff r = 0 := by
  unfold diskPoleCutoff
  have hge : 1 ≤ (r - 1 / 4) / (1 / 2) := by linarith
  rw [Real.smoothTransition.one_of_one_le hge, sub_self]

theorem diskPoleCutoff_mem_Icc (r : ℝ) : diskPoleCutoff r ∈ Icc (0 : ℝ) 1 := by
  unfold diskPoleCutoff
  exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    sub_le_self 1 (Real.smoothTransition.nonneg _)⟩

/-- The radial Euclidean function `z ↦ diskPoleCutoff ‖z‖ * Real.log ‖z‖` is smooth on
`E2 \ {0}`, equals `Real.log ‖z‖` on `ball 0 (1 / 4) \ {0}`, and vanishes for `‖z‖ ≥ 3 / 4`. -/
noncomputable def euclideanLogCutoff (z : E2) : ℝ :=
  diskPoleCutoff ‖z‖ * Real.log ‖z‖

theorem contDiffAt_euclideanLogCutoff {z : E2} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ euclideanLogCutoff z := by
  have hnorm : ContDiffAt ℝ ∞ (fun y : E2 ↦ ‖y‖) z := contDiffAt_norm ℝ hz
  have hpos : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  exact (contDiff_diskPoleCutoff.contDiffAt.comp z hnorm).mul
    ((Real.contDiffAt_log.mpr hpos).comp z hnorm)

theorem euclideanLogCutoff_eq_log {z : E2} (hz : ‖z‖ < 1 / 4) :
    euclideanLogCutoff z = Real.log ‖z‖ := by
  simp [euclideanLogCutoff, diskPoleCutoff_eq_one hz.le]

theorem euclideanLogCutoff_eq_zero {z : E2} (hz : 3 / 4 ≤ ‖z‖) :
    euclideanLogCutoff z = 0 := by
  simp [euclideanLogCutoff, diskPoleCutoff_eq_zero hz]

/-- On `E2 \ {0}`, the flat Euclidean Laplacian of `z ↦ Real.log ‖z‖` vanishes identically. -/
theorem laplacian_log_norm_e2 {z : E2} (hz : z ≠ 0) :
    Δ (fun y : E2 ↦ Real.log ‖y‖) z = 0 := by
  have hsq : ∀ y : E2, y ≠ 0 → Real.log ‖y‖ = (1 / 2 : ℝ) * Real.log (‖y‖ ^ 2) := by
    intro y _
    rw [Real.log_pow]; push_cast; ring
  have hsq_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hgrad_log : ∀ y : E2, y ≠ 0 → ∇ (fun w : E2 ↦ Real.log ‖w‖) y = (‖y‖ ^ 2)⁻¹ • y := by
    intro y hy
    have hnsq_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
    have hf1 : HasFDerivAt (fun w : E2 ↦ ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) y := by
      have h := (hasFDerivAt_id y).norm_sq
      have hlin : (2 : ℝ) • innerSL ℝ y =
          (2 : ℕ) • (innerSL ℝ (id y)).comp (ContinuousLinearMap.id ℝ E2) := by
        ext v; simp
      exact hlin ▸ h
    have hf2 : HasFDerivAt (fun w : E2 ↦ (1 / 2 : ℝ) * Real.log (‖w‖ ^ 2))
        ((‖y‖ ^ 2)⁻¹ • innerSL ℝ y) y := by
      have h := ((Real.hasDerivAt_log hnsq_pos.ne').comp_hasFDerivAt y hf1).const_mul (1 / 2 : ℝ)
      have hlin : (1 / 2 : ℝ) • ((‖y‖ ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ y)) =
          (‖y‖ ^ 2)⁻¹ • innerSL ℝ y := by
        ext v; simp [smul_eq_mul]; ring
      simpa only [Function.comp_def, hlin] using h
    have hevy : (fun w : E2 ↦ Real.log ‖w‖) =ᶠ[𝓝 y]
        fun w : E2 ↦ (1 / 2 : ℝ) * Real.log (‖w‖ ^ 2) := by
      filter_upwards [isOpen_ne.mem_nhds hy] with w hw
      exact hsq w hw
    have hgf := (hf2.congr_of_eventuallyEq hevy).hasGradientAt.gradient
    rw [hgf]
    apply (InnerProductSpace.toDual ℝ E2).injective
    ext v
    simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  have hlap := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    (fun y : E2 ↦ Real.log ‖y‖) (EuclideanSpace.basisFun (Fin 2) ℝ)) z
  rw [hlap]
  have h_eq_d : ∀ i : Fin 2,
      iteratedFDeriv ℝ 2 (fun y : E2 ↦ Real.log ‖y‖) z
        ![EuclideanSpace.basisFun (Fin 2) ℝ i, EuclideanSpace.basisFun (Fin 2) ℝ i] =
      ⟪fderiv ℝ (fun y : E2 ↦ (‖y‖ ^ 2)⁻¹ • y) z (EuclideanSpace.basisFun (Fin 2) ℝ i),
        EuclideanSpace.basisFun (Fin 2) ℝ i⟫ := by
    intro i
    have hf_ev : (fun y : E2 ↦ ∇ (fun w : E2 ↦ Real.log ‖w‖) y) =ᶠ[𝓝 z]
        fun y : E2 ↦ (‖y‖ ^ 2)⁻¹ • y := by
      filter_upwards [isOpen_ne.mem_nhds hz] with y hy
      exact hgrad_log y hy
    have hdiff : DifferentiableAt ℝ (fun y : E2 ↦ (‖y‖ ^ 2)⁻¹ • y) z :=
      (((hasFDerivAt_id z).norm_sq).differentiableAt.inv hsq_pos.ne').smul differentiableAt_id
    have hgr : HasFDerivAt (fun y : E2 ↦ fderiv ℝ (fun w : E2 ↦ Real.log ‖w‖) y)
        ((InnerProductSpace.toDual ℝ E2).toContinuousLinearMap.comp
          (fderiv ℝ (fun y : E2 ↦ (‖y‖ ^ 2)⁻¹ • y) z)) z := by
      have hfd_eq : (fun y : E2 ↦ fderiv ℝ (fun w : E2 ↦ Real.log ‖w‖) y) =ᶠ[𝓝 z]
          fun y : E2 ↦ (InnerProductSpace.toDual ℝ E2) ((‖y‖ ^ 2)⁻¹ • y) := by
        filter_upwards [hf_ev] with y hy
        ext v
        rw [← hy, InnerProductSpace.toDual_apply_apply, gradient,
          ← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
      have hcomp := (InnerProductSpace.toDual ℝ E2).toContinuousLinearMap.hasFDerivAt.comp z
        hdiff.hasFDerivAt
      exact hcomp.congr_of_eventuallyEq hfd_eq
    rw [iteratedFDeriv_two_apply, hgr.fderiv]
    simp [InnerProductSpace.toDual_apply_apply]
  have hf_smul : HasFDerivAt (fun y : E2 ↦ (‖y‖ ^ 2)⁻¹ • y)
      ((‖z‖ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ E2 -
        ((2 / (‖z‖ ^ 2) ^ 2) • (innerSL ℝ z).smulRight z)) z := by
    have hnsq : HasFDerivAt (fun y : E2 ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z := by
      have h := (hasFDerivAt_id z).norm_sq
      have hlin : (2 : ℝ) • innerSL ℝ z =
          (2 : ℕ) • (innerSL ℝ (id z)).comp (ContinuousLinearMap.id ℝ E2) := by
        ext v; simp
      exact hlin ▸ h
    have hinv : HasFDerivAt (fun y : E2 ↦ (‖y‖ ^ 2)⁻¹)
        ((-(2 / (‖z‖ ^ 2) ^ 2)) • innerSL ℝ z) z := by
      have h := (hasDerivAt_inv hsq_pos.ne').comp_hasFDerivAt z hnsq
      have hlin : (-((‖z‖ ^ 2) ^ 2)⁻¹) • ((2 : ℝ) • innerSL ℝ z) =
          (-(2 / (‖z‖ ^ 2) ^ 2)) • innerSL ℝ z := by
        ext v; simp [smul_eq_mul]; ring
      simpa only [Function.comp_def, hlin] using h
    have hsm := hinv.smul (hasFDerivAt_id z)
    have hlin : (‖z‖ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ E2 -
        (2 / (‖z‖ ^ 2) ^ 2) • (innerSL ℝ z).smulRight z =
        (‖z‖ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ E2 +
          ((-(2 / (‖z‖ ^ 2) ^ 2)) • innerSL ℝ z).smulRight (id z) := by
      ext v
      simp [ContinuousLinearMap.smulRight_apply, sub_eq_add_neg, neg_smul, mul_assoc]
    exact hlin ▸ hsm
  simp_rw [h_eq_d, hf_smul.fderiv]
  simp only [Fin.sum_univ_two, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_sub_left, real_inner_smul_left, OrthonormalBasis.inner_eq_one, mul_one]
  have hnorm_sq : ⟪z, EuclideanSpace.basisFun (Fin 2) ℝ 0⟫ *
      ⟪z, EuclideanSpace.basisFun (Fin 2) ℝ 0⟫ +
      ⟪z, EuclideanSpace.basisFun (Fin 2) ℝ 1⟫ *
      ⟪z, EuclideanSpace.basisFun (Fin 2) ℝ 1⟫ = ‖z‖ ^ 2 := by
    have hparseval := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_sq_inner_right z
    simpa [Fin.sum_univ_two, sq] using hparseval
  field_simp [hsq_pos.ne']
  linarith [hnorm_sq]

theorem laplacian_euclideanLogCutoff_eq_zero_of_lt {z : E2} (hz0 : z ≠ 0) (hz : ‖z‖ < 1 / 4) :
    Δ euclideanLogCutoff z = 0 := by
  have hev : euclideanLogCutoff =ᶠ[𝓝 z] fun y : E2 ↦ Real.log ‖y‖ := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with y hy
    exact euclideanLogCutoff_eq_log hy
  have hL : Δ euclideanLogCutoff z = Δ (fun y : E2 ↦ Real.log ‖y‖) z := by
    rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
          euclideanLogCutoff (EuclideanSpace.basisFun (Fin 2) ℝ)) z,
        congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
          (fun y : E2 ↦ Real.log ‖y‖) (EuclideanSpace.basisFun (Fin 2) ℝ)) z]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hev.iteratedFDeriv ℝ 2).eq_of_nhds]
  rw [hL, laplacian_log_norm_e2 hz0]

theorem laplacian_euclideanLogCutoff_eq_zero_of_ge {z : E2} (hz : 3 / 4 < ‖z‖) :
    Δ euclideanLogCutoff z = 0 := by
  have hev : euclideanLogCutoff =ᶠ[𝓝 z] fun _ : E2 ↦ (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with y hy
    exact euclideanLogCutoff_eq_zero hy.le
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
        euclideanLogCutoff (EuclideanSpace.basisFun (Fin 2) ℝ)) z]
  simp [(hev.iteratedFDeriv ℝ 2).eq_of_nhds]

/-- The smooth Euclidean RHS `euclideanLogRHS : E2 → ℝ` equal to `Δ (euclideanLogCutoff)` off `0`
and `0` at `0`. -/
noncomputable def euclideanLogRHS (z : E2) : ℝ :=
  if z = 0 then 0 else Δ euclideanLogCutoff z

theorem euclideanLogRHS_eq_zero_of_lt {z : E2} (hz : ‖z‖ < 1 / 4) :
    euclideanLogRHS z = 0 := by
  unfold euclideanLogRHS
  split_ifs with h0
  · rfl
  · exact laplacian_euclideanLogCutoff_eq_zero_of_lt h0 hz

theorem euclideanLogRHS_eq_zero_of_ge {z : E2} (hz : 3 / 4 < ‖z‖) :
    euclideanLogRHS z = 0 := by
  unfold euclideanLogRHS
  split_ifs with h0
  · rfl
  · exact laplacian_euclideanLogCutoff_eq_zero_of_ge hz

theorem contDiff_euclideanLogRHS : ContDiff ℝ ∞ euclideanLogRHS := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    have hev : euclideanLogRHS =ᶠ[𝓝 (0 : E2)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [ball_mem_nhds (0 : E2) (by norm_num : (0 : ℝ) < 1 / 4)] with y hy
      exact euclideanLogRHS_eq_zero_of_lt (by simpa [mem_ball_zero_iff] using hy)
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hev : euclideanLogRHS =ᶠ[𝓝 z] fun y ↦ Δ euclideanLogCutoff y := by
      filter_upwards [isOpen_ne.mem_nhds hz] with y hy
      simp [euclideanLogRHS, hy]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have hsm : ContDiffAt ℝ ∞ euclideanLogCutoff z := contDiffAt_euclideanLogCutoff hz
    have hsum : (fun y : E2 ↦ Δ euclideanLogCutoff y) =
        fun y : E2 ↦ ∑ i : Fin 2, iteratedFDeriv ℝ 2 euclideanLogCutoff y
          ![EuclideanSpace.basisFun (Fin 2) ℝ i, EuclideanSpace.basisFun (Fin 2) ℝ i] :=
      InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
        (EuclideanSpace.basisFun (Fin 2) ℝ)
    rw [hsum]
    refine ContDiffAt.sum fun i _ ↦ ?_
    have h2 : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ 2 euclideanLogCutoff) z :=
      hsm.iteratedFDeriv_right (by simp)
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E2) ℝ
      ![EuclideanSpace.basisFun (Fin 2) ℝ i, EuclideanSpace.basisFun (Fin 2) ℝ i]).contDiff.contDiffAt).comp z h2

/-- A smooth compactly supported nonnegative bump function on a manifold equal to `1` at `x₀`
and supported inside an open neighborhood `U` of `x₀`. -/
theorem exists_smooth_bump_on_double
    {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace E2 N] [IsManifold I2 ∞ N]
    {U : Set N} (hU : IsOpen U) {x₀ : N} (hx₀ : x₀ ∈ U) :
    ∃ φ : C^∞⟮I2, N; ℝ⟯,
      (∀ x, 0 ≤ φ x) ∧ φ x₀ = 1 ∧ tsupport (φ : N → ℝ) ⊆ U := by
  classical
  let e := chartAt E2 x₀
  have hpre : IsOpen (e.target ∩ e.symm ⁻¹' U) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hU
  have hmem : e x₀ ∈ e.target ∩ e.symm ⁻¹' U :=
    ⟨e.map_source (mem_chart_source E2 x₀), by
      simpa [e.left_inv (mem_chart_source E2 x₀)] using hx₀⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hpre (e x₀) hmem
  let b : ContDiffBump (e x₀) := ⟨r / 4, r / 2, by linarith, by linarith⟩
  let φfun : N → ℝ := fun x ↦ if x ∈ e.source then b (e x) else 0
  have hsupp_sub : tsupport φfun ⊆ e.source ∩ e ⁻¹' closedBall (e x₀) (r / 2) := by
    have hcl : IsClosed (e.symm '' closedBall (e x₀) (r / 2)) :=
      ((isCompact_closedBall (e x₀) (r / 2)).image_of_continuousOn
        (e.continuousOn_symm.mono fun z hz ↦
          (hr_sub (closedBall_subset_ball (by linarith) hz)).1)).isClosed
    have heq : e.source ∩ e ⁻¹' closedBall (e x₀) (r / 2) =
        e.symm '' closedBall (e x₀) (r / 2) := by
      ext y; constructor
      · rintro ⟨hy, hzy⟩
        exact ⟨e y, hzy, e.left_inv hy⟩
      · rintro ⟨z, hz, rfl⟩
        have hzt : z ∈ e.target := (hr_sub (closedBall_subset_ball (by linarith) hz)).1
        exact ⟨e.map_target hzt, by simpa [e.right_inv hzt] using hz⟩
    rw [heq]
    refine closure_minimal ?_ hcl
    intro y hy
    rw [Function.mem_support] at hy
    by_cases hys : y ∈ e.source
    · simp only [φfun, hys, ↓reduceIte] at hy
      have hz : e y ∈ closedBall (e x₀) (r / 2) :=
        ball_subset_closedBall (b.support_eq ▸ Function.mem_support.mpr hy)
      exact ⟨e y, hz, e.left_inv hys⟩
    · simp [φfun, hys] at hy
  have htsupp_U : tsupport φfun ⊆ U := by
    intro y hy
    obtain ⟨hys, hball⟩ := hsupp_sub hy
    have hz : e y ∈ ball (e x₀) r := closedBall_subset_ball (by linarith) hball
    have hmemU := (hr_sub hz).2
    simpa [e.left_inv hys] using hmemU
  have hsm : ContMDiff I2 IR ∞ φfun := by
    intro y
    by_cases hy : y ∈ e.source
    · have hev : φfun =ᶠ[𝓝 y] fun x ↦ b (e x) := by
        filter_upwards [e.open_source.mem_nhds hy] with x hx
        simp [φfun, hx]
      exact ((b.contDiff.contMDiff.contMDiffAt).comp y
        ((contMDiffOn_chart (I := I2) (n := ∞) (x := x₀)).contMDiffAt
          (e.open_source.mem_nhds hy))).congr_of_eventuallyEq hev
    · have hnot : y ∉ tsupport φfun := fun h ↦ hy (hsupp_sub h).1
      have hev : φfun =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport φfun).isOpen_compl.mem_nhds hnot] with x hx
        exact image_eq_zero_of_notMem_tsupport hx
      exact contMDiffAt_const.congr_of_eventuallyEq hev
  refine ⟨⟨φfun, hsm⟩, fun x ↦ ?_, ?_, htsupp_U⟩
  · change 0 ≤ φfun x
    dsimp only [φfun]; split_ifs
    · exact b.nonneg
    · exact le_rfl
  · change φfun x₀ = 1
    dsimp only [φfun]
    rw [ite_eq_left (mem_chart_source E2 x₀)]
    exact b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)

/-- On a Riemannian manifold, the lower integral of a nonnegative continuous function that is
strictly positive at some point `x₀` is strictly positive. -/
theorem lintegral_riemannianVolume_pos_local
    {N : Type*} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace E2 N] [IsManifold I2 ∞ N]
    [MeasurableSpace N] [BorelSpace N]
    [RiemannianBundle (fun x : N ↦ TangentSpace I2 x)]
    [IsContinuousRiemannianBundle E2 (fun x : N ↦ TangentSpace I2 x)]
    [IsContMDiffRiemannianBundle I2 0 E2 (fun x : N ↦ TangentSpace I2 x)]
    {f : N → ℝ} (hf : Continuous f) {x₀ : N} (hx₀ : 0 < f x₀) :
    0 < ∫⁻ x, ENNReal.ofReal (f x) ∂TauCeti.riemannianVolume I2 N := by
  let := TauCeti.extChartAtMeasurableSpaceE (E := E2)
  have := TauCeti.extChartAtBorelSpaceE (E := E2)
  let e := extChartAt I2 x₀
  let ρ := TauCeti.chartVolumeDensity (I := I2) x₀
  have hx₀_s : x₀ ∈ (trivializationAt E2 (TangentSpace I2) x₀).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' x₀
  have hρ_pos : 0 < ρ x₀ := TauCeti.chartVolumeDensity_pos x₀ hx₀_s
  let W : Set E2 := e.target ∩ e.symm ⁻¹' ({x | 0 < f x} ∩
    (trivializationAt E2 (TangentSpace I2) x₀).baseSet)
  have hW_open : IsOpen W :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀)
      ((isOpen_lt continuous_const hf).inter (trivializationAt E2 (TangentSpace I2) x₀).open_baseSet)
  have hW_mem : e x₀ ∈ W :=
    ⟨e.map_source (mem_extChartAt_source x₀), by
      simpa [e.left_inv (mem_extChartAt_source x₀)] using And.intro hx₀ hx₀_s⟩
  have hsub_int : ∫⁻ y in W, ENNReal.ofReal (ρ (e.symm y)) * ENNReal.ofReal (f (e.symm y))
        ∂(Module.finBasis ℝ E2).addHaar ≤
      ∫⁻ x, ENNReal.ofReal (f x) ∂TauCeti.riemannianVolume I2 N := by
    have heq := TauCeti.setLIntegral_riemannianVolume_inter_preimage (I := I2) x₀ hW_open
      inter_subset_left (fun x ↦ ENNReal.ofReal (f x))
    exact heq.symm.le.trans (setLIntegral_le_lintegral _ _)
  have hlint_pos : 0 < ∫⁻ y in W, ENNReal.ofReal (ρ (e.symm y)) * ENNReal.ofReal (f (e.symm y))
      ∂(Module.finBasis ℝ E2).addHaar := by
    let c : ℝ := (ρ x₀ / 2) * (f x₀ / 2)
    have hc_pos : 0 < c := by positivity
    have hρ_c : ContinuousOn ρ (trivializationAt E2 (TangentSpace I2) x₀).baseSet := by
      have : IsManifold I2 ((0 : ℕ∞ω) + 1) N := by norm_num; infer_instance
      exact (TauCeti.contMDiffOn_chartVolumeDensity (I := I2) (n := 0) x₀).continuousOn
    have hcont_prod : ContinuousOn (fun y : E2 ↦ ρ (e.symm y) * f (e.symm y)) W :=
      (hρ_c.comp ((continuousOn_extChartAt_symm x₀).mono inter_subset_left)
        (fun y (hy : y ∈ W) ↦ hy.2.2)).mul
        (hf.comp_continuousOn ((continuousOn_extChartAt_symm x₀).mono inter_subset_left))
    have hval_gt : c < ρ (e.symm (e x₀)) * f (e.symm (e x₀)) := by
      rw [e.left_inv (mem_extChartAt_source x₀)]; dsimp only [c]; nlinarith
    have hU_open : IsOpen (W ∩ {y : E2 | c < ρ (e.symm y) * f (e.symm y)}) :=
      hcont_prod.isOpen_inter_preimage hW_open isOpen_Ioi
    have hU_ne : (W ∩ {y : E2 | c < ρ (e.symm y) * f (e.symm y)}).Nonempty := ⟨e x₀, hW_mem, hval_gt⟩
    have hmeas_pos : (Module.finBasis ℝ E2).addHaar
        (W ∩ {y : E2 | c < ρ (e.symm y) * f (e.symm y)}) ≠ 0 :=
      Measure.IsOpenPosMeasure.open_pos _ hU_open hU_ne
    calc (0 : ℝ≥0∞)
        < ENNReal.ofReal c * (Module.finBasis ℝ E2).addHaar
            (W ∩ {y : E2 | c < ρ (e.symm y) * f (e.symm y)}) :=
          ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_pos).ne' hmeas_pos
      _ = ∫⁻ _ in W ∩ {y : E2 | c < ρ (e.symm y) * f (e.symm y)}, ENNReal.ofReal c
            ∂(Module.finBasis ℝ E2).addHaar := by simp
      _ ≤ ∫⁻ y in W ∩ {y : E2 | c < ρ (e.symm y) * f (e.symm y)},
            ENNReal.ofReal (ρ (e.symm y)) * ENNReal.ofReal (f (e.symm y))
            ∂(Module.finBasis ℝ E2).addHaar := by
          refine setLIntegral_mono' hU_open.measurableSet fun y hy ↦ ?_
          rw [← ENNReal.ofReal_mul (TauCeti.chartVolumeDensity_nonneg _ _)]
          exact ENNReal.ofReal_le_ofReal hy.2.le
      _ ≤ ∫⁻ y in W, ENNReal.ofReal (ρ (e.symm y)) * ENNReal.ofReal (f (e.symm y))
            ∂(Module.finBasis ℝ E2).addHaar :=
          lintegral_mono_set inter_subset_left
  exact hlint_pos.trans_le hsub_int

/-- Two continuous functions on an open set `U` that agree a.e. for `riemannianVolume`
agree everywhere on `U`. -/
theorem eqOn_of_ae_eq_riemannianVolume
    {N : Type*} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace E2 N] [IsManifold I2 ∞ N]
    [MeasurableSpace N] [BorelSpace N]
    [RiemannianBundle (fun x : N ↦ TangentSpace I2 x)]
    [IsContinuousRiemannianBundle E2 (fun x : N ↦ TangentSpace I2 x)]
    [IsContMDiffRiemannianBundle I2 0 E2 (fun x : N ↦ TangentSpace I2 x)]
    {U : Set N} (hU : IsOpen U) {f g : N → ℝ}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hae : f =ᵐ[(TauCeti.riemannianVolume I2 N).restrict U] g) :
    EqOn f g U := by
  intro x₀ hx₀
  by_contra hne
  have hpos : 0 < |f x₀ - g x₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hV_open : IsOpen {x ∈ U | 0 < |f x - g x|} :=
    (hf.sub hg).abs.isOpen_inter_preimage hU isOpen_Ioi
  obtain ⟨φ, hφ_nn, hφ_one, hφ_supp⟩ := exists_smooth_bump_on_double hV_open ⟨hx₀, hpos⟩
  have hprod_cont : Continuous (fun x : N ↦ φ x * |f x - g x|) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ tsupport (φ : N → ℝ)
    · exact φ.2.continuous.continuousAt.mul
        (((hf.sub hg).abs).continuousAt (hU.mem_nhds (hφ_supp hx).1))
    · have hev : (fun y : N ↦ φ y * |f y - g y|) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
        simp [image_eq_zero_of_notMem_tsupport hy]
      exact continuousAt_const.congr hev.symm
  have hli_pos : 0 < ∫⁻ x, ENNReal.ofReal (φ x * |f x - g x|)
      ∂TauCeti.riemannianVolume I2 N :=
    lintegral_riemannianVolume_pos_local hprod_cont (by rw [hφ_one, one_mul]; exact hpos)
  have hae_zero : (fun x ↦ ENNReal.ofReal (φ x * |f x - g x|))
      =ᵐ[TauCeti.riemannianVolume I2 N] 0 := by
    have h1 := (ae_restrict_iff' hU.measurableSet).mp hae
    filter_upwards [h1] with x hx
    by_cases hxU : x ∈ U
    · simp [hx hxU]
    · have hnt : x ∉ tsupport (φ : N → ℝ) := fun ht ↦ hxU (hφ_supp ht).1
      simp [image_eq_zero_of_notMem_tsupport hnt]
  have hli_zero : ∫⁻ x, ENNReal.ofReal (φ x * |f x - g x|)
      ∂TauCeti.riemannianVolume I2 N = 0 := by
    rw [lintegral_congr_ae hae_zero]; simp
  exact hli_pos.ne' hli_zero

end Helpers

/-! ## Section 1 (Step A): Antisymmetric singular potential `u₀` and smooth RHS `f₀` -/

section GreenPotentialSetup

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace Plane M] [IsManifold IP ∞ M] {C : CollaredRegion M}
  (S : C.SymmetricFlatMetricData)

/-- The `RiemannianBundle` instance on `DoubleE2 C` induced by `S.metric`. -/
@[instance_reducible]
noncomputable def doubleRiemannianBundle (S : C.SymmetricFlatMetricData) :
    RiemannianBundle (fun x : DoubleE2 C ↦ TangentSpace I2 x) :=
  ⟨S.metric.toRiemannianMetric⟩

theorem isContMDiffRiemannianBundle_double (S : C.SymmetricFlatMetricData) :
    letI := doubleRiemannianBundle S
    IsContMDiffRiemannianBundle I2 ∞ E2 (fun x : DoubleE2 C ↦ TangentSpace I2 x) :=
  letI := doubleRiemannianBundle S
  ⟨⟨S.metric.inner, S.metric.contMDiff, fun _ _ _ ↦ rfl⟩⟩

theorem isContinuousRiemannianBundle_double (S : C.SymmetricFlatMetricData) :
    letI := doubleRiemannianBundle S
    IsContinuousRiemannianBundle E2 (fun x : DoubleE2 C ↦ TangentSpace I2 x) :=
  letI := doubleRiemannianBundle S
  ⟨⟨S.metric.inner, S.metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩

/-- The antisymmetric singular potential `u₀ : DoubleE2 C → ℝ` equal to
`χ(‖zPos x‖) log ‖zPos x‖` on `VPos \ {xPos}`, `-χ(‖zNeg x‖) log ‖zNeg x‖` on `VNeg \ {xNeg}`,
and `0` elsewhere. -/
noncomputable def greenPotential0 (x : DoubleE2 C) : ℝ := by
  classical
  exact if x ∈ S.VPos then euclideanLogCutoff (S.zPos x)
    else if DoubleE2.swap x ∈ S.VPos then -euclideanLogCutoff (S.zPos (DoubleE2.swap x))
    else 0

theorem greenPotential0_swap (x : DoubleE2 C) :
    greenPotential0 S (DoubleE2.swap x) = -greenPotential0 S x := by
  classical
  unfold greenPotential0
  rw [DoubleE2.swap_involutive]
  by_cases hx : x ∈ S.VPos
  · have hns : DoubleE2.swap x ∉ S.VPos := fun hs ↦
      S.hV_disjoint.le_bot ⟨hs, ⟨x, hx, rfl⟩⟩
    simp [hx, hns]
  · by_cases hsx : DoubleE2.swap x ∈ S.VPos
    · simp [hx, hsx]
    · simp [hx, hsx]

theorem greenPotential0_eq_of_mem_VPos {x : DoubleE2 C} (hx : x ∈ S.VPos) :
    greenPotential0 S x = euclideanLogCutoff (S.zPos x) := by
  classical
  simp [greenPotential0, hx]

theorem greenPotential0_eq_of_mem_VNeg {x : DoubleE2 C} (hx : DoubleE2.swap x ∈ S.VPos) :
    greenPotential0 S x = -euclideanLogCutoff (S.zPos (DoubleE2.swap x)) := by
  classical
  have hns : x ∉ S.VPos := fun h ↦
    S.hV_disjoint.le_bot ⟨h, ⟨DoubleE2.swap x, hx, DoubleE2.swap_involutive x⟩⟩
  simp [greenPotential0, hns, hx]

theorem greenPotential0_eq_zero_outside {x : DoubleE2 C}
    (hx : x ∉ S.VPos) (hsx : DoubleE2.swap x ∉ S.VPos) :
    greenPotential0 S x = 0 := by
  classical
  simp [greenPotential0, hx, hsx]

theorem zPos_ne_zero_of_ne_xPos {x : DoubleE2 C} (hx : x ∈ S.VPos) (hp : x ≠ S.xPos) :
    S.zPos x ≠ 0 := fun h0 ↦ hp <| by
  have h1 : S.zPos.symm (S.zPos x) = S.zPos.symm 0 := congrArg S.zPos.symm h0
  have hl : S.zPos.symm (S.zPos x) = x := S.zPos.left_inv (S.hzPos_source.symm ▸ hx)
  have h2 : S.zPos.symm (S.zPos S.xPos) = S.xPos :=
    S.zPos.left_inv (S.hzPos_source.symm ▸ S.hxPos_mem)
  rw [S.hzPos_center] at h2
  exact hl.symm.trans (h1.trans h2)

theorem isClosed_VPos_closedBall (r : ℝ) (hr : r < 2) :
    IsClosed (S.VPos ∩ S.zPos ⁻¹' closedBall (0 : E2) r) := by
  have heq : S.VPos ∩ S.zPos ⁻¹' closedBall (0 : E2) r =
      S.zPos.symm '' closedBall (0 : E2) r := by
    ext y; constructor
    · rintro ⟨hy, hzy⟩
      exact ⟨S.zPos y, hzy, S.zPos.left_inv (S.hzPos_source.symm ▸ hy)⟩
    · rintro ⟨z, hz, rfl⟩
      have hzt : z ∈ S.zPos.target := S.hzPos_target.symm ▸ closedBall_subset_ball hr hz
      refine ⟨S.hzPos_source ▸ S.zPos.map_target hzt, ?_⟩
      change S.zPos (S.zPos.symm z) ∈ closedBall (0 : E2) r
      rwa [show S.zPos (S.zPos.symm z) = z from S.zPos.right_inv hzt]
  rw [heq]
  exact ((isCompact_closedBall (0 : E2) r).image_of_continuousOn
    (S.zPos.toOpenPartialHomeomorph.symm.continuousOn.mono fun z hz ↦ by
      change z ∈ S.zPos.target
      rw [S.hzPos_target]; exact closedBall_subset_ball hr hz)).isClosed

theorem contMDiffAt_greenPotential0 {x : DoubleE2 C} (hp : x ≠ S.xPos) (hn : x ≠ S.xNeg) :
    ContMDiffAt I2 IR ∞ (greenPotential0 S) x := by
  by_cases hx : x ∈ S.VPos
  · have hz_ne := zPos_ne_zero_of_ne_xPos S hx hp
    have hev : greenPotential0 S =ᶠ[𝓝 x] fun y ↦ euclideanLogCutoff (S.zPos y) := by
      filter_upwards [S.hVPos_open.mem_nhds hx] with y hy
      exact greenPotential0_eq_of_mem_VPos S hy
    exact ((contDiffAt_euclideanLogCutoff hz_ne).contMDiffAt.comp x
      (S.zPos.contMDiffOn_toFun.contMDiffAt ((S.hzPos_source.symm ▸ S.hVPos_open).mem_nhds
        (S.hzPos_source.symm ▸ hx)))).congr_of_eventuallyEq hev
  · by_cases hsx : DoubleE2.swap x ∈ S.VPos
    · have hsp : DoubleE2.swap x ≠ S.xPos := fun h ↦ hn <| by
        have := congrArg DoubleE2.swap h
        rwa [DoubleE2.swap_involutive, S.hx_swap] at this
      have hz_ne := zPos_ne_zero_of_ne_xPos S hsx hsp
      have hopen : IsOpen (DoubleE2.swap ⁻¹' S.VPos) :=
        S.hVPos_open.preimage DoubleE2.swap.continuous
      have hsm_comp : ContMDiffAt I2 IR ∞
          (fun y ↦ -euclideanLogCutoff (S.zPos (DoubleE2.swap y))) x :=
        ((contDiffAt_euclideanLogCutoff hz_ne).contMDiffAt.comp x
          ((S.zPos.contMDiffOn_toFun.contMDiffAt ((S.hzPos_source.symm ▸ S.hVPos_open).mem_nhds
            (S.hzPos_source.symm ▸ hsx))).comp x DoubleE2.swap.contMDiff.contMDiffAt)).neg
      refine hsm_comp.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hsx] with y hy
      exact greenPotential0_eq_of_mem_VNeg S hy
    · have hclPos := isClosed_VPos_closedBall S (3 / 4) (by norm_num)
      have hclNeg := hclPos.preimage DoubleE2.swap.continuous
      have hmem : x ∈ (S.VPos ∩ S.zPos ⁻¹' closedBall (0 : E2) (3 / 4))ᶜ ∩
          (DoubleE2.swap ⁻¹' (S.VPos ∩ S.zPos ⁻¹' closedBall (0 : E2) (3 / 4)))ᶜ :=
        ⟨fun h ↦ hx h.1, fun h ↦ hsx h.1⟩
      have hev : greenPotential0 S =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(hclPos.isOpen_compl.inter hclNeg.isOpen_compl).mem_nhds hmem] with y ⟨hy1, hy2⟩
        by_cases hvp : y ∈ S.VPos
        · have hgt : 3 / 4 < ‖S.zPos y‖ := by
            have : S.zPos y ∉ closedBall (0 : E2) (3 / 4) := fun h ↦ hy1 ⟨hvp, h⟩
            simpa [mem_closedBall_zero_iff] using this
          rw [greenPotential0_eq_of_mem_VPos S hvp, euclideanLogCutoff_eq_zero hgt.le]
        · by_cases hvn : DoubleE2.swap y ∈ S.VPos
          · have hgt : 3 / 4 < ‖S.zPos (DoubleE2.swap y)‖ := by
              have : S.zPos (DoubleE2.swap y) ∉ closedBall (0 : E2) (3 / 4) := fun h ↦ hy2 ⟨hvn, h⟩
              simpa [mem_closedBall_zero_iff] using this
            rw [greenPotential0_eq_of_mem_VNeg S hvn, euclideanLogCutoff_eq_zero hgt.le, neg_zero]
          · exact greenPotential0_eq_zero_outside S hvp hvn
      exact contMDiffAt_const.congr_of_eventuallyEq hev

/-- The smooth antisymmetric RHS `greenRHS0 : DoubleE2 C → ℝ` equal to
`euclideanLogRHS (S.zPos x)` on `VPos`, `-euclideanLogRHS (S.zPos (swap x))` on `VNeg`,
and `0` elsewhere. -/
noncomputable def greenRHS0 (x : DoubleE2 C) : ℝ := by
  classical
  exact if x ∈ S.VPos then euclideanLogRHS (S.zPos x)
    else if DoubleE2.swap x ∈ S.VPos then -euclideanLogRHS (S.zPos (DoubleE2.swap x))
    else 0

theorem greenRHS0_swap (x : DoubleE2 C) :
    greenRHS0 S (DoubleE2.swap x) = -greenRHS0 S x := by
  classical
  unfold greenRHS0
  rw [DoubleE2.swap_involutive]
  by_cases hx : x ∈ S.VPos
  · have hns : DoubleE2.swap x ∉ S.VPos := fun hs ↦
      S.hV_disjoint.le_bot ⟨hs, ⟨x, hx, rfl⟩⟩
    simp [hx, hns]
  · by_cases hsx : DoubleE2.swap x ∈ S.VPos
    · simp [hx, hsx]
    · simp [hx, hsx]

theorem greenRHS0_eq_of_mem_VPos {x : DoubleE2 C} (hx : x ∈ S.VPos) :
    greenRHS0 S x = euclideanLogRHS (S.zPos x) := by
  classical
  simp [greenRHS0, hx]

theorem greenRHS0_eq_of_mem_VNeg {x : DoubleE2 C} (hx : DoubleE2.swap x ∈ S.VPos) :
    greenRHS0 S x = -euclideanLogRHS (S.zPos (DoubleE2.swap x)) := by
  classical
  have hns : x ∉ S.VPos := fun h ↦
    S.hV_disjoint.le_bot ⟨h, ⟨DoubleE2.swap x, hx, DoubleE2.swap_involutive x⟩⟩
  simp [greenRHS0, hns, hx]

theorem greenRHS0_eq_zero_outside {x : DoubleE2 C}
    (hx : x ∉ S.VPos) (hsx : DoubleE2.swap x ∉ S.VPos) :
    greenRHS0 S x = 0 := by
  classical
  simp [greenRHS0, hx, hsx]

theorem contMDiff_greenRHS0 : ContMDiff I2 IR ∞ (greenRHS0 S) := by
  intro x
  by_cases hx : x ∈ S.VPos
  · have hev : greenRHS0 S =ᶠ[𝓝 x] fun y ↦ euclideanLogRHS (S.zPos y) := by
      filter_upwards [S.hVPos_open.mem_nhds hx] with y hy
      exact greenRHS0_eq_of_mem_VPos S hy
    exact (contDiff_euclideanLogRHS.contMDiff.contMDiffAt.comp x
      (S.zPos.contMDiffOn_toFun.contMDiffAt ((S.hzPos_source.symm ▸ S.hVPos_open).mem_nhds
        (S.hzPos_source.symm ▸ hx)))).congr_of_eventuallyEq hev
  · by_cases hsx : DoubleE2.swap x ∈ S.VPos
    · have hopen : IsOpen (DoubleE2.swap ⁻¹' S.VPos) :=
        S.hVPos_open.preimage DoubleE2.swap.continuous
      have hev : greenRHS0 S =ᶠ[𝓝 x] fun y ↦ -euclideanLogRHS (S.zPos (DoubleE2.swap y)) := by
        filter_upwards [hopen.mem_nhds hsx] with y hy
        exact greenRHS0_eq_of_mem_VNeg S hy
      exact ((contDiff_euclideanLogRHS.contMDiff.contMDiffAt.comp x
        ((S.zPos.contMDiffOn_toFun.contMDiffAt ((S.hzPos_source.symm ▸ S.hVPos_open).mem_nhds
          (S.hzPos_source.symm ▸ hsx))).comp x DoubleE2.swap.contMDiff.contMDiffAt)).neg).congr_of_eventuallyEq hev
    · have hclPos := isClosed_VPos_closedBall S (3 / 4) (by norm_num)
      have hclNeg := hclPos.preimage DoubleE2.swap.continuous
      have hmem : x ∈ (S.VPos ∩ S.zPos ⁻¹' closedBall (0 : E2) (3 / 4))ᶜ ∩
          (DoubleE2.swap ⁻¹' (S.VPos ∩ S.zPos ⁻¹' closedBall (0 : E2) (3 / 4)))ᶜ :=
        ⟨fun h ↦ hx h.1, fun h ↦ hsx h.1⟩
      have hev : greenRHS0 S =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(hclPos.isOpen_compl.inter hclNeg.isOpen_compl).mem_nhds hmem] with y ⟨hy1, hy2⟩
        by_cases hvp : y ∈ S.VPos
        · have hgt : 3 / 4 < ‖S.zPos y‖ := by
            have : S.zPos y ∉ closedBall (0 : E2) (3 / 4) := fun h ↦ hy1 ⟨hvp, h⟩
            simpa [mem_closedBall_zero_iff] using this
          rw [greenRHS0_eq_of_mem_VPos S hvp, euclideanLogRHS_eq_zero_of_ge hgt]
        · by_cases hvn : DoubleE2.swap y ∈ S.VPos
          · have hgt : 3 / 4 < ‖S.zPos (DoubleE2.swap y)‖ := by
              have : S.zPos (DoubleE2.swap y) ∉ closedBall (0 : E2) (3 / 4) := fun h ↦ hy2 ⟨hvn, h⟩
              simpa [mem_closedBall_zero_iff] using this
            rw [greenRHS0_eq_of_mem_VNeg S hvn, euclideanLogRHS_eq_zero_of_ge hgt, neg_zero]
          · exact greenRHS0_eq_zero_outside S hvp hvn
      exact contMDiffAt_const.congr_of_eventuallyEq hev

/-- Smooth bundled version of `greenRHS0 S`. -/
noncomputable def greenRHS0Map : C^∞⟮I2, DoubleE2 C; ℝ⟯ :=
  ⟨greenRHS0 S, contMDiff_greenRHS0 S⟩

/-- Continuous bundled version of `greenRHS0 S`. -/
noncomputable def greenRHS0CMap : C(DoubleE2 C, ℝ) :=
  ⟨greenRHS0 S, (contMDiff_greenRHS0 S).continuous⟩

/-- Under `S.metric`, `DoubleE2.swap` is a smooth Riemannian isometry. -/
noncomputable def swapIsometry :
    letI := doubleRiemannianBundle S
    TauCeti.RiemannianIsometry I2 I2 (DoubleE2 C) (DoubleE2 C) :=
  letI := doubleRiemannianBundle S
  { toDiffeomorph := DoubleE2.swap
    inner_mfderiv' := fun x v w ↦ S.hmetric_swap x v w }

/-- By antisymmetry under the Riemannian isometry `swap`, `∫ greenRHS0 S dV = 0`. -/
theorem integral_greenRHS0_eq_zero :
    let := doubleRiemannianBundle S
    let := isContMDiffRiemannianBundle_double S
    let := isContinuousRiemannianBundle_double S
    let : MeasurableSpace (DoubleE2 C) := borel (DoubleE2 C)
    let : BorelSpace (DoubleE2 C) := ⟨rfl⟩
    ∫ x, greenRHS0 S x ∂TauCeti.riemannianVolume I2 (DoubleE2 C) = 0 := by
  let := doubleRiemannianBundle S
  have := isContMDiffRiemannianBundle_double S
  have := isContinuousRiemannianBundle_double S
  let : MeasurableSpace (DoubleE2 C) := borel (DoubleE2 C)
  have : BorelSpace (DoubleE2 C) := ⟨rfl⟩
  let Φ := swapIsometry S
  have hmp := Φ.measurePreserving_riemannianVolume
  have he : MeasurableEmbedding Φ := Φ.toDiffeomorph.toHomeomorph.measurableEmbedding
  have heq : ∫ x, greenRHS0 S (Φ x) ∂TauCeti.riemannianVolume I2 (DoubleE2 C) =
      ∫ x, greenRHS0 S x ∂TauCeti.riemannianVolume I2 (DoubleE2 C) :=
    hmp.integral_comp he (greenRHS0 S)
  have hneg : ∫ x, greenRHS0 S (Φ x) ∂TauCeti.riemannianVolume I2 (DoubleE2 C) =
      -∫ x, greenRHS0 S x ∂TauCeti.riemannianVolume I2 (DoubleE2 C) := by
    have hfun : (fun x ↦ greenRHS0 S (Φ x)) = fun x ↦ -greenRHS0 S x :=
      funext (greenRHS0_swap S)
    rw [hfun, integral_neg]
  linarith

end GreenPotentialSetup

/-! ## Section 2 (Step B): Weak Poisson solution, antisymmetry, and smooth elliptic regularity -/

section GreenPotentialSolution

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace Plane M] [IsManifold IP ∞ M] {C : CollaredRegion M}
  (S : C.SymmetricFlatMetricData)

/-- Helper: the constant linear equivalence sending `Module.finBasis ℝ E2` to the standard
orthonormal basis `EuclideanSpace.basisFun (Fin 2) ℝ`. -/
noncomputable def finBasisToStdE2 : E2 ≃L[ℝ] E2 :=
  let hcard : Module.finrank ℝ E2 = 2 := by simp
  ((Module.finBasis ℝ E2).equiv (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (finCongr hcard)).toContinuousLinearEquiv

theorem finBasisToStdE2_apply_finBasis (i : Fin (Module.finrank ℝ E2)) :
    finBasisToStdE2 (Module.finBasis ℝ E2 i) =
      EuclideanSpace.basisFun (Fin 2) ℝ (finCongr (by simp) i) := by
  simp [finBasisToStdE2]

/-- In a chart at `α`, the inner product of gradients of two smooth functions is the inverse
Gram matrix contraction of their coordinate partial derivatives (along `Module.finBasis ℝ E2`). -/
theorem inner_mgradient_eq_sum_chartInvGramMatrix
    {N : Type*} [TopologicalSpace N] [ChartedSpace E2 N] [IsManifold I2 ∞ N]
    [RiemannianBundle (fun x : N ↦ TangentSpace I2 x)]
    (α : N) {x : N} (hx : x ∈ (chartAt E2 α).source) (u v : N → ℝ) :
    inner ℝ (TauCeti.Manifold.mgradient I2 u x) (TauCeti.Manifold.mgradient I2 v x) =
      ∑ i, ∑ j,
        Riemannian.Tensor.chartInvGramMatrix (I := I2) α x i j *
          (mvfderiv I2 u x (Riemannian.Tensor.chartLocalFrame (I := I2) α i x) *
            mvfderiv I2 v x (Riemannian.Tensor.chartLocalFrame (I := I2) α j x)) := by
  have h1 := (Riemannian.Tensor.sum_inner_chartDualFrame_smul (I := I2) α hx
    (TauCeti.Manifold.mgradient I2 u x)).2
  conv_lhs => rw [← h1]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, Riemannian.Tensor.chartDualFrame_apply, sum_inner,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left,
    TauCeti.Manifold.inner_mgradient_right,
    TauCeti.Manifold.inner_mgradient_right]
  ring

/-- The weak Poisson solution `w ∈ H¹(DoubleE2 C)` solving `-Δ_g w = greenRHS0 S` with zero mean. -/
noncomputable def greenCorrectionH1 :
    let := doubleRiemannianBundle S
    let := isContinuousRiemannianBundle_double S
    let : MeasurableSpace (DoubleE2 C) := borel (DoubleE2 C)
    let : BorelSpace (DoubleE2 C) := ⟨rfl⟩
    TauCeti.Manifold.SobolevH1 I2 (DoubleE2 C) :=
  letI := doubleRiemannianBundle S
  haveI := isContinuousRiemannianBundle_double S
  letI : MeasurableSpace (DoubleE2 C) := borel (DoubleE2 C)
  haveI : BorelSpace (DoubleE2 C) := ⟨rfl⟩
  let fLp : Lp ℝ 2 (TauCeti.riemannianVolume I2 (DoubleE2 C)) :=
    ContinuousMap.toLp 2 (TauCeti.riemannianVolume I2 (DoubleE2 C)) ℝ (greenRHS0CMap S)
  have hf_zero : ∫ x, fLp x ∂TauCeti.riemannianVolume I2 (DoubleE2 C) = 0 := by
    have hae := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ)
      (TauCeti.riemannianVolume I2 (DoubleE2 C)) (greenRHS0CMap S)
    rw [integral_congr_ae hae]
    exact integral_greenRHS0_eq_zero S
  (TauCeti.Manifold.SobolevH1.existsUnique_dirichletForm_eq fLp hf_zero).choose

theorem greenCorrectionH1_spec :
    let := doubleRiemannianBundle S
    let := isContinuousRiemannianBundle_double S
    let : MeasurableSpace (DoubleE2 C) := borel (DoubleE2 C)
    let : BorelSpace (DoubleE2 C) := ⟨rfl⟩
    (∫ x, TauCeti.Manifold.SobolevH1.toLp (greenCorrectionH1 S) x
      ∂TauCeti.riemannianVolume I2 (DoubleE2 C) = 0) ∧
    ∀ v : TauCeti.Manifold.SobolevH1 I2 (DoubleE2 C),
      TauCeti.Manifold.SobolevH1.dirichletForm (greenCorrectionH1 S) v =
        ∫ x, greenRHS0 S x * TauCeti.Manifold.SobolevH1.toLp v x
          ∂TauCeti.riemannianVolume I2 (DoubleE2 C) := by
  let := doubleRiemannianBundle S
  have := isContinuousRiemannianBundle_double S
  let : MeasurableSpace (DoubleE2 C) := borel (DoubleE2 C)
  have : BorelSpace (DoubleE2 C) := ⟨rfl⟩
  let fLp : Lp ℝ 2 (TauCeti.riemannianVolume I2 (DoubleE2 C)) :=
    ContinuousMap.toLp 2 (TauCeti.riemannianVolume I2 (DoubleE2 C)) ℝ (greenRHS0CMap S)
  have hae := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ)
    (TauCeti.riemannianVolume I2 (DoubleE2 C)) (greenRHS0CMap S)
  have hf_zero : ∫ x, fLp x ∂TauCeti.riemannianVolume I2 (DoubleE2 C) = 0 := by
    rw [integral_congr_ae hae]; exact integral_greenRHS0_eq_zero S
  have hspec := (TauCeti.Manifold.SobolevH1.existsUnique_dirichletForm_eq fLp hf_zero).choose_spec.1
  refine ⟨hspec.1, fun v ↦ ?_⟩
  have h2 := hspec.2 v
  dsimp only [greenCorrectionH1]
  rw [h2]
  exact integral_congr_ae (hae.mono fun x hx ↦ congrArg (· * _) hx)

/-- Antisymmetry of `greenCorrectionH1` in `H¹(DoubleE2 C)` by uniqueness and isometry invariance. -/
theorem greenCorrectionH1_swap :
    let := doubleRiemannianBundle S
    let := isContinuousRiemannianBundle_double S
    let : MeasurableSpace (DoubleE2 C) := borel (DoubleE2 C)
    let : BorelSpace (DoubleE2 C) := ⟨rfl⟩
    TauCeti.Manifold.SobolevH1.compRiemannianIsometry (swapIsometry S) (greenCorrectionH1 S) =
      -greenCorrectionH1 S := by
  let := doubleRiemannianBundle S
  have := isContinuousRiemannianBundle_double S
  let : MeasurableSpace (DoubleE2 C) := borel (DoubleE2 C)
  have : BorelSpace (DoubleE2 C) := ⟨rfl⟩
  let Φ := swapIsometry S
  let fLp : Lp ℝ 2 (TauCeti.riemannianVolume I2 (DoubleE2 C)) :=
    ContinuousMap.toLp 2 (TauCeti.riemannianVolume I2 (DoubleE2 C)) ℝ (greenRHS0CMap S)
  have hae := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ)
    (TauCeti.riemannianVolume I2 (DoubleE2 C)) (greenRHS0CMap S)
  have hf_zero : ∫ x, fLp x ∂TauCeti.riemannianVolume I2 (DoubleE2 C) = 0 := by
    rw [integral_congr_ae hae]; exact integral_greenRHS0_eq_zero S
  have huniq := (TauCeti.Manifold.SobolevH1.existsUnique_dirichletForm_eq fLp hf_zero).choose_spec.2
  have hspec := greenCorrectionH1_spec S
  let w := greenCorrectionH1 S
  let w' := -TauCeti.Manifold.SobolevH1.compRiemannianIsometry Φ w
  have hw'_eq : w' = w := by
    refine huniq w' ⟨?_, fun v ↦ ?_⟩
    · rw [map_neg, integral_congr_ae (Lp.coeFn_neg _)]
      simp_rw [Pi.neg_apply, integral_neg]
      rw [TauCeti.Manifold.SobolevH1.toLp_compRiemannianIsometry]
      have hmp := Φ.measurePreserving_riemannianVolume
      have he : MeasurableEmbedding Φ := Φ.toDiffeomorph.toHomeomorph.measurableEmbedding
      have hc := integral_congr_ae (Lp.coeFn_compMeasurePreserving (TauCeti.Manifold.SobolevH1.toLp w) hmp)
      rw [hc]
      dsimp only [Function.comp_apply]
      rw [hmp.integral_comp he, hspec.1, neg_zero]
    · have hinv : Φ.trans Φ = TauCeti.RiemannianIsometry.refl I2 (DoubleE2 C) :=
        TauCeti.RiemannianIsometry.ext fun x ↦ by
          rw [TauCeti.RiemannianIsometry.trans_apply, TauCeti.RiemannianIsometry.refl_apply]
          exact DoubleE2.swap_involutive x
      let v' := TauCeti.Manifold.SobolevH1.compRiemannianIsometry Φ v
      have hdir : TauCeti.Manifold.SobolevH1.dirichletForm w' v =
          -TauCeti.Manifold.SobolevH1.dirichletForm w v' := by
        dsimp only [w', v']
        rw [map_neg, neg_apply]
        have hcomp_v : TauCeti.Manifold.SobolevH1.compRiemannianIsometry Φ
            (TauCeti.Manifold.SobolevH1.compRiemannianIsometry Φ v) = v := by
          have := TauCeti.Manifold.SobolevH1.compRiemannianIsometry_trans Φ Φ
          rw [hinv, TauCeti.Manifold.SobolevH1.compRiemannianIsometry_refl] at this
          simpa using congrArg (fun e ↦ e v) this.symm
        conv_lhs => rw [← hcomp_v]
        rw [TauCeti.Manifold.SobolevH1.dirichletForm_compRiemannianIsometry]
      rw [hdir, hspec.2 v']
      have hmp := Φ.measurePreserving_riemannianVolume
      have he : MeasurableEmbedding Φ := Φ.toDiffeomorph.toHomeomorph.measurableEmbedding
      have haev := Lp.coeFn_compMeasurePreserving (TauCeti.Manifold.SobolevH1.toLp v) hmp
      rw [TauCeti.Manifold.SobolevH1.toLp_compRiemannianIsometry]
      calc -∫ x, greenRHS0 S x *
              (Lp.compMeasurePreserving Φ hmp (TauCeti.Manifold.SobolevH1.toLp v)) x
                ∂TauCeti.riemannianVolume I2 (DoubleE2 C)
          = ∫ x, (-greenRHS0 S x) * TauCeti.Manifold.SobolevH1.toLp v (Φ x)
              ∂TauCeti.riemannianVolume I2 (DoubleE2 C) := by
            rw [← integral_neg]
            refine integral_congr_ae (haev.mono fun x hx ↦ ?_)
            change -(greenRHS0 S x * _) = _
            rw [hx]; simp [Function.comp_apply]
        _ = ∫ x, greenRHS0 S (Φ x) * TauCeti.Manifold.SobolevH1.toLp v (Φ x)
              ∂TauCeti.riemannianVolume I2 (DoubleE2 C) := by
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            change (-greenRHS0 S x) * _ = greenRHS0 S (DoubleE2.swap x) * _
            rw [greenRHS0_swap S]
        _ = ∫ x, greenRHS0 S x * TauCeti.Manifold.SobolevH1.toLp v x
              ∂TauCeti.riemannianVolume I2 (DoubleE2 C) :=
            hmp.integral_comp he (fun x ↦ greenRHS0 S x * TauCeti.Manifold.SobolevH1.toLp v x)
        _ = ∫ x, fLp x * TauCeti.Manifold.SobolevH1.toLp v x
              ∂TauCeti.riemannianVolume I2 (DoubleE2 C) :=
            integral_congr_ae (hae.mono fun x hx ↦ by
              change greenRHS0 S x * _ = fLp x * _
              exact congrArg (· * _) hx.symm)
  have := congrArg Neg.neg hw'_eq
  simpa [w', w] using this

end GreenPotentialSolution

/-! ## Section 2b: Elliptic regularity and the smooth Green potential `u = u₀ + w` -/

section GreenPotentialSmooth

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace Plane M] [IsManifold IP ∞ M]
  {C : CollaredRegion M} (S : C.SymmetricFlatMetricData)

/-- Coordinate elliptic coefficient matrix `a^{kl}(y) = ρ(e⁻¹ y) ∑_{i,j} G^{ij}(e⁻¹ y) b_j^k b_i^l`
for the Laplace-Beltrami operator in the extended chart `e = extChartAt I2 α`. -/
noncomputable def chartCoeffMatrix (α : DoubleE2 C) (y : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  let := doubleRiemannianBundle S
  let x := (extChartAt I2 α).symm y
  let ρ := TauCeti.chartVolumeDensity (I := I2) α x
  let Ginv := Riemannian.Tensor.chartInvGramMatrix (I := I2) α x
  let b := Module.finBasis ℝ E2
  Matrix.of fun k l ↦ ρ * ∑ i, ∑ j, Ginv i j * b j k * b i l

private theorem dotProduct_chartCoeffMatrix_mulVec (α : DoubleE2 C) (y : E2) (η ξ : E2) :
    η ⬝ᵥ (chartCoeffMatrix S α y *ᵥ ξ) =
      let := doubleRiemannianBundle S
      let x := (extChartAt I2 α).symm y
      let ρ := TauCeti.chartVolumeDensity (I := I2) α x
      let Ginv := Riemannian.Tensor.chartInvGramMatrix (I := I2) α x
      let b := Module.finBasis ℝ E2
      ρ * ∑ i, ∑ j, Ginv i j * ⟪ξ, b i⟫ * ⟪η, b j⟫ := by
  let := doubleRiemannianBundle S
  have hinner (v w : E2) : ⟪v, w⟫ = ∑ k : Fin 2, v k * w k := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  have hL : η ⬝ᵥ (chartCoeffMatrix S α y *ᵥ ξ) =
      ∑ k : Fin 2, ∑ l : Fin 2, ∑ i, ∑ j,
        TauCeti.chartVolumeDensity (I := I2) α ((extChartAt I2 α).symm y) *
          Riemannian.Tensor.chartInvGramMatrix (I := I2) α ((extChartAt I2 α).symm y) i j *
          (ξ l * Module.finBasis ℝ E2 i l) * (η k * Module.finBasis ℝ E2 j k) := by
    simp only [chartCoeffMatrix, dotProduct, Matrix.mulVec, Matrix.of_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hR : (TauCeti.chartVolumeDensity (I := I2) α ((extChartAt I2 α).symm y) *
        ∑ i, ∑ j, Riemannian.Tensor.chartInvGramMatrix (I := I2) α ((extChartAt I2 α).symm y) i j *
          ⟪ξ, Module.finBasis ℝ E2 i⟫ * ⟪η, Module.finBasis ℝ E2 j⟫) =
      ∑ i, ∑ j, ∑ k : Fin 2, ∑ l : Fin 2,
        TauCeti.chartVolumeDensity (I := I2) α ((extChartAt I2 α).symm y) *
          Riemannian.Tensor.chartInvGramMatrix (I := I2) α ((extChartAt I2 α).symm y) i j *
          (ξ l * Module.finBasis ℝ E2 i l) * (η k * Module.finBasis ℝ E2 j k) := by
    simp_rw [hinner]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hL]
  dsimp only
  rw [hR]
  calc ∑ k : Fin 2, ∑ l : Fin 2, ∑ i, ∑ j,
          TauCeti.chartVolumeDensity (I := I2) α ((extChartAt I2 α).symm y) *
            Riemannian.Tensor.chartInvGramMatrix (I := I2) α ((extChartAt I2 α).symm y) i j *
            (ξ l * Module.finBasis ℝ E2 i l) * (η k * Module.finBasis ℝ E2 j k)
      = ∑ k : Fin 2, ∑ i, ∑ j, ∑ l : Fin 2,
          TauCeti.chartVolumeDensity (I := I2) α ((extChartAt I2 α).symm y) *
            Riemannian.Tensor.chartInvGramMatrix (I := I2) α ((extChartAt I2 α).symm y) i j *
            (ξ l * Module.finBasis ℝ E2 i l) * (η k * Module.finBasis ℝ E2 j k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
    _ = ∑ i, ∑ k : Fin 2, ∑ j, ∑ l : Fin 2,
          TauCeti.chartVolumeDensity (I := I2) α ((extChartAt I2 α).symm y) *
            Riemannian.Tensor.chartInvGramMatrix (I := I2) α ((extChartAt I2 α).symm y) i j *
            (ξ l * Module.finBasis ℝ E2 i l) * (η k * Module.finBasis ℝ E2 j k) :=
        Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k : Fin 2, ∑ l : Fin 2,
          TauCeti.chartVolumeDensity (I := I2) α ((extChartAt I2 α).symm y) *
            Riemannian.Tensor.chartInvGramMatrix (I := I2) α ((extChartAt I2 α).symm y) i j *
            (ξ l * Module.finBasis ℝ E2 i l) * (η k * Module.finBasis ℝ E2 j k) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private theorem contDiffOn_chartCoeffMatrix_entry (α : DoubleE2 C) (k l : Fin 2) :
    ContDiffOn ℝ ∞ (fun y : E2 ↦ chartCoeffMatrix S α y k l) (extChartAt I2 α).target := by
  let := doubleRiemannianBundle S
  have := isContMDiffRiemannianBundle_double S
  have : IsManifold I2 ((∞ : ℕ∞ω) + 1) (DoubleE2 C) := by
    change IsManifold I2 ∞ (DoubleE2 C); infer_instance
  have hρ : ContMDiffOn I2 𝓘(ℝ) ∞ (TauCeti.chartVolumeDensity (I := I2) α)
      (trivializationAt E2 (TangentSpace I2) α).baseSet :=
    TauCeti.contMDiffOn_chartVolumeDensity (I := I2) (n := ∞) α
  have hG (i j) : ContMDiffOn I2 𝓘(ℝ) ∞
      (fun x ↦ Riemannian.Tensor.chartInvGramMatrix (I := I2) α x i j)
      (trivializationAt E2 (TangentSpace I2) α).baseSet :=
    Riemannian.Tensor.contMDiffOn_chartInvGramMatrix_entry (I := I2) (n := ∞) α i j
  have hterm (i j) : ContMDiffOn I2 𝓘(ℝ) ∞
      (fun x ↦ Riemannian.Tensor.chartInvGramMatrix (I := I2) α x i j *
        Module.finBasis ℝ E2 j k * Module.finBasis ℝ E2 i l)
      (trivializationAt E2 (TangentSpace I2) α).baseSet :=
    ((hG i j).mul contMDiffOn_const).mul contMDiffOn_const
  have hsum_j (i) : ContMDiffOn I2 𝓘(ℝ) ∞
      (fun x ↦ ∑ j, Riemannian.Tensor.chartInvGramMatrix (I := I2) α x i j *
        Module.finBasis ℝ E2 j k * Module.finBasis ℝ E2 i l)
      (trivializationAt E2 (TangentSpace I2) α).baseSet := by
    have : ∀ s : Finset (Fin (Module.finrank ℝ E2)), ContMDiffOn I2 𝓘(ℝ) ∞
        (fun x ↦ ∑ j ∈ s, Riemannian.Tensor.chartInvGramMatrix (I := I2) α x i j *
          Module.finBasis ℝ E2 j k * Module.finBasis ℝ E2 i l)
        (trivializationAt E2 (TangentSpace I2) α).baseSet := by
      intro s; induction s using Finset.cons_induction with
      | empty => simpa using contMDiffOn_const
      | cons a s ha ih =>
        have hEq : (fun x ↦ ∑ j ∈ Finset.cons a s ha,
            Riemannian.Tensor.chartInvGramMatrix (I := I2) α x i j *
              Module.finBasis ℝ E2 j k * Module.finBasis ℝ E2 i l) =
          (fun x ↦ Riemannian.Tensor.chartInvGramMatrix (I := I2) α x i a *
              Module.finBasis ℝ E2 a k * Module.finBasis ℝ E2 i l) +
          (fun x ↦ ∑ j ∈ s, Riemannian.Tensor.chartInvGramMatrix (I := I2) α x i j *
              Module.finBasis ℝ E2 j k * Module.finBasis ℝ E2 i l) :=
          funext fun x ↦ Finset.sum_cons ha
        rw [hEq]; exact (hterm i a).add ih
    exact this Finset.univ
  have hsum_i : ContMDiffOn I2 𝓘(ℝ) ∞
      (fun x ↦ ∑ i, ∑ j, Riemannian.Tensor.chartInvGramMatrix (I := I2) α x i j *
        Module.finBasis ℝ E2 j k * Module.finBasis ℝ E2 i l)
      (trivializationAt E2 (TangentSpace I2) α).baseSet := by
    have : ∀ s : Finset (Fin (Module.finrank ℝ E2)), ContMDiffOn I2 𝓘(ℝ) ∞
        (fun x ↦ ∑ i ∈ s, ∑ j, Riemannian.Tensor.chartInvGramMatrix (I := I2) α x i j *
          Module.finBasis ℝ E2 j k * Module.finBasis ℝ E2 i l)
        (trivializationAt E2 (TangentSpace I2) α).baseSet := by
      intro s; induction s using Finset.cons_induction with
      | empty => simpa using contMDiffOn_const
      | cons a s ha ih =>
        have hEq : (fun x ↦ ∑ i ∈ Finset.cons a s ha, ∑ j,
            Riemannian.Tensor.chartInvGramMatrix (I := I2) α x i j *
              Module.finBasis ℝ E2 j k * Module.finBasis ℝ E2 i l) =
          (fun x ↦ ∑ j, Riemannian.Tensor.chartInvGramMatrix (I := I2) α x a j *
              Module.finBasis ℝ E2 j k * Module.finBasis ℝ E2 a l) +
          (fun x ↦ ∑ i ∈ s, ∑ j, Riemannian.Tensor.chartInvGramMatrix (I := I2) α x i j *
              Module.finBasis ℝ E2 j k * Module.finBasis ℝ E2 i l) :=
          funext fun x ↦ Finset.sum_cons ha
        rw [hEq]; exact (hsum_j a).add ih
    exact this Finset.univ
  have hsum : ContMDiffOn I2 𝓘(ℝ) ∞
      (fun x ↦ TauCeti.chartVolumeDensity (I := I2) α x *
        ∑ i, ∑ j, Riemannian.Tensor.chartInvGramMatrix (I := I2) α x i j *
          Module.finBasis ℝ E2 j k * Module.finBasis ℝ E2 i l)
      (trivializationAt E2 (TangentSpace I2) α).baseSet :=
    hρ.mul hsum_i
  have hmaps : MapsTo (extChartAt I2 α).symm (extChartAt I2 α).target
      (trivializationAt E2 (TangentSpace I2) α).baseSet := by
    intro y hy
    rw [TangentBundle.trivializationAt_baseSet]
    have := (extChartAt I2 α).map_target hy
    rwa [extChartAt_source] at this
  exact (hsum.comp (contMDiffOn_extChartAt_symm α) hmaps).contDiffOn

private theorem continuousOn_sum_fin {X : Type*} [TopologicalSpace X] {s : Set X} {n : ℕ}
    {f : Fin n → X → ℝ} (hf : ∀ i, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i : Fin n, f i x) s := by
  have : ∀ t : Finset (Fin n), ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) s := by
    intro t; induction t using Finset.cons_induction with
    | empty => simpa using continuousOn_const
    | cons a t ha ih =>
      have hEq : (fun x ↦ ∑ i ∈ Finset.cons a t ha, f i x) =
          (fun x ↦ f a x + ∑ i ∈ t, f i x) := funext fun x ↦ Finset.sum_cons ha
      rw [hEq]; exact (hf a).add ih
  exact this Finset.univ

private theorem uniformlyEllipticOn_chartCoeffMatrix (α : DoubleE2 C) {y₀ : E2} {R : ℝ} (hR : 0 < R)
    (hclosed : closedBall y₀ R ⊆ (extChartAt I2 α).target) :
    ∃ lam Lam : ℝ, TauCeti.PDE.UniformlyEllipticOn (ball y₀ R) (chartCoeffMatrix S α) lam Lam := by
  let := doubleRiemannianBundle S
  have hK : IsCompact (closedBall y₀ R ×ˢ sphere (0 : E2) 1) :=
    (isCompact_closedBall y₀ R).prod (isCompact_sphere (0 : E2) 1)
  have hKne : (closedBall y₀ R ×ˢ sphere (0 : E2) 1).Nonempty :=
    ⟨(y₀, EuclideanSpace.single 0 1), mem_closedBall_self hR.le, by simp⟩
  let q : E2 × E2 → ℝ := fun p ↦ p.2 ⬝ᵥ (chartCoeffMatrix S α p.1 *ᵥ p.2)
  have hq_cont : ContinuousOn q (closedBall y₀ R ×ˢ sphere (0 : E2) 1) := by
    change ContinuousOn (fun p : E2 × E2 ↦ ∑ k : Fin 2, p.2 k * ∑ l : Fin 2, chartCoeffMatrix S α p.1 k l * p.2 l) _
    refine continuousOn_sum_fin fun k ↦ ?_
    refine ((EuclideanSpace.proj k).continuous.comp continuous_snd).continuousOn.mul
      (continuousOn_sum_fin fun l ↦ ?_)
    exact (((contDiffOn_chartCoeffMatrix_entry S α k l).continuousOn.mono hclosed).comp
      continuous_fst.continuousOn (fun (p : E2 × E2) (hp : p ∈ closedBall y₀ R ×ˢ sphere (0 : E2) 1) ↦ hp.1)).mul
      ((EuclideanSpace.proj l).continuous.comp continuous_snd).continuousOn
  have hq_pos : ∀ p ∈ closedBall y₀ R ×ˢ sphere (0 : E2) 1, 0 < q p := by
    rintro ⟨y, ξ⟩ ⟨hy, hξ⟩
    change 0 < ξ ⬝ᵥ (chartCoeffMatrix S α y *ᵥ ξ)
    rw [dotProduct_chartCoeffMatrix_mulVec S α y ξ ξ]
    dsimp only
    have hys : (extChartAt I2 α).symm y ∈ (chartAt E2 α).source := by
      have := (extChartAt I2 α).map_target (hclosed hy)
      rwa [extChartAt_source] at this
    have hyb : (extChartAt I2 α).symm y ∈ (trivializationAt E2 (TangentSpace I2) α).baseSet := by
      rwa [TangentBundle.trivializationAt_baseSet]
    have hρ_pos : 0 < TauCeti.chartVolumeDensity (I := I2) α ((extChartAt I2 α).symm y) :=
      TauCeti.chartVolumeDensity_pos α hyb
    let φ : TangentSpace I2 ((extChartAt I2 α).symm y) →L[ℝ] ℝ :=
      (innerSL ℝ ξ).comp ((trivializationAt E2 (TangentSpace I2) α).continuousLinearMapAt ℝ
        ((extChartAt I2 α).symm y))
    have hcancel (v : E2) :
        (trivializationAt E2 (TangentSpace I2) α).continuousLinearMapAt ℝ ((extChartAt I2 α).symm y)
          ((trivializationAt E2 (TangentSpace I2) α).symmL ℝ ((extChartAt I2 α).symm y) v) = v := by
      rw [Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply,
        ite_eq_left hyb, Trivialization.symmL_apply _ hyb]
      exact congrArg Prod.snd (Trivialization.apply_mk_symm _ hyb v)
    have hφ_eval (i) :
        φ (Riemannian.Tensor.chartLocalFrame (I := I2) α i ((extChartAt I2 α).symm y)) =
          ⟪ξ, Module.finBasis ℝ E2 i⟫ := by
      simp only [φ, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        Riemannian.Tensor.chartLocalFrame_eq_symmL, hcancel]
    have hnorm := Riemannian.Tensor.norm_sq_eq_dotProduct_chartInvGramMatrix_mulVec
      (I := I2) α hys φ
    have hsum_eq : ∑ i, ∑ j,
          Riemannian.Tensor.chartInvGramMatrix (I := I2) α ((extChartAt I2 α).symm y) i j *
            ⟪ξ, Module.finBasis ℝ E2 i⟫ * ⟪ξ, Module.finBasis ℝ E2 j⟫ = ‖φ‖ ^ 2 := by
      rw [hnorm]
      simp only [dotProduct, Matrix.mulVec, hφ_eval, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_eq]
    have hφ_ne : φ ≠ 0 := by
      intro hφ0
      have hξ_norm : ‖ξ‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hξ
      have hval := congrArg (fun f : TangentSpace I2 ((extChartAt I2 α).symm y) →L[ℝ] ℝ ↦
        f ((trivializationAt E2 (TangentSpace I2) α).symmL ℝ ((extChartAt I2 α).symm y) ξ)) hφ0
      simp only [φ, ContinuousLinearMap.comp_apply, zero_apply,
        innerSL_apply_apply, hcancel, real_inner_self_eq_norm_sq, hξ_norm, one_pow] at hval
      norm_num at hval
    have hφ_pos : 0 < ‖φ‖ := lt_of_le_of_ne (norm_nonneg φ) fun h0 ↦
      hφ_ne ((@norm_eq_zero (TangentSpace I2 ((extChartAt I2 α).symm y) →L[ℝ] ℝ) _ φ).mp h0.symm)
    exact mul_pos hρ_pos (sq_pos_of_pos hφ_pos)
  obtain ⟨pmin, hpmin, hmin⟩ := hK.exists_isMinOn hKne hq_cont
  let lam := q pmin
  have hlam : 0 < lam := hq_pos pmin hpmin
  -- Upper bound on `|η ⬝ᵥ (a y *ᵥ ξ)|` over `closedBall y₀ R ×ˢ sphere ×ˢ sphere`.
  let bfn : E2 × (E2 × E2) → ℝ := fun p ↦ |p.2.1 ⬝ᵥ (chartCoeffMatrix S α p.1 *ᵥ p.2.2)|
  have hbK : IsCompact (closedBall y₀ R ×ˢ (sphere (0 : E2) 1 ×ˢ sphere (0 : E2) 1)) :=
    (isCompact_closedBall y₀ R).prod ((isCompact_sphere (0 : E2) 1).prod (isCompact_sphere (0 : E2) 1))
  have hbKne : (closedBall y₀ R ×ˢ (sphere (0 : E2) 1 ×ˢ sphere (0 : E2) 1)).Nonempty :=
    ⟨(y₀, EuclideanSpace.single 0 1, EuclideanSpace.single 0 1),
      mem_closedBall_self hR.le, by simp, by simp⟩
  have hbfn_cont : ContinuousOn bfn (closedBall y₀ R ×ˢ (sphere (0 : E2) 1 ×ˢ sphere (0 : E2) 1)) := by
    change ContinuousOn (fun p : E2 × (E2 × E2) ↦ |∑ k : Fin 2, p.2.1 k * ∑ l : Fin 2, chartCoeffMatrix S α p.1 k l * p.2.2 l|) _
    refine ContinuousOn.abs (continuousOn_sum_fin fun k ↦ ?_)
    refine ((EuclideanSpace.proj k).continuous.comp (continuous_fst.comp continuous_snd)).continuousOn.mul
      (continuousOn_sum_fin fun l ↦ ?_)
    exact (((contDiffOn_chartCoeffMatrix_entry S α k l).continuousOn.mono hclosed).comp
      continuous_fst.continuousOn (fun (p : E2 × (E2 × E2)) (hp : p ∈ closedBall y₀ R ×ˢ (sphere (0 : E2) 1 ×ˢ sphere (0 : E2) 1)) ↦ hp.1)).mul
      ((EuclideanSpace.proj l).continuous.comp (continuous_snd.comp continuous_snd)).continuousOn
  obtain ⟨pmax, hpmax, hmax⟩ := hbK.exists_isMaxOn hbKne hbfn_cont
  let Lam := max lam (bfn pmax)
  have hlam_le_Lam : lam ≤ Lam := le_max_left _ _
  refine ⟨lam, Lam, TauCeti.PDE.uniformlyEllipticOn_iff.mpr ⟨hlam, hlam_le_Lam, fun y hy ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩⟩
  · have hyc : y ∈ closedBall y₀ R := ball_subset_closedBall hy
    by_cases hξ0 : ξ = 0
    · simp [hξ0]
    · have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
      let u := ‖ξ‖⁻¹ • ξ
      have hu : u ∈ sphere (0 : E2) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      have hle : lam ≤ q (y, u) := hmin ⟨hyc, hu⟩
      have hscale : q (y, u) = (‖ξ‖ ^ 2)⁻¹ * (chartCoeffMatrix S α y).toQuadraticForm' ξ := by
        dsimp only [q, u]
        rw [WithLp.ofLp_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, Matrix.toQuadraticForm'_apply]
        field_simp
      rw [hscale] at hle
      have hnsq : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos hn
      calc lam * ‖ξ‖ ^ 2 ≤ ((‖ξ‖ ^ 2)⁻¹ * (chartCoeffMatrix S α y).toQuadraticForm' ξ) * ‖ξ‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hle hnsq.le
        _ = (chartCoeffMatrix S α y).toQuadraticForm' ξ := by field_simp
  · have hyc : y ∈ closedBall y₀ R := ball_subset_closedBall hy
    by_cases hη0 : η = 0
    · simp [hη0]
    by_cases hξ0 : ξ = 0
    · simp [hξ0]
    have hηn : 0 < ‖η‖ := norm_pos_iff.mpr hη0
    have hξn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
    have huη : ‖η‖⁻¹ • η ∈ sphere (0 : E2) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hηn.ne']
    have huξ : ‖ξ‖⁻¹ • ξ ∈ sphere (0 : E2) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hξn.ne']
    have hle0 : bfn (y, ‖η‖⁻¹ • η, ‖ξ‖⁻¹ • ξ) ≤ bfn pmax := hmax ⟨hyc, huη, huξ⟩
    have hle : bfn (y, ‖η‖⁻¹ • η, ‖ξ‖⁻¹ • ξ) ≤ Lam := hle0.trans (le_max_right lam (bfn pmax))
    have hscale : bfn (y, ‖η‖⁻¹ • η, ‖ξ‖⁻¹ • ξ) =
        |η.ofLp ⬝ᵥ (chartCoeffMatrix S α y *ᵥ ξ.ofLp)| / (‖η‖ * ‖ξ‖) := by
      dsimp only [bfn]
      rw [WithLp.ofLp_smul, WithLp.ofLp_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hηn),
        abs_of_pos (inv_pos.mpr hξn)]
      rw [div_eq_mul_inv, mul_inv]; ring
    rw [hscale, div_le_iff₀ (mul_pos hηn hξn), ← mul_assoc] at hle
    exact hle

/-- Pointwise coordinate expression for `⟪∇u, ∇v⟫_g` in `extChartAt I2 α` using
`chartCoeffMatrix`. -/
private theorem chartVolumeDensity_mul_inner_mgradient_eq (α : DoubleE2 C) {y : E2}
    (hy : y ∈ (extChartAt I2 α).target) {u v : DoubleE2 C → ℝ}
    (hu : MDifferentiableAt I2 𝓘(ℝ) u ((extChartAt I2 α).symm y))
    (hv : MDifferentiableAt I2 𝓘(ℝ) v ((extChartAt I2 α).symm y)) :
    let := doubleRiemannianBundle S
    TauCeti.chartVolumeDensity (I := I2) α ((extChartAt I2 α).symm y) *
      inner ℝ (TauCeti.Manifold.mgradient I2 u ((extChartAt I2 α).symm y))
        (TauCeti.Manifold.mgradient I2 v ((extChartAt I2 α).symm y)) =
      (∇ (fun z : E2 ↦ v ((extChartAt I2 α).symm z)) y).ofLp ⬝ᵥ
        (chartCoeffMatrix S α y *ᵥ (∇ (fun z : E2 ↦ u ((extChartAt I2 α).symm z)) y).ofLp) := by
  let := doubleRiemannianBundle S
  have hys : (extChartAt I2 α).symm y ∈ (chartAt E2 α).source := by
    have := (extChartAt I2 α).map_target hy
    rwa [extChartAt_source] at this
  have hri : extChartAt I2 α ((extChartAt I2 α).symm y) = y := (extChartAt I2 α).right_inv hy
  dsimp only
  rw [inner_mgradient_eq_sum_chartInvGramMatrix α hys u v,
    dotProduct_chartCoeffMatrix_mulVec S α y]
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hdu := Riemannian.Tensor.mvfderiv_chartLocalFrame (I := I2) α hys hu i
  have hdv := Riemannian.Tensor.mvfderiv_chartLocalFrame (I := I2) α hys hv j
  rw [hri] at hdu hdv
  rw [hdu, hdv]
  have hgu : fderiv ℝ (fun z : E2 ↦ u ((extChartAt I2 α).symm z)) y (Module.finBasis ℝ E2 i) =
      ⟪∇ (fun z : E2 ↦ u ((extChartAt I2 α).symm z)) y, Module.finBasis ℝ E2 i⟫ := by
    rw [gradient, ← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  have hgv : fderiv ℝ (fun z : E2 ↦ v ((extChartAt I2 α).symm z)) y (Module.finBasis ℝ E2 j) =
      ⟪∇ (fun z : E2 ↦ v ((extChartAt I2 α).symm z)) y, Module.finBasis ℝ E2 j⟫ := by
    rw [gradient, ← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [show (u ∘ (extChartAt I2 α).symm) = fun z : E2 ↦ u ((extChartAt I2 α).symm z) from rfl,
    show (v ∘ (extChartAt I2 α).symm) = fun z : E2 ↦ v ((extChartAt I2 α).symm z) from rfl,
    hgu, hgv]
  ring

/-- Push a smooth compactly supported test function `ψ ∈ 𝓓(B, ℝ)` in `extChartAt I2 α`
(with `B ⊆ (extChartAt I2 α).target`) to a global smooth function on `DoubleE2 C`. -/
private noncomputable def extendTestFunction (α : DoubleE2 C) {B : Opens E2}
    (hB : (B : Set E2) ⊆ (extChartAt I2 α).target) (ψ : 𝓓(B, ℝ)) :
    C^∞⟮I2, DoubleE2 C; ℝ⟯ :=
  ⟨fun x ↦ by
      classical
      exact if x ∈ (extChartAt I2 α).source then ψ (extChartAt I2 α x) else 0, by
    classical
    let K : Set (DoubleE2 C) := (extChartAt I2 α).symm '' tsupport ψ
    have hK_sub_src : K ⊆ (extChartAt I2 α).source := by
      rintro _ ⟨y, hy, rfl⟩
      exact (extChartAt I2 α).map_target (hB (ψ.tsupport_subset hy))
    have hK_comp : IsCompact K :=
      ψ.hasCompactSupport.isCompact.image_of_continuousOn
        ((continuousOn_extChartAt_symm α).mono (ψ.tsupport_subset.trans hB))
    intro x
    by_cases hxK : x ∈ K
    · have hxs : x ∈ (extChartAt I2 α).source := hK_sub_src hxK
      have hev : (fun z ↦ if z ∈ (extChartAt I2 α).source then ψ (extChartAt I2 α z) else 0) =ᶠ[𝓝 x]
          fun z ↦ ψ (extChartAt I2 α z) := by
        filter_upwards [(isOpen_extChartAt_source α).mem_nhds hxs] with z hz
        exact ite_eq_left hz
      have hsm : ContMDiffAt I2 𝓘(ℝ) ∞ (fun z ↦ ψ (extChartAt I2 α z)) x :=
        ψ.contDiff.contMDiff.contMDiffAt.comp x
          (contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hxs))
      exact hsm.congr_of_eventuallyEq hev
    · have hKc : IsOpen Kᶜ := hK_comp.isClosed.isOpen_compl
      have hev : (fun z ↦ if z ∈ (extChartAt I2 α).source then ψ (extChartAt I2 α z) else 0) =ᶠ[𝓝 x]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [hKc.mem_nhds hxK] with z hz
        by_cases hzs : z ∈ (extChartAt I2 α).source
        · rw [ite_eq_left hzs]
          by_contra hne
          apply hz
          exact ⟨extChartAt I2 α z, subset_tsupport _ hne, (extChartAt I2 α).left_inv hzs⟩
        · exact ite_eq_right hzs
      exact contMDiffAt_const.congr_of_eventuallyEq hev⟩

/-- Around every point `α : DoubleE2 C`, `greenCorrectionH1 S` agrees a.e. on an open
neighbourhood of `α` with a `C^∞` function. -/
private theorem setIntegral_riemannianVolume_of_subset_e2_aux
    {m₁ m₂ : MeasurableSpace E2} [b₁ : @BorelSpace E2 _ m₁] [b₂ : @BorelSpace E2 _ m₂]
    (s : Set E2) (f : E2 → ℝ) :
    @integral E2 ℝ _ _ m₁
      (@Measure.restrict E2 m₁ (@Module.Basis.addHaar _ E2 _ _ _ m₁ _ (Module.finBasis ℝ E2)) s) f =
    @integral E2 ℝ _ _ m₂
      (@Measure.restrict E2 m₂ (@Module.Basis.addHaar _ E2 _ _ _ m₂ _ (Module.finBasis ℝ E2)) s) f := by
  obtain rfl : m₁ = m₂ := b₁.measurable_eq.trans b₂.measurable_eq.symm
  cases Subsingleton.elim b₁ b₂
  rfl

private theorem setIntegral_riemannianVolume_of_subset_e2
    (S : C.SymmetricFlatMetricData)
    {α : DoubleE2 C} {s : Set (DoubleE2 C)} (hs : s ⊆ (chartAt E2 α).source)
    (hs' : let : MeasurableSpace (DoubleE2 C) := borel (DoubleE2 C); MeasurableSet s)
    (φ : DoubleE2 C → ℝ) :
    let := doubleRiemannianBundle S
    let := isContinuousRiemannianBundle_double S
    let : MeasurableSpace (DoubleE2 C) := borel (DoubleE2 C)
    let : BorelSpace (DoubleE2 C) := ⟨rfl⟩
    ∫ x in s, φ x ∂TauCeti.riemannianVolume I2 (DoubleE2 C) =
      ∫ y in (extChartAt I2 α) '' s,
        TauCeti.chartVolumeDensity (I := I2) α ((extChartAt I2 α).symm y) •
          φ ((extChartAt I2 α).symm y)
        ∂(Module.finBasis ℝ E2).addHaar := by
  let := doubleRiemannianBundle S
  have := isContinuousRiemannianBundle_double S
  let : MeasurableSpace (DoubleE2 C) := borel (DoubleE2 C)
  have : BorelSpace (DoubleE2 C) := ⟨rfl⟩
  exact (TauCeti.setIntegral_riemannianVolume_of_subset (I := I2) (α := α) hs hs' φ).trans
    (setIntegral_riemannianVolume_of_subset_e2_aux
      (m₁ := TauCeti.extChartAtMeasurableSpaceE) (m₂ := inferInstance)
      (b₁ := TauCeti.extChartAtBorelSpaceE) (b₂ := inferInstance) _ _)

set_option maxHeartbeats 800000 in
theorem exists_smooth_local_greenCorrection (α : DoubleE2 C) :
    let := doubleRiemannianBundle S
    let := isContinuousRiemannianBundle_double S
    let : MeasurableSpace (DoubleE2 C) := borel (DoubleE2 C)
    let : BorelSpace (DoubleE2 C) := ⟨rfl⟩
    ∃ U : Set (DoubleE2 C), IsOpen U ∧ α ∈ U ∧
      ∃ g : DoubleE2 C → ℝ, ContMDiffOn I2 𝓘(ℝ) ∞ g U ∧
        (TauCeti.Manifold.SobolevH1.toLp (greenCorrectionH1 S) : DoubleE2 C → ℝ)
          =ᵐ[(TauCeti.riemannianVolume I2 (DoubleE2 C)).restrict U] g := by
  let := doubleRiemannianBundle S
  have := isContMDiffRiemannianBundle_double S
  have := isContinuousRiemannianBundle_double S
  let : MeasurableSpace (DoubleE2 C) := borel (DoubleE2 C)
  have : BorelSpace (DoubleE2 C) := ⟨rfl⟩
  let e := extChartAt I2 α
  obtain ⟨Ω, hαΩ, hΩt, T, hTsmooth, hTval⟩ :=
    TauCeti.Manifold.SobolevH1.exists_continuousLinearMap_w1p_extChartAt
      (I := I2) (M := DoubleE2 C) α (ContinuousLinearEquiv.refl ℝ E2)
  change e α ∈ Ω at hαΩ
  have hΩt' : (Ω : Set E2) ⊆ e.target := fun y hy ↦ hΩt hy
  obtain ⟨R, hR, hRΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds hαΩ)
  set B : Opens E2 := ⟨ball (e α) R, isOpen_ball⟩
  have hB_le_Ω : B ≤ Ω := fun y hy ↦ hRΩ (ball_subset_closedBall hy)
  have hBt : (B : Set E2) ⊆ e.target := (SetLike.coe_subset_coe.mpr hB_le_Ω).trans hΩt'
  have hBc_t : closedBall (e α) R ⊆ e.target := hRΩ.trans hΩt'
  -- Haar measure ratio between `volume` on `E2` and `(Module.finBasis ℝ E2).addHaar`.
  obtain ⟨cVol, hcVol⟩ : ∃ c : ℝ≥0, (volume : Measure E2) = c • (Module.finBasis ℝ E2).addHaar :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  have hcVol_pos : (0 : ℝ) < (cVol : ℝ) := by
    by_contra hle
    have h0 : cVol = 0 := by exact_mod_cast le_antisymm (not_lt.mp hle) cVol.coe_nonneg
    rw [h0, zero_smul] at hcVol
    have hpos : 0 < (volume : Measure E2) univ :=
      IsOpen.measure_pos (volume : Measure E2) isOpen_univ univ_nonempty
    rw [hcVol] at hpos
    simp at hpos
  let a := chartCoeffMatrix S α
  let fCoord : E2 → ℝ := fun y ↦
    TauCeti.chartVolumeDensity (I := I2) α (e.symm y) * greenRHS0 S (e.symm y)
  have ha_smooth : ∀ k l : Fin 2, ContDiffOn ℝ ∞ (fun y ↦ a y k l) B :=
    fun k l ↦ (contDiffOn_chartCoeffMatrix_entry S α k l).mono hBt
  have ha_cont_cl : ContinuousOn a (closure (B : Set E2)) := by
    refine ContinuousOn.mono ?_ closure_ball_subset_closedBall
    refine continuousOn_pi.mpr fun k ↦ continuousOn_pi.mpr fun l ↦ ?_
    exact (contDiffOn_chartCoeffMatrix_entry S α k l).continuousOn.mono hBc_t
  obtain ⟨lam, Lam, hUE⟩ := uniformlyEllipticOn_chartCoeffMatrix S α hR hBc_t
  have hf_smooth : ContDiffOn ℝ ∞ fCoord e.target := by
    have : IsManifold I2 ((∞ : ℕ∞ω) + 1) (DoubleE2 C) := by
      change IsManifold I2 ∞ (DoubleE2 C); infer_instance
    have hρ : ContMDiffOn I2 𝓘(ℝ) ∞ (TauCeti.chartVolumeDensity (I := I2) α)
        (trivializationAt E2 (TangentSpace I2) α).baseSet :=
      TauCeti.contMDiffOn_chartVolumeDensity (I := I2) (n := ∞) α
    have hmaps : MapsTo e.symm e.target (trivializationAt E2 (TangentSpace I2) α).baseSet := by
      intro y hy; rw [TangentBundle.trivializationAt_baseSet]
      have := e.map_target hy; rwa [extChartAt_source] at this
    exact ((hρ.mul (contMDiff_greenRHS0 S).contMDiffOn).comp
      (contMDiffOn_extChartAt_symm α) hmaps).contDiffOn
  have hcoeff : MemLp (fun y ↦ TauCeti.PDE.energyIntegrand (a y) 0 0) ⊤
      (volume.restrict (B : Set E2)) :=
    TauCeti.PDE.memLp_energyIntegrand_of_continuousOn
      ((isCompact_closedBall (e α) R).of_isClosed_subset isClosed_closure
        closure_ball_subset_closedBall)
      ha_cont_cl continuousOn_const continuousOn_const
  let uB : TauCeti.W1p volume B 2 := TauCeti.W1p.restrictL hB_le_Ω (T (greenCorrectionH1 S))
  -- Weak equation holds for every test function `ψ ∈ 𝓓(B, ℝ)`.
  have hweak_test : ∀ ψ : 𝓓(B, ℝ),
      TauCeti.PDE.energyFormH1 a 0 0 uB (TauCeti.W1p.ofTestFunctionₗ volume B 2 ψ) =
        ∫ y in B, fCoord y * TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume B 2 ψ) y := by
    classical
    intro ψ
    let φM : C^∞⟮I2, DoubleE2 C; ℝ⟯ := extendTestFunction α hBt ψ
    have hφM_eq : ∀ y ∈ (B : Set E2), φM (e.symm y) = ψ y := fun y hy ↦ by
      change (if e.symm y ∈ e.source then ψ (e (e.symm y)) else 0) = ψ y
      rw [ite_eq_left (e.map_target (hBt hy)), e.right_inv (hBt hy)]
    have hφM_zero : ∀ x, x ∉ e.source ∩ e ⁻¹' (B : Set E2) → φM x = 0 := by
      intro x hx
      change (if x ∈ e.source then ψ (e x) else 0) = 0
      by_cases hxs : x ∈ e.source
      · rw [ite_eq_left hxs]
        exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hx ⟨hxs, ψ.tsupport_subset hmem⟩
      · exact ite_eq_right hxs
    have hgrad_φM_zero : ∀ x, x ∉ e.source ∩ e ⁻¹' (B : Set E2) →
        TauCeti.Manifold.mgradient I2 φM x = 0 := by
      intro x hx
      have hsub : tsupport (ψ : E2 → ℝ) ⊆ B := ψ.tsupport_subset
      let K : Set (DoubleE2 C) := e.symm '' tsupport (ψ : E2 → ℝ)
      have hK_comp : IsCompact K :=
        ψ.hasCompactSupport.isCompact.image_of_continuousOn
          ((continuousOn_extChartAt_symm α).mono (hsub.trans hBt))
      have hxK : x ∉ K := by
        rintro ⟨y, hy, rfl⟩
        exact hx ⟨e.map_target (hBt (hsub hy)), by rw [mem_preimage, e.right_inv (hBt (hsub hy))]; exact hsub hy⟩
      have hev : (φM : DoubleE2 C → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hxK] with z hz
        by_cases hzm : z ∈ e.source ∩ e ⁻¹' (B : Set E2)
        · by_cases hts : e z ∈ tsupport (ψ : E2 → ℝ)
          · exact False.elim (hz ⟨e z, hts, e.left_inv hzm.1⟩)
          · change (if z ∈ e.source then ψ (e z) else 0) = 0
            rw [ite_eq_left hzm.1]
            exact image_eq_zero_of_notMem_tsupport hts
        · exact hφM_zero z hzm
      have hd : mvfderiv I2 (φM : DoubleE2 C → ℝ) x = 0 := by
        have := hev.mfderiv_eq (I := I2) (I' := 𝓘(ℝ))
        rw [mfderiv_const] at this
        exact this
      apply ext_inner_right ℝ
      intro v
      rw [real_inner_comm, TauCeti.Manifold.inner_mgradient_right, hd, inner_zero_left]
      rfl
    let vψ : TauCeti.W1p volume B 2 := TauCeti.W1p.ofTestFunctionₗ volume B 2 ψ
    have hall : ∀ w : TauCeti.Manifold.SobolevH1 I2 (DoubleE2 C),
        TauCeti.PDE.energyFormH1 a 0 0 (TauCeti.W1p.restrictL hB_le_Ω (T w)) vψ =
          (cVol : ℝ) * TauCeti.Manifold.SobolevH1.dirichletForm w
            (TauCeti.Manifold.SobolevH1.ofSmooth φM) := by
      intro w
      refine TauCeti.Manifold.SobolevH1.induction_on w ?_ ?_
      · refine isClosed_eq ?_ ?_
        · have heq : (fun z ↦ TauCeti.PDE.energyFormH1 a 0 0 (TauCeti.W1p.restrictL hB_le_Ω (T z)) vψ) =
              fun z ↦ TauCeti.PDE.energyFormH1L hcoeff (TauCeti.W1p.restrictL hB_le_Ω (T z)) vψ :=
            funext fun z ↦ (TauCeti.PDE.energyFormH1L_apply hcoeff _ _).symm
          rw [heq]
          exact ((TauCeti.PDE.energyFormH1L hcoeff).flip vψ).continuous.comp
            ((TauCeti.W1p.restrictL hB_le_Ω).continuous.comp T.continuous)
        · exact continuous_const.mul
            ((TauCeti.Manifold.SobolevH1.dirichletForm.flip
              (TauCeti.Manifold.SobolevH1.ofSmooth φM)).continuous)
      · intro u
        have hLHS_ae :
            (fun y ↦ TauCeti.PDE.energyIntegrand (a y) ((0 : E2 → E2) y) ((0 : E2 → ℝ) y)
              (TauCeti.PDE.jetField (TauCeti.W1p.restrictL hB_le_Ω (T (TauCeti.Manifold.SobolevH1.ofSmooth u))) y)
              (TauCeti.PDE.jetField vψ y))
              =ᵐ[volume.restrict (B : Set E2)]
            fun y ↦ (∇ (ψ : E2 → ℝ) y).ofLp ⬝ᵥ
              (a y *ᵥ (∇ (fun z : E2 ↦ u (e.symm z)) y).ofLp) := by
          have hgu := ae_restrict_of_ae_restrict_of_subset hB_le_Ω (hTsmooth u).2
          have hgv : (TauCeti.W1p.gradient vψ : E2 → E2) =ᵐ[volume.restrict (B : Set E2)]
              ∇ (ψ : E2 → ℝ) := by
            rw [show vψ = TauCeti.W1p.ofTestFunctionₗ volume B 2 ψ from rfl,
              TauCeti.W1p.gradient_ofTestFunctionₗ]
            exact TauCeti.gradientTestFunctionLp_apply_ae 2 ψ
          have hgr := TauCeti.W1p.gradient_restrictL_ae (mu := volume) (p := 2) hB_le_Ω
            (T (TauCeti.Manifold.SobolevH1.ofSmooth u))
          filter_upwards [hgr, hgu, hgv] with y h1 h2 h3
          simp only [Pi.zero_apply, TauCeti.PDE.energyIntegrand_apply,
            TauCeti.PDE.driftForm_apply, TauCeti.PDE.massForm_apply,
            TauCeti.PDE.jetField_apply, TauCeti.PDE.matrixBilinearForm_apply,
            inner_zero_left, zero_mul, add_zero]
          rw [h1, h2, h3]
          rfl
        rw [TauCeti.PDE.energyFormH1_def, integral_congr_ae hLHS_ae]
        have hvol_eq : volume.restrict (B : Set E2) =
            (cVol : ℝ≥0∞) • (Module.finBasis ℝ E2).addHaar.restrict (B : Set E2) := by
          rw [hcVol, Measure.restrict_smul, ENNReal.smul_def]
        rw [hvol_eq, integral_smul_measure, ENNReal.coe_toReal]
        rw [TauCeti.Manifold.SobolevH1.dirichletForm_ofSmooth]
        congr 1
        have hsupp_eq :
            ∫ x, ⟪TauCeti.Manifold.mgradient I2 u x, TauCeti.Manifold.mgradient I2 φM x⟫
              ∂TauCeti.riemannianVolume I2 (DoubleE2 C) =
            ∫ x in e.source ∩ e ⁻¹' (B : Set E2),
              ⟪TauCeti.Manifold.mgradient I2 u x, TauCeti.Manifold.mgradient I2 φM x⟫
              ∂TauCeti.riemannianVolume I2 (DoubleE2 C) := by
          symm
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
          rw [hgrad_φM_zero x hx, inner_zero_right]
        rw [hsupp_eq]
        have hsub_src : e.source ∩ e ⁻¹' (B : Set E2) ⊆ (chartAt E2 α).source := by
          rw [← extChartAt_source (I := I2)]; exact inter_subset_left
        have hmeas_set : MeasurableSet (e.source ∩ e ⁻¹' (B : Set E2)) :=
          (isOpen_extChartAt_preimage' α B.isOpen).measurableSet
        rw [setIntegral_riemannianVolume_of_subset_e2 S hsub_src hmeas_set]
        have himg : e '' (e.source ∩ e ⁻¹' (B : Set E2)) = (B : Set E2) := by
          rw [PartialEquiv.image_source_inter_eq', PartialEquiv.target_inter_inv_preimage_preimage,
            inter_eq_right.mpr hBt]
        rw [himg]
        refine setIntegral_congr_fun B.isOpen.measurableSet fun y hy ↦ ?_
        rw [smul_eq_mul]
        have hsymm_d : MDifferentiableAt I2 𝓘(ℝ) (u : DoubleE2 C → ℝ) (e.symm y) :=
          u.contMDiff.mdifferentiableAt (by simp)
        have hφM_d : MDifferentiableAt I2 𝓘(ℝ) (φM : DoubleE2 C → ℝ) (e.symm y) :=
          φM.contMDiff.mdifferentiableAt (by simp)
        rw [chartVolumeDensity_mul_inner_mgradient_eq S α (hBt hy) hsymm_d hφM_d]
        have hev_φ : (fun z : E2 ↦ φM (e.symm z)) =ᶠ[𝓝 y] (ψ : E2 → ℝ) := by
          filter_upwards [B.isOpen.mem_nhds hy] with z hz
          exact hφM_eq z hz
        rw [hev_φ.gradient_eq]
    rw [hall (greenCorrectionH1 S), (greenCorrectionH1_spec S).2 (TauCeti.Manifold.SobolevH1.ofSmooth φM)]
    have hRHS_ae := TauCeti.Manifold.SobolevH1.toLp_ofSmooth_ae_eq (I := I2) φM
    have hRHS_eq1 : ∫ x, greenRHS0 S x *
          TauCeti.Manifold.SobolevH1.toLp (TauCeti.Manifold.SobolevH1.ofSmooth φM) x
          ∂TauCeti.riemannianVolume I2 (DoubleE2 C) =
        ∫ x, greenRHS0 S x * φM x ∂TauCeti.riemannianVolume I2 (DoubleE2 C) :=
      integral_congr_ae (hRHS_ae.mono fun x hx ↦ congrArg (greenRHS0 S x * ·) hx)
    rw [hRHS_eq1]
    have hsupp_rhs :
        ∫ x, greenRHS0 S x * φM x ∂TauCeti.riemannianVolume I2 (DoubleE2 C) =
        ∫ x in e.source ∩ e ⁻¹' (B : Set E2), greenRHS0 S x * φM x
          ∂TauCeti.riemannianVolume I2 (DoubleE2 C) := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      rw [hφM_zero x hx, mul_zero]
    rw [hsupp_rhs]
    have hsub_src : e.source ∩ e ⁻¹' (B : Set E2) ⊆ (chartAt E2 α).source := by
      rw [← extChartAt_source (I := I2)]; exact inter_subset_left
    have hmeas_set : MeasurableSet (e.source ∩ e ⁻¹' (B : Set E2)) :=
      (isOpen_extChartAt_preimage' α B.isOpen).measurableSet
    have hchg_rhs' :
        ∫ x in e.source ∩ e ⁻¹' (B : Set E2), greenRHS0 S x * φM x
          ∂TauCeti.riemannianVolume I2 (DoubleE2 C) =
        ∫ y in (B : Set E2),
          TauCeti.chartVolumeDensity (I := I2) α (e.symm y) •
            (greenRHS0 S (e.symm y) * φM (e.symm y))
          ∂(Module.finBasis ℝ E2).addHaar := by
      have himg : e '' (e.source ∩ e ⁻¹' (B : Set E2)) = (B : Set E2) := by
        rw [PartialEquiv.image_source_inter_eq', PartialEquiv.target_inter_inv_preimage_preimage,
          inter_eq_right.mpr hBt]
      have hchg_rhs := setIntegral_riemannianVolume_of_subset_e2 S hsub_src hmeas_set
        (fun x : DoubleE2 C ↦ greenRHS0 S x * φM x)
      exact hchg_rhs.trans (by rw [himg])
    have hval_ae : (TauCeti.W1p.value vψ : E2 → ℝ) =ᵐ[volume.restrict (B : Set E2)] ψ :=
      TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := (volume : Measure E2)) (Omega := B) (p := 2) ψ
    have hRHS_eq : ∫ y in B, fCoord y * TauCeti.W1p.value vψ y ∂volume =
        ∫ y in B, fCoord y * ψ y ∂volume :=
      integral_congr_ae (hval_ae.mono fun y hy ↦ congrArg (fCoord y * ·) hy)
    have hvol_eq : volume.restrict (B : Set E2) =
        (cVol : ℝ≥0∞) • (Module.finBasis ℝ E2).addHaar.restrict (B : Set E2) := by
      rw [hcVol, Measure.restrict_smul, ENNReal.smul_def]
    have hRHS_final : ∫ y in B, fCoord y * TauCeti.W1p.value vψ y ∂volume =
        (cVol : ℝ) * ∫ y in (B : Set E2),
          TauCeti.chartVolumeDensity (I := I2) α (e.symm y) •
            (greenRHS0 S (e.symm y) * φM (e.symm y))
          ∂(Module.finBasis ℝ E2).addHaar := by
      rw [hRHS_eq, hvol_eq, integral_smul_measure, ENNReal.coe_toReal]
      congr 1
      refine setIntegral_congr_fun B.isOpen.measurableSet fun y hy ↦ ?_
      simp only [smul_eq_mul, fCoord, hφM_eq y hy, mul_assoc]
    exact (congrArg ((cVol : ℝ) * ·) hchg_rhs').trans hRHS_final.symm
  -- Extend from `𝓓(B, ℝ)` to all `v ∈ W1p0 volume B 2` by continuity and density.
  have hweak : ∀ v : TauCeti.W1p0 volume B 2,
      TauCeti.PDE.energyFormH1 a 0 0 uB (v : TauCeti.W1p volume B 2) =
        ∫ y in B, fCoord y * TauCeti.W1p.value (v : TauCeti.W1p volume B 2) y := by
    have hf_memLp : MemLp fCoord 2 (volume.restrict (B : Set E2)) :=
      (hf_smooth.continuousOn.mono hBc_t).memLp_restrict_of_subset_isCompact
        (isCompact_closedBall (e α) R) B.isOpen.measurableSet ball_subset_closedBall 2
    let fB : Lp ℝ 2 (volume.restrict (B : Set E2)) := hf_memLp.toLp fCoord
    let L_lhs : TauCeti.W1p volume B 2 →L[ℝ] ℝ := TauCeti.PDE.energyFormH1L hcoeff uB
    let L_rhs : TauCeti.W1p volume B 2 →L[ℝ] ℝ := (innerSL ℝ fB).comp TauCeti.W1p.valueL
    have hs_eq : {v : TauCeti.W1p volume B 2 |
        TauCeti.PDE.energyFormH1 a 0 0 uB v = ∫ y in B, fCoord y * TauCeti.W1p.value v y} =
        {v | L_lhs v = L_rhs v} := by
      ext v
      simp only [mem_ofPred_eq, L_lhs, L_rhs, TauCeti.PDE.energyFormH1L_apply,
        ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        L2.inner_def, TauCeti.W1p.valueL_apply]
      constructor <;> intro h
      · exact h.trans (integral_congr_ae (hf_memLp.coeFn_toLp.mono fun y hy ↦ by
          dsimp only; rw [hy]; simp [mul_comm]))
      · exact h.trans (integral_congr_ae (hf_memLp.coeFn_toLp.mono fun y hy ↦ by
          rw [hy]; simp [mul_comm])).symm
    have hs_closed : IsClosed {v : TauCeti.W1p volume B 2 |
        TauCeti.PDE.energyFormH1 a 0 0 uB v = ∫ y in B, fCoord y * TauCeti.W1p.value v y} := by
      rw [hs_eq]
      exact isClosed_eq L_lhs.continuous L_rhs.continuous
    have hsub := TauCeti.w1p0Submodule_subset_of_isClosed hs_closed hweak_test
    intro v; exact hsub v.2
  -- Apply smooth interior elliptic regularity on `B`.
  have hf_wkp : ∀ y ∈ (B : Set E2), ∃ V : Opens E2, y ∈ V ∧
      ∀ k, ∃ F : TauCeti.Wkp volume V 2 k,
        (TauCeti.Wkp.value k F : E2 → ℝ) =ᵐ[volume.restrict (V : Set E2)] fCoord := by
    intro y hy
    obtain ⟨r, hr, hrB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (B.isOpen.mem_nhds hy)
    refine ⟨⟨ball y r, isOpen_ball⟩, mem_ball_self hr, fun k ↦ ?_⟩
    exact TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (p := 2) k
      (isOpen_extChartAt_target α) (hf_smooth.of_le (by simp)) (isCompact_closedBall y r)
      ball_subset_closedBall (hrB.trans hBt)
  obtain ⟨gE, hgE_sm, hgE_ae⟩ := hUE.exists_contDiffOn_ae_eq_of_contDiffOn
    ha_smooth contDiffOn_const contDiffOn_const hf_wkp hweak
  -- Transfer `gE` back to `U = e.source ∩ e ⁻¹' B` on `DoubleE2 C`.
  let U : Set (DoubleE2 C) := e.source ∩ e ⁻¹' (B : Set E2)
  have hU_open : IsOpen U := isOpen_extChartAt_preimage' α B.isOpen
  have hαU : α ∈ U := ⟨mem_extChartAt_source α, mem_ball_self hR⟩
  refine ⟨U, hU_open, hαU, fun x ↦ gE (e x), ?_, ?_⟩
  · exact hgE_sm.contMDiffOn.comp
      ((contMDiffOn_extChartAt (I := I2) (x := α)).mono (by
        intro x hx; have hx1 := hx.1; rwa [extChartAt_source] at hx1))
      (fun x hx ↦ hx.2)
  · have h_val_ae : (TauCeti.W1p.value uB : E2 → ℝ) =ᵐ[volume.restrict (B : Set E2)]
        fun y ↦ TauCeti.Manifold.SobolevH1.toLp (greenCorrectionH1 S) (e.symm y) :=
      (TauCeti.W1p.value_restrictL_ae hB_le_Ω (T (greenCorrectionH1 S))).trans
        (ae_restrict_of_ae_restrict_of_subset hB_le_Ω (hTval (greenCorrectionH1 S)))
    have h_eq_E : (fun y ↦ TauCeti.Manifold.SobolevH1.toLp (greenCorrectionH1 S) (e.symm y))
        =ᵐ[(Module.finBasis ℝ E2).addHaar.restrict (B : Set E2)] gE := by
      have h1 := h_val_ae.symm.trans hgE_ae
      have hcne : (cVol : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (by
        intro h0; exact hcVol_pos.ne' (by simp [h0]))
      have hvol_eq : volume.restrict (B : Set E2) =
          (cVol : ℝ≥0∞) • (Module.finBasis ℝ E2).addHaar.restrict (B : Set E2) := by
        rw [hcVol, Measure.restrict_smul, ENNReal.smul_def]
      rw [EventuallyEq, ae_iff, hvol_eq, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_eq_zero] at h1
      exact ae_iff.mpr (h1.resolve_left hcne)
    let bad : Set E2 := {y ∈ (B : Set E2) |
      TauCeti.Manifold.SobolevH1.toLp (greenCorrectionH1 S) (e.symm y) ≠ gE y}
    have hbad_null : (Module.finBasis ℝ E2).addHaar bad = 0 := by
      have := (ae_restrict_iff' B.isOpen.measurableSet).mp h_eq_E
      rw [ae_iff] at this
      simpa [bad, not_imp, and_comm] using this
    let badM : Set E2 := toMeasurable (Module.finBasis ℝ E2).addHaar bad
    have hbadM_meas : MeasurableSet badM := measurableSet_toMeasurable _ _
    have hbadM_null : (Module.finBasis ℝ E2).addHaar badM = 0 := by
      rw [measure_toMeasurable]; exact hbad_null
    have hbadM_sub : MeasurableSet (e.source ∩ e ⁻¹' (badM ∩ (B : Set E2))) := by
      have h1 : MeasurableSet (badM ∩ (B : Set E2)) := hbadM_meas.inter B.isOpen.measurableSet
      have hcont_e : Continuous (e.source.domRestrict e) :=
        continuousOn_iff_continuous_domRestrict.mp (continuousOn_extChartAt α)
      have hsrc : MeasurableSet e.source := (isOpen_extChartAt_source α).measurableSet
      have himg_eq : Subtype.val '' ((e.source.domRestrict e) ⁻¹' (badM ∩ (B : Set E2))) =
          e.source ∩ e ⁻¹' (badM ∩ (B : Set E2)) := by
        ext x; constructor
        · rintro ⟨⟨x', hx'⟩, hm, rfl⟩; exact ⟨hx', hm⟩
        · rintro ⟨hx', hm⟩; exact ⟨⟨x, hx'⟩, hm, rfl⟩
      rw [← himg_eq]
      exact hsrc.subtype_image (hcont_e.measurable h1)
    have hnull_M : TauCeti.riemannianVolume I2 (DoubleE2 C)
        (e.source ∩ e ⁻¹' (badM ∩ (B : Set E2))) = 0 := by
      rw [← setLIntegral_one]
      have hsub_chart : e.source ∩ e ⁻¹' (badM ∩ (B : Set E2)) ⊆ (chartAt E2 α).source := by
        rw [← extChartAt_source (I := I2)]; exact inter_subset_left
      rw [TauCeti.setLIntegral_riemannianVolume_of_subset hsub_chart hbadM_sub]
      have hchart_eq : (chartAt E2 α) '' (e.source ∩ e ⁻¹' (badM ∩ (B : Set E2))) ⊆ badM := by
        rintro _ ⟨x, ⟨_, hx⟩, rfl⟩; exact hx.1
      have hzero_set : @MeasureTheory.Measure.restrict E2 TauCeti.extChartAtMeasurableSpaceE
          (@Module.Basis.addHaar _ E2 _ _ _ TauCeti.extChartAtMeasurableSpaceE
            TauCeti.extChartAtBorelSpaceE (Module.finBasis ℝ E2))
          ((chartAt E2 α) '' (e.source ∩ e ⁻¹' (badM ∩ (B : Set E2)))) = 0 := by
        have haux : ∀ {m₁ m₂ : MeasurableSpace E2} [b₁ : @BorelSpace E2 _ m₁] [b₂ : @BorelSpace E2 _ m₂]
            (t : Set E2),
            @Module.Basis.addHaar _ E2 _ _ _ m₁ _ (Module.finBasis ℝ E2) t =
            @Module.Basis.addHaar _ E2 _ _ _ m₂ _ (Module.finBasis ℝ E2) t := by
          intro m₁ m₂ b₁ b₂ t
          obtain rfl : m₁ = m₂ := b₁.measurable_eq.trans b₂.measurable_eq.symm
          cases Subsingleton.elim b₁ b₂; rfl
        have hbm : @Module.Basis.addHaar _ E2 _ _ _ TauCeti.extChartAtMeasurableSpaceE
            TauCeti.extChartAtBorelSpaceE (Module.finBasis ℝ E2) badM = 0 := by
          rw [haux (m₁ := TauCeti.extChartAtMeasurableSpaceE) (m₂ := inferInstance)
            (b₁ := TauCeti.extChartAtBorelSpaceE) (b₂ := inferInstance) badM]
          exact hbadM_null
        let : MeasurableSpace E2 := TauCeti.extChartAtMeasurableSpaceE
        let : BorelSpace E2 := TauCeti.extChartAtBorelSpaceE
        exact Measure.restrict_eq_zero.mpr (measure_mono_null hchart_eq hbm)
      change ∫⁻ y in (chartAt E2 α) '' (e.source ∩ e ⁻¹' (badM ∩ (B : Set E2))), _ ∂_ = 0
      rw [hzero_set, lintegral_zero_measure]
    rw [EventuallyEq, ae_restrict_iff' hU_open.measurableSet, ae_iff]
    refine measure_mono_null ?_ hnull_M
    intro x hx
    push Not at hx
    exact ⟨hx.1.1, subset_toMeasurable _ _ ⟨hx.1.2, by
      simpa [e.left_inv hx.1.1] using hx.2⟩, hx.1.2⟩

/-- Global `C^∞` representative of `greenCorrectionH1 S`, antisymmetric under `DoubleE2.swap`. -/
theorem exists_smooth_greenCorrection :
    let := doubleRiemannianBundle S
    let := isContinuousRiemannianBundle_double S
    let : MeasurableSpace (DoubleE2 C) := borel (DoubleE2 C)
    let : BorelSpace (DoubleE2 C) := ⟨rfl⟩
    ∃ w : DoubleE2 C → ℝ,
      ContMDiff I2 𝓘(ℝ) ∞ w ∧
      (∀ x, w (DoubleE2.swap x) = -w x) ∧
      (TauCeti.Manifold.SobolevH1.toLp (greenCorrectionH1 S) : DoubleE2 C → ℝ)
        =ᵐ[TauCeti.riemannianVolume I2 (DoubleE2 C)] w := by
  let := doubleRiemannianBundle S
  have := isContMDiffRiemannianBundle_double S
  have := isContinuousRiemannianBundle_double S
  let : MeasurableSpace (DoubleE2 C) := borel (DoubleE2 C)
  have : BorelSpace (DoubleE2 C) := ⟨rfl⟩
  choose U hU_open hU_mem g hg_sm hg_ae using exists_smooth_local_greenCorrection S
  have hagree : ∀ α β : DoubleE2 C, EqOn (g α) (g β) (U α ∩ U β) := fun α β ↦
    eqOn_of_ae_eq_riemannianVolume ((hU_open α).inter (hU_open β))
      ((hg_sm α).continuousOn.mono inter_subset_left)
      ((hg_sm β).continuousOn.mono inter_subset_right)
      (by
        have h1 := ae_restrict_of_ae_restrict_of_subset
          (inter_subset_left (s := U α) (t := U β)) (hg_ae α)
        have h2 := ae_restrict_of_ae_restrict_of_subset
          (inter_subset_right (s := U α) (t := U β)) (hg_ae β)
        filter_upwards [h1, h2] with x hx1 hx2
        exact hx1.symm.trans hx2)
  let w : DoubleE2 C → ℝ := fun x ↦ g x x
  have hw_eq : ∀ α : DoubleE2 C, EqOn w (g α) (U α) := fun α x hx ↦
    hagree x α ⟨hU_mem x, hx⟩
  have hw_sm : ContMDiff I2 𝓘(ℝ) ∞ w := fun x ↦
    ((hg_sm x).congr (hw_eq x)).contMDiffAt ((hU_open x).mem_nhds (hU_mem x))
  have hw_ae : (TauCeti.Manifold.SobolevH1.toLp (greenCorrectionH1 S) : DoubleE2 C → ℝ)
      =ᵐ[TauCeti.riemannianVolume I2 (DoubleE2 C)] w := by
    have hcover : (⋃ α : DoubleE2 C, U α) = univ :=
      eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨x, hU_mem x⟩
    obtain ⟨t, ht_cnt, ht_cov⟩ :=
      TopologicalSpace.isOpen_iUnion_countable (s := U) hU_open
    have ht_univ : (⋃ α ∈ t, U α) = univ := by rwa [ht_cov]
    have hae_each : ∀ α : DoubleE2 C,
        (TauCeti.Manifold.SobolevH1.toLp (greenCorrectionH1 S) : DoubleE2 C → ℝ)
          =ᵐ[(TauCeti.riemannianVolume I2 (DoubleE2 C)).restrict (U α)] w := fun α ↦
      (hg_ae α).trans (ae_restrict_of_forall_mem (hU_open α).measurableSet fun x hx ↦ (hw_eq α hx).symm)
    rw [EventuallyEq, ae_iff]
    have hsub : {x | TauCeti.Manifold.SobolevH1.toLp (greenCorrectionH1 S) x ≠ w x} ⊆
        ⋃ α ∈ t, {x ∈ U α | TauCeti.Manifold.SobolevH1.toLp (greenCorrectionH1 S) x ≠ w x} := by
      intro x hx
      have hmem : x ∈ ⋃ α ∈ t, U α := by rw [ht_univ]; trivial
      obtain ⟨α, hαt, hαx⟩ := mem_iUnion₂.mp hmem
      exact mem_iUnion₂.mpr ⟨α, hαt, hαx, hx⟩
    refine measure_mono_null hsub (measure_biUnion_null_iff ht_cnt |>.mpr fun α _ ↦ ?_)
    have := (ae_restrict_iff' (hU_open α).measurableSet).mp (hae_each α)
    simpa [ae_iff, not_imp, and_comm] using this
  have hw_swap : ∀ x, w (DoubleE2.swap x) = -w x := by
    have hsw := greenCorrectionH1_swap S
    have hlp := congrArg TauCeti.Manifold.SobolevH1.toLp hsw
    rw [TauCeti.Manifold.SobolevH1.toLp_compRiemannianIsometry, map_neg] at hlp
    let Φ := swapIsometry S
    have hmp := Φ.measurePreserving_riemannianVolume
    have h1 : (fun x ↦ TauCeti.Manifold.SobolevH1.toLp (greenCorrectionH1 S) (Φ x))
        =ᵐ[TauCeti.riemannianVolume I2 (DoubleE2 C)] fun x ↦ -w x := by
      have hae_lhs := Lp.coeFn_compMeasurePreserving
        (TauCeti.Manifold.SobolevH1.toLp (greenCorrectionH1 S)) hmp
      have hae_rhs := Lp.coeFn_neg (TauCeti.Manifold.SobolevH1.toLp (greenCorrectionH1 S))
      exact (hae_lhs.symm.trans (by rw [hlp]; exact hae_rhs)).trans (hw_ae.mono fun x hx ↦ congrArg Neg.neg hx)
    have h2 : (fun x ↦ TauCeti.Manifold.SobolevH1.toLp (greenCorrectionH1 S) (Φ x))
        =ᵐ[TauCeti.riemannianVolume I2 (DoubleE2 C)] fun x ↦ w (DoubleE2.swap x) :=
      hmp.quasiMeasurePreserving.ae_eq_comp hw_ae
    have heq := eqOn_of_ae_eq_riemannianVolume isOpen_univ
      (f := fun x ↦ w (DoubleE2.swap x)) (g := fun x ↦ -w x)
      (hw_sm.continuous.comp DoubleE2.swap.continuous).continuousOn
      hw_sm.continuous.neg.continuousOn
      (by
        rw [Measure.restrict_univ]
        filter_upwards [h2, h1] with x hx2 hx1
        exact hx2.symm.trans hx1)
    intro x; exact heq (mem_univ x)
  exact ⟨w, hw_sm, hw_swap, hw_ae⟩

/-- Smooth antisymmetric correction `w : DoubleE2 C → ℝ` solving `-Δ_g w = greenRHS0 S`. -/
noncomputable def greenCorrection : DoubleE2 C → ℝ :=
  (exists_smooth_greenCorrection S).choose

theorem contMDiff_greenCorrection : ContMDiff I2 𝓘(ℝ) ∞ (greenCorrection S) :=
  (exists_smooth_greenCorrection S).choose_spec.1

theorem greenCorrection_swap (x : DoubleE2 C) :
    greenCorrection S (DoubleE2.swap x) = -greenCorrection S x :=
  (exists_smooth_greenCorrection S).choose_spec.2.1 x

theorem greenCorrection_eq_zero_of_swap_eq_self {x : DoubleE2 C} (hx : DoubleE2.swap x = x) :
    greenCorrection S x = 0 := by
  have := greenCorrection_swap S x
  rw [hx] at this
  linarith

/-- Strong PDE `-Δ_g w = greenRHS0 S` everywhere on `DoubleE2 C`. -/
theorem laplaceBeltrami_greenCorrection (x : DoubleE2 C) :
    let := doubleRiemannianBundle S
    let := isContMDiffRiemannianBundle_double S
    TauCeti.Manifold.laplaceBeltrami I2 (greenCorrection S) x = -greenRHS0 S x := by
  let := doubleRiemannianBundle S
  have := isContMDiffRiemannianBundle_double S
  have := isContinuousRiemannianBundle_double S
  let : MeasurableSpace (DoubleE2 C) := borel (DoubleE2 C)
  have : BorelSpace (DoubleE2 C) := ⟨rfl⟩
  let w := greenCorrection S
  have hw_sm : ContMDiff I2 𝓘(ℝ) ∞ w := contMDiff_greenCorrection S
  let wMap : C^∞⟮I2, DoubleE2 C; ℝ⟯ := ⟨w, hw_sm⟩
  have hw_ae : (TauCeti.Manifold.SobolevH1.toLp (greenCorrectionH1 S) : DoubleE2 C → ℝ)
      =ᵐ[TauCeti.riemannianVolume I2 (DoubleE2 C)] w :=
    (exists_smooth_greenCorrection S).choose_spec.2.2
  have hw_eq_ofSmooth : greenCorrectionH1 S = TauCeti.Manifold.SobolevH1.ofSmooth wMap :=
    TauCeti.Manifold.SobolevH1.toLp_injective <| Lp.ext <|
      hw_ae.trans (TauCeti.Manifold.SobolevH1.toLp_ofSmooth_ae_eq wMap).symm
  by_contra hne
  have hne' : TauCeti.Manifold.laplaceBeltrami I2 w x + greenRHS0 S x ≠ 0 := by
    intro h; exact hne (by linarith)
  have hsq_pos : 0 < (TauCeti.Manifold.laplaceBeltrami I2 w x + greenRHS0 S x) ^ 2 :=
    sq_pos_of_ne_zero hne'
  let φfun : DoubleE2 C → ℝ := fun z ↦ TauCeti.Manifold.laplaceBeltrami I2 w z + greenRHS0 S z
  have hφ_sm : ContMDiff I2 𝓘(ℝ) ∞ φfun := by
    have hw_top : ContMDiff I2 𝓘(ℝ) ((∞ : ℕ∞ω) + 2) w := by
      have h : (∞ : ℕ∞ω) + 2 = (∞ : ℕ∞ω) := by norm_cast
      rwa [h]
    have hΔ : ContMDiff I2 𝓘(ℝ) ∞ (TauCeti.Manifold.laplaceBeltrami I2 w) :=
      TauCeti.Manifold.contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞)
        (by simp) (by simp) hw_top
    exact hΔ.add (contMDiff_greenRHS0 S)
  let φ : C^∞⟮I2, DoubleE2 C; ℝ⟯ := ⟨φfun, hφ_sm⟩
  have htoLp_w := TauCeti.Manifold.SobolevH1.toLp_ofSmooth_ae_eq (I := I2) wMap
  have htoLp_φ := TauCeti.Manifold.SobolevH1.toLp_ofSmooth_ae_eq (I := I2) φ
  have hdir' : ∫ z, w z * -TauCeti.Manifold.laplaceBeltrami I2 φ z
      ∂TauCeti.riemannianVolume I2 (DoubleE2 C) =
      ∫ z, greenRHS0 S z * φ z ∂TauCeti.riemannianVolume I2 (DoubleE2 C) := by
    have h0 := (greenCorrectionH1_spec S).2 (TauCeti.Manifold.SobolevH1.ofSmooth φ)
    rw [hw_eq_ofSmooth, TauCeti.Manifold.SobolevH1.dirichletForm_ofSmooth_right] at h0
    have hlhs : ∫ z, TauCeti.Manifold.SobolevH1.toLp (TauCeti.Manifold.SobolevH1.ofSmooth wMap) z *
        -TauCeti.Manifold.laplaceBeltrami I2 φ z ∂TauCeti.riemannianVolume I2 (DoubleE2 C) =
        ∫ z, w z * -TauCeti.Manifold.laplaceBeltrami I2 φ z
          ∂TauCeti.riemannianVolume I2 (DoubleE2 C) :=
      integral_congr_ae (htoLp_w.mono fun z hz ↦ congrArg (· * _) hz)
    have hrhs : ∫ z, greenRHS0 S z *
        TauCeti.Manifold.SobolevH1.toLp (TauCeti.Manifold.SobolevH1.ofSmooth φ) z
        ∂TauCeti.riemannianVolume I2 (DoubleE2 C) =
        ∫ z, greenRHS0 S z * φ z ∂TauCeti.riemannianVolume I2 (DoubleE2 C) :=
      integral_congr_ae (htoLp_φ.mono fun z hz ↦ congrArg (_ * ·) hz)
    exact hlhs.symm.trans (h0.trans hrhs)
  have hsym : ∫ z, φ z * -TauCeti.Manifold.laplaceBeltrami I2 w z
      ∂TauCeti.riemannianVolume I2 (DoubleE2 C) =
      ∫ z, w z * -TauCeti.Manifold.laplaceBeltrami I2 φ z
      ∂TauCeti.riemannianVolume I2 (DoubleE2 C) := by
    have h1 := TauCeti.Manifold.SobolevH1.dirichletForm_ofSmooth_right
      (TauCeti.Manifold.SobolevH1.ofSmooth φ) wMap
    have h2 := TauCeti.Manifold.SobolevH1.dirichletForm_ofSmooth_right
      (TauCeti.Manifold.SobolevH1.ofSmooth wMap) φ
    rw [TauCeti.Manifold.SobolevH1.dirichletForm_comm, h2] at h1
    have hlhs : ∫ z, TauCeti.Manifold.SobolevH1.toLp (TauCeti.Manifold.SobolevH1.ofSmooth φ) z *
        -TauCeti.Manifold.laplaceBeltrami I2 w z ∂TauCeti.riemannianVolume I2 (DoubleE2 C) =
        ∫ z, φ z * -TauCeti.Manifold.laplaceBeltrami I2 w z
          ∂TauCeti.riemannianVolume I2 (DoubleE2 C) :=
      integral_congr_ae (htoLp_φ.mono fun z hz ↦ congrArg (· * _) hz)
    have hrhs : ∫ z, TauCeti.Manifold.SobolevH1.toLp (TauCeti.Manifold.SobolevH1.ofSmooth wMap) z *
        -TauCeti.Manifold.laplaceBeltrami I2 φ z ∂TauCeti.riemannianVolume I2 (DoubleE2 C) =
        ∫ z, w z * -TauCeti.Manifold.laplaceBeltrami I2 φ z
          ∂TauCeti.riemannianVolume I2 (DoubleE2 C) :=
      integral_congr_ae (htoLp_w.mono fun z hz ↦ congrArg (· * _) hz)
    exact hlhs.symm.trans (h1.symm.trans hrhs)
  have heq_int : ∫ z, φ z * -TauCeti.Manifold.laplaceBeltrami I2 w z
      ∂TauCeti.riemannianVolume I2 (DoubleE2 C) =
      ∫ z, greenRHS0 S z * φ z ∂TauCeti.riemannianVolume I2 (DoubleE2 C) :=
    hsym.trans hdir'
  have hint_c {f : DoubleE2 C → ℝ} (hf : Continuous f) :
      Integrable f (TauCeti.riemannianVolume I2 (DoubleE2 C)) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hzero_int : ∫ z, (φfun z) ^ 2 ∂TauCeti.riemannianVolume I2 (DoubleE2 C) = 0 := by
    have h1 : ∀ z, (φfun z) ^ 2 = greenRHS0 S z * φ z - φ z * -TauCeti.Manifold.laplaceBeltrami I2 w z :=
      fun z ↦ by change (TauCeti.Manifold.laplaceBeltrami I2 w z + greenRHS0 S z) ^ 2 =
        greenRHS0 S z * (TauCeti.Manifold.laplaceBeltrami I2 w z + greenRHS0 S z) -
        (TauCeti.Manifold.laplaceBeltrami I2 w z + greenRHS0 S z) *
          -TauCeti.Manifold.laplaceBeltrami I2 w z; ring
    simp_rw [h1]
    rw [integral_sub
      (f := fun z ↦ greenRHS0 S z * φ z)
      (g := fun z ↦ φ z * -TauCeti.Manifold.laplaceBeltrami I2 w z)
      (hint_c ((contMDiff_greenRHS0 S).continuous.mul hφ_sm.continuous))
      (hint_c (hφ_sm.continuous.mul (TauCeti.Manifold.continuous_laplaceBeltrami (hw_sm.of_le (by simp))).neg)),
      heq_int, sub_self]
  have hpos_lint : 0 < ∫⁻ z, ENNReal.ofReal ((φfun z) ^ 2) ∂TauCeti.riemannianVolume I2 (DoubleE2 C) :=
    lintegral_riemannianVolume_pos_local (hφ_sm.continuous.pow 2) hsq_pos
  have heq_lint : ∫⁻ z, ENNReal.ofReal ((φfun z) ^ 2) ∂TauCeti.riemannianVolume I2 (DoubleE2 C) =
      ENNReal.ofReal (∫ z, (φfun z) ^ 2 ∂TauCeti.riemannianVolume I2 (DoubleE2 C)) :=
    (ofReal_integral_eq_lintegral_ofReal (hint_c (hφ_sm.continuous.pow 2))
      (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
  rw [heq_lint, hzero_int, ENNReal.ofReal_zero] at hpos_lint
  exact lt_irrefl 0 hpos_lint

/-- Weak identity for `greenCorrection S` against every smooth test function. -/
theorem integral_inner_mgradient_greenCorrection (φ : C^∞⟮I2, DoubleE2 C; ℝ⟯) :
    let := doubleRiemannianBundle S
    let := isContinuousRiemannianBundle_double S
    let : MeasurableSpace (DoubleE2 C) := borel (DoubleE2 C)
    let : BorelSpace (DoubleE2 C) := ⟨rfl⟩
    ∫ x, ⟪TauCeti.Manifold.mgradient I2 (greenCorrection S) x,
        TauCeti.Manifold.mgradient I2 φ x⟫
      ∂TauCeti.riemannianVolume I2 (DoubleE2 C) =
      ∫ x, greenRHS0 S x * φ x ∂TauCeti.riemannianVolume I2 (DoubleE2 C) := by
  let := doubleRiemannianBundle S
  have := isContinuousRiemannianBundle_double S
  let : MeasurableSpace (DoubleE2 C) := borel (DoubleE2 C)
  have : BorelSpace (DoubleE2 C) := ⟨rfl⟩
  let wMap : C^∞⟮I2, DoubleE2 C; ℝ⟯ := ⟨greenCorrection S, contMDiff_greenCorrection S⟩
  have hw_ae := (exists_smooth_greenCorrection S).choose_spec.2.2
  have hw_eq : greenCorrectionH1 S = TauCeti.Manifold.SobolevH1.ofSmooth wMap :=
    TauCeti.Manifold.SobolevH1.toLp_injective <| Lp.ext <|
      hw_ae.trans (TauCeti.Manifold.SobolevH1.toLp_ofSmooth_ae_eq wMap).symm
  have h := (greenCorrectionH1_spec S).2 (TauCeti.Manifold.SobolevH1.ofSmooth φ)
  rw [hw_eq, TauCeti.Manifold.SobolevH1.dirichletForm_ofSmooth] at h
  change ∫ x, ⟪TauCeti.Manifold.mgradient I2 (⇑wMap) x, TauCeti.Manifold.mgradient I2 φ x⟫
    ∂TauCeti.riemannianVolume I2 (DoubleE2 C) = _
  rw [h]
  exact integral_congr_ae ((TauCeti.Manifold.SobolevH1.toLp_ofSmooth_ae_eq φ).mono
    fun x hx ↦ congrArg (greenRHS0 S x * ·) hx)

/-- The smooth antisymmetric Green potential `u = u₀ + w` on `DoubleE2 C`. -/
noncomputable def greenFn (x : DoubleE2 C) : ℝ :=
  greenPotential0 S x + greenCorrection S x

theorem greenFn_swap (x : DoubleE2 C) :
    greenFn S (DoubleE2.swap x) = -greenFn S x := by
  dsimp only [greenFn]
  rw [greenPotential0_swap S, greenCorrection_swap S]
  ring

theorem greenFn_eq_zero_of_swap_eq_self {x : DoubleE2 C} (hx : DoubleE2.swap x = x) :
    greenFn S x = 0 := by
  have := greenFn_swap S x
  rw [hx] at this
  linarith

theorem contMDiffAt_greenFn {x : DoubleE2 C} (hpos : x ≠ S.xPos) (hneg : x ≠ S.xNeg) :
    ContMDiffAt I2 𝓘(ℝ) ∞ (greenFn S) x :=
  (contMDiffAt_greenPotential0 S hpos hneg).add (contMDiff_greenCorrection S).contMDiffAt

/-- On `ℝ × ℝ`, the integral of a compactly supported `C¹` function's derivative in either
coordinate vanishes. -/
private theorem integral_fderiv_e2_eq_zero_of_hasCompactSupport {f : E2 → ℝ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (i : Fin 2) :
    ∫ x : E2, fderiv ℝ f x (EuclideanSpace.basisFun (Fin 2) ℝ i) ∂volume = 0 := by
  let eL : (ℝ × ℝ) ≃L[ℝ] E2 :=
    { toFun := fun p ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p.1, p.2]
      invFun := fun x ↦ (x 0, x 1)
      left_inv := fun ⟨a, b⟩ ↦ by simp
      right_inv := fun x ↦ by
        ext j; fin_cases j <;> simp
      map_add' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ by
        ext j; fin_cases j <;> simp
      map_smul' := fun r ⟨a, b⟩ ↦ by
        ext j; fin_cases j <;> simp
      continuous_toFun := by
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
        refine continuous_pi fun j ↦ ?_
        fin_cases j <;> [exact continuous_fst; exact continuous_snd]
      continuous_invFun :=
        (EuclideanSpace.proj 0).continuous.prodMk (EuclideanSpace.proj 1).continuous }
  have hhaar : ((volume : Measure (ℝ × ℝ)).map eL).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact eL.isAddHaarMeasure_map (volume.prod volume)
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (volume : Measure E2) = c • (volume : Measure (ℝ × ℝ)).map eL :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  let g : ℝ × ℝ → ℝ := fun p ↦ f (eL p)
  have hg_sm : ContDiff ℝ 1 g := hf.comp eL.contDiff
  have hgc : HasCompactSupport g := hfc.comp_homeomorph eL.toHomeomorph
  obtain ⟨R, hR⟩ := hgc.isBounded.subset_closedBall (0 : ℝ × ℝ)
  have hg_zero : ∀ p : ℝ × ℝ, R < ‖p‖ → g p = 0 := fun p hp ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ (not_le_of_gt hp) (by simpa [mem_closedBall_zero_iff] using hR hmem)
  have hchg : ∫ x : E2, fderiv ℝ f x (EuclideanSpace.basisFun (Fin 2) ℝ i) ∂volume =
      (c : ℝ) * ∫ p : ℝ × ℝ, fderiv ℝ f (eL p) (EuclideanSpace.basisFun (Fin 2) ℝ i) ∂volume := by
    rw [hc, show (c • (volume : Measure (ℝ × ℝ)).map eL) = ((c : ℝ≥0∞) • (volume : Measure (ℝ × ℝ)).map eL) by rfl,
      integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul,
      MeasureTheory.integral_map eL.continuous.aemeasurable
        (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable)]
  rw [hchg]
  suffices h0 : ∫ p : ℝ × ℝ, fderiv ℝ f (eL p) (EuclideanSpace.basisFun (Fin 2) ℝ i) ∂volume = 0 by
    rw [h0, mul_zero]
  have hint_g : Integrable (fun p : ℝ × ℝ ↦ fderiv ℝ f (eL p) (EuclideanSpace.basisFun (Fin 2) ℝ i)) volume := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ f (eL p) (EuclideanSpace.basisFun (Fin 2) ℝ i)) :=
      ((hf.continuous_fderiv one_ne_zero).comp eL.continuous).clm_apply continuous_const
    refine hcont.integrable_of_hasCompactSupport ?_
    have : tsupport (fun p : ℝ × ℝ ↦ fderiv ℝ f (eL p) (EuclideanSpace.basisFun (Fin 2) ℝ i)) ⊆ tsupport g := by
      refine closure_minimal ?_ (isClosed_tsupport g)
      intro p hp
      by_contra hnt
      have hev : g =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) :=
        Filter.Eventually.mono ((isClosed_tsupport g).isOpen_compl.mem_nhds hnt) fun q hq ↦
          image_eq_zero_of_notMem_tsupport hq
      have hfd : fderiv ℝ f (eL p) (EuclideanSpace.basisFun (Fin 2) ℝ i) =
          fderiv ℝ g p (eL.symm (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
        have hcomp := (hf.differentiable one_ne_zero (eL p)).hasFDerivAt.comp p eL.hasFDerivAt
        have := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L (eL.symm (EuclideanSpace.basisFun (Fin 2) ℝ i))) hcomp.fderiv
        simpa [g, Function.comp_def, eL.apply_symm_apply] using this.symm
      rw [Function.mem_support, hfd, hev.fderiv_eq, fderiv_const_apply] at hp
      exact hp rfl
    exact hgc.of_isClosed_subset isClosed_closure this
  fin_cases i
  · rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun b ↦ ?_)
    have hderiv_eq : ∀ a : ℝ, fderiv ℝ f (eL (a, b)) (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
        deriv (fun t : ℝ ↦ g (t, b)) a := by
      intro a
      have h1 : HasDerivAt (fun t : ℝ ↦ (t, b)) ((1 : ℝ), (0 : ℝ)) a :=
        (hasDerivAt_id a).prodMk (hasDerivAt_const a b)
      have h2 : HasDerivAt (fun t : ℝ ↦ eL (t, b)) (eL (1, 0)) a :=
        eL.hasFDerivAt.comp_hasDerivAt a h1
      have h3 : HasDerivAt (fun t : ℝ ↦ g (t, b)) (fderiv ℝ f (eL (a, b)) (eL (1, 0))) a :=
        (hf.differentiable one_ne_zero (eL (a, b))).hasFDerivAt.comp_hasDerivAt a h2
      have hb0 : eL (1, 0) = EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
        ext j; fin_cases j <;> simp [eL]
      rw [hb0] at h3; exact h3.deriv.symm
    dsimp only
    rw [show (∫ a : ℝ, fderiv ℝ f (eL (a, b)) (EuclideanSpace.basisFun (Fin 2) ℝ ((fun i ↦ i) ⟨0, by decide⟩)) ∂volume) =
      ∫ a : ℝ, deriv (fun t : ℝ ↦ g (t, b)) a ∂volume from
        integral_congr_ae (Eventually.of_forall hderiv_eq)]
    have hφ_sm : ContDiff ℝ 1 (fun t : ℝ ↦ g (t, b)) :=
      hg_sm.comp (contDiff_id.prodMk contDiff_const)
    have hIcc := intervalIntegral.integral_deriv_eq_sub
      (a := -(max R 0 + 2)) (b := max R 0 + 2)
      (fun t _ ↦ hφ_sm.differentiable one_ne_zero t)
      ((hφ_sm.continuous_deriv le_rfl).intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le (by linarith [le_max_right R 0])] at hIcc
    have hsupp : ∫ t : ℝ, deriv (fun s : ℝ ↦ g (s, b)) t ∂volume =
        ∫ t in Ioc (-(max R 0 + 2)) (max R 0 + 2), deriv (fun s : ℝ ↦ g (s, b)) t ∂volume := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
      have hgt : R < |t| := by
        by_contra hle; push Not at hle
        have := abs_le.mp hle
        exact ht ⟨by linarith [le_max_left R 0], by linarith [le_max_left R 0]⟩
      have hev : (fun s : ℝ ↦ g (s, b)) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with s hs
        exact hg_zero (s, b) (lt_of_lt_of_le hs (le_max_left |s| |b|))
      rw [hev.deriv_eq, deriv_const]
    rw [hsupp, hIcc,
      hg_zero (max R 0 + 2, b) (lt_of_lt_of_le (by rw [Real.norm_eq_abs, abs_of_pos (by linarith [le_max_right R 0])]; linarith [le_max_left R 0]) (le_max_left _ _)),
      hg_zero (-(max R 0 + 2), b) (lt_of_lt_of_le (by rw [Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith [le_max_right R 0])]; linarith [le_max_left R 0]) (le_max_left _ _)),
      sub_self]; rfl
  · rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ (by rwa [← Measure.volume_eq_prod])]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun a ↦ ?_)
    have hderiv_eq : ∀ b : ℝ, fderiv ℝ f (eL (a, b)) (EuclideanSpace.basisFun (Fin 2) ℝ 1) =
        deriv (fun t : ℝ ↦ g (a, t)) b := by
      intro b
      have h1 : HasDerivAt (fun t : ℝ ↦ (a, t)) ((0 : ℝ), (1 : ℝ)) b :=
        (hasDerivAt_const b a).prodMk (hasDerivAt_id b)
      have h2 : HasDerivAt (fun t : ℝ ↦ eL (a, t)) (eL (0, 1)) b :=
        eL.hasFDerivAt.comp_hasDerivAt b h1
      have h3 : HasDerivAt (fun t : ℝ ↦ g (a, t)) (fderiv ℝ f (eL (a, b)) (eL (0, 1))) b :=
        (hf.differentiable one_ne_zero (eL (a, b))).hasFDerivAt.comp_hasDerivAt b h2
      have hb1 : eL (0, 1) = EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
        ext j; fin_cases j <;> simp [eL]
      rw [hb1] at h3; exact h3.deriv.symm
    dsimp only
    rw [show (∫ b : ℝ, fderiv ℝ f (eL (a, b)) (EuclideanSpace.basisFun (Fin 2) ℝ ((fun i ↦ i) ⟨1, by decide⟩)) ∂volume) =
      ∫ b : ℝ, deriv (fun t : ℝ ↦ g (a, t)) b ∂volume from
        integral_congr_ae (Eventually.of_forall hderiv_eq)]
    have hφ_sm : ContDiff ℝ 1 (fun t : ℝ ↦ g (a, t)) :=
      hg_sm.comp (contDiff_const.prodMk contDiff_id)
    have hIcc := intervalIntegral.integral_deriv_eq_sub
      (a := -(max R 0 + 2)) (b := max R 0 + 2)
      (fun t _ ↦ hφ_sm.differentiable one_ne_zero t)
      ((hφ_sm.continuous_deriv le_rfl).intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le (by linarith [le_max_right R 0])] at hIcc
    have hsupp : ∫ t : ℝ, deriv (fun s : ℝ ↦ g (a, s)) t ∂volume =
        ∫ t in Ioc (-(max R 0 + 2)) (max R 0 + 2), deriv (fun s : ℝ ↦ g (a, s)) t ∂volume := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
      have hgt : R < |t| := by
        by_contra hle; push Not at hle
        have := abs_le.mp hle
        exact ht ⟨by linarith [le_max_left R 0], by linarith [le_max_left R 0]⟩
      have hev : (fun s : ℝ ↦ g (a, s)) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with s hs
        exact hg_zero (a, s) (lt_of_lt_of_le hs (le_max_right |a| |s|))
      rw [hev.deriv_eq, deriv_const]
    rw [hsupp, hIcc,
      hg_zero (a, max R 0 + 2) (lt_of_lt_of_le (by rw [Real.norm_eq_abs, abs_of_pos (by linarith [le_max_right R 0])]; linarith [le_max_left R 0]) (le_max_right _ _)),
      hg_zero (a, -(max R 0 + 2)) (lt_of_lt_of_le (by rw [Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith [le_max_right R 0])]; linarith [le_max_left R 0]) (le_max_right _ _)),
      sub_self]; rfl

/-- Green's first identity on `E2`: for `C²` `u` and compactly supported `C¹` `v`,
`∫ ⟪∇u, ∇v⟫ = -∫ v · Δu`. -/
private theorem integral_inner_gradient_eq_neg_integral_mul_laplacian_e2 {u v : E2 → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v) (hvc : HasCompactSupport v) :
    ∫ x : E2, ⟪∇ u x, ∇ v x⟫ ∂volume = -∫ x : E2, v x * Δ u x ∂volume := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hu1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hdu (i : Fin 2) : ContDiff ℝ 1 (fun y : E2 ↦ fderiv ℝ u y (b i)) :=
    hu1.clm_apply contDiff_const
  have hinner (x : E2) : ⟪∇ u x, ∇ v x⟫ =
      ∑ i : Fin 2, fderiv ℝ u x (b i) * fderiv ℝ v x (b i) := by
    rw [← b.sum_inner_mul_inner (∇ u x) (∇ v x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : ⟪∇ u x, b i⟫ = fderiv ℝ u x (b i) := by
      rw [gradient, ← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    have h2 : ⟪b i, ∇ v x⟫ = fderiv ℝ v x (b i) := by
      rw [real_inner_comm, gradient, ← InnerProductSpace.toDual_apply_apply,
        LinearIsometryEquiv.apply_symm_apply]
    rw [h1, h2]
  have hΔ (x : E2) : Δ u x = ∑ i : Fin 2, fderiv ℝ (fun y : E2 ↦ fderiv ℝ u y (b i)) x (b i) := by
    rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u b) x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iteratedFDeriv_two_apply]
    have hfd : fderiv ℝ (fun y : E2 ↦ fderiv ℝ u y (b i)) x (b i) =
        (fderiv ℝ (fderiv ℝ u) x (b i)) (b i) := by
      have h := (hu1.differentiable one_ne_zero x).hasFDerivAt.clm_apply (hasFDerivAt_const (b i) x)
      simpa using congrArg (fun L : E2 →L[ℝ] ℝ ↦ L (b i)) h.fderiv
    exact hfd.symm
  have hcs_dv (i : Fin 2) : HasCompactSupport (fun x : E2 ↦ fderiv ℝ v x (b i)) := by
    have : tsupport (fun x : E2 ↦ fderiv ℝ v x (b i)) ⊆ tsupport v :=
      closure_minimal (fun x hx ↦ by
        by_contra hnt
        have hev : v =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
          Filter.Eventually.mono ((isClosed_tsupport v).isOpen_compl.mem_nhds hnt) fun q hq ↦
            image_eq_zero_of_notMem_tsupport hq
        rw [Function.mem_support, hev.fderiv_eq, fderiv_const_apply] at hx; exact hx rfl) (isClosed_tsupport v)
    exact hvc.of_isClosed_subset isClosed_closure this
  have hint_a (i : Fin 2) : Integrable (fun x : E2 ↦ fderiv ℝ u x (b i) * fderiv ℝ v x (b i)) volume :=
    ((hdu i).continuous.mul ((hv.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (hcs_dv i).mul_left
  have hint_b (i : Fin 2) : Integrable (fun x : E2 ↦ v x * fderiv ℝ (fun y : E2 ↦ fderiv ℝ u y (b i)) x (b i)) volume :=
    (hv.continuous.mul (((hdu i).continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
      hvc.mul_right
  have hterm (i : Fin 2) :
      ∫ x : E2, fderiv ℝ u x (b i) * fderiv ℝ v x (b i) ∂volume =
        -∫ x : E2, v x * fderiv ℝ (fun y : E2 ↦ fderiv ℝ u y (b i)) x (b i) ∂volume := by
    have hzero := integral_fderiv_e2_eq_zero_of_hasCompactSupport
      (hv.mul (hdu i)) hvc.mul_right i
    have hprod (x : E2) : fderiv ℝ (fun y ↦ v y * fderiv ℝ u y (b i)) x (b i) =
        fderiv ℝ u x (b i) * fderiv ℝ v x (b i) +
          v x * fderiv ℝ (fun y : E2 ↦ fderiv ℝ u y (b i)) x (b i) := by
      have h := (hv.differentiable one_ne_zero x).hasFDerivAt.mul
        ((hdu i).differentiable one_ne_zero x).hasFDerivAt
      have h1 := congrArg (fun L : E2 →L[ℝ] ℝ ↦ L (b i)) h.fderiv
      change fderiv ℝ (fun y ↦ v y * fderiv ℝ u y (b i)) x (b i) = _ at h1
      simpa only [add_apply, smul_apply, smul_eq_mul, mul_comm, add_comm] using h1
    change ∫ x : E2, fderiv ℝ (fun y ↦ v y * fderiv ℝ u y (b i)) x (b i) ∂volume = 0 at hzero
    rw [show (∫ x : E2, fderiv ℝ (fun y ↦ v y * fderiv ℝ u y (b i)) x (b i) ∂volume) =
      ∫ x : E2, (fderiv ℝ u x (b i) * fderiv ℝ v x (b i) +
        v x * fderiv ℝ (fun y : E2 ↦ fderiv ℝ u y (b i)) x (b i)) ∂volume from
        integral_congr_ae (Eventually.of_forall hprod)] at hzero
    rw [integral_add (hint_a i) (hint_b i)] at hzero
    linarith
  simp_rw [hinner, hΔ, Finset.mul_sum, Fin.sum_univ_two]
  rw [integral_add (hint_a 0) (hint_a 1), integral_add (hint_b 0) (hint_b 1),
    hterm 0, hterm 1]
  ring

/-- Conformal invariance of weak harmonicity: if `u` is smooth and weakly harmonic on an open set
`W ⊆ DoubleE2 C`, and `e : PartialDiffeomorph I2 I2 (DoubleE2 C) E2 ∞` maps into `W` with metric
conformal in `e` (`g = lam * e^* g_eucl`, `lam > 0`), then `u ∘ e.symm` is classically Euclidean
harmonic (`Δ = 0`) on `e.target`. -/
theorem laplacian_eq_zero_of_conformal_chart
    {W : Set (DoubleE2 C)} (hW : IsOpen W)
    {u : DoubleE2 C → ℝ} (hu : ContMDiffOn I2 𝓘(ℝ) ∞ u W)
    (hweak : let := doubleRiemannianBundle S
      let := isContinuousRiemannianBundle_double S
      let : MeasurableSpace (DoubleE2 C) := borel (DoubleE2 C)
      let : BorelSpace (DoubleE2 C) := ⟨rfl⟩
      ∀ φ : C^∞⟮I2, DoubleE2 C; ℝ⟯, tsupport (φ : DoubleE2 C → ℝ) ⊆ W →
        ∫ x, ⟪TauCeti.Manifold.mgradient I2 u x, TauCeti.Manifold.mgradient I2 φ x⟫
          ∂TauCeti.riemannianVolume I2 (DoubleE2 C) = 0)
    (e : PartialDiffeomorph I2 I2 (DoubleE2 C) E2 ∞)
    (he_src : e.source ⊆ W)
    {lam : E2 → ℝ} (hlam_pos : ∀ y ∈ e.target, 0 < lam y)
    (hconf : ∀ y ∈ e.target, ∀ v w : TangentSpace I2 (e.symm y),
      S.metric.inner (e.symm y) v w =
        lam y * ∑ k : Fin 2, (mfderiv I2 I2 e (e.symm y) v).ofLp k * (mfderiv I2 I2 e (e.symm y) w).ofLp k)
    {z₀ : E2} (hz₀ : z₀ ∈ e.target) :
    Δ (u ∘ e.symm) z₀ = 0 := by
  let := doubleRiemannianBundle S
  have := isContMDiffRiemannianBundle_double S
  have := isContinuousRiemannianBundle_double S
  let : MeasurableSpace (DoubleE2 C) := borel (DoubleE2 C)
  have : BorelSpace (DoubleE2 C) := ⟨rfl⟩
  let α : DoubleE2 C := e.symm z₀
  let c : PartialEquiv (DoubleE2 C) E2 := extChartAt I2 α
  let h : E2 → ℝ := u ∘ e.symm
  have hh_sm : ContDiffOn ℝ ∞ h e.target :=
    (hu.comp (e.symm.contMDiffOn) fun y hy ↦ he_src (e.map_target hy)).contDiffOn
  have hΔ_cont : ContinuousOn (fun y ↦ Δ h y) e.target := by
    have h2 : ContDiffOn ℝ 2 h e.target := hh_sm.of_le (by simp)
    refine ContinuousOn.congr (f := fun y ↦ ∑ i : Fin 2,
        iteratedFDerivWithin ℝ 2 h e.target y ![EuclideanSpace.basisFun (Fin 2) ℝ i,
          EuclideanSpace.basisFun (Fin 2) ℝ i]) ?_ ?_
    · refine continuousOn_sum_fin fun i ↦ ?_
      have hc2 := h2.continuousOn_iteratedFDerivWithin (m := 2) le_rfl e.open_target.uniqueDiffOn
      exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E2) ℝ
        ![EuclideanSpace.basisFun (Fin 2) ℝ i,
          EuclideanSpace.basisFun (Fin 2) ℝ i]).continuous).comp_continuousOn hc2
    · intro y hy
      dsimp only
      rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis h
        (EuclideanSpace.basisFun (Fin 2) ℝ)) y]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [iteratedFDerivWithin_of_isOpen 2 e.open_target hy]
  by_contra hne
  have hmem_dom : z₀ ∈ e.target ∩ e.symm ⁻¹' c.source :=
    ⟨hz₀, mem_extChartAt_source α⟩
  have hopen_dom : IsOpen (e.target ∩ e.symm ⁻¹' c.source) :=
    e.toOpenPartialHomeomorph.continuousOn_symm.isOpen_inter_preimage e.open_target (isOpen_extChartAt_source α)
  have hopen_sign : IsOpen (e.target ∩ {y | if 0 < Δ h z₀ then 0 < Δ h y else Δ h y < 0}) := by
    by_cases hp : 0 < Δ h z₀
    · simp only [hp, ite_true]
      exact hΔ_cont.isOpen_inter_preimage e.open_target isOpen_Ioi
    · simp only [hp, ite_false]
      exact hΔ_cont.isOpen_inter_preimage e.open_target isOpen_Iio
  have hmem_sign : z₀ ∈ e.target ∩ {y | if 0 < Δ h z₀ then 0 < Δ h y else Δ h y < 0} := by
    refine ⟨hz₀, ?_⟩
    by_cases hp : 0 < Δ h z₀
    · simp [hp]
    · simp [hp, lt_of_le_of_ne (not_lt.mp hp) hne]
  obtain ⟨r₂, hr₂, hrr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hopen_dom.inter hopen_sign).mem_nhds ⟨hmem_dom, hmem_sign⟩)
  let r : ℝ := r₂ / 2
  have hr : 0 < r := half_pos hr₂
  have hr_tgt : closedBall z₀ r₂ ⊆ e.target := fun y hy ↦ (hrr hy).1.1
  have hr_src : ∀ y ∈ closedBall z₀ r₂, e.symm y ∈ c.source := fun y hy ↦ (hrr hy).1.2
  have hr_sign : ∀ y ∈ closedBall z₀ r₂,
      if 0 < Δ h z₀ then 0 < Δ h y else Δ h y < 0 := fun y hy ↦ (hrr hy).2.2
  have hr_le_r2 : r ≤ r₂ := by dsimp only [r]; linarith
  have hhalf_le_r2 : r / 2 ≤ r₂ := by dsimp only [r]; linarith
  have hball_tgt : ∀ {y}, y ∈ ball z₀ r → y ∈ e.target := fun hy ↦
    hr_tgt (closedBall_subset_closedBall hr_le_r2 (ball_subset_closedBall hy))
  have hball_src : ∀ {y}, y ∈ ball z₀ r → e.symm y ∈ c.source := fun hy ↦
    hr_src _ (closedBall_subset_closedBall hr_le_r2 (ball_subset_closedBall hy))
  let b : ContDiffBump z₀ := ⟨r / 4, r / 2, by linarith, by linarith⟩
  let ψ : E2 → ℝ := fun y ↦ b y
  have hψ_sm : ContDiff ℝ ∞ ψ := b.contDiff
  have hψ_supp_ball : support ψ ⊆ ball z₀ (r / 2) := fun y hy ↦ by
    by_contra hnb
    exact hy (b.zero_of_le_dist (by simpa [mem_ball, not_lt, dist_comm] using hnb))
  have hψ_tsupp : tsupport ψ ⊆ closedBall z₀ (r / 2) :=
    closure_minimal (hψ_supp_ball.trans ball_subset_closedBall) isClosed_closedBall
  have hψ_cs : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z₀ (r / 2))
      (hψ_supp_ball.trans ball_subset_closedBall)
  let φfun : DoubleE2 C → ℝ := fun x ↦ by
    classical exact if x ∈ e.source then ψ (e x) else 0
  let K : Set (DoubleE2 C) := e.symm '' closedBall z₀ (r / 2)
  have hK_comp : IsCompact K :=
    (isCompact_closedBall z₀ (r / 2)).image_of_continuousOn
      (e.toOpenPartialHomeomorph.continuousOn_symm.mono ((closedBall_subset_closedBall hhalf_le_r2).trans hr_tgt))
  have hK_sub_e : K ⊆ e.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact e.map_target (hr_tgt (closedBall_subset_closedBall hhalf_le_r2 hy))
  have hφ_sm : ContMDiff I2 𝓘(ℝ) ∞ φfun := by
    classical
    intro x
    by_cases hxK : x ∈ K
    · have hxe : x ∈ e.source := hK_sub_e hxK
      have hev : φfun =ᶠ[𝓝 x] fun w ↦ ψ (e w) := by
        filter_upwards [e.open_source.mem_nhds hxe] with w hw
        exact ite_eq_left hw
      exact (hψ_sm.contMDiff.contMDiffAt.comp x
        (e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hxe))).congr_of_eventuallyEq hev
    · have hev : φfun =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hxK] with w hw
        by_cases hwe : w ∈ e.source
        · change (if w ∈ e.source then ψ (e w) else 0) = 0
          rw [ite_eq_left hwe]
          exact image_eq_zero_of_notMem_tsupport fun hts ↦
            hw ⟨e w, hψ_tsupp hts, e.left_inv hwe⟩
        · change (if w ∈ e.source then ψ (e w) else 0) = 0
          exact ite_eq_right hwe
      exact contMDiffAt_const.congr_of_eventuallyEq hev
  have hφ_tsupp_K : tsupport φfun ⊆ K := by
    classical
    refine closure_minimal ?_ hK_comp.isClosed
    intro x hx
    by_contra hxK
    apply hx
    by_cases hxe : x ∈ e.source
    · change (if x ∈ e.source then ψ (e x) else 0) = 0
      rw [ite_eq_left hxe]
      exact image_eq_zero_of_notMem_tsupport fun hts ↦
        hxK ⟨e x, hψ_tsupp hts, e.left_inv hxe⟩
    · change (if x ∈ e.source then ψ (e x) else 0) = 0
      exact ite_eq_right hxe
  let φ : C^∞⟮I2, DoubleE2 C; ℝ⟯ := ⟨φfun, hφ_sm⟩
  have h0_M := hweak φ (hφ_tsupp_K.trans (hK_sub_e.trans he_src))
  let sM : Set (DoubleE2 C) := e.symm '' ball z₀ r
  have hK_sub_sM : K ⊆ sM := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, closedBall_subset_ball (half_lt_self hr) hy, rfl⟩
  have hsM_sub_c : sM ⊆ (chartAt E2 α).source := by
    rintro _ ⟨y, hy, rfl⟩
    have := hball_src hy
    rwa [extChartAt_source] at this
  have hsM_open : IsOpen sM := by
    have : sM = e.source ∩ e ⁻¹' ball z₀ r := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨e.map_target (hball_tgt hy), by
          change e.toPartialEquiv (e.toPartialEquiv.symm y) ∈ ball z₀ r
          rw [e.toPartialEquiv.right_inv (hball_tgt hy)]; exact hy⟩
      · rintro ⟨hxe, hxb⟩
        exact ⟨e x, hxb, e.left_inv hxe⟩
    rw [this]; exact e.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball
  have hsupp_M :
      ∫ x, ⟪TauCeti.Manifold.mgradient I2 u x, TauCeti.Manifold.mgradient I2 φ x⟫
        ∂TauCeti.riemannianVolume I2 (DoubleE2 C) =
      ∫ x in sM, ⟪TauCeti.Manifold.mgradient I2 u x, TauCeti.Manifold.mgradient I2 φ x⟫
        ∂TauCeti.riemannianVolume I2 (DoubleE2 C) := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hxK : x ∉ K := fun hmem ↦ hx (hK_sub_sM hmem)
    have hev : (φ : DoubleE2 C → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hxK] with w hw
      exact image_eq_zero_of_notMem_tsupport fun hts ↦ hw (hφ_tsupp_K hts)
    have hd : mvfderiv I2 (φ : DoubleE2 C → ℝ) x = 0 := by
      have := hev.mfderiv_eq (I := I2) (I' := 𝓘(ℝ))
      rw [mfderiv_const] at this; exact this
    rw [TauCeti.Manifold.inner_mgradient_right, hd]
    rfl
  rw [hsupp_M, setIntegral_riemannianVolume_of_subset_e2 S hsM_sub_c hsM_open.measurableSet] at h0_M
  let τ : E2 → E2 := fun p ↦ e (c.symm p)
  let sC : Set E2 := c '' sM
  have hsC_open : IsOpen sC := by
    have : sC = c.target ∩ c.symm ⁻¹' sM := by
      ext p; constructor
      · rintro ⟨x, hx, rfl⟩
        have hxc : x ∈ c.source := by
          have := hsM_sub_c hx; rwa [← extChartAt_source (I := I2)] at this
        exact ⟨c.map_source hxc, by
          change c.symm (c x) ∈ sM
          rw [c.left_inv hxc]; exact hx⟩
      · rintro ⟨hpt, hps⟩
        exact ⟨c.symm p, hps, c.right_inv hpt⟩
    rw [this]; exact (continuousOn_extChartAt_symm α).isOpen_inter_preimage
      (isOpen_extChartAt_target α) hsM_open
  have hτ_img : τ '' sC = ball z₀ r := by
    ext y; constructor
    · rintro ⟨p, ⟨x, ⟨y', hy', rfl⟩, rfl⟩, rfl⟩
      have hxc : e.symm y' ∈ c.source := hball_src hy'
      dsimp only [τ]
      rw [show c.symm (c (e.symm y')) = e.symm y' from c.left_inv hxc,
        show e (e.symm y') = y' from e.toPartialEquiv.right_inv (hball_tgt hy')]
      exact hy'
    · intro hy
      have hxc : e.symm y ∈ c.source := hball_src hy
      refine ⟨c (e.symm y), ⟨e.symm y, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
      dsimp only [τ]
      rw [show c.symm (c (e.symm y)) = e.symm y from c.left_inv hxc,
        show e (e.symm y) = y from e.toPartialEquiv.right_inv (hball_tgt hy)]
  have hτ_inj : InjOn τ sC := by
    rintro p₁ ⟨x₁, ⟨y₁, hy₁, rfl⟩, rfl⟩ p₂ ⟨x₂, ⟨y₂, hy₂, rfl⟩, rfl⟩ heq
    dsimp only [τ] at heq
    rw [show c.symm (c (e.symm y₁)) = e.symm y₁ from c.left_inv (hball_src hy₁),
      show c.symm (c (e.symm y₂)) = e.symm y₂ from c.left_inv (hball_src hy₂),
      show e (e.symm y₁) = y₁ from e.toPartialEquiv.right_inv (hball_tgt hy₁),
      show e (e.symm y₂) = y₂ from e.toPartialEquiv.right_inv (hball_tgt hy₂)] at heq
    rw [heq]
  have hτ_fderiv : ∀ p ∈ sC, HasFDerivWithinAt τ (fderiv ℝ τ p) sC p := by
    rintro p ⟨x, hx, rfl⟩
    have hxc : x ∈ c.source := by
      have := hsM_sub_c hx; rwa [← extChartAt_source (I := I2)] at this
    rcases hx with ⟨y, hy, rfl⟩
    have hxe : e.symm y ∈ e.source := e.map_target (hball_tgt hy)
    have hsm_τ : ContDiffAt ℝ ∞ τ (c (e.symm y)) := by
      have h1 : ContMDiffAt I2 I2 ∞ c.symm (c (e.symm y)) :=
        (contMDiffOn_extChartAt_symm α).contMDiffAt
          ((isOpen_extChartAt_target α).mem_nhds (c.map_source hxc))
      have h2 : ContMDiffAt I2 I2 ∞ e (c.symm (c (e.symm y))) := by
        rw [c.left_inv hxc]
        exact e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hxe)
      exact (h2.comp (c (e.symm y)) h1).contDiffAt
    exact (hsm_τ.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  let bFin := Module.finBasis ℝ E2
  let bStd := EuclideanSpace.basisFun (Fin 2) ℝ
  let σ := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm
  let Bmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun k j ↦ bFin (σ j) k
  have hBdet_ne : Bmat.det ≠ 0 := by
    intro hdet0
    let bFin2 : Module.Basis (Fin 2) ℝ E2 := bFin.reindex σ.symm
    have hB_eq : Bmat = bStd.toBasis.toMatrix bFin2 := by
      ext k j
      simp [Bmat, bFin2, bStd, Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_repr]
    rw [hB_eq] at hdet0
    have hunit : IsUnit (bStd.toBasis.toMatrix bFin2) :=
      ⟨⟨bStd.toBasis.toMatrix bFin2, bFin2.toMatrix bStd.toBasis,
        Module.Basis.toMatrix_mul_toMatrix_flip _ _,
        Module.Basis.toMatrix_mul_toMatrix_flip _ _⟩, rfl⟩
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero hdet0
  have hpt : ∀ p ∈ sC,
      TauCeti.chartVolumeDensity (I := I2) α (c.symm p) •
        ⟪TauCeti.Manifold.mgradient I2 u (c.symm p),
          TauCeti.Manifold.mgradient I2 φ (c.symm p)⟫ =
      |Bmat.det| * (|(fderiv ℝ τ p).det| • @inner ℝ E2 _ (∇ h (τ p)) (∇ ψ (τ p))) := by
    rintro p ⟨x, hx, rfl⟩
    have hxc : x ∈ c.source := by
      have := hsM_sub_c hx; rwa [← extChartAt_source (I := I2)] at this
    have hcx : c.symm (c x) = x := c.left_inv hxc
    rw [hcx]
    rcases hx with ⟨y, hy, rfl⟩
    have hyt := hball_tgt hy
    have hxe : e.symm y ∈ e.source := e.map_target hyt
    have hτ_eq : τ (c (e.symm y)) = y := by
      dsimp only [τ]
      rw [hcx, show e (e.symm y) = y from e.toPartialEquiv.right_inv hyt]
    rw [hτ_eq]
    have hlp : 0 < lam y := hlam_pos y hyt
    have hd_frame (i : Fin (Module.finrank ℝ E2)) :
        mfderiv I2 I2 e (e.symm y) (Riemannian.Tensor.chartLocalFrame (I := I2) α i (e.symm y)) =
          fderiv ℝ τ (c (e.symm y)) (bFin i) := by
      have hxs : e.symm y ∈ (chartAt E2 α).source := by rwa [extChartAt_source] at hxc
      have hcsymm : MDifferentiableAt I2 I2 c.symm (c (e.symm y)) :=
        ((contMDiffOn_extChartAt_symm (I := I2) (n := ∞) α).contMDiffAt
          ((isOpen_extChartAt_target α).mem_nhds (c.map_source hxc))).mdifferentiableAt (by simp)
      have he_d : MDifferentiableAt I2 I2 e (c.symm (c (e.symm y))) := by
        rw [hcx]; exact (e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hxe)).mdifferentiableAt (by simp)
      have hcomp := mfderiv_comp (c (e.symm y)) he_d hcsymm
      have h1 : mfderiv I2 I2 (e ∘ c.symm) (c (e.symm y)) (bFin i) =
          mfderiv I2 I2 e (c.symm (c (e.symm y))) (mfderiv I2 I2 c.symm (c (e.symm y)) (bFin i)) :=
        congrArg (fun L : TangentSpace I2 (c (e.symm y)) →L[ℝ] TangentSpace I2 (e (c.symm (c (e.symm y)))) ↦ L (bFin i)) hcomp
      have h2 : mfderiv I2 I2 c.symm (c (e.symm y)) (bFin i) =
          hcx.symm ▸ Riemannian.Tensor.chartLocalFrame (I := I2) α i (e.symm y) := by
        rw [Riemannian.Tensor.chartLocalFrame_eq_symmL, TangentBundle.symmL_trivializationAt hxs,
          ModelWithCorners.range_eq_univ I2, mfderivWithin_univ]
        generalize hcx' : c.symm (c (e.symm y)) = p at hcx ⊢
        subst hcx; rfl
      have h3 : mfderiv I2 I2 e (c.symm (c (e.symm y))) (mfderiv I2 I2 c.symm (c (e.symm y)) (bFin i)) =
          mfderiv I2 I2 e (e.symm y) (Riemannian.Tensor.chartLocalFrame (I := I2) α i (e.symm y)) := by
        rw [h2]
        generalize hcx' : c.symm (c (e.symm y)) = p at hcx ⊢
        subst hcx; rfl
      have hf_eq : mfderiv I2 I2 (e ∘ c.symm) (c (e.symm y)) (bFin i) =
          fderiv ℝ τ (c (e.symm y)) (bFin i) := by
        rw [mfderiv_eq_fderiv]; rfl
      exact h3.symm.trans (h1.symm.trans hf_eq)
    have hρ_eq : TauCeti.chartVolumeDensity (I := I2) α (e.symm y) =
        lam y * |Bmat.det| * |(fderiv ℝ τ (c (e.symm y))).det| := by
      let A : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of fun k l ↦ (fderiv ℝ τ (c (e.symm y)) (bStd l)) k
      have hG_eq : (Riemannian.Tensor.chartGramMatrix (I := I2) α (e.symm y)).reindex σ.symm σ.symm =
          lam y • ((A * Bmat)ᵀ * (A * Bmat)) := by
        ext i j
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
        rw [Riemannian.Tensor.chartGramMatrix_apply]
        have hc_eq := hconf y hyt
          (Riemannian.Tensor.chartLocalFrame (I := I2) α (σ i) (e.symm y))
          (Riemannian.Tensor.chartLocalFrame (I := I2) α (σ j) (e.symm y))
        change S.metric.inner (e.symm y) _ _ = _
        rw [hc_eq, hd_frame (σ i), hd_frame (σ j)]
        congr 1
        have hAB (j' k : Fin 2) : (A * Bmat) k j' =
            (fderiv ℝ τ (c (e.symm y)) (bFin (σ j'))) k := by
          have hb_exp : bFin (σ j') = ∑ l : Fin 2, Bmat l j' • bStd l := by
            ext m
            fin_cases m <;> simp [Bmat, bStd, Fin.sum_univ_two, EuclideanSpace.basisFun_apply]
          rw [hb_exp, map_sum]
          simp [Matrix.mul_apply, A, mul_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← hAB i k, ← hAB j k]
        simp only [Matrix.mul_apply]
      have hdetG : (Riemannian.Tensor.chartGramMatrix (I := I2) α (e.symm y)).det =
          (lam y * |Bmat.det| * |(fderiv ℝ τ (c (e.symm y))).det|) ^ 2 := by
        have hre := Matrix.det_reindex_self σ.symm
          (Riemannian.Tensor.chartGramMatrix (I := I2) α (e.symm y))
        rw [← hre, hG_eq, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_transpose,
          Matrix.det_mul]
        have hdetA : A.det = (fderiv ℝ τ (c (e.symm y))).det := by
          have hA_eq : A = LinearMap.toMatrix bStd.toBasis bStd.toBasis
              (fderiv ℝ τ (c (e.symm y))).toLinearMap := by
            ext k l
            simp [A, LinearMap.toMatrix_apply, bStd, EuclideanSpace.basisFun_repr]
          rw [hA_eq, LinearMap.det_toMatrix]
        rw [hdetA, mul_pow, mul_pow, sq_abs, sq_abs]
        ring
      rw [TauCeti.chartVolumeDensity_def, hdetG, Real.sqrt_sq (by positivity)]
    have hinner_eq : ⟪TauCeti.Manifold.mgradient I2 u (e.symm y),
        TauCeti.Manifold.mgradient I2 φ (e.symm y)⟫ = (lam y)⁻¹ * @inner ℝ E2 _ (∇ h y) (∇ ψ y) := by
      let bE : Fin 2 → TangentSpace I2 (e.symm y) := fun k ↦
        (Real.sqrt (lam y))⁻¹ • mfderiv I2 I2 e.symm y (bStd k)
      have hde_inv (v : E2) : mfderiv I2 I2 e (e.symm y) (mfderiv I2 I2 e.symm y v) = v := by
        have hcomp_id : (e ∘ e.symm) =ᶠ[𝓝 y] id := by
          filter_upwards [e.open_target.mem_nhds hyt] with w hw
          exact e.toPartialEquiv.right_inv hw
        have hd1 : MDifferentiableAt I2 I2 e.symm y :=
          (e.symm.contMDiffOn.contMDiffAt (e.open_target.mem_nhds hyt)).mdifferentiableAt (by simp)
        have hd2 : MDifferentiableAt I2 I2 e (e.symm y) :=
          (e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hxe)).mdifferentiableAt (by simp)
        have hcm := mfderiv_comp y hd2 hd1
        have heq := (hcomp_id.mfderiv_eq (I := I2) (I' := I2)).symm.trans hcm
        rw [mfderiv_id] at heq
        exact (congrArg (fun L : E2 →L[ℝ] E2 ↦ L v) heq).symm
      have hbE_on : Orthonormal ℝ bE := by
        rw [orthonormal_iff_ite]
        intro i j
        change S.metric.inner (e.symm y) (bE i) (bE j) = _
        rw [hconf y hyt (bE i) (bE j)]
        have hmap (k : Fin 2) : mfderiv I2 I2 e (e.symm y) (bE k) =
            (Real.sqrt (lam y))⁻¹ • bStd k := by
          change mfderiv I2 I2 e (e.symm y) ((Real.sqrt (lam y))⁻¹ • mfderiv I2 I2 e.symm y (bStd k)) = _
          rw [map_smul, hde_inv]; rfl
        rw [hmap i, hmap j]
        have hs := Real.mul_self_sqrt hlp.le
        have hsum_ij : ∑ k : Fin 2, ((Real.sqrt (lam y))⁻¹ • bStd i).ofLp k *
            ((Real.sqrt (lam y))⁻¹ • bStd j).ofLp k =
            (Real.sqrt (lam y))⁻¹ * (Real.sqrt (lam y))⁻¹ * (if i = j then 1 else 0) := by
          fin_cases i <;> fin_cases j <;> simp [bStd, EuclideanSpace.basisFun_apply]
        rw [hsum_ij]
        have hsq : lam y * ((Real.sqrt (lam y))⁻¹ * (Real.sqrt (lam y))⁻¹) = 1 := by
          rw [← mul_inv, hs, mul_inv_cancel₀ hlp.ne']
        rw [← mul_assoc, hsq, one_mul]
      let onb : OrthonormalBasis (Fin 2) ℝ (TangentSpace I2 (e.symm y)) :=
        OrthonormalBasis.mkOfOrthogonalEqBot hbE_on (by
          have hfin : Module.finrank ℝ (TangentSpace I2 (e.symm y)) = 2 := by
            change Module.finrank ℝ E2 = 2
            exact finrank_euclideanSpace_fin
          have hspan := hbE_on.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [hfin])
          rw [hspan, Submodule.top_orthogonal_eq_bot])
      rw [← onb.sum_inner_mul_inner
        (TauCeti.Manifold.mgradient I2 u (e.symm y))
        (TauCeti.Manifold.mgradient I2 φ (e.symm y)),
        ← bStd.sum_inner_mul_inner (∇ h y) (∇ ψ y), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hEval : onb k = bE k := by simp [onb]
      have hdu_k : ⟪TauCeti.Manifold.mgradient I2 u (e.symm y), onb k⟫ =
          (Real.sqrt (lam y))⁻¹ * @inner ℝ E2 _ (∇ h y) (bStd k) := by
        rw [real_inner_comm, TauCeti.Manifold.inner_mgradient_right, hEval]
        dsimp only [bE]; rw [map_smul, smul_eq_mul]
        congr 1
        have hu_d : MDifferentiableAt I2 𝓘(ℝ) u (e.symm y) :=
          (hu.contMDiffAt (hW.mem_nhds (he_src hxe))).mdifferentiableAt (by simp)
        have he_s : MDifferentiableAt I2 I2 e.symm y :=
          (e.symm.contMDiffOn.contMDiffAt (e.open_target.mem_nhds hyt)).mdifferentiableAt (by simp)
        have hcm := mfderiv_comp y hu_d he_s
        have h1 : mfderiv I2 𝓘(ℝ) (u ∘ e.symm) y (bStd k) =
            mfderiv I2 𝓘(ℝ) u (e.symm y) (mfderiv I2 I2 e.symm y (bStd k)) :=
          congrArg (fun L : TangentSpace I2 y →L[ℝ] ℝ ↦ L (bStd k)) hcm
        rw [gradient, ← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
        have hf_eq : mfderiv I2 𝓘(ℝ) (u ∘ e.symm) y (bStd k) = fderiv ℝ (u ∘ e.symm) y (bStd k) := by
          rw [mfderiv_eq_fderiv]; rfl
        exact h1.symm.trans hf_eq
      have hdφ_k : ⟪onb k, TauCeti.Manifold.mgradient I2 φ (e.symm y)⟫ =
          (Real.sqrt (lam y))⁻¹ * @inner ℝ E2 _ (bStd k) (∇ ψ y) := by
        rw [TauCeti.Manifold.inner_mgradient_right, hEval]
        dsimp only [bE]; rw [map_smul, smul_eq_mul]
        congr 1
        have hφ_d : MDifferentiableAt I2 𝓘(ℝ) (φ : DoubleE2 C → ℝ) (e.symm y) :=
          hφ_sm.mdifferentiableAt (by simp)
        have he_s : MDifferentiableAt I2 I2 e.symm y :=
          (e.symm.contMDiffOn.contMDiffAt (e.open_target.mem_nhds hyt)).mdifferentiableAt (by simp)
        have hcm := mfderiv_comp y hφ_d he_s
        have h1 : mfderiv I2 𝓘(ℝ) ((φ : DoubleE2 C → ℝ) ∘ e.symm) y (bStd k) =
            mfderiv I2 𝓘(ℝ) (φ : DoubleE2 C → ℝ) (e.symm y) (mfderiv I2 I2 e.symm y (bStd k)) :=
          congrArg (fun L : TangentSpace I2 y →L[ℝ] ℝ ↦ L (bStd k)) hcm
        have hev_φψ : ((φ : DoubleE2 C → ℝ) ∘ e.symm) =ᶠ[𝓝 y] ψ := by
          classical
          filter_upwards [e.open_target.mem_nhds hyt] with w hw
          change (if e.symm.toPartialEquiv w ∈ e.source then ψ (e.toPartialEquiv (e.symm.toPartialEquiv w)) else 0) = ψ w
          split_ifs with h
          · exact congrArg ψ (e.toPartialEquiv.right_inv hw)
          · exact absurd (e.map_target hw) h
        rw [@real_inner_comm E2, gradient, ← InnerProductSpace.toDual_apply_apply,
          LinearIsometryEquiv.apply_symm_apply]
        have hf_eq : mfderiv I2 𝓘(ℝ) ((φ : DoubleE2 C → ℝ) ∘ e.symm) y (bStd k) =
            fderiv ℝ ((φ : DoubleE2 C → ℝ) ∘ e.symm) y (bStd k) := by
          rw [mfderiv_eq_fderiv]; rfl
        rw [← hev_φψ.fderiv_eq]
        exact h1.symm.trans hf_eq
      rw [hdu_k, hdφ_k]
      have hs := Real.mul_self_sqrt hlp.le
      have hsq : (Real.sqrt (lam y))⁻¹ * (Real.sqrt (lam y))⁻¹ = (lam y)⁻¹ := by
        rw [← mul_inv, hs]
      calc (Real.sqrt (lam y))⁻¹ * @inner ℝ E2 _ (∇ h y) (bStd k) * ((Real.sqrt (lam y))⁻¹ * @inner ℝ E2 _ (bStd k) (∇ ψ y))
          = ((Real.sqrt (lam y))⁻¹ * (Real.sqrt (lam y))⁻¹) * (@inner ℝ E2 _ (∇ h y) (bStd k) * @inner ℝ E2 _ (bStd k) (∇ ψ y)) := by ring
        _ = (lam y)⁻¹ * (@inner ℝ E2 _ (∇ h y) (bStd k) * @inner ℝ E2 _ (bStd k) (∇ ψ y)) := by rw [hsq]
    rw [smul_eq_mul, smul_eq_mul, hρ_eq, hinner_eq]
    field_simp [hlp.ne']
  rw [setIntegral_congr_fun hsC_open.measurableSet hpt] at h0_M
  obtain ⟨cVol, hcVol⟩ : ∃ c : ℝ≥0, (volume : Measure E2) = c • bFin.addHaar :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  have h0_vol : ∫ p in sC, |(fderiv ℝ τ p).det| • ⟪∇ h (τ p), ∇ ψ (τ p)⟫ ∂volume = 0 := by
    have h1 : ∫ p in sC, |Bmat.det| * (|(fderiv ℝ τ p).det| • ⟪∇ h (τ p), ∇ ψ (τ p)⟫) ∂bFin.addHaar =
        |Bmat.det| * ∫ p in sC, |(fderiv ℝ τ p).det| • ⟪∇ h (τ p), ∇ ψ (τ p)⟫ ∂bFin.addHaar :=
      integral_const_mul _ _
    rw [h1] at h0_M
    have h2 : ∫ p in sC, |(fderiv ℝ τ p).det| • ⟪∇ h (τ p), ∇ ψ (τ p)⟫ ∂bFin.addHaar = 0 :=
      (mul_eq_zero.mp h0_M).resolve_left (abs_ne_zero.mpr hBdet_ne)
    rw [hcVol, Measure.restrict_smul,
      show cVol • bFin.addHaar.restrict sC = (cVol : ℝ≥0∞) • bFin.addHaar.restrict sC by rfl,
      integral_smul_measure, ENNReal.coe_toReal, h2, smul_zero]
  have h0_E : ∫ y in ball z₀ r, ⟪∇ h y, ∇ ψ y⟫ ∂volume = 0 := by
    have hjac := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
      (volume : Measure E2) hsC_open.measurableSet hτ_fderiv hτ_inj
      (fun y : E2 ↦ ⟪∇ h y, ∇ ψ y⟫)
    rw [hτ_img] at hjac
    rw [hjac, h0_vol]
  let χb : ContDiffBump z₀ := ⟨r, (3 / 2 : ℝ) * r, hr, by linarith⟩
  let hExt : E2 → ℝ := fun y ↦ χb y * h y
  have hhExt_sm : ContDiff ℝ ∞ hExt := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ ball z₀ r₂
    · exact χb.contDiff.contDiffAt.mul (hh_sm.contDiffAt (e.open_target.mem_nhds (hr_tgt (ball_subset_closedBall hy))))
    · have hnot : y ∉ closedBall z₀ ((3 / 2 : ℝ) * r) := fun hm ↦
        hy (closedBall_subset_ball (by dsimp only [r]; linarith) hm)
      have hev : hExt =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnot] with w hw
        have hdist : (3 / 2 : ℝ) * r ≤ dist w z₀ :=
          le_of_lt (by simpa [mem_closedBall] using hw)
        change χb w * h w = 0
        rw [χb.zero_of_le_dist hdist, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hhExt_eq : ∀ y ∈ ball z₀ r, hExt =ᶠ[𝓝 y] h := fun y hy ↦ by
    filter_upwards [isOpen_ball.mem_nhds hy] with w hw
    change χb w * h w = h w
    rw [χb.one_of_mem_closedBall (ball_subset_closedBall hw), one_mul]
  have h0_ext : ∫ y : E2, ⟪∇ hExt y, ∇ ψ y⟫ ∂volume = 0 := by
    have hsup : ∫ y : E2, ⟪∇ hExt y, ∇ ψ y⟫ ∂volume =
        ∫ y in ball z₀ r, ⟪∇ hExt y, ∇ ψ y⟫ ∂volume := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
      have hnot : y ∉ closedBall z₀ (r / 2) := fun hm ↦
        hy (closedBall_subset_ball (half_lt_self hr) hm)
      have hev : ψ =ᶠ[𝓝 y] Function.const E2 (0 : ℝ) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnot] with w hw
        exact image_eq_zero_of_notMem_tsupport fun hts ↦ hw (hψ_tsupp hts)
      rw [hev.gradient_eq, gradient_const, inner_zero_right]
    rw [hsup]
    have hcongr : ∫ y in ball z₀ r, ⟪∇ hExt y, ∇ ψ y⟫ ∂volume =
        ∫ y in ball z₀ r, ⟪∇ h y, ∇ ψ y⟫ ∂volume := by
      refine setIntegral_congr_fun isOpen_ball.measurableSet fun y hy ↦ ?_
      rw [(hhExt_eq y hy).gradient_eq]
    rw [hcongr, h0_E]
  have hibp := integral_inner_gradient_eq_neg_integral_mul_laplacian_e2
    (hhExt_sm.of_le (by simp)) (hψ_sm.of_le (by simp)) hψ_cs
  rw [h0_ext] at hibp
  have hΔ_zero : ∫ y : E2, ψ y * Δ h y ∂volume = 0 := by
    have h1 : ∫ y : E2, ψ y * Δ hExt y ∂volume = 0 := by linarith
    have h2 : ∫ y : E2, ψ y * Δ hExt y ∂volume = ∫ y : E2, ψ y * Δ h y ∂volume := by
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ ball z₀ r
      · have hev := hhExt_eq y hy
        dsimp only
        congr 1
        rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis hExt bStd) y,
          congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis h bStd) y]
        simp [(hev.iteratedFDeriv ℝ 2).eq_of_nhds]
      · have h0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport fun hts ↦
          hy (closedBall_subset_ball (half_lt_self hr) (hψ_tsupp hts))
        simp [h0]
    exact h2.symm.trans h1
  have hpos_int : ∀ {f : E2 → ℝ}, ContinuousOn f (ball z₀ r) →
      (∀ y ∈ ball z₀ r, 0 < f y) → 0 < ∫ y : E2, ψ y * f y ∂volume := by
    intro f hf hfp
    have hnn : ∀ y : E2, 0 ≤ ψ y * f y := fun y ↦ by
      by_cases hy : y ∈ ball z₀ r
      · exact mul_nonneg (b.nonneg' y) (hfp y hy).le
      · have h0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport fun hts ↦
          hy (closedBall_subset_ball (half_lt_self hr) (hψ_tsupp hts))
        simp [h0]
    have hint : Integrable (fun y : E2 ↦ ψ y * f y) volume := by
      refine Continuous.integrable_of_hasCompactSupport ?_ hψ_cs.mul_right
      rw [continuous_iff_continuousAt]
      intro y
      by_cases hy : y ∈ ball z₀ r
      · exact hψ_sm.continuous.continuousAt.mul (hf.continuousAt (isOpen_ball.mem_nhds hy))
      · have hnot : y ∉ closedBall z₀ (r / 2) := fun hm ↦
          hy (closedBall_subset_ball (half_lt_self hr) hm)
        have hev : (fun w ↦ ψ w * f w) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnot] with w hw
          have h0 : ψ w = 0 := image_eq_zero_of_notMem_tsupport fun hts ↦ hw (hψ_tsupp hts)
          simp [h0]
        exact continuousAt_const.congr hev.symm
    have hlint_pos : 0 < ∫⁻ y : E2, ENNReal.ofReal (ψ y * f y) ∂volume := by
      let c₀ : ℝ := f z₀ / 2
      have hc₀ : 0 < c₀ := half_pos (hfp z₀ (mem_ball_self hr))
      have hopen : IsOpen (ball z₀ (r / 4) ∩ {y | c₀ < f y}) :=
        (hf.mono (ball_subset_ball (by linarith))).isOpen_inter_preimage isOpen_ball isOpen_Ioi
      have hne_s : (ball z₀ (r / 4) ∩ {y | c₀ < f y}).Nonempty :=
        ⟨z₀, mem_ball_self (by linarith [hr]), show c₀ < f z₀ from by dsimp only [c₀]; linarith [hfp z₀ (mem_ball_self hr)]⟩
      have hmpos : volume (ball z₀ (r / 4) ∩ {y | c₀ < f y}) ≠ 0 :=
        (hopen.measure_pos volume hne_s).ne'
      calc (0 : ℝ≥0∞)
          < ENNReal.ofReal c₀ * volume (ball z₀ (r / 4) ∩ {y | c₀ < f y}) :=
            ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc₀).ne' hmpos
        _ = ∫⁻ _ in ball z₀ (r / 4) ∩ {y | c₀ < f y}, ENNReal.ofReal c₀ ∂volume := by simp
        _ ≤ ∫⁻ y in ball z₀ (r / 4) ∩ {y | c₀ < f y}, ENNReal.ofReal (ψ y * f y) ∂volume := by
            refine setLIntegral_mono' hopen.measurableSet fun y hy ↦ ?_
            have h1 : ψ y = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hy.1)
            rw [h1, one_mul]
            exact ENNReal.ofReal_le_ofReal hy.2.le
        _ ≤ ∫⁻ y : E2, ENNReal.ofReal (ψ y * f y) ∂volume := setLIntegral_le_lintegral _ _
    have heq := ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)
    rw [← heq] at hlint_pos
    exact ENNReal.ofReal_pos.mp hlint_pos
  have hΔ_cont_r : ContinuousOn (fun y ↦ Δ h y) (ball z₀ r) :=
    hΔ_cont.mono ((ball_subset_closedBall.trans (closedBall_subset_closedBall hr_le_r2)).trans hr_tgt)
  by_cases hp : 0 < Δ h z₀
  · have hfp : ∀ y ∈ ball z₀ r, 0 < Δ h y := fun y hy ↦ by
      have := hr_sign y (closedBall_subset_closedBall hr_le_r2 (ball_subset_closedBall hy))
      simpa [hp] using this
    exact (hpos_int hΔ_cont_r hfp).ne' hΔ_zero
  · have hfn : ∀ y ∈ ball z₀ r, 0 < -Δ h y := fun y hy ↦ by
      have := hr_sign y (closedBall_subset_closedBall hr_le_r2 (ball_subset_closedBall hy))
      have : Δ h y < 0 := by simpa [hp] using this
      linarith
    have hneg_zero : ∫ y : E2, ψ y * (-Δ h y) ∂volume = 0 := by
      simp_rw [mul_neg, integral_neg, hΔ_zero, neg_zero]
    exact (hpos_int hΔ_cont_r.neg hfn).ne' hneg_zero

/-- In the flat coordinate `zPos` on `ball 0 (1 / 4)`, `greenCorrection S ∘ zPos.symm` is
classically Euclidean harmonic (`Δ = 0`). -/
theorem laplacian_greenCorrection_comp_zPos_symm {z : E2} (hz : z ∈ ball (0 : E2) (1 / 4)) :
    Δ (greenCorrection S ∘ S.zPos.symm) z = 0 := by
  let := doubleRiemannianBundle S
  have := isContMDiffRiemannianBundle_double S
  have := isContinuousRiemannianBundle_double S
  let : MeasurableSpace (DoubleE2 C) := borel (DoubleE2 C)
  have : BorelSpace (DoubleE2 C) := ⟨rfl⟩
  let W : Set (DoubleE2 C) := S.zPos.symm '' ball (0 : E2) (1 / 4)
  have hW_open : IsOpen W := by
    have : W = S.zPos.source ∩ S.zPos ⁻¹' ball (0 : E2) (1 / 4) := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩
        have hyt : y ∈ S.zPos.target := S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hy
        exact ⟨S.zPos.map_target hyt, by
          rw [mem_preimage]
          exact (S.zPos.right_inv hyt).symm ▸ hy⟩
      · rintro ⟨hxs, hxb⟩
        exact ⟨S.zPos x, hxb, S.zPos.left_inv hxs⟩
    rw [this]
    exact S.zPos.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage S.zPos.open_source isOpen_ball
  let e : PartialDiffeomorph I2 I2 (DoubleE2 C) E2 ∞ := S.zPos.restrOpen W hW_open
  have he_src_eq : e.source = S.zPos.source ∩ W := PartialDiffeomorph.restrOpen_source S.zPos hW_open
  have he_tgt_eq : e.target = S.zPos.symm ⁻¹' W ∩ S.zPos.target := by
    ext y
    simp only [e, PartialDiffeomorph.restrOpen_target, mem_inter_iff, mem_preimage, and_comm]
    rfl
  have hpe : e.toPartialEquiv = S.zPos.toPartialEquiv.restr W :=
    PartialDiffeomorph.restrOpen_toPartialEquiv S.zPos hW_open
  have he_symm_eq : ∀ w : E2, e.symm w = S.zPos.symm w := fun w ↦ by
    change e.toPartialEquiv.symm w = S.zPos.toPartialEquiv.symm w
    rw [hpe]; rfl
  have hz_tgt : z ∈ e.target := by
    rw [he_tgt_eq]
    have hyt : z ∈ S.zPos.target := S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hz
    exact ⟨⟨z, hz, rfl⟩, hyt⟩
  have hcomp_eq : Δ (greenCorrection S ∘ e.symm) z = Δ (greenCorrection S ∘ S.zPos.symm) z := by
    have hfun : (greenCorrection S ∘ e.symm) = (greenCorrection S ∘ S.zPos.symm) := by
      funext w; dsimp only [Function.comp_apply]; rw [he_symm_eq w]
    exact congrArg (fun f : E2 → ℝ ↦ Δ f z) hfun
  rw [← hcomp_eq]
  refine laplacian_eq_zero_of_conformal_chart S hW_open (contMDiff_greenCorrection S).contMDiffOn
    (fun φ hφ ↦ ?_) e (fun x hx ↦ by rw [he_src_eq] at hx; exact hx.2) (lam := fun _ ↦ 1) (fun _ _ ↦ one_pos)
    (fun y hy v w ↦ ?_) hz_tgt
  · rw [integral_inner_mgradient_greenCorrection S φ]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hxW : x ∈ W
    · rcases hxW with ⟨y, hy, rfl⟩
      have hyt : y ∈ S.zPos.target := S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hy
      have hxV : S.zPos.symm y ∈ S.VPos := S.hzPos_source ▸ S.zPos.map_target hyt
      dsimp only
      rw [greenRHS0_eq_of_mem_VPos S hxV,
        show S.zPos (S.zPos.symm y) = y from S.zPos.toPartialEquiv.right_inv hyt,
        euclideanLogRHS_eq_zero_of_lt (by simpa [mem_ball_zero_iff] using hy), zero_mul]; rfl
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hts ↦ hxW (hφ hts)
      dsimp only; rw [h0, mul_zero]; rfl
  · rw [he_tgt_eq] at hy
    have hyt : y ∈ S.zPos.target := hy.2
    have hyW : S.zPos.symm y ∈ W := hy.1
    rcases hyW with ⟨y', hy', hy'eq⟩
    have hy1 : S.zPos (S.zPos.symm y) ∈ closedBall (0 : E2) 1 := by
      rw [show S.zPos (S.zPos.symm y) = y from S.zPos.toPartialEquiv.right_inv hyt]
      have : y = y' := by
        have h1 := congrArg S.zPos hy'eq
        rw [show S.zPos (S.zPos.symm y') = y' from
            S.zPos.toPartialEquiv.right_inv (S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hy'),
          show S.zPos (S.zPos.symm y) = y from S.zPos.toPartialEquiv.right_inv hyt] at h1
        exact h1.symm
      rw [this]; exact ball_subset_closedBall (ball_subset_ball (by norm_num) hy')
    have hsy : e.symm.toPartialEquiv y = S.zPos.symm.toPartialEquiv y := he_symm_eq y
    have hflat := S.hmetric_flat_pos (S.zPos.symm.toPartialEquiv y) (S.zPos.map_target hyt) hy1
    have hinner_eq : S.metric.inner (e.symm.toPartialEquiv y) v w =
        S.metric.inner (S.zPos.symm.toPartialEquiv y) (hsy ▸ v) (hsy ▸ w) := by
      generalize hp : e.symm.toPartialEquiv y = a at hsy ⊢
      generalize hq : S.zPos.symm.toPartialEquiv y = b at hsy ⊢
      subst hsy; rfl
    have hmf_eq : ∀ u : TangentSpace I2 (e.symm.toPartialEquiv y),
        mfderiv I2 I2 e (e.symm.toPartialEquiv y) u =
          mfderiv I2 I2 S.zPos (S.zPos.symm.toPartialEquiv y) (hsy ▸ u) := by
      intro u
      have hev : (e : DoubleE2 C → E2) =ᶠ[𝓝 (e.symm.toPartialEquiv y)] (S.zPos : DoubleE2 C → E2) :=
        Eventually.of_forall fun x ↦ by
          rw [hpe]; rfl
      rw [hev.mfderiv_eq]
      generalize hp : e.symm.toPartialEquiv y = a at hsy ⊢
      generalize hq : S.zPos.symm.toPartialEquiv y = b at hsy ⊢
      subst hsy; rfl
    rw [one_mul, hinner_eq, hflat (hsy ▸ v) (hsy ▸ w), ← hmf_eq v, ← hmf_eq w]
    have hE2_in : ∀ (a b : E2), @inner ℝ E2 _ a b = ∑ k : Fin 2, a.ofLp k * b.ofLp k :=
      fun a b ↦ by rw [PiLp.inner_apply]; simp [RCLike.inner_apply, conj_trivial, mul_comm]
    exact hE2_in _ _

end GreenPotentialSmooth

/-! ## Section 3 (Step C): Harmonic conjugates, isothermal coordinates, and no interior critical points -/

section HarmonicConjugate

/-- The canonical real-linear isometry equivalence `ℂ ≃ₗᵢ[ℝ] E2`. -/
noncomputable def complexToE2 : ℂ ≃ₗᵢ[ℝ] E2 where
  toFun z := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![z.re, z.im]
  invFun x := ⟨x.ofLp 0, x.ofLp 1⟩
  map_add' z w := by apply (EuclideanSpace.equiv (Fin 2) ℝ).injective; ext i; fin_cases i <;> simp
  map_smul' r z := by apply (EuclideanSpace.equiv (Fin 2) ℝ).injective; ext i; fin_cases i <;> simp
  left_inv z := by apply Complex.ext <;> simp
  right_inv x := by apply (EuclideanSpace.equiv (Fin 2) ℝ).injective; ext i; fin_cases i <;> simp
  norm_map' z := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_def, Complex.normSq_apply]
    simp only [Real.norm_eq_abs, sq_abs]
    change Real.sqrt (z.re ^ 2 + z.im ^ 2) = Real.sqrt (z.re * z.re + z.im * z.im)
    congr 1; ring

@[simp]
theorem complexToE2_apply_zero (z : ℂ) : (complexToE2 z).ofLp 0 = z.re := rfl

@[simp]
theorem complexToE2_apply_one (z : ℂ) : (complexToE2 z).ofLp 1 = z.im := rfl

@[simp]
theorem complexToE2_one : complexToE2 1 = EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective; ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

@[simp]
theorem complexToE2_I : complexToE2 Complex.I = EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective; ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

@[simp]
theorem complexToE2_symm_apply (x : E2) : complexToE2.symm x = ⟨x.ofLp 0, x.ofLp 1⟩ := rfl

/-- The Laplacian of a `C²` function `h : ℂ → ℝ` (transported to `E2`) equals `∂_xx h + ∂_yy h`. -/
theorem laplacian_comp_complexToE2_symm {h : ℂ → ℝ} {z : ℂ} (hh : ContDiffAt ℝ 2 h z) :
    Δ (h ∘ complexToE2.symm) (complexToE2 z) =
      fderiv ℝ (fun w ↦ fderiv ℝ h w 1) z 1 +
        fderiv ℝ (fun w ↦ fderiv ℝ h w Complex.I) z Complex.I := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have h1 : Δ (h ∘ complexToE2.symm) (complexToE2 z) =
      ∑ i : Fin 2, fderiv ℝ (fun y : E2 ↦ fderiv ℝ (h ∘ complexToE2.symm) y (b i))
        (complexToE2 z) (b i) := by
    rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (h ∘ complexToE2.symm) b) (complexToE2 z)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iteratedFDeriv_two_apply]
    have hdu : (fun y : E2 ↦ fderiv ℝ (h ∘ complexToE2.symm) y (b i)) =
        (ContinuousLinearMap.apply ℝ ℝ (b i)) ∘ fderiv ℝ (h ∘ complexToE2.symm) := rfl
    have hcomp : ContDiffAt ℝ 2 (h ∘ complexToE2.symm) (complexToE2 z) := by
      have : complexToE2.symm (complexToE2 z) = z := complexToE2.symm_apply_apply z
      exact (this.symm ▸ hh).comp (complexToE2 z) complexToE2.symm.toContinuousLinearEquiv.contDiff.contDiffAt
    have hd_fd : DifferentiableAt ℝ (fderiv ℝ (h ∘ complexToE2.symm)) (complexToE2 z) :=
      (hcomp.fderiv_right (by norm_num)).differentiableAt one_ne_zero
    rw [hdu, fderiv_comp (complexToE2 z) (ContinuousLinearMap.differentiableAt _) hd_fd,
      ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply]
    rfl
  rw [h1, Fin.sum_univ_two]
  have hpart (v : ℂ) :
      fderiv ℝ (fun y : E2 ↦ fderiv ℝ (h ∘ complexToE2.symm) y (complexToE2 v))
        (complexToE2 z) (complexToE2 v) =
      fderiv ℝ (fun w : ℂ ↦ fderiv ℝ h w v) z v := by
    have hfun : (fun y : E2 ↦ fderiv ℝ (h ∘ complexToE2.symm) y (complexToE2 v)) =
        fun y ↦ fderiv ℝ h (complexToE2.symm y) v := by
      funext y
      by_cases hd : DifferentiableAt ℝ h (complexToE2.symm y)
      · have hcomp := hd.hasFDerivAt.comp y complexToE2.symm.toContinuousLinearEquiv.hasFDerivAt
        have := congrArg (fun L : E2 →L[ℝ] ℝ ↦ L (complexToE2 v)) hcomp.fderiv
        simpa [complexToE2.symm_apply_apply] using this
      · have hnd : ¬ DifferentiableAt ℝ (h ∘ complexToE2.symm) y := fun hdy ↦ hd (by
          have hdy' : DifferentiableAt ℝ (h ∘ complexToE2.symm) (complexToE2 (complexToE2.symm y)) := by
            rwa [complexToE2.apply_symm_apply]
          have hc := hdy'.comp (complexToE2.symm y) complexToE2.toContinuousLinearEquiv.differentiableAt
          have hceq : (h ∘ complexToE2.symm) ∘ complexToE2 = h := by
            funext w; exact congrArg h (complexToE2.symm_apply_apply w)
          rwa [hceq] at hc)
        rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd]
        simp
    rw [hfun]
    have hd_hv : DifferentiableAt ℝ (fun w : ℂ ↦ fderiv ℝ h w v) z := by
      have hf1 : ContDiffAt ℝ 1 (fderiv ℝ h) z := hh.fderiv_right (by norm_num)
      exact ((ContinuousLinearMap.apply ℝ ℝ v).differentiableAt.comp z
        (hf1.differentiableAt one_ne_zero))
    have hcomp := (show DifferentiableAt ℝ (fun w : ℂ ↦ fderiv ℝ h w v) (complexToE2.symm (complexToE2 z))
      by simpa [complexToE2.symm_apply_apply] using hd_hv).hasFDerivAt.comp
      (complexToE2 z) complexToE2.symm.toContinuousLinearEquiv.hasFDerivAt
    have := congrArg (fun L : E2 →L[ℝ] ℝ ↦ L (complexToE2 v)) hcomp.fderiv
    simpa [Function.comp_def, ContinuousLinearMap.comp_apply, complexToE2.symm_apply_apply] using this
  rw [← complexToE2_one, ← complexToE2_I, hpart 1, hpart Complex.I]

set_option maxHeartbeats 800000 in
/-- Local harmonic conjugate on an open disc `ball c R ⊆ ℂ`: if `h` is smooth and harmonic on
`ball c R`, there exists a smooth `v : ℂ → ℝ` with `v c = 0` such that `z ↦ h z + I * v z` is
holomorphic (`DifferentiableOn ℂ`) on `ball c R`. -/
theorem exists_harmonic_conjugate_ball {c : ℂ} {R : ℝ} (_hR : 0 < R)
    {h : ℂ → ℝ} (hh : ContDiffOn ℝ ∞ h (ball c R))
    (hharm : ∀ z ∈ ball c R, Δ (h ∘ complexToE2.symm) (complexToE2 z) = 0) :
    ∃ v : ℂ → ℝ, v c = 0 ∧ ContDiffOn ℝ ∞ v (ball c R) ∧
      DifferentiableOn ℂ (fun z ↦ (h z : ℂ) + Complex.I * (v z : ℂ)) (ball c R) := by
  let hx : ℂ → ℝ := fun w ↦ fderiv ℝ h w 1
  let hy : ℂ → ℝ := fun w ↦ fderiv ℝ h w Complex.I
  have hhx_sm : ContDiffOn ℝ ∞ hx (ball c R) := by
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ h) (ball c R) := fun w hw ↦
      ((hh.contDiffAt (isOpen_ball.mem_nhds hw)).fderiv_right (by simp)).contDiffWithinAt
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd
  have hhy_sm : ContDiffOn ℝ ∞ hy (ball c R) := by
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ h) (ball c R) := fun w hw ↦
      ((hh.contDiffAt (isOpen_ball.mem_nhds hw)).fderiv_right (by simp)).contDiffWithinAt
    exact (ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd
  have hlap : ∀ w ∈ ball c R, fderiv ℝ hx w 1 + fderiv ℝ hy w Complex.I = 0 := by
    intro w hw
    have hc2 : ContDiffAt ℝ 2 h w := (hh.contDiffAt (isOpen_ball.mem_nhds hw)).of_le (by simp)
    rw [← laplacian_comp_complexToE2_symm hc2]
    exact hharm w hw
  have hsymm_mix : ∀ w ∈ ball c R, fderiv ℝ hx w Complex.I = fderiv ℝ hy w 1 := by
    intro w hw
    have hc2 : ContDiffAt ℝ 2 h w := (hh.contDiffAt (isOpen_ball.mem_nhds hw)).of_le (by simp)
    have hsym := hc2.isSymmSndFDerivAt (by simp)
    have h1 := hsym 1 Complex.I
    have hd_fd : DifferentiableAt ℝ (fderiv ℝ h) w :=
      (hc2.fderiv_right (by norm_num)).differentiableAt one_ne_zero
    have hfx : fderiv ℝ hx w Complex.I = fderiv ℝ (fderiv ℝ h) w Complex.I 1 := by
      have h' := ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).hasFDerivAt).comp w hd_fd.hasFDerivAt
      have he := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L Complex.I) h'.fderiv
      exact he.trans (by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply])
    have hfy : fderiv ℝ hy w 1 = fderiv ℝ (fderiv ℝ h) w 1 Complex.I := by
      have h' := ((ContinuousLinearMap.apply ℝ ℝ Complex.I).hasFDerivAt).comp w hd_fd.hasFDerivAt
      have he := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L 1) h'.fderiv
      exact he.trans (by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply])
    rw [hfx, hfy, h1]
  let G : ℂ → ℝ → ℝ := fun z t ↦
    (z - c).im * hx (c + (t : ℝ) • (z - c)) - (z - c).re * hy (c + (t : ℝ) • (z - c))
  let G' : ℂ → ℝ → (ℂ →L[ℝ] ℝ) := fun z t ↦
    hx (c + (t : ℝ) • (z - c)) • Complex.imCLM +
    ((z - c).im * t) • (fderiv ℝ hx (c + (t : ℝ) • (z - c))) -
    hy (c + (t : ℝ) • (z - c)) • Complex.reCLM -
    ((z - c).re * t) • (fderiv ℝ hy (c + (t : ℝ) • (z - c)))
  let v : ℂ → ℝ := fun z ↦ ∫ t in (0 : ℝ)..1, G z t
  have hmem_seg : ∀ {z : ℂ} {t : ℝ}, z ∈ ball c R → t ∈ uIcc (0 : ℝ) 1 →
      c + (t : ℝ) • (z - c) ∈ ball c R := by
    intro z t hz ht
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    have hzn : ‖z - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hz
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hzn
  have hv_fderiv : ∀ z ∈ ball c R,
      HasFDerivAt v ((-hy z) • Complex.reCLM + (hx z) • Complex.imCLM) z := by
    intro z₀ hz₀
    obtain ⟨δ, hδ, hδB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hz₀)
    have hseg_cb : ∀ z ∈ closedBall z₀ δ, ∀ t ∈ uIcc (0 : ℝ) 1,
        c + (t : ℝ) • (z - c) ∈ (fun p : ℂ × ℝ ↦ c + p.2 • (p.1 - c)) '' (closedBall z₀ δ ×ˢ Icc 0 1) := by
      intro z hz t ht
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
      exact ⟨(z, t), ⟨hz, ht⟩, rfl⟩
    let K : Set ℂ := (fun p : ℂ × ℝ ↦ c + p.2 • (p.1 - c)) '' (closedBall z₀ δ ×ˢ Icc 0 1)
    have hK_comp : IsCompact K :=
      ((isCompact_closedBall z₀ δ).prod isCompact_Icc).image (by fun_prop)
    have hK_sub : K ⊆ ball c R := by
      rintro _ ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
      exact hmem_seg (hδB hz) (by rwa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)])
    have hG'_cont : ContinuousOn (fun p : ℂ × ℝ ↦ G' p.1 p.2) (closedBall z₀ δ ×ˢ Icc 0 1) := by
      have harg : Continuous (fun p : ℂ × ℝ ↦ c + p.2 • (p.1 - c)) := by fun_prop
      have hmap : MapsTo (fun p : ℂ × ℝ ↦ c + p.2 • (p.1 - c)) (closedBall z₀ δ ×ˢ Icc 0 1) (ball c R) :=
        fun p hp ↦ hK_sub ⟨p, hp, rfl⟩
      have h1 : ContinuousOn (fun p : ℂ × ℝ ↦ hx (c + p.2 • (p.1 - c))) (closedBall z₀ δ ×ˢ Icc 0 1) :=
        hhx_sm.continuousOn.comp harg.continuousOn hmap
      have h2 : ContinuousOn (fun p : ℂ × ℝ ↦ hy (c + p.2 • (p.1 - c))) (closedBall z₀ δ ×ˢ Icc 0 1) :=
        hhy_sm.continuousOn.comp harg.continuousOn hmap
      have hfdx : ContinuousOn (fderiv ℝ hx) (ball c R) := fun w hw ↦
        ((hhx_sm.contDiffAt (isOpen_ball.mem_nhds hw)).continuousAt_fderiv (by simp)).continuousWithinAt
      have hfdy : ContinuousOn (fderiv ℝ hy) (ball c R) := fun w hw ↦
        ((hhy_sm.contDiffAt (isOpen_ball.mem_nhds hw)).continuousAt_fderiv (by simp)).continuousWithinAt
      have h3 : ContinuousOn (fun p : ℂ × ℝ ↦ fderiv ℝ hx (c + p.2 • (p.1 - c))) (closedBall z₀ δ ×ˢ Icc 0 1) :=
        hfdx.comp harg.continuousOn hmap
      have h4 : ContinuousOn (fun p : ℂ × ℝ ↦ fderiv ℝ hy (c + p.2 • (p.1 - c))) (closedBall z₀ δ ×ˢ Icc 0 1) :=
        hfdy.comp harg.continuousOn hmap
      refine (((h1.smul continuousOn_const).add
        (((Complex.continuous_im.comp (continuous_fst.sub continuous_const)).mul continuous_snd).continuousOn.smul h3)).sub
        (h2.smul continuousOn_const)).sub
        (((Complex.continuous_re.comp (continuous_fst.sub continuous_const)).mul continuous_snd).continuousOn.smul h4)
    obtain ⟨M, hM⟩ := ((isCompact_closedBall z₀ δ).prod isCompact_Icc).exists_bound_of_continuousOn hG'_cont
    have hG_fd : ∀ z ∈ ball z₀ δ, ∀ t ∈ uIcc (0 : ℝ) 1,
        HasFDerivAt (fun w ↦ G w t) (G' z t) z := by
      intro z hz t ht
      have hpt := hmem_seg (hδB (ball_subset_closedBall hz)) ht
      have ha : HasFDerivAt (fun w : ℂ ↦ c + t • (w - c)) (t • ContinuousLinearMap.id ℝ ℂ) z := by
        have h1 : HasFDerivAt (fun w : ℂ ↦ w - c) (ContinuousLinearMap.id ℝ ℂ) z :=
          (hasFDerivAt_id z).sub_const c
        have h2 : HasFDerivAt (fun w : ℂ ↦ t • (w - c)) (t • ContinuousLinearMap.id ℝ ℂ) z :=
          h1.const_smul t
        exact h2.const_add c
      have hhx_fd : HasFDerivAt hx (fderiv ℝ hx (c + t • (z - c))) (c + t • (z - c)) :=
        ((hhx_sm.contDiffAt (isOpen_ball.mem_nhds hpt)).differentiableAt (by simp)).hasFDerivAt
      have hhy_fd : HasFDerivAt hy (fderiv ℝ hy (c + t • (z - c))) (c + t • (z - c)) :=
        ((hhy_sm.contDiffAt (isOpen_ball.mem_nhds hpt)).differentiableAt (by simp)).hasFDerivAt
      have him_fd : HasFDerivAt (fun w : ℂ ↦ (w - c).im) Complex.imCLM z := by
        have h1 := Complex.imCLM.hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const c)
        rw [ContinuousLinearMap.comp_id] at h1
        exact h1
      have hre_fd : HasFDerivAt (fun w : ℂ ↦ (w - c).re) Complex.reCLM z := by
        have h1 := Complex.reCLM.hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const c)
        rw [ContinuousLinearMap.comp_id] at h1
        exact h1
      have hterm1 := him_fd.mul (hhx_fd.comp z ha)
      have hterm2 := hre_fd.mul (hhy_fd.comp z ha)
      have hsub := hterm1.sub hterm2
      have hL_eq : (G' z t) =
          (z - c).im • (fderiv ℝ hx (c + t • (z - c)) ∘SL (t • ContinuousLinearMap.id ℝ ℂ)) +
            hx (c + t • (z - c)) • Complex.imCLM -
          ((z - c).re • (fderiv ℝ hy (c + t • (z - c)) ∘SL (t • ContinuousLinearMap.id ℝ ℂ)) +
            hy (c + t • (z - c)) • Complex.reCLM) := by
        ext u
        simp only [G', sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, smul_eq_mul, map_smul, Complex.imCLM_apply,
          Complex.reCLM_apply]
        ring
      exact hL_eq.symm ▸ hsub
    have hcont_G : ∀ z ∈ ball z₀ δ, ContinuousOn (G z) (uIcc 0 1) := fun z hz ↦ by
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      have harg : Continuous (fun t : ℝ ↦ c + t • (z - c)) := by fun_prop
      have hmap : MapsTo (fun t : ℝ ↦ c + t • (z - c)) (Icc 0 1) (ball c R) :=
        fun t ht ↦ hmem_seg (hδB (ball_subset_closedBall hz))
          (by rwa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)])
      exact (continuousOn_const.mul (hhx_sm.continuousOn.comp harg.continuousOn hmap)).sub
        (continuousOn_const.mul (hhy_sm.continuousOn.comp harg.continuousOn hmap))
    have hcont_G' : ContinuousOn (G' z₀) (uIcc 0 1) := by
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      refine ContinuousOn.comp (g := fun p : ℂ × ℝ ↦ G' p.1 p.2) (f := fun t : ℝ ↦ (z₀, t))
        hG'_cont (continuousOn_const.prodMk continuousOn_id) ?_
      intro t ht
      exact ⟨mem_closedBall_self hδ.le, ht⟩
    have hdiff : HasFDerivAt v (∫ t in (0 : ℝ)..1, G' z₀ t) z₀ :=
      intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F := G) (F' := G') (a := (0 : ℝ)) (b := 1) (x₀ := z₀) (s := ball z₀ δ)
        (bound := fun _ ↦ M) (μ := volume)
        (isOpen_ball.mem_nhds (mem_ball_self hδ))
        (Filter.Eventually.mono (isOpen_ball.mem_nhds (mem_ball_self hδ)) fun z hz ↦
          ((hcont_G z hz).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
        ((hcont_G z₀ (mem_ball_self hδ)).intervalIntegrable)
        ((hcont_G'.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
        (by
          refine Eventually.of_forall fun t ht z hz ↦ ?_
          have htI : t ∈ Icc (0 : ℝ) 1 := by
            rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
            exact Ioc_subset_Icc_self ht
          exact hM (z, t) ⟨ball_subset_closedBall hz, htI⟩)
        (intervalIntegrable_const)
        (by
          refine Eventually.of_forall fun t ht z hz ↦ ?_
          have htI : t ∈ uIcc (0 : ℝ) 1 := Set.uIoc_subset_uIcc ht
          exact hG_fd z hz t htI)
    -- Evaluate the integral of `G' z₀ t` at `1` and `I` by FTC.
    have hG'_eval : ∫ t in (0 : ℝ)..1, G' z₀ t = (-hy z₀) • Complex.reCLM + (hx z₀) • Complex.imCLM := by
      have hInt : IntervalIntegrable (G' z₀) volume 0 1 := hcont_G'.intervalIntegrable
      apply ContinuousLinearMap.ext; intro u
      have happ (w : ℂ) : (∫ t in (0 : ℝ)..1, G' z₀ t) w = ∫ t in (0 : ℝ)..1, (G' z₀ t) w :=
        ((ContinuousLinearMap.apply ℝ ℝ w).intervalIntegral_comp_comm hInt).symm
      have hRe : (∫ t in (0 : ℝ)..1, G' z₀ t) 1 = -hy z₀ := by
        rw [happ 1]
        have hder : ∀ t ∈ uIcc (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ ↦ -(s * hy (c + s • (z₀ - c)))) ((G' z₀ t) 1) t := by
          intro t ht
          have hpt := hmem_seg hz₀ ht
          have harg : HasDerivAt (fun s : ℝ ↦ c + s • (z₀ - c)) (z₀ - c) t := by
            simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const (z₀ - c)).const_add c
          have hhy_d := ((hhy_sm.contDiffAt (isOpen_ball.mem_nhds hpt)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t harg
          have hmul := ((hasDerivAt_id t).mul hhy_d).neg
          have hmul' : HasDerivAt (fun s : ℝ ↦ -(s * hy (c + s • (z₀ - c))))
              (-(1 * hy (c + t • (z₀ - c)) + t * fderiv ℝ hy (c + t • (z₀ - c)) (z₀ - c))) t := hmul
          have hval : (G' z₀ t) 1 =
              -(1 * hy (c + t • (z₀ - c)) + t * fderiv ℝ hy (c + t • (z₀ - c)) (z₀ - c)) := by
            have hlap_t := hlap (c + t • (z₀ - c)) hpt
            have hmix_t := hsymm_mix (c + t • (z₀ - c)) hpt
            have hexp : z₀ - c = (z₀ - c).re • (1 : ℂ) + (z₀ - c).im • Complex.I := by
              apply Complex.ext <;> simp
            have hdy : fderiv ℝ hy (c + t • (z₀ - c)) (z₀ - c) =
                (z₀ - c).re * fderiv ℝ hy (c + t • (z₀ - c)) 1 +
                  (z₀ - c).im * fderiv ℝ hy (c + t • (z₀ - c)) Complex.I := by
              have := congrArg (fderiv ℝ hy (c + t • (z₀ - c))) hexp
              rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
              exact this
            dsimp only [G']
            simp only [sub_apply, add_apply, smul_apply, smul_eq_mul,
              Complex.imCLM_apply, Complex.reCLM_apply, Complex.one_im, Complex.one_re]
            rw [hdy]
            linear_combination (z₀ - c).im * t * hlap_t
          exact hval ▸ hmul'
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
          (((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp_continuousOn hcont_G').intervalIntegrable)]
        simp
      have hIm : (∫ t in (0 : ℝ)..1, G' z₀ t) Complex.I = hx z₀ := by
        rw [happ Complex.I]
        have hder : ∀ t ∈ uIcc (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ ↦ s * hx (c + s • (z₀ - c))) ((G' z₀ t) Complex.I) t := by
          intro t ht
          have hpt := hmem_seg hz₀ ht
          have harg : HasDerivAt (fun s : ℝ ↦ c + s • (z₀ - c)) (z₀ - c) t := by
            simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const (z₀ - c)).const_add c
          have hhx_d := ((hhx_sm.contDiffAt (isOpen_ball.mem_nhds hpt)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t harg
          have hmul := (hasDerivAt_id t).mul hhx_d
          have hmul' : HasDerivAt (fun s : ℝ ↦ s * hx (c + s • (z₀ - c)))
              (1 * hx (c + t • (z₀ - c)) + t * fderiv ℝ hx (c + t • (z₀ - c)) (z₀ - c)) t := hmul
          have hval : (G' z₀ t) Complex.I =
              1 * hx (c + t • (z₀ - c)) + t * fderiv ℝ hx (c + t • (z₀ - c)) (z₀ - c) := by
            have hlap_t := hlap (c + t • (z₀ - c)) hpt
            have hmix_t := hsymm_mix (c + t • (z₀ - c)) hpt
            have hexp : z₀ - c = (z₀ - c).re • (1 : ℂ) + (z₀ - c).im • Complex.I := by
              apply Complex.ext <;> simp
            have hdx : fderiv ℝ hx (c + t • (z₀ - c)) (z₀ - c) =
                (z₀ - c).re * fderiv ℝ hx (c + t • (z₀ - c)) 1 +
                  (z₀ - c).im * fderiv ℝ hx (c + t • (z₀ - c)) Complex.I := by
              have := congrArg (fderiv ℝ hx (c + t • (z₀ - c))) hexp
              rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
              exact this
            dsimp only [G']
            simp only [sub_apply, add_apply, smul_apply, smul_eq_mul,
              Complex.imCLM_apply, Complex.reCLM_apply, Complex.I_im, Complex.I_re]
            rw [hdx]
            linear_combination -(z₀ - c).re * t * hlap_t
          exact hval ▸ hmul'
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
          (((ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp_continuousOn hcont_G').intervalIntegrable)]
        simp
      have hu : u = u.re • (1 : ℂ) + u.im • Complex.I := by apply Complex.ext <;> simp
      conv_lhs => rw [hu]
      conv_rhs => rw [hu]
      simp only [map_add, map_smul, smul_eq_mul, hRe, hIm, add_apply, smul_apply,
        Complex.reCLM_apply, Complex.imCLM_apply, Complex.one_re, Complex.one_im,
        Complex.I_re, Complex.I_im]
      ring
    exact hG'_eval ▸ hdiff
  have hf_diff : DifferentiableOn ℂ (fun z ↦ (h z : ℂ) + Complex.I * (v z : ℂ)) (ball c R) := by
    intro z hz
    have hh_fd := ((hh.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have hv_fd := hv_fderiv z hz
    have hd : HasDerivAt (fun w : ℂ ↦ (h w : ℂ) + Complex.I * (v w : ℂ))
        ((hx z : ℂ) - Complex.I * (hy z : ℂ)) z := by
      have h1 : HasFDerivAt (fun w : ℂ ↦ (h w : ℂ) + Complex.I * (v w : ℂ))
          (Complex.ofRealCLM.comp (fderiv ℝ h z) +
            Complex.I • (Complex.ofRealCLM.comp ((-hy z) • Complex.reCLM + (hx z) • Complex.imCLM))) z :=
        (Complex.ofRealCLM.hasFDerivAt.comp z hh_fd).add
          ((Complex.ofRealCLM.hasFDerivAt.comp z hv_fd).const_mul Complex.I)
      have hlin : ∀ u : ℂ,
          (Complex.ofRealCLM.comp (fderiv ℝ h z) +
            Complex.I • (Complex.ofRealCLM.comp ((-hy z) • Complex.reCLM + (hx z) • Complex.imCLM))) u =
          u * ((hx z : ℂ) - Complex.I * (hy z : ℂ)) := by
        intro u
        have hu : u = u.re • (1 : ℂ) + u.im • Complex.I := by apply Complex.ext <;> simp
        have hdu : fderiv ℝ h z u = u.re * hx z + u.im * hy z := by
          have := congrArg (fderiv ℝ h z) hu
          simpa only [hx, hy, map_add, map_smul, smul_eq_mul] using this
        apply Complex.ext <;> simp [hdu, Complex.ofRealCLM_apply]; ring
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      exact (hasFDerivAt_iff_isLittleO_nhds_zero.mp h1).congr_left fun u ↦ by
        simp only [hlin u, smul_eq_mul]
    exact hd.differentiableAt.differentiableWithinAt
  have hv_sm : ContDiffOn ℝ ∞ v (ball c R) := by
    have hf_an : AnalyticOnNhd ℂ (fun z ↦ (h z : ℂ) + Complex.I * (v z : ℂ)) (ball c R) :=
      (Complex.analyticOnNhd_iff_differentiableOn isOpen_ball).mpr hf_diff
    have hf_sm : ContDiffOn ℝ ∞ (fun z ↦ (h z : ℂ) + Complex.I * (v z : ℂ)) (ball c R) :=
      fun z hz ↦ (hf_an z hz).contDiffAt.restrict_scalars ℝ |>.contDiffWithinAt
    refine (Complex.imCLM.contDiff.comp_contDiffOn hf_sm).congr fun z _ ↦ ?_
    simp [Complex.imCLM_apply]
  refine ⟨v, ?_, hv_sm, hf_diff⟩
  simp [v, G]

end HarmonicConjugate

section IsothermalCoordinates

/-- Helper: a `C¹` map `g : ℂ → ℂ` vanishing outside `closedBall 0 1` with `‖g z‖ ≤ M` and
`‖fderiv ℝ g z‖ ≤ L` lies in `HolderSpace (1 / 2) ℂ ℂ` with norm `≤ M + √(2 * M * L)`. -/
private noncomputable def holderSpaceHalfOfC1
    {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) {M L : ℝ} (hM0 : 0 ≤ M) (hL0 : 0 ≤ L)
    (hM : ∀ z, ‖g z‖ ≤ M) (hL : ∀ z, ‖fderiv ℝ g z‖ ≤ L) :
    TauCeti.HolderSpace (1 / 2 : ℝ≥0) ℂ ℂ :=
  let bcf : BoundedContinuousFunction ℂ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup g hg.continuous M hM
  let K : ℝ≥0 := Real.toNNReal (Real.sqrt (2 * M * L))
  have hH : HolderWith K (1 / 2 : ℝ≥0) g := by
    intro z₁ z₂
    have hlip : ‖g z₁ - g z₂‖ ≤ L * ‖z₁ - z₂‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ hg.differentiable one_ne_zero z) (fun z _ ↦ hL z) (mem_univ _) (mem_univ _)
    have hbd : ‖g z₁ - g z₂‖ ≤ 2 * M :=
      (norm_sub_le _ _).trans (by linarith [hM z₁, hM z₂])
    have hsq : ‖g z₁ - g z₂‖ ^ 2 ≤ (2 * M * L) * ‖z₁ - z₂‖ := by
      have h1 : ‖g z₁ - g z₂‖ * ‖g z₁ - g z₂‖ ≤ (2 * M) * (L * ‖z₁ - z₂‖) :=
        mul_le_mul hbd hlip (norm_nonneg _) (by linarith)
      linarith [sq (‖g z₁ - g z₂‖)]
    have hsqrt : ‖g z₁ - g z₂‖ ≤ Real.sqrt (2 * M * L) * ‖z₁ - z₂‖ ^ (1 / 2 : ℝ) := by
      have hr : Real.sqrt ((2 * M * L) * ‖z₁ - z₂‖) =
          Real.sqrt (2 * M * L) * ‖z₁ - z₂‖ ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_mul (by positivity), ← Real.sqrt_eq_rpow]
      rw [← hr]
      exact Real.le_sqrt_of_sq_le hsq
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
    have hcast : ((1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) := by norm_num
    rw [hcast]
    calc ENNReal.ofReal ‖g z₁ - g z₂‖
        ≤ ENNReal.ofReal (Real.sqrt (2 * M * L) * ‖z₁ - z₂‖ ^ (1 / 2 : ℝ)) :=
          ENNReal.ofReal_le_ofReal hsqrt
      _ = ENNReal.ofReal (Real.sqrt (2 * M * L)) * ENNReal.ofReal (‖z₁ - z₂‖ ^ (1 / 2 : ℝ)) :=
          ENNReal.ofReal_mul (Real.sqrt_nonneg _)
      _ = (K : ℝ≥0∞) * ENNReal.ofReal ‖z₁ - z₂‖ ^ (1 / 2 : ℝ) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
          rfl
  TauCeti.HolderSpace.ofBoundedContinuousFunction bcf ⟨K, hH⟩

private theorem norm_holderSpaceHalfOfC1_le
    {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) {M L : ℝ} (hM0 : 0 ≤ M) (hL0 : 0 ≤ L)
    (hM : ∀ z, ‖g z‖ ≤ M) (hL : ∀ z, ‖fderiv ℝ g z‖ ≤ L) :
    ‖holderSpaceHalfOfC1 hg hM0 hL0 hM hL‖ ≤ M + Real.sqrt (2 * M * L) := by
  let K : ℝ≥0 := Real.toNNReal (Real.sqrt (2 * M * L))
  have hcoe : ∀ z : ℂ, holderSpaceHalfOfC1 hg hM0 hL0 hM hL z = g z := fun z ↦ by
    unfold holderSpaceHalfOfC1
    exact TauCeti.HolderSpace.ofBoundedContinuousFunction_apply _ _ z
  have hH : HolderWith K (1 / 2 : ℝ≥0) (holderSpaceHalfOfC1 hg hM0 hL0 hM hL) := by
    intro z₁ z₂
    have hlip : ‖g z₁ - g z₂‖ ≤ L * ‖z₁ - z₂‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ hg.differentiable one_ne_zero z) (fun z _ ↦ hL z) (mem_univ _) (mem_univ _)
    have hbd : ‖g z₁ - g z₂‖ ≤ 2 * M :=
      (norm_sub_le _ _).trans (by linarith [hM z₁, hM z₂])
    have hsq : ‖g z₁ - g z₂‖ ^ 2 ≤ (2 * M * L) * ‖z₁ - z₂‖ := by
      have h1 : ‖g z₁ - g z₂‖ * ‖g z₁ - g z₂‖ ≤ (2 * M) * (L * ‖z₁ - z₂‖) :=
        mul_le_mul hbd hlip (norm_nonneg _) (by linarith)
      linarith [sq (‖g z₁ - g z₂‖)]
    have hsqrt : ‖g z₁ - g z₂‖ ≤ Real.sqrt (2 * M * L) * ‖z₁ - z₂‖ ^ (1 / 2 : ℝ) := by
      have hr : Real.sqrt ((2 * M * L) * ‖z₁ - z₂‖) =
          Real.sqrt (2 * M * L) * ‖z₁ - z₂‖ ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_mul (by positivity), ← Real.sqrt_eq_rpow]
      rw [← hr]
      exact Real.le_sqrt_of_sq_le hsq
    rw [hcoe z₁, hcoe z₂, edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
    have hcast : ((1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) := by norm_num
    rw [hcast]
    calc ENNReal.ofReal ‖g z₁ - g z₂‖
        ≤ ENNReal.ofReal (Real.sqrt (2 * M * L) * ‖z₁ - z₂‖ ^ (1 / 2 : ℝ)) :=
          ENNReal.ofReal_le_ofReal hsqrt
      _ = ENNReal.ofReal (Real.sqrt (2 * M * L)) * ENNReal.ofReal (‖z₁ - z₂‖ ^ (1 / 2 : ℝ)) :=
          ENNReal.ofReal_mul (Real.sqrt_nonneg _)
      _ = (K : ℝ≥0∞) * ENNReal.ofReal ‖z₁ - z₂‖ ^ (1 / 2 : ℝ) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
          rfl
  have hle := TauCeti.HolderSpace.norm_le_of_norm_le_of_holderWith hM0
    (fun z ↦ by rw [hcoe z]; exact hM z) hH
  rwa [show (K : ℝ) = Real.sqrt (2 * M * L) from Real.coe_toNNReal _ (Real.sqrt_nonneg _)] at hle

/-- Explicit 2×2 almost complex structure on `ℂ` induced by a positive-definite symmetric metric
`G = [[E, F], [F, K]]` with `D = √(E * K - F²) > 0`, oriented positively for
`stdComplexSymplecticForm`. -/
private noncomputable def metricACS (E F K : ℝ) (_hE : 0 < E) (hdet : 0 < E * K - F ^ 2) :
    TauCeti.AlmostComplexStructure ℂ where
  toLinearMap :=
    let D := Real.sqrt (E * K - F ^ 2)
    { toFun := fun z ↦ ⟨(-F * z.re - K * z.im) / D, (E * z.re + F * z.im) / D⟩
      map_add' := fun z w ↦ by apply Complex.ext <;> simp <;> ring
      map_smul' := fun r z ↦ by apply Complex.ext <;> simp <;> ring }
  square_neg := by
    have hD : 0 < Real.sqrt (E * K - F ^ 2) := Real.sqrt_pos.mpr hdet
    have hD2 : Real.sqrt (E * K - F ^ 2) ^ 2 = E * K - F ^ 2 := Real.sq_sqrt hdet.le
    ext z
    apply Complex.ext
    · simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply,
        LinearMap.coe_mk, AddHom.coe_mk, Complex.neg_re]
      field_simp [hD.ne']
      rw [show Real.sqrt (K * E - F ^ 2) ^ 2 = K * E - F ^ 2 from Real.sq_sqrt (by linarith)]
      rw [div_eq_iff (by linarith)]
      ring
    · simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply,
        LinearMap.coe_mk, AddHom.coe_mk, Complex.neg_im]
      field_simp [hD.ne']
      rw [hD2]
      ring

private theorem metricACS_tames (E F K : ℝ) (hE : 0 < E) (hdet : 0 < E * K - F ^ 2) :
    TauCeti.stdComplexSymplecticForm.Tames (metricACS E F K hE hdet) := by
  intro z hz
  have hD : 0 < Real.sqrt (E * K - F ^ 2) := Real.sqrt_pos.mpr hdet
  rw [TauCeti.stdComplexSymplecticForm_apply]
  change 0 < z.re * ((E * z.re + F * z.im) / Real.sqrt (E * K - F ^ 2)) -
      z.im * ((-F * z.re - K * z.im) / Real.sqrt (E * K - F ^ 2))
  have hnum : z.re * (E * z.re + F * z.im) - z.im * (-F * z.re - K * z.im) =
      E * (z.re + F / E * z.im) ^ 2 + (E * K - F ^ 2) / E * z.im ^ 2 := by
    field_simp [hE.ne']; ring
  have heq : z.re * ((E * z.re + F * z.im) / Real.sqrt (E * K - F ^ 2)) -
      z.im * ((-F * z.re - K * z.im) / Real.sqrt (E * K - F ^ 2)) =
      (z.re * (E * z.re + F * z.im) - z.im * (-F * z.re - K * z.im)) /
        Real.sqrt (E * K - F ^ 2) := by ring
  rw [heq, hnum]
  refine div_pos ?_ hD
  by_cases him : z.im = 0
  · have hre : z.re ≠ 0 := fun h0 ↦ hz (Complex.ext h0 him)
    rw [him]; simp; positivity
  · have h1 : 0 ≤ E * (z.re + F / E * z.im) ^ 2 := by positivity
    have h2 : 0 < (E * K - F ^ 2) / E * z.im ^ 2 := by positivity
    linarith

private theorem metricACS_std :
    metricACS 1 0 1 one_pos (by norm_num) = TauCeti.AlmostComplexStructure.ofComplexModule ℂ := by
  ext z
  apply Complex.ext <;> simp [metricACS, TauCeti.AlmostComplexStructure.ofComplexModule_apply]

/-- Explicit closed-form Beltrami coefficient `μ(E, F, K)` of `metricACS E F K`.
Algebraically, `μ = (E - K + 2 i F) / (E + K + 2 √(E K - F²))`, which is manifestly smooth! -/
private noncomputable def metricBeltramiCoeff (E F K : ℝ) : ℂ :=
  ((E - K : ℝ) + (2 * F : ℝ) * Complex.I) /
    ((E + K + 2 * Real.sqrt (E * K - F ^ 2) : ℝ) : ℂ)

private theorem coefficientEquiv_metricACS (E F K : ℝ) (hE : 0 < E) (hdet : 0 < E * K - F ^ 2) :
    (TauCeti.Beltrami.coefficientEquiv ⟨metricACS E F K hE hdet, metricACS_tames E F K hE hdet⟩).val =
      metricBeltramiCoeff E F K := by
  let J := metricACS E F K hE hdet
  have hJ := metricACS_tames E F K hE hdet
  let μ := (TauCeti.Beltrami.coefficientEquiv ⟨J, hJ⟩).val
  have hlin := TauCeti.Beltrami.linearMap_intertwines J hJ 1
  simp only [TauCeti.Beltrami.linearMap_apply, map_one] at hlin
  set D := Real.sqrt (E * K - F ^ 2)
  have hD : 0 < D := Real.sqrt_pos.mpr hdet
  have hD2 : D ^ 2 = E * K - F ^ 2 := Real.sq_sqrt hdet.le
  have hJ1 : J 1 = ⟨-F / D, E / D⟩ := by apply Complex.ext <;> simp [J, metricACS, D]
  rw [hJ1] at hlin
  have hden_pos : 0 < E + K + 2 * D := by
    have hK : 0 < K := by nlinarith
    linarith
  have hcoeff : ((⟨-F / D, E / D⟩ : ℂ) - Complex.I) =
      μ * (Complex.I - conj (⟨-F / D, E / D⟩ : ℂ)) := by
    linear_combination hlin
  have hne : (Complex.I - conj (⟨-F / D, E / D⟩ : ℂ)) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp at him
    have : E / D + 1 = 0 := by linarith
    have : 0 < E / D := div_pos hE hD
    linarith
  have hμ_eq : μ = ((⟨-F / D, E / D⟩ : ℂ) - Complex.I) / (Complex.I - conj (⟨-F / D, E / D⟩ : ℂ)) :=
    eq_div_of_mul_eq hne hcoeff.symm
  change μ = metricBeltramiCoeff E F K
  rw [hμ_eq, metricBeltramiCoeff]
  have hden_c : ((E + K + 2 * D : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
  rw [div_eq_div_iff hne hden_c]
  apply Complex.ext <;> simp <;> field_simp [hD.ne'] <;> nlinarith [hD2]

/-- Smoothness of `metricBeltramiCoeff (E z) (F z) (K z)` wherever `E > 0` and `E K - F² > 0`. -/
private theorem contDiffAt_metricBeltramiCoeff {E F K : ℂ → ℝ} {z₀ : ℂ}
    (hE_sm : ContDiffAt ℝ ∞ E z₀) (hF_sm : ContDiffAt ℝ ∞ F z₀) (hK_sm : ContDiffAt ℝ ∞ K z₀)
    (hE : 0 < E z₀) (hdet : 0 < E z₀ * K z₀ - F z₀ ^ 2) :
    ContDiffAt ℝ ∞ (fun z ↦ metricBeltramiCoeff (E z) (F z) (K z)) z₀ := by
  have hD_sm : ContDiffAt ℝ ∞ (fun z ↦ Real.sqrt (E z * K z - F z ^ 2)) z₀ :=
    (Real.contDiffAt_sqrt hdet.ne').comp z₀ ((hE_sm.mul hK_sm).sub (hF_sm.pow 2))
  have hnum_sm : ContDiffAt ℝ ∞ (fun z ↦ ((E z - K z : ℝ) : ℂ) + ((2 * F z : ℝ) : ℂ) * Complex.I) z₀ :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp z₀ (hE_sm.sub hK_sm)).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp z₀ (contDiffAt_const.mul hF_sm)).mul contDiffAt_const)
  have hden_r_pos : 0 < E z₀ + K z₀ + 2 * Real.sqrt (E z₀ * K z₀ - F z₀ ^ 2) := by
    have hK : 0 < K z₀ := by nlinarith
    have hD : 0 < Real.sqrt (E z₀ * K z₀ - F z₀ ^ 2) := Real.sqrt_pos.mpr hdet
    linarith
  have hden_sm : ContDiffAt ℝ ∞
      (fun z ↦ ((E z + K z + 2 * Real.sqrt (E z * K z - F z ^ 2) : ℝ) : ℂ)) z₀ :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z₀ ((hE_sm.add hK_sm).add (contDiffAt_const.mul hD_sm))
  have hinv_sm : ContDiffAt ℝ ∞
      (fun z ↦ (((E z + K z + 2 * Real.sqrt (E z * K z - F z ^ 2) : ℝ) : ℂ))⁻¹) z₀ :=
    ((contDiffAt_inv (𝕜 := ℂ) (Complex.ofReal_ne_zero.mpr hden_r_pos.ne')).restrict_scalars ℝ).comp
      z₀ hden_sm
  simpa only [metricBeltramiCoeff, div_eq_mul_inv] using hnum_sm.mul hinv_sm

/-- For a `C¹` function `φ : E2 → E2` satisfying the metric Cauchy-Riemann equation
`dφ₂ = dφ₁ ∘ J` and `dφ₁ = -dφ₂ ∘ J` for `G = [[E, F], [F, K]]`, both components are weak
solutions of `-div(a ∇u) = 0` where `a = D⁻¹ [[K, -F], [-F, E]]`. -/
private theorem weak_div_harmonic_of_beltrami
    {E F K : E2 → ℝ} {B : Opens E2}
    (_hE_sm : ContDiffOn ℝ ∞ E B) (_hF_sm : ContDiffOn ℝ ∞ F B) (_hK_sm : ContDiffOn ℝ ∞ K B)
    (_hE : ∀ y ∈ (B : Set E2), 0 < E y) (_hdet : ∀ y ∈ (B : Set E2), 0 < E y * K y - F y ^ 2)
    {φ₁ φ₂ : E2 → ℝ} (hφ₁ : ContDiffOn ℝ 1 φ₁ B) (hφ₂ : ContDiffOn ℝ 1 φ₂ B)
    (hCR : ∀ y ∈ (B : Set E2),
      let D := Real.sqrt (E y * K y - F y ^ 2)
      let a : Matrix (Fin 2) (Fin 2) ℝ :=
        D⁻¹ • ![![K y, -F y], ![-F y, E y]]
      (a *ᵥ (∇ φ₂ y).ofLp) 0 = -(∇ φ₁ y).ofLp 1 ∧
      (a *ᵥ (∇ φ₂ y).ofLp) 1 = (∇ φ₁ y).ofLp 0 ∧
      (a *ᵥ (∇ φ₁ y).ofLp) 0 = (∇ φ₂ y).ofLp 1 ∧
      (a *ᵥ (∇ φ₁ y).ofLp) 1 = -(∇ φ₂ y).ofLp 0)
    (isFirst : Bool) (ψ : 𝓓(B, ℝ)) :
    let a : E2 → Matrix (Fin 2) (Fin 2) ℝ := fun y ↦
      (Real.sqrt (E y * K y - F y ^ 2))⁻¹ • ![![K y, -F y], ![-F y, E y]]
    ∫ y in (B : Set E2),
      (∇ (if isFirst then φ₁ else φ₂) y).ofLp ⬝ᵥ (a y *ᵥ (∇ (ψ : E2 → ℝ) y).ofLp) ∂volume = 0 := by
  intro a
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hpair (y : E2) :
      (∇ (if isFirst then φ₁ else φ₂) y).ofLp ⬝ᵥ (a y *ᵥ (∇ (ψ : E2 → ℝ) y).ofLp) =
      (a y *ᵥ (∇ (if isFirst then φ₁ else φ₂) y).ofLp) ⬝ᵥ (∇ (ψ : E2 → ℝ) y).ofLp := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, a]
    ring
  have hgrad_coord (f : E2 → ℝ) (y : E2) (i : Fin 2) :
      (∇ f y).ofLp i = fderiv ℝ f y (b i) := by
    have : ⟪∇ f y, b i⟫ = fderiv ℝ f y (b i) := by
      rw [gradient, ← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    have h2 : ⟪∇ f y, b i⟫ = (∇ f y).ofLp i := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
    exact h2.symm.trans this
  -- Suffices to show: for any `C¹` function `g` on `B` and `ψ ∈ 𝓓(B, ℝ)`,
  -- `∫ (∂_x g ∂_y ψ - ∂_y g ∂_x ψ) = 0`.
  have hskew (g : E2 → ℝ) (hg : ContDiffOn ℝ 1 g B) :
      ∫ y : E2, (fderiv ℝ g y (b 0) * fderiv ℝ (ψ : E2 → ℝ) y (b 1) -
        fderiv ℝ g y (b 1) * fderiv ℝ (ψ : E2 → ℝ) y (b 0)) ∂volume = 0 := by
    have hts : tsupport (ψ : E2 → ℝ) ⊆ (B : Set E2) := ψ.tsupport_subset
    have hcs_ψ : HasCompactSupport (ψ : E2 → ℝ) := ψ.hasCompactSupport
    have hcs_dψ (i : Fin 2) : HasCompactSupport (fun y ↦ fderiv ℝ (ψ : E2 → ℝ) y (b i)) := by
      refine hcs_ψ.of_isClosed_subset isClosed_closure (closure_minimal (fun y hy ↦ ?_) (isClosed_tsupport _))
      by_contra hnt
      have hev : (ψ : E2 → ℝ) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
        Filter.Eventually.mono ((isClosed_tsupport _).isOpen_compl.mem_nhds hnt) fun q hq ↦
          image_eq_zero_of_notMem_tsupport hq
      rw [Function.mem_support, hev.fderiv_eq, fderiv_const_apply] at hy; exact hy rfl
    have hcs_dψ_sub (i : Fin 2) : tsupport (fun y ↦ fderiv ℝ (ψ : E2 → ℝ) y (b i)) ⊆ (B : Set E2) :=
      (closure_minimal (fun y hy ↦ by
        by_contra hnt
        have hev : (ψ : E2 → ℝ) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
          Filter.Eventually.mono ((isClosed_tsupport _).isOpen_compl.mem_nhds hnt) fun q hq ↦
            image_eq_zero_of_notMem_tsupport hq
        rw [Function.mem_support, hev.fderiv_eq, fderiv_const_apply] at hy; exact hy rfl)
        (isClosed_tsupport _)).trans hts
    have hψ_d_sm (j : Fin 2) : ContDiff ℝ 1 (fun y : E2 ↦ fderiv ℝ (ψ : E2 → ℝ) y (b j)) :=
      (ContinuousLinearMap.apply ℝ ℝ (b j)).contDiff.comp
        ((ψ.contDiff.of_le (by simp : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).fderiv_right (by norm_num))
    have hprod_sm (i j : Fin 2) : ContDiff ℝ 1 (fun y : E2 ↦ g y * fderiv ℝ (ψ : E2 → ℝ) y (b j)) := by
      rw [contDiff_iff_contDiffAt]; intro y
      by_cases hy : y ∈ (B : Set E2)
      · exact (hg.contDiffAt (B.isOpen.mem_nhds hy)).mul (hψ_d_sm j).contDiffAt
      · have hnot : y ∉ tsupport (fun w ↦ fderiv ℝ (ψ : E2 → ℝ) w (b j)) := fun hm ↦ hy (hcs_dψ_sub j hm)
        have hev : (fun w ↦ g w * fderiv ℝ (ψ : E2 → ℝ) w (b j)) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
          Filter.Eventually.mono ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot) fun q hq ↦ by
            simp [image_eq_zero_of_notMem_tsupport hq]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have h0 := integral_fderiv_e2_eq_zero_of_hasCompactSupport (hprod_sm 0 1) (hcs_dψ 1).mul_left 0
    have h1 := integral_fderiv_e2_eq_zero_of_hasCompactSupport (hprod_sm 1 0) (hcs_dψ 0).mul_left 1
    have hψ_mix (y : E2) :
        fderiv ℝ (fun w ↦ fderiv ℝ (ψ : E2 → ℝ) w (b 1)) y (b 0) =
        fderiv ℝ (fun w ↦ fderiv ℝ (ψ : E2 → ℝ) w (b 0)) y (b 1) := by
      have hc2 : ContDiffAt ℝ 2 (ψ : E2 → ℝ) y := ψ.contDiff.contDiffAt.of_le (by simp)
      have hsym := hc2.isSymmSndFDerivAt (by simp) (b 0) (b 1)
      have hd_fd : DifferentiableAt ℝ (fderiv ℝ (ψ : E2 → ℝ)) y :=
        (hc2.fderiv_right (by norm_num)).differentiableAt one_ne_zero
      have hf10 := ((ContinuousLinearMap.apply ℝ ℝ (b 1)).hasFDerivAt.comp y hd_fd.hasFDerivAt).fderiv
      have hf01 := ((ContinuousLinearMap.apply ℝ ℝ (b 0)).hasFDerivAt.comp y hd_fd.hasFDerivAt).fderiv
      have e1 : fderiv ℝ (fun w ↦ fderiv ℝ (ψ : E2 → ℝ) w (b 1)) y (b 0) =
          fderiv ℝ (fderiv ℝ (ψ : E2 → ℝ)) y (b 0) (b 1) :=
        (congrArg (fun L : E2 →L[ℝ] ℝ ↦ L (b 0)) hf10).trans (by
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply])
      have e2 : fderiv ℝ (fun w ↦ fderiv ℝ (ψ : E2 → ℝ) w (b 0)) y (b 1) =
          fderiv ℝ (fderiv ℝ (ψ : E2 → ℝ)) y (b 1) (b 0) :=
        (congrArg (fun L : E2 →L[ℝ] ℝ ↦ L (b 1)) hf01).trans (by
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply])
      rw [e1, e2, hsym]
    have hdiff_eq : ∀ y : E2,
        fderiv ℝ (fun w ↦ g w * fderiv ℝ (ψ : E2 → ℝ) w (b 1)) y (b 0) -
          fderiv ℝ (fun w ↦ g w * fderiv ℝ (ψ : E2 → ℝ) w (b 0)) y (b 1) =
        fderiv ℝ g y (b 0) * fderiv ℝ (ψ : E2 → ℝ) y (b 1) -
          fderiv ℝ g y (b 1) * fderiv ℝ (ψ : E2 → ℝ) y (b 0) := by
      intro y
      by_cases hy : y ∈ (B : Set E2)
      · have hg_d := ((hg.contDiffAt (B.isOpen.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt
        have hψ1_d := ((hψ_d_sm 1).differentiable one_ne_zero y).hasFDerivAt
        have hψ0_d := ((hψ_d_sm 0).differentiable one_ne_zero y).hasFDerivAt
        have hp0 := congrArg (fun L : E2 →L[ℝ] ℝ ↦ L (b 0)) (hg_d.mul hψ1_d).fderiv
        have hp1 := congrArg (fun L : E2 →L[ℝ] ℝ ↦ L (b 1)) (hg_d.mul hψ0_d).fderiv
        change fderiv ℝ (fun w ↦ g w * fderiv ℝ (ψ : E2 → ℝ) w (b 1)) y (b 0) = _ at hp0
        change fderiv ℝ (fun w ↦ g w * fderiv ℝ (ψ : E2 → ℝ) w (b 0)) y (b 1) = _ at hp1
        simp only [add_apply, smul_apply, smul_eq_mul] at hp0 hp1
        rw [hp0, hp1, hψ_mix y]; ring
      · have hn1 : y ∉ tsupport (fun w ↦ fderiv ℝ (ψ : E2 → ℝ) w (b 1)) := fun hm ↦ hy (hcs_dψ_sub 1 hm)
        have hn0 : y ∉ tsupport (fun w ↦ fderiv ℝ (ψ : E2 → ℝ) w (b 0)) := fun hm ↦ hy (hcs_dψ_sub 0 hm)
        have he1 : (fun w ↦ g w * fderiv ℝ (ψ : E2 → ℝ) w (b 1)) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
          Filter.Eventually.mono ((isClosed_tsupport _).isOpen_compl.mem_nhds hn1) fun q hq ↦ by
            simp [image_eq_zero_of_notMem_tsupport hq]
        have he0 : (fun w ↦ g w * fderiv ℝ (ψ : E2 → ℝ) w (b 0)) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
          Filter.Eventually.mono ((isClosed_tsupport _).isOpen_compl.mem_nhds hn0) fun q hq ↦ by
            simp [image_eq_zero_of_notMem_tsupport hq]
        rw [he1.fderiv_eq, he0.fderiv_eq,
          image_eq_zero_of_notMem_tsupport hn1, image_eq_zero_of_notMem_tsupport hn0]
        simp
    have hint0 : Integrable (fun y ↦ fderiv ℝ (fun w ↦ g w * fderiv ℝ (ψ : E2 → ℝ) w (b 1)) y (b 0)) volume :=
      (((hprod_sm 0 1).continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
        ((hcs_dψ 1).mul_left.of_isClosed_subset isClosed_closure (closure_minimal (fun y hy ↦ by
          by_contra hnt
          have hev : (fun w ↦ g w * fderiv ℝ (ψ : E2 → ℝ) w (b 1)) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
            Filter.Eventually.mono ((isClosed_tsupport _).isOpen_compl.mem_nhds hnt) fun q hq ↦
              image_eq_zero_of_notMem_tsupport (f := fun w ↦ g w * fderiv ℝ (ψ : E2 → ℝ) w (b 1)) hq
          rw [Function.mem_support, hev.fderiv_eq, fderiv_const_apply] at hy; exact hy rfl) (isClosed_tsupport _)))
    have hint1 : Integrable (fun y ↦ fderiv ℝ (fun w ↦ g w * fderiv ℝ (ψ : E2 → ℝ) w (b 0)) y (b 1)) volume :=
      (((hprod_sm 1 0).continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
        ((hcs_dψ 0).mul_left.of_isClosed_subset isClosed_closure (closure_minimal (fun y hy ↦ by
          by_contra hnt
          have hev : (fun w ↦ g w * fderiv ℝ (ψ : E2 → ℝ) w (b 0)) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
            Filter.Eventually.mono ((isClosed_tsupport _).isOpen_compl.mem_nhds hnt) fun q hq ↦
              image_eq_zero_of_notMem_tsupport (f := fun w ↦ g w * fderiv ℝ (ψ : E2 → ℝ) w (b 0)) hq
          rw [Function.mem_support, hev.fderiv_eq, fderiv_const_apply] at hy; exact hy rfl) (isClosed_tsupport _)))
    rw [show (∫ y : E2, (fderiv ℝ g y (b 0) * fderiv ℝ (ψ : E2 → ℝ) y (b 1) -
        fderiv ℝ g y (b 1) * fderiv ℝ (ψ : E2 → ℝ) y (b 0)) ∂volume) =
      ∫ y : E2, (fderiv ℝ (fun w ↦ g w * fderiv ℝ (ψ : E2 → ℝ) w (b 1)) y (b 0) -
        fderiv ℝ (fun w ↦ g w * fderiv ℝ (ψ : E2 → ℝ) w (b 0)) y (b 1)) ∂volume from
        integral_congr_ae (Eventually.of_forall fun y ↦ (hdiff_eq y).symm),
      integral_sub hint0 hint1, h0, h1, sub_self]
  have hsupp_B (g : E2 → ℝ) :
      ∫ y in (B : Set E2), (fderiv ℝ g y (b 0) * fderiv ℝ (ψ : E2 → ℝ) y (b 1) -
        fderiv ℝ g y (b 1) * fderiv ℝ (ψ : E2 → ℝ) y (b 0)) ∂volume =
      ∫ y : E2, (fderiv ℝ g y (b 0) * fderiv ℝ (ψ : E2 → ℝ) y (b 1) -
        fderiv ℝ g y (b 1) * fderiv ℝ (ψ : E2 → ℝ) y (b 0)) ∂volume := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
    have hnt : y ∉ tsupport (ψ : E2 → ℝ) := fun hm ↦ hy (ψ.tsupport_subset hm)
    have hev : (ψ : E2 → ℝ) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
      Filter.Eventually.mono ((isClosed_tsupport _).isOpen_compl.mem_nhds hnt) fun q hq ↦
        image_eq_zero_of_notMem_tsupport hq
    rw [hev.fderiv_eq, fderiv_const_apply]; simp
  rw [setIntegral_congr_fun B.isOpen.measurableSet fun y _ ↦ hpair y]
  cases isFirst
  · -- `φ₂`: `a ∇φ₂ = (-∂_y φ₁, ∂_x φ₁)`, so `⟨a ∇φ₂, ∇ψ⟩ = ∂_x φ₁ ∂_y ψ - ∂_y φ₁ ∂_x ψ`.
    have heq : ∫ y in (B : Set E2),
        (a y *ᵥ (∇ (if false = true then φ₁ else φ₂) y).ofLp) ⬝ᵥ (∇ (ψ : E2 → ℝ) y).ofLp ∂volume =
        ∫ y in (B : Set E2), (fderiv ℝ φ₁ y (b 0) * fderiv ℝ (ψ : E2 → ℝ) y (b 1) -
          fderiv ℝ φ₁ y (b 1) * fderiv ℝ (ψ : E2 → ℝ) y (b 0)) ∂volume := by
      refine setIntegral_congr_fun B.isOpen.measurableSet fun y hy ↦ ?_
      simp only [Bool.false_eq_true, ite_false, dotProduct, Fin.sum_univ_two,
        hgrad_coord (ψ : E2 → ℝ) y]
      have hc := hCR y hy
      rw [hc.1, hc.2.1, hgrad_coord φ₁ y 0, hgrad_coord φ₁ y 1]
      ring
    exact heq.trans ((hsupp_B φ₁).trans (hskew φ₁ hφ₁))
  · -- `φ₁`: `a ∇φ₁ = (∂_y φ₂, -∂_x φ₂)`, so `⟨a ∇φ₁, ∇ψ⟩ = -(∂_x φ₂ ∂_y ψ - ∂_y φ₂ ∂_x ψ)`.
    have heq : ∫ y in (B : Set E2),
        (a y *ᵥ (∇ (if true = true then φ₁ else φ₂) y).ofLp) ⬝ᵥ (∇ (ψ : E2 → ℝ) y).ofLp ∂volume =
        -∫ y in (B : Set E2), (fderiv ℝ φ₂ y (b 0) * fderiv ℝ (ψ : E2 → ℝ) y (b 1) -
          fderiv ℝ φ₂ y (b 1) * fderiv ℝ (ψ : E2 → ℝ) y (b 0)) ∂volume := by
      rw [← integral_neg]
      refine setIntegral_congr_fun B.isOpen.measurableSet fun y hy ↦ ?_
      simp only [ite_true, dotProduct, Fin.sum_univ_two,
        hgrad_coord (ψ : E2 → ℝ) y]
      have hc := hCR y hy
      rw [hc.2.2.1, hc.2.2.2, hgrad_coord φ₂ y 0, hgrad_coord φ₂ y 1]
      ring
    rw [heq, hsupp_B φ₂, hskew φ₂ hφ₂, neg_zero]

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace Plane M] [IsManifold IP ∞ M]
  {C : CollaredRegion M}

/-- Uniform ellipticity on `ball 0 (1 / 8)` of the normalized adjugate matrix of a positive
definite continuous metric `[[E, F], [F, K]]` on `closedBall 0 (1 / 8)`. -/
private theorem uniformlyEllipticOn_adjugate
    {Efn Ffn Kfn : E2 → ℝ}
    {a : E2 → Matrix (Fin 2) (Fin 2) ℝ}
    (ha_eq : ∀ y, a y = (Real.sqrt (Efn y * Kfn y - Ffn y ^ 2))⁻¹ • ![![Kfn y, -Ffn y], ![-Ffn y, Efn y]])
    (ha_cont : ∀ k l : Fin 2, ContinuousOn (fun y ↦ a y k l) (closedBall (0 : E2) (1 / 8)))
    (hE_pos : ∀ y ∈ closedBall (0 : E2) (1 / 8), 0 < Efn y)
    (hdet_pos : ∀ y ∈ closedBall (0 : E2) (1 / 8), 0 < Efn y * Kfn y - Ffn y ^ 2) :
    ∃ lam Lam : ℝ, TauCeti.PDE.UniformlyEllipticOn (ball (0 : E2) (1 / 8)) a lam Lam := by
  let S2 : Set (E2 × E2) := closedBall (0 : E2) (1 / 8) ×ˢ sphere (0 : E2) 1
  have hS2_comp : IsCompact S2 := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hquad_cont : ContinuousOn (fun p : E2 × E2 ↦ p.2.ofLp ⬝ᵥ (a p.1 *ᵥ p.2.ofLp)) S2 := by
    have heq_f : (fun p : E2 × E2 ↦ p.2.ofLp ⬝ᵥ (a p.1 *ᵥ p.2.ofLp)) =
        fun p ↦ ∑ k : Fin 2, p.2.ofLp k * ∑ l : Fin 2, a p.1 k l * p.2.ofLp l := by
      funext p; simp [dotProduct, Matrix.mulVec]
    rw [heq_f]
    refine continuousOn_sum_fin fun k ↦
      ((EuclideanSpace.proj k).continuous.comp continuous_snd).continuousOn.mul
        (continuousOn_sum_fin fun l ↦
          ((ha_cont k l).comp continuous_fst.continuousOn
            (fun (p : E2 × E2) (hp : p ∈ S2) ↦ hp.1)).mul
            ((EuclideanSpace.proj l).continuous.comp continuous_snd).continuousOn)
  have hquad_pos : ∀ p ∈ S2, 0 < p.2.ofLp ⬝ᵥ (a p.1 *ᵥ p.2.ofLp) := by
    rintro ⟨y, ξ⟩ ⟨hy, hξ⟩
    have hne : ξ.ofLp ≠ 0 := fun h0 ↦ by
      have : ξ = 0 := by ext i; exact congrFun h0 i
      simp [this] at hξ
    have hEy := hE_pos y hy
    have hdy := hdet_pos y hy
    have hD : 0 < Real.sqrt (Efn y * Kfn y - Ffn y ^ 2) := Real.sqrt_pos.mpr hdy
    have hval : ξ.ofLp ⬝ᵥ (a y *ᵥ ξ.ofLp) =
        (Efn y * (ξ.ofLp 1 - Ffn y / Efn y * ξ.ofLp 0) ^ 2 +
          (Efn y * Kfn y - Ffn y ^ 2) / Efn y * ξ.ofLp 0 ^ 2) /
          Real.sqrt (Efn y * Kfn y - Ffn y ^ 2) := by
      rw [ha_eq y]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      field_simp [hEy.ne', hD.ne']
      ring
    rw [hval]
    refine div_pos ?_ hD
    by_cases h0 : ξ.ofLp 0 = 0
    · have h1 : ξ.ofLp 1 ≠ 0 := fun h10 ↦ hne (funext fun i ↦ by fin_cases i <;> assumption)
      rw [h0]; simp; positivity
    · have : 0 ≤ Efn y * (ξ.ofLp 1 - Ffn y / Efn y * ξ.ofLp 0) ^ 2 := by positivity
      have : 0 < (Efn y * Kfn y - Ffn y ^ 2) / Efn y * ξ.ofLp 0 ^ 2 := by positivity
      linarith
  have hS2_ne : S2.Nonempty := ⟨(0, EuclideanSpace.basisFun (Fin 2) ℝ 0),
    mem_closedBall_self (by norm_num), by
      rw [mem_sphere, dist_zero_right]
      exact (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0⟩
  obtain ⟨pmin, hpmin, hmin⟩ := hS2_comp.exists_isMinOn hS2_ne hquad_cont
  let lam := pmin.2.ofLp ⬝ᵥ (a pmin.1 *ᵥ pmin.2.ofLp)
  have hlam_pos : 0 < lam := hquad_pos pmin hpmin
  let bfn : E2 × (E2 × E2) → ℝ := fun p ↦ |p.2.1.ofLp ⬝ᵥ (a p.1 *ᵥ p.2.2.ofLp)|
  let hbK_set : Set (E2 × (E2 × E2)) := closedBall (0 : E2) (1 / 8) ×ˢ (sphere (0 : E2) 1 ×ˢ sphere (0 : E2) 1)
  have hbK : IsCompact hbK_set :=
    (isCompact_closedBall _ _).prod ((isCompact_sphere _ _).prod (isCompact_sphere _ _))
  have hbKne : hbK_set.Nonempty :=
    ⟨(0, EuclideanSpace.single 0 1, EuclideanSpace.single 0 1),
      mem_closedBall_self (by norm_num), by simp, by simp⟩
  have hbfn_cont : ContinuousOn bfn hbK_set := by
    have heq_b : bfn = fun p ↦ |∑ k : Fin 2, p.2.1.ofLp k * ∑ l : Fin 2, a p.1 k l * p.2.2.ofLp l| := by
      funext p; simp [bfn, dotProduct, Matrix.mulVec]
    rw [heq_b]
    exact ContinuousOn.abs (continuousOn_sum_fin fun k ↦
      ((EuclideanSpace.proj k).continuous.comp (continuous_fst.comp continuous_snd)).continuousOn.mul
        (continuousOn_sum_fin fun l ↦
          ((ha_cont k l).comp continuous_fst.continuousOn
            (fun (p : E2 × (E2 × E2)) (hp : p ∈ hbK_set) ↦ hp.1)).mul
            ((EuclideanSpace.proj l).continuous.comp (continuous_snd.comp continuous_snd)).continuousOn))
  obtain ⟨pmax, _, hmax⟩ := hbK.exists_isMaxOn hbKne hbfn_cont
  let Lam := max lam (bfn pmax)
  refine ⟨lam, Lam, TauCeti.PDE.uniformlyEllipticOn_iff.mpr ⟨hlam_pos, le_max_left _ _,
    fun y hy ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩⟩
  · by_cases hξ : ξ = 0
    · simp [hξ]
    · have hnp : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      let u := ‖ξ‖⁻¹ • ξ
      have hu : u ∈ sphere (0 : E2) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnp.ne']
      have hle : lam ≤ u.ofLp ⬝ᵥ (a y *ᵥ u.ofLp) :=
        hmin (show (y, u) ∈ S2 from ⟨ball_subset_closedBall hy, hu⟩)
      have hsc : u.ofLp ⬝ᵥ (a y *ᵥ u.ofLp) = ‖ξ‖⁻¹ ^ 2 * (ξ.ofLp ⬝ᵥ (a y *ᵥ ξ.ofLp)) := by
        change (‖ξ‖⁻¹ • ξ.ofLp) ⬝ᵥ (a y *ᵥ (‖ξ‖⁻¹ • ξ.ofLp)) = _
        simp [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, sq]; ring
      rw [hsc] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖ξ‖)
      have hsq : ‖ξ‖ ^ 2 * (‖ξ‖⁻¹ ^ 2 * (ξ.ofLp ⬝ᵥ (a y *ᵥ ξ.ofLp))) = ξ.ofLp ⬝ᵥ (a y *ᵥ ξ.ofLp) := by
        field_simp [hnp.ne']
      rw [hsq] at hmul
      simpa [Matrix.toQuadraticForm'_apply, mul_comm] using hmul
  · by_cases hη : η = 0
    · simp [hη]
    · by_cases hξ : ξ = 0
      · simp [hξ]
      · have hnη : 0 < ‖η‖ := norm_pos_iff.mpr hη
        have hnξ : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
        let u := ‖η‖⁻¹ • η
        let v := ‖ξ‖⁻¹ • ξ
        have hu : u ∈ sphere (0 : E2) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnη.ne']
        have hv : v ∈ sphere (0 : E2) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnξ.ne']
        have hle : bfn (y, u, v) ≤ Lam :=
          (hmax (show (y, u, v) ∈ hbK_set from ⟨ball_subset_closedBall hy, hu, hv⟩)).trans (le_max_right _ _)
        have hsc : bfn (y, u, v) = (‖η‖ * ‖ξ‖)⁻¹ * |η.ofLp ⬝ᵥ (a y *ᵥ ξ.ofLp)| := by
          change |(‖η‖⁻¹ • η.ofLp) ⬝ᵥ (a y *ᵥ (‖ξ‖⁻¹ • ξ.ofLp))| = _
          simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, abs_mul,
            abs_of_pos (inv_pos.mpr hnη), abs_of_pos (inv_pos.mpr hnξ), mul_inv]
          ring
        rw [hsc] at hle
        have hmul := mul_le_mul_of_nonneg_left hle (mul_nonneg hnη.le hnξ.le)
        have hcancel : (‖η‖ * ‖ξ‖) * ((‖η‖ * ‖ξ‖)⁻¹ * |η.ofLp ⬝ᵥ (a y *ᵥ ξ.ofLp)|) =
            |η.ofLp ⬝ᵥ (a y *ᵥ ξ.ofLp)| := by field_simp [hnη.ne', hnξ.ne']
        rw [hcancel] at hmul
        linarith

set_option maxHeartbeats 800000 in
/-- **Existence of local smooth isothermal coordinates** around every point `p : DoubleE2 C`. -/
theorem exists_smooth_isothermal_chart (S : C.SymmetricFlatMetricData) (p : DoubleE2 C) :
    ∃ (e : PartialDiffeomorph I2 I2 (DoubleE2 C) E2 ∞) (lam : E2 → ℝ),
      p ∈ e.source ∧ e p = 0 ∧
      (∀ y ∈ e.target, 0 < lam y) ∧
      (∀ y ∈ e.target, ∀ v w : TangentSpace I2 (e.symm y),
        S.metric.inner (e.symm y) v w =
          lam y * ∑ k : Fin 2, (mfderiv I2 I2 e (e.symm y) v).ofLp k *
            (mfderiv I2 I2 e (e.symm y) w).ofLp k) := by
  let := doubleRiemannianBundle S
  have := isContMDiffRiemannianBundle_double S
  have := isContinuousRiemannianBundle_double S
  -- Step 1: pick a smooth chart centered at `p` whose metric at `0 ∈ ℂ` is standard Euclidean.
  let c₀ : PartialEquiv (DoubleE2 C) E2 := extChartAt I2 p
  have hp_src : p ∈ c₀.source := mem_extChartAt_source p
  let onb0 : OrthonormalBasis (Fin 2) ℝ (TangentSpace I2 p) :=
    stdOrthonormalBasis ℝ (TangentSpace I2 p) |>.reindex
      (finCongr (by change Module.finrank ℝ E2 = 2; exact finrank_euclideanSpace_fin))
  let L0 : ℂ ≃L[ℝ] E2 := by
    let l : ℂ →ₗ[ℝ] E2 :=
      { toFun := fun z ↦ mfderiv I2 I2 c₀ p (z.re • onb0 0 + z.im • onb0 1)
        map_add' := fun z w ↦ by
          rw [Complex.add_re, Complex.add_im, add_smul, add_smul,
            show (z.re • onb0 0 + w.re • onb0 0) + (z.im • onb0 1 + w.im • onb0 1) =
              (z.re • onb0 0 + z.im • onb0 1) + (w.re • onb0 0 + w.im • onb0 1) by abel,
            map_add]
          rfl
        map_smul' := fun r z ↦ by
          rw [RingHom.id_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im]
          simp only [zero_mul, sub_zero, add_zero]
          rw [mul_smul, mul_smul, ← smul_add, map_smul]
          rfl }
    have hli : Function.Injective l := by
      intro z w hzw
      have hd1 : MDifferentiableAt I2 I2 c₀ p :=
        ((contMDiffOn_extChartAt (I := I2) (n := ∞) (x := p)).contMDiffAt
          ((chartAt E2 p).open_source.mem_nhds (mem_chart_source _ _))).mdifferentiableAt (by simp)
      have hd2 : MDifferentiableAt I2 I2 c₀.symm (c₀ p) :=
        ((contMDiffOn_extChartAt_symm (I := I2) (n := ∞) p).contMDiffAt
          ((isOpen_extChartAt_target p).mem_nhds (c₀.map_source hp_src))).mdifferentiableAt (by simp)
      have hcomp := mfderiv_comp p hd2 hd1
      have hid : (c₀.symm ∘ c₀) =ᶠ[𝓝 p] id :=
        Filter.Eventually.mono ((isOpen_extChartAt_source p).mem_nhds hp_src) fun q hq ↦ c₀.left_inv hq
      have hinv : ∀ u : TangentSpace I2 p, mfderiv I2 I2 c₀.symm (c₀ p) (mfderiv I2 I2 c₀ p u) = u := by
        intro u
        have heq := (hid.mfderiv_eq (I := I2) (I' := I2)).symm.trans hcomp
        rw [mfderiv_id] at heq
        exact (congrArg (fun T : TangentSpace I2 p →L[ℝ] TangentSpace I2 p ↦ T u) heq).symm
      have heq' := congrArg (mfderiv I2 I2 c₀.symm (c₀ p)) hzw
      change mfderiv I2 I2 c₀.symm (c₀ p) (mfderiv I2 I2 c₀ p (z.re • onb0 0 + z.im • onb0 1)) =
        mfderiv I2 I2 c₀.symm (c₀ p) (mfderiv I2 I2 c₀ p (w.re • onb0 0 + w.im • onb0 1)) at heq'
      rw [hinv, hinv] at heq'
      have h0 : (z.re - w.re) • onb0 0 + (z.im - w.im) • onb0 1 = 0 := by
        have hsub := sub_eq_zero.mpr heq'
        rw [sub_smul, sub_smul]
        have heq_ab : z.re • onb0 0 - w.re • onb0 0 + (z.im • onb0 1 - w.im • onb0 1) =
            (z.re • onb0 0 + z.im • onb0 1) - (w.re • onb0 0 + w.im • onb0 1) := by abel
        exact heq_ab.trans hsub
      have hr : z.re - w.re = 0 := by
        have := congrArg (fun u ↦ ⟪onb0 0, u⟫) h0
        simpa [inner_add_right, real_inner_smul_right,
          orthonormal_iff_ite.mp onb0.orthonormal] using this
      have hi : z.im - w.im = 0 := by
        have := congrArg (fun u ↦ ⟪onb0 1, u⟫) h0
        simpa [inner_add_right, real_inner_smul_right,
          orthonormal_iff_ite.mp onb0.orthonormal] using this
      exact Complex.ext (sub_eq_zero.mp hr) (sub_eq_zero.mp hi)
    have hsurj : Function.Surjective l :=
      LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin]) |>.mp hli
    exact (LinearEquiv.ofBijective l ⟨hli, hsurj⟩).toContinuousLinearEquiv
  let q₀ : ℂ → DoubleE2 C := fun z ↦ c₀.symm (c₀ p + L0 z)
  have hq₀_zero : q₀ 0 = p := by simp [q₀, c₀.left_inv hp_src]
  have hopen_q : IsOpen {z : ℂ | c₀ p + L0 z ∈ c₀.target} :=
    (isOpen_extChartAt_target p).preimage (continuous_const.add L0.continuous)
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hopen_q.mem_nhds (by change c₀ p + L0 0 ∈ c₀.target; rw [map_zero, add_zero]; exact c₀.map_source hp_src))
  have hq₀_sm : ContMDiffOn IC I2 ∞ q₀ (ball 0 r₀) := by
    have h1 : ContDiff ℝ ∞ (fun z : ℂ ↦ c₀ p + L0 z) := contDiff_const.add L0.contDiff
    exact (contMDiffOn_extChartAt_symm (I := I2) (n := ∞) p).comp h1.contMDiff.contMDiffOn
      fun z hz ↦ hr₀_sub (ball_subset_closedBall hz)
  have hdq₀_at : ∀ z ∈ closedBall (0 : ℂ) r₀,
      ContMDiffAt IC I2 ∞ q₀ z := fun z hz ↦
    (contMDiffOn_extChartAt_symm (I := I2) (n := ∞) p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds (hr₀_sub hz)) |>.comp z
      (contDiff_const.add L0.contDiff).contMDiff.contMDiffAt
  have hdq₀_zero : ∀ z : ℂ, mfderiv IC I2 q₀ 0 z = z.re • onb0 0 + z.im • onb0 1 := by
    intro z
    have h1 : MDifferentiableAt IC I2 (fun w : ℂ ↦ c₀ p + L0 w) 0 :=
      ((contDiff_const.add L0.contDiff).contMDiff.contMDiffAt (n := ∞)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt I2 I2 c₀.symm (c₀ p + L0 0) :=
      ((contMDiffOn_extChartAt_symm (I := I2) (n := ∞) p).contMDiffAt
        ((isOpen_extChartAt_target p).mem_nhds (by rw [map_zero, add_zero]; exact c₀.map_source hp_src))).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp 0 h2 h1
    have hf1 : mfderiv IC I2 (fun w : ℂ ↦ c₀ p + L0 w) 0 z = L0 z := by
      have hfd : HasFDerivAt (fun w : ℂ ↦ c₀ p + L0 w) L0.toContinuousLinearMap 0 :=
        L0.hasFDerivAt.const_add (c₀ p)
      rw [mfderiv_eq_fderiv]
      change (fderiv ℝ (fun w : ℂ ↦ c₀ p + L0 w) 0) z = L0 z
      rw [hfd.fderiv]; rfl
    have hd_c : MDifferentiableAt I2 I2 c₀ p :=
      ((contMDiffOn_extChartAt (I := I2) (n := ∞) (x := p)).contMDiffAt
        ((chartAt E2 p).open_source |>.mem_nhds (mem_chart_source _ _))).mdifferentiableAt (by simp)
    have hd_cs : MDifferentiableAt I2 I2 c₀.symm (c₀ p) := by
      rwa [map_zero, add_zero] at h2
    have hinv : ∀ u : TangentSpace I2 p, mfderiv I2 I2 c₀.symm (c₀ p) (mfderiv I2 I2 c₀ p u) = u := by
      intro u
      have hid : (c₀.symm ∘ c₀) =ᶠ[𝓝 p] id :=
        Filter.Eventually.mono ((isOpen_extChartAt_source p).mem_nhds hp_src) fun q hq ↦ c₀.left_inv hq
      have heq := (hid.mfderiv_eq (I := I2) (I' := I2)).symm.trans (mfderiv_comp p hd_cs hd_c)
      rw [mfderiv_id] at heq
      exact (congrArg (fun T : TangentSpace I2 p →L[ℝ] TangentSpace I2 p ↦ T u) heq).symm
    have h0 : mfderiv IC I2 q₀ 0 z = mfderiv I2 I2 c₀.symm (c₀ p) (L0 z) := by
      have := congrArg (fun T : ℂ →L[ℝ] TangentSpace I2 (q₀ 0) ↦ T z) hcomp
      change mfderiv IC I2 q₀ 0 z = mfderiv I2 I2 c₀.symm (c₀ p + L0 0) (mfderiv IC I2 (fun w : ℂ ↦ c₀ p + L0 w) 0 z) at this
      rw [hf1, map_zero, add_zero] at this
      exact this
    rw [h0]
    exact hinv (z.re • onb0 0 + z.im • onb0 1)
  -- Pullback metric coefficients `E, F, K` on `closedBall 0 r₀`.
  let v1 : (z : ℂ) → TangentSpace IC z := fun _ ↦ (1 : ℂ)
  let vI : (z : ℂ) → TangentSpace IC z := fun _ ↦ Complex.I
  let Efn : ℂ → ℝ := fun z ↦ S.metric.inner (q₀ z) (mfderiv IC I2 q₀ z (v1 z)) (mfderiv IC I2 q₀ z (v1 z))
  let Ffn : ℂ → ℝ := fun z ↦ S.metric.inner (q₀ z) (mfderiv IC I2 q₀ z (v1 z)) (mfderiv IC I2 q₀ z (vI z))
  let Kfn : ℂ → ℝ := fun z ↦ S.metric.inner (q₀ z) (mfderiv IC I2 q₀ z (vI z)) (mfderiv IC I2 q₀ z (vI z))
  have hinner_onb (i j : Fin 2) : S.metric.inner p (onb0 i) (onb0 j) = if i = j then 1 else 0 := by
    have h := orthonormal_iff_ite.mp onb0.orthonormal i j
    exact h
  have hE0 : Efn 0 = 1 := by
    change S.metric.inner (q₀ 0) (mfderiv IC I2 q₀ 0 (v1 0)) (mfderiv IC I2 q₀ 0 (v1 0)) = 1
    rw [hdq₀_zero (v1 0)]
    have hv : (v1 0 : ℂ).re • onb0 0 + (v1 0 : ℂ).im • onb0 1 = onb0 0 := by
      simp [v1]
    rw [hv]
    exact (show S.metric.inner (q₀ 0) (onb0 0) (onb0 0) = S.metric.inner p (onb0 0) (onb0 0) by
      generalize q₀ 0 = x at hq₀_zero ⊢; subst hq₀_zero; rfl).trans (by simpa using hinner_onb 0 0)
  have hF0 : Ffn 0 = 0 := by
    change S.metric.inner (q₀ 0) (mfderiv IC I2 q₀ 0 (v1 0)) (mfderiv IC I2 q₀ 0 (vI 0)) = 0
    rw [hdq₀_zero (v1 0), hdq₀_zero (vI 0)]
    have hv1 : (v1 0 : ℂ).re • onb0 0 + (v1 0 : ℂ).im • onb0 1 = onb0 0 := by simp [v1]
    have hvI : (vI 0 : ℂ).re • onb0 0 + (vI 0 : ℂ).im • onb0 1 = onb0 1 := by simp [vI]
    rw [hv1, hvI]
    exact (show S.metric.inner (q₀ 0) (onb0 0) (onb0 1) = S.metric.inner p (onb0 0) (onb0 1) by
      generalize q₀ 0 = x at hq₀_zero ⊢; subst hq₀_zero; rfl).trans (by simpa using hinner_onb 0 1)
  have hK0 : Kfn 0 = 1 := by
    change S.metric.inner (q₀ 0) (mfderiv IC I2 q₀ 0 (vI 0)) (mfderiv IC I2 q₀ 0 (vI 0)) = 1
    rw [hdq₀_zero (vI 0)]
    have hvI : (vI 0 : ℂ).re • onb0 0 + (vI 0 : ℂ).im • onb0 1 = onb0 1 := by simp [vI]
    rw [hvI]
    exact (show S.metric.inner (q₀ 0) (onb0 1) (onb0 1) = S.metric.inner p (onb0 1) (onb0 1) by
      generalize q₀ 0 = x at hq₀_zero ⊢; subst hq₀_zero; rfl).trans (by simpa using hinner_onb 1 1)
  have hEFK_sm : ∀ z ∈ closedBall (0 : ℂ) r₀,
      ContDiffAt ℝ ∞ Efn z ∧ ContDiffAt ℝ ∞ Ffn z ∧ ContDiffAt ℝ ∞ Kfn z := by
    intro z hz
    have hq : ContMDiffAt IC I2 ∞ q₀ z := hdq₀_at z hz
    have hB : ContMDiffAt IC 𝓘(ℝ, E2 →L[ℝ] E2 →L[ℝ] ℝ) ∞
        (fun ζ : ℂ ↦ ((trivializationAt (E2 →L[ℝ] E2 →L[ℝ] ℝ)
          (fun y : DoubleE2 C ↦ TangentSpace I2 y →L[ℝ] TangentSpace I2 y →L[ℝ] ℝ) (q₀ z))
          ⟨q₀ ζ, S.metric.inner (q₀ ζ)⟩).2) z :=
      ((contMDiffAt_section_iff (q₀ z)).1 S.metric.contMDiff.contMDiffAt).comp z hq
    have hL : ContMDiffAt IC 𝓘(ℝ, ℂ →L[ℝ] E2) ∞
        (inTangentCoordinates IC I2 id q₀ (fun ζ ↦ mfderiv IC I2 q₀ ζ) z) z :=
      hq.mfderiv_const le_rfl
    have hpair_sm (w₁ w₂ : ℂ) : ContDiffAt ℝ ∞
        (fun ζ : ℂ ↦ S.metric.inner (q₀ ζ) (mfderiv IC I2 q₀ ζ w₁) (mfderiv IC I2 q₀ ζ w₂)) z := by
      have heval : ContMDiffAt IC 𝓘(ℝ, ℝ) ∞
          (fun ζ : ℂ ↦ ((trivializationAt (E2 →L[ℝ] E2 →L[ℝ] ℝ)
            (fun y : DoubleE2 C ↦ TangentSpace I2 y →L[ℝ] TangentSpace I2 y →L[ℝ] ℝ) (q₀ z))
            ⟨q₀ ζ, S.metric.inner (q₀ ζ)⟩).2
            (inTangentCoordinates IC I2 id q₀ (fun ζ ↦ mfderiv IC I2 q₀ ζ) z ζ w₁)
            (inTangentCoordinates IC I2 id q₀ (fun ζ ↦ mfderiv IC I2 q₀ ζ) z ζ w₂)) z :=
        (hB.clm_apply (hL.clm_apply contMDiffAt_const)).clm_apply (hL.clm_apply contMDiffAt_const)
      refine (contMDiffAt_iff_contDiffAt.mp heval).congr_of_eventuallyEq ?_
      have hnb : ∀ᶠ ζ : ℂ in 𝓝 z, q₀ ζ ∈ (trivializationAt E2 (TangentSpace I2) (q₀ z)).baseSet :=
        hq.continuousAt.preimage_mem_nhds
          ((trivializationAt E2 (TangentSpace I2) (q₀ z)).open_baseSet.mem_nhds
            (mem_baseSet_trivializationAt E2 (TangentSpace I2) (q₀ z)))
      filter_upwards [hnb] with ζ hζ
      have hζhom : q₀ ζ ∈ (trivializationAt (E2 →L[ℝ] ℝ)
          (fun y : DoubleE2 C ↦ TangentSpace I2 y →L[ℝ] ℝ) (q₀ z)).baseSet := by
        simpa [hom_trivializationAt_baseSet] using hζ
      simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
        inTangentCoordinates, Function.comp_apply, ContinuousLinearMap.coe_comp,
        Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply,
        hζhom, ite_true, Trivial.fiberBundle_trivializationAt',
        Trivial.trivialization_baseSet, Set.mem_univ, Trivial.trivialization_apply,
        ite_eq_left hζ, id_eq]
      have key (u : TangentSpace I2 (q₀ ζ)) :
          (trivializationAt E2 (TangentSpace I2) (q₀ z)).symmL ℝ (q₀ ζ)
            ((trivializationAt E2 (TangentSpace I2) (q₀ z)) ⟨q₀ ζ, u⟩).2 = u := by
        rw [Trivialization.symmL_apply _ hζ]
        exact Trivialization.symm_apply_apply_mk _ hζ u
      have keyC (w : ℂ) :
          (trivializationAt ℂ (TangentSpace IC) z).symmL ℝ ζ w = w := by
        rw [TangentBundle.symmL_model_space]; rfl
      rw [key, key, keyC, keyC]
    exact ⟨hpair_sm 1 1, hpair_sm 1 Complex.I, hpair_sm Complex.I Complex.I⟩
  have hpos_open : IsOpen {z ∈ ball (0 : ℂ) r₀ | 0 < Efn z ∧ 0 < Efn z * Kfn z - Ffn z ^ 2} := by
    have hE_c : ContinuousOn Efn (ball 0 r₀) := fun z hz ↦ (hEFK_sm z (ball_subset_closedBall hz)).1.continuousAt.continuousWithinAt
    have hF_c : ContinuousOn Ffn (ball 0 r₀) := fun z hz ↦ (hEFK_sm z (ball_subset_closedBall hz)).2.1.continuousAt.continuousWithinAt
    have hK_c : ContinuousOn Kfn (ball 0 r₀) := fun z hz ↦ (hEFK_sm z (ball_subset_closedBall hz)).2.2.continuousAt.continuousWithinAt
    have h1 : IsOpen (ball (0 : ℂ) r₀ ∩ Efn ⁻¹' Ioi 0) :=
      hE_c.isOpen_inter_preimage isOpen_ball isOpen_Ioi
    have h2 : IsOpen (ball (0 : ℂ) r₀ ∩ (fun z ↦ Efn z * Kfn z - Ffn z ^ 2) ⁻¹' Ioi 0) :=
      ((hE_c.mul hK_c).sub (hF_c.pow 2)).isOpen_inter_preimage isOpen_ball isOpen_Ioi
    have heq : {z ∈ ball (0 : ℂ) r₀ | 0 < Efn z ∧ 0 < Efn z * Kfn z - Ffn z ^ 2} =
        (ball (0 : ℂ) r₀ ∩ Efn ⁻¹' Ioi 0) ∩
          (ball (0 : ℂ) r₀ ∩ (fun z ↦ Efn z * Kfn z - Ffn z ^ 2) ⁻¹' Ioi 0) := by
      ext z; simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi]; tauto
    rw [heq]; exact h1.inter h2
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hpos_open.mem_nhds ⟨mem_ball_self hr₀, by rw [hE0]; norm_num, by rw [hE0, hF0, hK0]; norm_num⟩)
  -- Step 2: define raw smooth Beltrami coefficient `μ_raw` on `ball 0 r₁`, with `μ_raw 0 = 0`.
  let μ_raw : ℂ → ℂ := fun z ↦ metricBeltramiCoeff (Efn z) (Ffn z) (Kfn z)
  have hμ_raw0 : μ_raw 0 = 0 := by simp [μ_raw, metricBeltramiCoeff, hE0, hF0, hK0]
  have hμ_raw_sm : ContDiffOn ℝ ∞ μ_raw (closedBall 0 r₁) := fun z hz ↦ by
    have hmem := hr₁_sub hz
    have hs := hEFK_sm z (ball_subset_closedBall hmem.1)
    exact (contDiffAt_metricBeltramiCoeff hs.1 hs.2.1 hs.2.2 hmem.2.1 hmem.2.2).contDiffWithinAt
  have hμ_raw_fd_cont : ContinuousOn (fderiv ℝ μ_raw) (closedBall 0 r₁) := fun z hz ↦ by
    have hmem := hr₁_sub hz
    have hs := hEFK_sm z (ball_subset_closedBall hmem.1)
    exact ((contDiffAt_metricBeltramiCoeff hs.1 hs.2.1 hs.2.2 hmem.2.1 hmem.2.2).continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨L_raw, hL_raw⟩ := (isCompact_closedBall (0 : ℂ) r₁).exists_bound_of_continuousOn hμ_raw_fd_cont
  have hL_raw0 : 0 ≤ max L_raw 0 := le_max_right _ _
  -- Step 3: smooth cutoff `φ_1(z) = χ_cut(‖z‖) • z` (eq `z` on `‖z‖ ≤ 1/2`, eq `0` on `‖z‖ ≥ 1`).
  let χ_cut : ℝ → ℝ := fun t ↦ 1 - Real.smoothTransition ((t - 1 / 2) / (1 / 2))
  let φ_cut : ℂ → ℂ := fun z ↦ (χ_cut ‖z‖ : ℝ) • z
  have hφ_cut_sm : ContDiff ℝ ∞ φ_cut := by
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases hz : z = 0
    · subst hz
      have hev : φ_cut =ᶠ[𝓝 (0 : ℂ)] id := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))] with w hw
        have hw' : ‖w‖ ≤ 1 / 2 := (by simpa [mem_ball_zero_iff] using hw : ‖w‖ < 1 / 2).le
        have h1 : χ_cut ‖w‖ = 1 := by
          dsimp only [χ_cut]; rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
        simp [φ_cut, h1]
      exact contDiffAt_id.congr_of_eventuallyEq hev
    · have hnorm_sm : ContDiffAt ℝ ∞ (fun w : ℂ ↦ ‖w‖) z := by
        have : (fun w : ℂ ↦ ‖w‖) = fun w ↦ Real.sqrt (w.re ^ 2 + w.im ^ 2) := by
          funext w; rw [Complex.norm_def, Complex.normSq_apply]; ring_nf
        rw [this]
        have hpos : 0 < z.re ^ 2 + z.im ^ 2 := by
          have : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
          rw [Complex.normSq_apply] at this; linarith
        exact (Real.contDiffAt_sqrt hpos.ne').comp z
          ((Complex.reCLM.contDiff.contDiffAt.pow 2).add (Complex.imCLM.contDiff.contDiffAt.pow 2))
      have hχ_sm : ContDiff ℝ ∞ χ_cut :=
        contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
      exact (hχ_sm.contDiffAt.comp z hnorm_sm).smul contDiffAt_id
  have hφ_cut_zero : ∀ z : ℂ, 1 ≤ ‖z‖ → φ_cut z = 0 := fun z hz ↦ by
    have h0 : χ_cut ‖z‖ = 0 := by
      dsimp only [χ_cut]; rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]
    simp [φ_cut, h0]
  have hφ_cut_id : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → φ_cut z = z := fun z hz ↦ by
    have h1 : χ_cut ‖z‖ = 1 := by
      dsimp only [χ_cut]; rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
    simp [φ_cut, h1]
  have hφ_cut_norm : ∀ z : ℂ, ‖φ_cut z‖ ≤ 1 := fun z ↦ by
    by_cases hz : 1 ≤ ‖z‖
    · rw [hφ_cut_zero z hz, norm_zero]; norm_num
    · have h0 : 0 ≤ χ_cut ‖z‖ := by
        dsimp only [χ_cut]; linarith [Real.smoothTransition.le_one ((‖z‖ - 1 / 2) / (1 / 2))]
      have h1 : χ_cut ‖z‖ ≤ 1 := by
        dsimp only [χ_cut]; linarith [Real.smoothTransition.nonneg ((‖z‖ - 1 / 2) / (1 / 2))]
      rw [show ‖φ_cut z‖ = |χ_cut ‖z‖| * ‖z‖ by simp [φ_cut], abs_of_nonneg h0]
      nlinarith [norm_nonneg z]
  obtain ⟨C_φ, hC_φ⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (hφ_cut_sm.continuous_fderiv (by simp)).continuousOn
  have hC_φ0 : 0 ≤ max C_φ 0 := le_max_right _ _
  have hC_φ_all : ∀ z : ℂ, ‖fderiv ℝ φ_cut z‖ ≤ max C_φ 0 := fun z ↦ by
    by_cases hz : ‖z‖ ≤ 1
    · exact (hC_φ z (by simpa [mem_closedBall_zero_iff] using hz)).trans (le_max_left _ _)
    · have hev : φ_cut =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) :=
        Filter.Eventually.mono ((isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.mp hz))
          fun w hw ↦ hφ_cut_zero w hw.le
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]; exact hC_φ0
  -- Step 4: invoke `TauCeti.Beltrami.exists_isComplexLinear_chart` for small `ε > 0`.
  obtain ⟨δ, hδ, _C_belt, hbeltrami⟩ :=
    TauCeti.Beltrami.exists_isComplexLinear_chart (α := (1 / 2 : ℝ≥0)) (r := (1 : ℝ))
      (by norm_num) (by norm_num) (0 : ℂ) one_pos
  let L_all := max L_raw 0
  let C_all := max C_φ 0
  let K_tot : ℝ := L_all + Real.sqrt (2 * L_all * (L_all * C_all)) + 1
  have hK_tot_pos : 0 < K_tot := by positivity
  let ε : ℝ := min (r₁ / 2) (δ / (2 * K_tot))
  have hε_pos : 0 < ε := lt_min (half_pos hr₁) (div_pos hδ (by positivity))
  have hε_le_r₁ : ε ≤ r₁ := (min_le_left _ _).trans (by linarith)
  have hε_map : ∀ z : ℂ, ε • φ_cut z ∈ closedBall (0 : ℂ) r₁ := fun z ↦ by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hε_pos.le]
    exact (mul_le_of_le_one_right hε_pos.le (hφ_cut_norm z)).trans hε_le_r₁
  let Jε : ℂ → TauCeti.AlmostComplexStructure ℂ := fun z ↦
    let w := ε • φ_cut z
    have hw := hr₁_sub (hε_map z)
    metricACS (Efn w) (Ffn w) (Kfn w) hw.2.1 hw.2.2
  have hJε_tame : ∀ z ∈ closedBall (0 : ℂ) 1, TauCeti.stdComplexSymplecticForm.Tames (Jε z) :=
    fun z _ ↦ metricACS_tames _ _ _ _ _
  let μ_fun : ℂ → ℂ := fun z ↦ μ_raw (ε • φ_cut z)
  have hμ_sm : ContDiff ℝ 1 μ_fun := by
    rw [contDiff_iff_contDiffAt]; intro z
    have hmem := hr₁_sub (hε_map z)
    have hs := hEFK_sm (ε • φ_cut z) (ball_subset_closedBall hmem.1)
    exact ((contDiffAt_metricBeltramiCoeff hs.1 hs.2.1 hs.2.2 hmem.2.1 hmem.2.2).comp z
      (hφ_cut_sm.contDiffAt.const_smul ε)).of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  have hμ_bd : ∀ z : ℂ, ‖μ_fun z‖ ≤ L_all * ε := fun z ↦ by
    have hdiff_r1 : ∀ w ∈ closedBall (0 : ℂ) r₁, DifferentiableAt ℝ μ_raw w := fun w hw ↦ by
      have hm := hr₁_sub hw; have hs := hEFK_sm w (ball_subset_closedBall hm.1)
      exact (contDiffAt_metricBeltramiCoeff hs.1 hs.2.1 hs.2.2 hm.2.1 hm.2.2).differentiableAt
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have h1 : ‖μ_raw (ε • φ_cut z) - μ_raw 0‖ ≤ L_all * ‖ε • φ_cut z - 0‖ :=
      (convex_closedBall (0 : ℂ) r₁).norm_image_sub_le_of_norm_fderiv_le
        hdiff_r1 (fun w hw ↦ (hL_raw w hw).trans (le_max_left _ _))
        (mem_closedBall_self hr₁.le) (hε_map z)
    rw [hμ_raw0, sub_zero, sub_zero, norm_smul, Real.norm_of_nonneg hε_pos.le] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hε_pos.le (hφ_cut_norm z)) hL_raw0)
  have hμ_fderiv_bd : ∀ z : ℂ, ‖fderiv ℝ μ_fun z‖ ≤ L_all * C_all * ε := fun z ↦ by
    have hm := hr₁_sub (hε_map z); have hs := hEFK_sm (ε • φ_cut z) (ball_subset_closedBall hm.1)
    have hd1 : HasFDerivAt μ_raw (fderiv ℝ μ_raw (ε • φ_cut z)) (ε • φ_cut z) :=
      ((contDiffAt_metricBeltramiCoeff hs.1 hs.2.1 hs.2.2 hm.2.1 hm.2.2).differentiableAt
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasFDerivAt
    have hd2 : HasFDerivAt (fun w : ℂ ↦ ε • φ_cut w) (ε • fderiv ℝ φ_cut z) z :=
      (hφ_cut_sm.differentiable (by simp) z).hasFDerivAt.const_smul ε
    have hcomp_fd : HasFDerivAt (μ_raw ∘ fun w : ℂ ↦ ε • φ_cut w)
        ((fderiv ℝ μ_raw (ε • φ_cut z)).comp (ε • fderiv ℝ φ_cut z)) z :=
      hd1.comp z hd2
    rw [show fderiv ℝ μ_fun z =
        (fderiv ℝ μ_raw (ε • φ_cut z)).comp (ε • fderiv ℝ φ_cut z) from hcomp_fd.fderiv]
    calc ‖(fderiv ℝ μ_raw (ε • φ_cut z)).comp (ε • fderiv ℝ φ_cut z)‖
        ≤ ‖fderiv ℝ μ_raw (ε • φ_cut z)‖ * ‖ε • fderiv ℝ φ_cut z‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ L_all * (ε * C_all) := by
          rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
          exact mul_le_mul ((hL_raw _ (hε_map z)).trans (le_max_left _ _))
            (mul_le_mul_of_nonneg_left (hC_φ_all z) hε_pos.le)
            (by positivity) hL_raw0
      _ = L_all * C_all * ε := by ring
  let μH := holderSpaceHalfOfC1 hμ_sm (by positivity) (by positivity) hμ_bd hμ_fderiv_bd
  have hμH_val : ∀ z : ℂ, μH z = μ_fun z := fun z ↦ by
    change holderSpaceHalfOfC1 hμ_sm _ _ hμ_bd hμ_fderiv_bd z = μ_fun z
    unfold holderSpaceHalfOfC1
    exact TauCeti.HolderSpace.ofBoundedContinuousFunction_apply _ _ z
  have hμH_supp : μH ∈ TauCeti.supportedHolderSubmodule (Y := ℂ) (1 / 2 : ℝ≥0) (closedBall (0 : ℂ) 1) := by
    rw [TauCeti.mem_supportedHolderSubmodule_iff]
    intro z hz
    have h1 : 1 ≤ ‖z‖ := le_of_lt (by simpa [mem_closedBall_zero_iff] using hz)
    rw [hμH_val z]
    change μ_raw (ε • φ_cut z) = 0
    rw [hφ_cut_zero z h1, smul_zero, hμ_raw0]
  have hμH_eq : ∀ z (hz : z ∈ closedBall (0 : ℂ) 1),
      μH z = (TauCeti.Beltrami.coefficientEquiv ⟨Jε z, hJε_tame z hz⟩).val := fun z _ ↦ by
    rw [hμH_val z]
    exact (coefficientEquiv_metricACS _ _ _ _ _).symm
  have hμH_norm : ‖μH‖ < δ := by
    have h1 := norm_holderSpaceHalfOfC1_le hμ_sm (by positivity) (by positivity) hμ_bd hμ_fderiv_bd
    have hsqrt_eq : Real.sqrt (2 * (L_all * ε) * (L_all * C_all * ε)) =
        ε * Real.sqrt (2 * L_all * (L_all * C_all)) := by
      have : 2 * (L_all * ε) * (L_all * C_all * ε) =
          ε ^ 2 * (2 * L_all * (L_all * C_all)) := by ring
      rw [this, Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε_pos.le]
    have hle : ‖μH‖ ≤ ε * K_tot := by
      calc ‖μH‖ ≤ L_all * ε + Real.sqrt (2 * (L_all * ε) * (L_all * C_all * ε)) := h1
        _ = ε * (L_all + Real.sqrt (2 * L_all * (L_all * C_all))) := by rw [hsqrt_eq]; ring
        _ ≤ ε * K_tot := mul_le_mul_of_nonneg_left (by dsimp only [K_tot]; linarith) hε_pos.le
    have hε_bd : ε * K_tot ≤ δ / 2 := by
      calc ε * K_tot ≤ (δ / (2 * K_tot)) * K_tot :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hK_tot_pos.le
        _ = δ / 2 := by field_simp [hK_tot_pos.ne']
    linarith
  obtain ⟨h_sol, -, -, -, -, -, -, -, -, hψ_C1, hψ_zero, hψ_d1, hψ_clin, -⟩ :=
    hbeltrami Jε hJε_tame μH hμH_supp hμH_eq hμH_norm
  set ψC : ℂ → ℂ := TauCeti.Beltrami.normalizedChart (TauCeti.Beltrami.cauchySolution h_sol) 0
  -- Step 5: upgrade `ψC` from `C¹` to `C^∞` on a small ball `B` using `weak_div_harmonic_of_beltrami` + `Smooth.lean`.
  let Eε : E2 → ℝ := fun y ↦ Efn (ε • complexToE2.symm y)
  let Fε : E2 → ℝ := fun y ↦ Ffn (ε • complexToE2.symm y)
  let Kε : E2 → ℝ := fun y ↦ Kfn (ε • complexToE2.symm y)
  let B0 : Opens E2 := ⟨ball (0 : E2) (1 / 4), isOpen_ball⟩
  have hB0_map : ∀ y ∈ (B0 : Set E2), ε • complexToE2.symm y ∈ ball (0 : ℂ) r₁ := fun y hy ↦ by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hε_pos.le, complexToE2.symm.norm_map]
    have hy' : ‖y‖ < 1 / 4 := by simpa [B0, mem_ball_zero_iff] using hy
    have hr₁_ε : ε ≤ r₁ / 2 := min_le_left _ _
    nlinarith
  have hEε_sm : ContDiffOn ℝ ∞ Eε B0 := fun y hy ↦
    ((hEFK_sm _ (ball_subset_closedBall (hr₁_sub (ball_subset_closedBall (hB0_map y hy))).1)).1.comp y
      (complexToE2.symm.toContinuousLinearEquiv.contDiff.contDiffAt.const_smul ε)).contDiffWithinAt
  have hFε_sm : ContDiffOn ℝ ∞ Fε B0 := fun y hy ↦
    ((hEFK_sm _ (ball_subset_closedBall (hr₁_sub (ball_subset_closedBall (hB0_map y hy))).1)).2.1.comp y
      (complexToE2.symm.toContinuousLinearEquiv.contDiff.contDiffAt.const_smul ε)).contDiffWithinAt
  have hKε_sm : ContDiffOn ℝ ∞ Kε B0 := fun y hy ↦
    ((hEFK_sm _ (ball_subset_closedBall (hr₁_sub (ball_subset_closedBall (hB0_map y hy))).1)).2.2.comp y
      (complexToE2.symm.toContinuousLinearEquiv.contDiff.contDiffAt.const_smul ε)).contDiffWithinAt
  have hEε_pos : ∀ y ∈ (B0 : Set E2), 0 < Eε y := fun y hy ↦
    (hr₁_sub (ball_subset_closedBall (hB0_map y hy))).2.1
  have hdetε_pos : ∀ y ∈ (B0 : Set E2), 0 < Eε y * Kε y - Fε y ^ 2 := fun y hy ↦
    (hr₁_sub (ball_subset_closedBall (hB0_map y hy))).2.2
  let φ₁ : E2 → ℝ := fun y ↦ (ψC (complexToE2.symm y)).re
  let φ₂ : E2 → ℝ := fun y ↦ (ψC (complexToE2.symm y)).im
  have hB0_sub_ball : ∀ y ∈ (B0 : Set E2), complexToE2.symm y ∈ ball (0 : ℂ) (1 + 1) := fun y hy ↦ by
    rw [mem_ball_zero_iff, complexToE2.symm.norm_map]
    have : ‖y‖ < 1 / 4 := by simpa [B0, mem_ball_zero_iff] using hy
    linarith
  have hφ₁_C1 : ContDiffOn ℝ 1 φ₁ B0 :=
    Complex.reCLM.contDiff.comp_contDiffOn (hψ_C1.comp complexToE2.symm.toContinuousLinearEquiv.contDiff.contDiffOn hB0_sub_ball)
  have hφ₂_C1 : ContDiffOn ℝ 1 φ₂ B0 :=
    Complex.imCLM.contDiff.comp_contDiffOn (hψ_C1.comp complexToE2.symm.toContinuousLinearEquiv.contDiff.contDiffOn hB0_sub_ball)
  have hCR_B0 : ∀ y ∈ (B0 : Set E2),
      let D := Real.sqrt (Eε y * Kε y - Fε y ^ 2)
      let a : Matrix (Fin 2) (Fin 2) ℝ := D⁻¹ • ![![Kε y, -Fε y], ![-Fε y, Eε y]]
      (a *ᵥ (∇ φ₂ y).ofLp) 0 = -(∇ φ₁ y).ofLp 1 ∧
      (a *ᵥ (∇ φ₂ y).ofLp) 1 = (∇ φ₁ y).ofLp 0 ∧
      (a *ᵥ (∇ φ₁ y).ofLp) 0 = (∇ φ₂ y).ofLp 1 ∧
      (a *ᵥ (∇ φ₁ y).ofLp) 1 = -(∇ φ₂ y).ofLp 0 := by
    intro y hy D a
    let z := complexToE2.symm y
    have hz_half : ‖z‖ ≤ 1 / 2 := by
      rw [complexToE2.symm.norm_map]
      have : ‖y‖ < 1 / 4 := by simpa [B0, mem_ball_zero_iff] using hy
      linarith
    have hz_cb : z ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff]; linarith
    have hJε_eq : Jε z = metricACS (Eε y) (Fε y) (Kε y) (hEε_pos y hy) (hdetε_pos y hy) := by
      have hcut : φ_cut z = z := hφ_cut_id z hz_half
      simp only [Jε, hcut, Eε, Fε, Kε, z]
    have hcl := hψ_clin z hz_cb
    have hcl_apply (v : ℂ) : fderiv ℝ ψC z (Jε z v) = Complex.I * fderiv ℝ ψC z v := by
      have := hcl.apply v
      simpa [TauCeti.AlmostComplexStructure.ofComplexModule_apply] using this
    have hdψ : DifferentiableAt ℝ ψC z :=
      (hψ_C1.contDiffAt (isOpen_ball.mem_nhds (hB0_sub_ball y hy))).differentiableAt one_ne_zero
    have hgr_re (i : Fin 2) : (∇ φ₁ y).ofLp i = (fderiv ℝ ψC z (if i = 0 then 1 else Complex.I)).re := by
      have h1 : ⟪∇ φ₁ y, EuclideanSpace.basisFun (Fin 2) ℝ i⟫ = fderiv ℝ φ₁ y (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
        rw [gradient, ← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
      have h2 : ⟪∇ φ₁ y, EuclideanSpace.basisFun (Fin 2) ℝ i⟫ = (∇ φ₁ y).ofLp i := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
      have hcomp_fd : HasFDerivAt φ₁
          (Complex.reCLM.comp ((fderiv ℝ ψC z).comp complexToE2.symm.toContinuousLinearEquiv.toContinuousLinearMap)) y :=
        Complex.reCLM.hasFDerivAt.comp y (hdψ.hasFDerivAt.comp y complexToE2.symm.toContinuousLinearEquiv.hasFDerivAt)
      rw [← h2, h1, hcomp_fd.fderiv]
      fin_cases i
      · change (fderiv ℝ ψC z (complexToE2.symm (EuclideanSpace.basisFun (Fin 2) ℝ 0))).re = _
        rw [← complexToE2_one, complexToE2.symm_apply_apply]; simp
      · change (fderiv ℝ ψC z (complexToE2.symm (EuclideanSpace.basisFun (Fin 2) ℝ 1))).re = _
        rw [← complexToE2_I, complexToE2.symm_apply_apply]; simp
    have hgr_im (i : Fin 2) : (∇ φ₂ y).ofLp i = (fderiv ℝ ψC z (if i = 0 then 1 else Complex.I)).im := by
      have h1 : ⟪∇ φ₂ y, EuclideanSpace.basisFun (Fin 2) ℝ i⟫ = fderiv ℝ φ₂ y (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
        rw [gradient, ← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
      have h2 : ⟪∇ φ₂ y, EuclideanSpace.basisFun (Fin 2) ℝ i⟫ = (∇ φ₂ y).ofLp i := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
      have hcomp_fd : HasFDerivAt φ₂
          (Complex.imCLM.comp ((fderiv ℝ ψC z).comp complexToE2.symm.toContinuousLinearEquiv.toContinuousLinearMap)) y :=
        Complex.imCLM.hasFDerivAt.comp y (hdψ.hasFDerivAt.comp y complexToE2.symm.toContinuousLinearEquiv.hasFDerivAt)
      rw [← h2, h1, hcomp_fd.fderiv]
      fin_cases i
      · change (fderiv ℝ ψC z (complexToE2.symm (EuclideanSpace.basisFun (Fin 2) ℝ 0))).im = _
        rw [← complexToE2_one, complexToE2.symm_apply_apply]; simp
      · change (fderiv ℝ ψC z (complexToE2.symm (EuclideanSpace.basisFun (Fin 2) ℝ 1))).im = _
        rw [← complexToE2_I, complexToE2.symm_apply_apply]; simp
    have hD_pos : 0 < D := Real.sqrt_pos.mpr (hdetε_pos y hy)
    have hc1 := hcl_apply 1
    have hcI := hcl_apply Complex.I
    rw [hJε_eq] at hc1 hcI
    have hexp1 : metricACS (Eε y) (Fε y) (Kε y) (hEε_pos y hy) (hdetε_pos y hy) 1 =
        (-Fε y / D) • (1 : ℂ) + (Eε y / D) • Complex.I := by
      apply Complex.ext <;> simp [metricACS, D]
    have hexpI : metricACS (Eε y) (Fε y) (Kε y) (hEε_pos y hy) (hdetε_pos y hy) Complex.I =
        (-Kε y / D) • (1 : ℂ) + (Fε y / D) • Complex.I := by
      apply Complex.ext <;> simp [metricACS, D]
    rw [hexp1, map_add, map_smul, map_smul] at hc1
    rw [hexpI, map_add, map_smul, map_smul] at hcI
    have h1r := congrArg Complex.re hc1; have h1i := congrArg Complex.im hc1
    have hIr := congrArg Complex.re hcI; have hIi := congrArg Complex.im hcI
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero,
      one_mul, zero_add] at h1r h1i hIr hIi
    field_simp [hD_pos.ne'] at h1r h1i hIr hIi
    have hr0 := hgr_re 0; have hr1 := hgr_re 1; have hi0 := hgr_im 0; have hi1 := hgr_im 1
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [ite_true, h10, ite_false] at hr0 hr1 hi0 hi1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, a, hr0, hr1, hi0, hi1]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hD_pos.ne'] <;> linarith
  -- Apply `UniformlyEllipticOn.exists_contDiffOn_ae_eq_of_contDiffOn` on `B0`.
  let aε : E2 → Matrix (Fin 2) (Fin 2) ℝ := fun y ↦
    (Real.sqrt (Eε y * Kε y - Fε y ^ 2))⁻¹ • ![![Kε y, -Fε y], ![-Fε y, Eε y]]
  have haε_sm : ∀ k l : Fin 2, ContDiffOn ℝ ∞ (fun y ↦ aε y k l) B0 := by
    intro k l
    have hD_sm : ContDiffOn ℝ ∞ (fun y ↦ (Real.sqrt (Eε y * Kε y - Fε y ^ 2))⁻¹) B0 :=
      fun y hy ↦ (((Real.contDiffAt_sqrt (hdetε_pos y hy).ne').comp y
        (((hEε_sm.contDiffAt (B0.isOpen.mem_nhds hy)).mul (hKε_sm.contDiffAt (B0.isOpen.mem_nhds hy))).sub
          ((hFε_sm.contDiffAt (B0.isOpen.mem_nhds hy)).pow 2))).inv (Real.sqrt_pos.mpr (hdetε_pos y hy)).ne').contDiffWithinAt
    fin_cases k <;> fin_cases l
    · exact hD_sm.mul hKε_sm
    · exact hD_sm.mul hFε_sm.neg
    · exact hD_sm.mul hFε_sm.neg
    · exact hD_sm.mul hEε_sm
  let B1 : Opens E2 := ⟨ball (0 : E2) (1 / 8), isOpen_ball⟩
  have hB1_cb : closedBall (0 : E2) (1 / 8) ⊆ (B0 : Set E2) := closedBall_subset_ball (by norm_num)
  have hB1_sub : B1 ≤ B0 := ball_subset_closedBall.trans hB1_cb
  have hUE_aε : ∃ lam Lam : ℝ, TauCeti.PDE.UniformlyEllipticOn (B1 : Set E2) aε lam Lam :=
    uniformlyEllipticOn_adjugate (fun _ ↦ rfl)
      (fun k l ↦ (haε_sm k l).continuousOn.mono hB1_cb)
      (fun y hy ↦ hEε_pos y (hB1_cb hy))
      (fun y hy ↦ hdetε_pos y (hB1_cb hy))
  obtain ⟨lam_e, Lam_e, hUE⟩ := hUE_aε
  have hsmooth_comp (isFirst : Bool) : ContDiffOn ℝ ∞ (if isFirst then φ₁ else φ₂) B1 := by
    let φc : E2 → ℝ := if isFirst then φ₁ else φ₂
    have hφc_C1 : ContDiffOn ℝ 1 φc B0 := by cases isFirst <;> [exact hφ₂_C1; exact hφ₁_C1]
    obtain ⟨uW, huW_val, huW_grad⟩ :=
      TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := B1) (p := 2)
        B0.isOpen hφc_C1 (isCompact_closedBall (0 : E2) (1 / 8)) ball_subset_closedBall hB1_cb
    let uB : TauCeti.W1p volume B1 2 := uW
    have hcoeff : MemLp (fun y ↦ TauCeti.PDE.energyIntegrand (aε y) 0 0) ⊤ (volume.restrict (B1 : Set E2)) := by
      have hcl_eq : closure (B1 : Set E2) = closedBall (0 : E2) (1 / 8) :=
        closure_ball (0 : E2) (by norm_num)
      have hcomp_cl : IsCompact (closure (B1 : Set E2)) := hcl_eq ▸ isCompact_closedBall _ _
      have ha_c : ContinuousOn aε (closure (B1 : Set E2)) := by
        rw [hcl_eq]
        exact continuousOn_pi.mpr fun k ↦ continuousOn_pi.mpr fun l ↦
          (haε_sm k l).continuousOn.mono hB1_cb
      exact TauCeti.PDE.memLp_energyIntegrand_of_continuousOn hcomp_cl ha_c continuousOn_const continuousOn_const
    have hweak_test : ∀ ψ : 𝓓(B1, ℝ),
        TauCeti.PDE.energyFormH1 aε 0 0 uB (TauCeti.W1p.ofTestFunctionₗ volume B1 2 ψ) =
          ∫ y in B1, (0 : ℝ) * TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume B1 2 ψ) y := by
      intro ψ
      simp only [zero_mul, integral_zero]
      have hgr := TauCeti.W1p.gradient_ofTestFunctionₗ (mu := volume) (Omega := B1) (p := 2) ψ
      have hgv := TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (2 : ENNReal) ψ
      have hgu : (TauCeti.W1p.gradient uB : E2 → E2) =ᵐ[volume.restrict (B1 : Set E2)] ∇ φc := huW_grad
      rw [TauCeti.PDE.energyFormH1_def, integral_congr_ae (by
        filter_upwards [hgr ▸ hgv, hgu] with y h1 h2
        simp only [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.driftForm_apply,
          TauCeti.PDE.massForm_apply, TauCeti.PDE.jetField_apply,
          TauCeti.PDE.matrixBilinearForm_apply, Pi.zero_apply, inner_zero_left, zero_mul, add_zero]
        rw [h1, h2])]
      have hsymm_dot : ∀ y : E2, (∇ (⇑ψ) y).ofLp ⬝ᵥ (aε y *ᵥ (∇ φc y).ofLp) =
          (∇ φc y).ofLp ⬝ᵥ (aε y *ᵥ (∇ (⇑ψ) y).ofLp) := fun y ↦ by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, aε, Pi.smul_apply,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      simp_rw [hsymm_dot]
      exact weak_div_harmonic_of_beltrami (hEε_sm.mono hB1_sub) (hFε_sm.mono hB1_sub) (hKε_sm.mono hB1_sub)
        (fun y hy ↦ hEε_pos y (hB1_sub hy)) (fun y hy ↦ hdetε_pos y (hB1_sub hy))
        (hφ₁_C1.mono hB1_sub) (hφ₂_C1.mono hB1_sub) (fun y hy ↦ hCR_B0 y (hB1_sub hy)) isFirst ψ
    have hweak : ∀ v : TauCeti.W1p0 volume B1 2,
        TauCeti.PDE.energyFormH1 aε 0 0 uB (v : TauCeti.W1p volume B1 2) =
          ∫ y in B1, (0 : ℝ) * TauCeti.W1p.value (v : TauCeti.W1p volume B1 2) y := by
      let L_lhs := TauCeti.PDE.energyFormH1L hcoeff uB
      have hs_closed : IsClosed {v : TauCeti.W1p volume B1 2 |
          TauCeti.PDE.energyFormH1 aε 0 0 uB v = ∫ y in B1, (0 : ℝ) * TauCeti.W1p.value v y} := by
        have : {v : TauCeti.W1p volume B1 2 |
            TauCeti.PDE.energyFormH1 aε 0 0 uB v = ∫ y in B1, (0 : ℝ) * TauCeti.W1p.value v y} =
            {v | L_lhs v = 0} := by
          ext v; simp only [mem_ofPred_eq, zero_mul, integral_zero, L_lhs,
            TauCeti.PDE.energyFormH1L_apply]; rfl
        rw [this]; exact isClosed_eq L_lhs.continuous continuous_const
      exact fun v ↦ TauCeti.w1p0Submodule_subset_of_isClosed hs_closed hweak_test v.2
    have hf_wkp : ∀ y ∈ (B1 : Set E2), ∃ V : Opens E2, y ∈ V ∧
        ∀ k, ∃ F : TauCeti.Wkp volume V 2 k,
          (TauCeti.Wkp.value k F : E2 → ℝ) =ᵐ[volume.restrict (V : Set E2)] fun _ ↦ (0 : ℝ) := by
      intro y hy
      obtain ⟨r, hr, hrB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (B1.isOpen.mem_nhds hy)
      refine ⟨⟨ball y r, isOpen_ball⟩, mem_ball_self hr, fun k ↦ ?_⟩
      exact TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (p := 2) k
        B1.isOpen contDiffOn_const (isCompact_closedBall y r) ball_subset_closedBall hrB
    obtain ⟨gS, hgS_sm, hgS_ae⟩ := hUE.exists_contDiffOn_ae_eq_of_contDiffOn
      (fun k l ↦ (haε_sm k l).mono hB1_sub) contDiffOn_const contDiffOn_const hf_wkp hweak
    have heq_B1 : EqOn φc gS B1 := by
      have hae := huW_val.symm.trans hgS_ae
      exact MeasureTheory.Measure.eqOn_of_ae_eq hae (hφc_C1.continuousOn.mono hB1_sub)
        hgS_sm.continuousOn (B1.isOpen.interior_eq.symm ▸ subset_closure)
    exact hgS_sm.congr heq_B1
  -- Step 6: assemble `C^∞` `PartialDiffeomorph` `e` centered at `p` and prove conformality.
  have hψ_sm_B1 : ContDiffOn ℝ ∞ (fun y : E2 ↦ complexToE2 (ψC (complexToE2.symm y))) B1 := by
    have h1 : ContDiffOn ℝ ∞ φ₁ B1 := by simpa using hsmooth_comp true
    have h2 : ContDiffOn ℝ ∞ φ₂ B1 := by simpa using hsmooth_comp false
    have h1c : ContDiffOn ℝ ∞ (fun y : E2 ↦ (φ₁ y : ℂ)) B1 :=
      (Complex.ofRealCLM.contDiff (n := ∞)).comp_contDiffOn h1
    have h2c : ContDiffOn ℝ ∞ (fun y : E2 ↦ (φ₂ y : ℂ)) B1 :=
      (Complex.ofRealCLM.contDiff (n := ∞)).comp_contDiffOn h2
    have hsum : ContDiffOn ℝ ∞ (fun y : E2 ↦ (φ₁ y : ℂ) + Complex.I * (φ₂ y : ℂ)) B1 :=
      h1c.add (contDiffOn_const.mul h2c)
    refine ((complexToE2.toContinuousLinearEquiv.contDiff (n := ∞)).comp_contDiffOn hsum).congr fun y _ ↦ ?_
    change complexToE2 (ψC (complexToE2.symm y)) = complexToE2 ((φ₁ y : ℂ) + Complex.I * (φ₂ y : ℂ))
    congr 1; apply Complex.ext <;> simp [φ₁, φ₂]
  let ψE : E2 → E2 := fun y ↦ complexToE2 (ψC (complexToE2.symm y))
  have hψE_zero : ψE 0 = 0 := by
    change complexToE2 (ψC (complexToE2.symm 0)) = 0
    rw [map_zero, hψ_zero, map_zero]
  have hψE_d0 : fderiv ℝ ψE 0 = ContinuousLinearMap.id ℝ E2 := by
    have hcl0 : ∀ v : ℂ, fderiv ℝ ψC 0 (Complex.I * v) = Complex.I * fderiv ℝ ψC 0 v := fun v ↦ by
      have := (hψ_clin 0 (mem_closedBall_self zero_le_one)).apply v
      have hJ0 : Jε 0 = TauCeti.AlmostComplexStructure.ofComplexModule ℂ := by
        simp only [Jε, hφ_cut_id 0 (by norm_num), smul_zero, hE0, hF0, hK0]
        exact metricACS_std
      simpa [hJ0, TauCeti.AlmostComplexStructure.ofComplexModule_apply] using this
    have hfd_id : fderiv ℝ ψC 0 = ContinuousLinearMap.id ℝ ℂ := by
      have h1 : fderiv ℝ ψC 0 1 = 1 := by
        have hw := hψ_d1
        rw [TauCeti.wirtingerDeriv_apply] at hw
        simp only [smul_eq_mul, mul_one] at hw
        have hI := hcl0 1; rw [mul_one] at hI
        rw [hI, ← mul_assoc, Complex.I_mul_I, neg_one_mul, sub_neg_eq_add] at hw
        linear_combination hw
      ext v
      have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
      conv_lhs => rw [hv]
      simp only [map_add, map_smul, h1, show fderiv ℝ ψC 0 Complex.I = Complex.I by
        simpa [h1] using hcl0 1, ContinuousLinearMap.id_apply]
      exact hv.symm
    have hdψ : DifferentiableAt ℝ ψC 0 :=
      (hψ_C1.contDiffAt (isOpen_ball.mem_nhds (by norm_num))).differentiableAt one_ne_zero
    have hcomp_fd : HasFDerivAt ψE
        (complexToE2.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((fderiv ℝ ψC 0).comp complexToE2.symm.toContinuousLinearEquiv.toContinuousLinearMap)) 0 :=
      complexToE2.toContinuousLinearEquiv.hasFDerivAt.comp (0 : E2)
        (hdψ.hasFDerivAt.comp (0 : E2) complexToE2.symm.toContinuousLinearEquiv.hasFDerivAt)
    rw [hcomp_fd.fderiv]
    ext y k
    simp [hfd_id]
  have hψE_strict : HasStrictFDerivAt ψE (ContinuousLinearEquiv.refl ℝ E2 : E2 →L[ℝ] E2) 0 := by
    have hsm : ContDiffAt ℝ ∞ ψE 0 := hψ_sm_B1.contDiffAt (B1.isOpen.mem_nhds (mem_ball_self (by norm_num)))
    have h := hsm.hasStrictFDerivAt_fderiv (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    rw [hψE_d0] at h
    exact h
  let locE0 : OpenPartialHomeomorph E2 E2 := hψE_strict.toOpenPartialHomeomorph ψE
  have h0_src : (0 : E2) ∈ locE0.source := hψE_strict.mem_toOpenPartialHomeomorph_source
  let bE : OrthonormalBasis (Fin 2) ℝ E2 := EuclideanSpace.basisFun (Fin 2) ℝ
  let detFn : E2 → ℝ := fun y ↦
    (fderiv ℝ ψE y (bE 0)).ofLp 0 * (fderiv ℝ ψE y (bE 1)).ofLp 1 -
    (fderiv ℝ ψE y (bE 0)).ofLp 1 * (fderiv ℝ ψE y (bE 1)).ofLp 0
  have hdet_cont : ContinuousOn detFn B1 := by
    have hfd_c : ContinuousOn (fderiv ℝ ψE) B1 := fun y hy ↦
      ((hψ_sm_B1.contDiffAt (B1.isOpen.mem_nhds hy)).continuousAt_fderiv (by simp : (∞ : WithTop ℕ∞) ≠ 0)).continuousWithinAt
    have hcol (i j : Fin 2) : ContinuousOn (fun y ↦ (fderiv ℝ ψE y (bE i)).ofLp j) B1 :=
      ((EuclideanSpace.proj j).continuous.comp (ContinuousLinearMap.apply ℝ E2 (bE i)).continuous).comp_continuousOn hfd_c
    exact ((hcol 0 0).mul (hcol 1 1)).sub ((hcol 0 1).mul (hcol 1 0))
  let W_E' : Set E2 := locE0.source ∩ ((B1 : Set E2) ∩ detFn ⁻¹' {0}ᶜ)
  have hW_E'_open : IsOpen W_E' :=
    locE0.open_source.inter (hdet_cont.isOpen_inter_preimage B1.isOpen isOpen_compl_singleton)
  have h0_W' : (0 : E2) ∈ W_E' := by
    refine ⟨h0_src, mem_ball_self (by norm_num), ?_⟩
    simp [detFn, hψE_d0, bE, EuclideanSpace.basisFun_apply]
  let locE' : OpenPartialHomeomorph E2 E2 := locE0.restrOpen W_E' hW_E'_open
  have hloc'_d : ContDiffOn ℝ ∞ locE' locE'.source := fun y hy ↦
    (hψ_sm_B1.contDiffAt (B1.isOpen.mem_nhds hy.2.2.1)).contDiffWithinAt
  have hloc'_inv_d : ContDiffOn ℝ ∞ locE'.symm locE'.target := by
    intro w hw
    let y : E2 := locE'.symm w
    have hy : y ∈ locE'.source := locE'.map_target hw
    have hyB : y ∈ (B1 : Set E2) := hy.2.2.1
    have hdet_ne : detFn y ≠ 0 := hy.2.2.2
    have hli : Function.Injective (fderiv ℝ ψE y).toLinearMap := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hv_eq : v = v.ofLp 0 • bE 0 + v.ofLp 1 • bE 1 := by
        apply (EuclideanSpace.equiv (Fin 2) ℝ).injective; ext i; fin_cases i <;> simp [bE, EuclideanSpace.basisFun_apply]
      have h0 : v.ofLp 0 * (fderiv ℝ ψE y (bE 0)).ofLp 0 + v.ofLp 1 * (fderiv ℝ ψE y (bE 1)).ofLp 0 = 0 := by
        have := congrArg (fun u : E2 ↦ u.ofLp 0) hv
        rw [show (fderiv ℝ ψE y).toLinearMap v = fderiv ℝ ψE y v from rfl, hv_eq, map_add, map_smul, map_smul] at this
        simpa using this
      have h1 : v.ofLp 0 * (fderiv ℝ ψE y (bE 0)).ofLp 1 + v.ofLp 1 * (fderiv ℝ ψE y (bE 1)).ofLp 1 = 0 := by
        have := congrArg (fun u : E2 ↦ u.ofLp 1) hv
        rw [show (fderiv ℝ ψE y).toLinearMap v = fderiv ℝ ψE y v from rfl, hv_eq, map_add, map_smul, map_smul] at this
        simpa using this
      have hv0 : v.ofLp 0 = 0 := by
        have : v.ofLp 0 * detFn y = 0 := by dsimp only [detFn]; linear_combination (fderiv ℝ ψE y (bE 1)).ofLp 1 * h0 - (fderiv ℝ ψE y (bE 1)).ofLp 0 * h1
        exact (mul_eq_zero.mp this).resolve_right hdet_ne
      have hv1 : v.ofLp 1 = 0 := by
        have : v.ofLp 1 * detFn y = 0 := by dsimp only [detFn]; linear_combination (fderiv ℝ ψE y (bE 0)).ofLp 0 * h1 - (fderiv ℝ ψE y (bE 0)).ofLp 1 * h0
        exact (mul_eq_zero.mp this).resolve_right hdet_ne
      apply (EuclideanSpace.equiv (Fin 2) ℝ).injective; ext i; fin_cases i <;> simp [hv0, hv1]
    have hsurj : Function.Surjective (fderiv ℝ ψE y).toLinearMap :=
      LinearMap.injective_iff_surjective.mp hli
    let eLin : E2 ≃L[ℝ] E2 :=
      (LinearEquiv.ofBijective (fderiv ℝ ψE y).toLinearMap ⟨hli, hsurj⟩).toContinuousLinearEquiv
    have hsm_y : ContDiffAt ℝ ∞ ψE y := hψ_sm_B1.contDiffAt (B1.isOpen.mem_nhds hyB)
    have hfd_y : HasFDerivAt ψE (eLin : E2 →L[ℝ] E2) y := (hsm_y.differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasFDerivAt
    have hinv_sm : ContDiffAt ℝ ∞ (hsm_y.localInverse hfd_y (by simp : (∞ : WithTop ℕ∞) ≠ 0)) (ψE y) :=
      hsm_y.to_localInverse hfd_y (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    let hloc_y : OpenPartialHomeomorph E2 E2 := hsm_y.toOpenPartialHomeomorph ψE hfd_y (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hev_eq : (locE'.symm : E2 → E2) =ᶠ[𝓝 w] hsm_y.localInverse hfd_y (by simp : (∞ : WithTop ℕ∞) ≠ 0) := by
      have hcont := locE'.continuousOn_symm.continuousAt (locE'.open_target.mem_nhds hw)
      have hmem_s : y ∈ hloc_y.source := hsm_y.mem_toOpenPartialHomeomorph_source hfd_y (by simp : (∞ : WithTop ℕ∞) ≠ 0)
      have h1 : ∀ᶠ z in 𝓝 w, z ∈ locE'.target ∧ locE'.symm z ∈ hloc_y.source :=
        Filter.inter_mem (locE'.open_target.mem_nhds hw)
          (hcont.preimage_mem_nhds (by simpa [y] using hloc_y.open_source.mem_nhds hmem_s))
      filter_upwards [h1] with z ⟨hzt, hzs⟩
      have hli_eq : hloc_y.symm (hloc_y (locE'.symm z)) = locE'.symm z := hloc_y.left_inv hzs
      have hfun_eq : hloc_y (locE'.symm z) = z := locE'.right_inv hzt
      rw [hfun_eq] at hli_eq
      exact hli_eq.symm
    have hwy : ψE y = w := locE'.right_inv hw
    rw [hwy] at hinv_sm
    exact (hinv_sm.congr_of_eventuallyEq hev_eq).contDiffWithinAt
  -- Compose `c₀(x) ↦ ε⁻¹ • complexToE2 (L0.symm (c₀ x - c₀ p))` with `locE'`.
  let preMap : DoubleE2 C → E2 := fun x ↦ ε⁻¹ • complexToE2 (L0.symm (c₀ x - c₀ p))
  let preInv : E2 → DoubleE2 C := fun y ↦ q₀ (ε • complexToE2.symm y)
  have haff_c : Continuous (fun t : E2 ↦ ε⁻¹ • complexToE2 (L0.symm (t - c₀ p))) := by
    have h1 : Continuous (fun t : E2 ↦ t - c₀ p) := continuous_id.sub continuous_const
    exact (complexToE2.continuous.comp (L0.symm.continuous.comp h1)).const_smul ε⁻¹
  have hpre_contOn : ContinuousOn preMap c₀.source :=
    haff_c.comp_continuousOn (continuousOn_extChartAt (I := I2) p)
  have hpre_src_open : IsOpen (c₀.source ∩ preMap ⁻¹' locE'.source) :=
    hpre_contOn.isOpen_inter_preimage (isOpen_extChartAt_source p) locE'.open_source
  let eHom : OpenPartialHomeomorph (DoubleE2 C) E2 :=
    { toFun := fun x ↦ locE' (preMap x)
      invFun := fun w ↦ preInv (locE'.symm w)
      source := c₀.source ∩ preMap ⁻¹' locE'.source
      target := locE'.target
      map_source' := fun x hx ↦ locE'.map_source hx.2
      map_target' := fun w hw ↦ by
        have hy : locE'.symm w ∈ locE'.source := locE'.map_target hw
        have hyB : locE'.symm w ∈ (B1 : Set E2) := hy.2.2.1
        have hmem_r1 : ε • complexToE2.symm (locE'.symm w) ∈ ball (0 : ℂ) r₁ :=
          hB0_map _ (hB1_sub hyB)
        have hmem_tgt : c₀ p + L0 (ε • complexToE2.symm (locE'.symm w)) ∈ c₀.target :=
          hr₀_sub (ball_subset_closedBall (hr₁_sub (ball_subset_closedBall hmem_r1)).1)
        refine ⟨c₀.map_target hmem_tgt, ?_⟩
        change ε⁻¹ • complexToE2 (L0.symm (c₀ (c₀.symm (c₀ p + L0 (ε • complexToE2.symm (locE'.symm w)))) - c₀ p)) ∈ locE'.source
        rw [c₀.right_inv hmem_tgt, add_sub_cancel_left, L0.symm_apply_apply,
          map_smul, complexToE2.apply_symm_apply, smul_smul, inv_mul_cancel₀ hε_pos.ne', one_smul]
        exact hy
      left_inv' := fun x hx ↦ by
        change c₀.symm (c₀ p + L0 (ε • complexToE2.symm (locE'.symm (locE' (preMap x))))) = x
        rw [locE'.left_inv hx.2]
        simp only [preMap, map_smul, complexToE2.symm_apply_apply, smul_smul,
          mul_inv_cancel₀ hε_pos.ne', one_smul, L0.apply_symm_apply, add_sub_cancel, c₀.left_inv hx.1]
      right_inv' := fun w hw ↦ by
        have hy : locE'.symm w ∈ locE'.source := locE'.map_target hw
        have hmem_r1 : ε • complexToE2.symm (locE'.symm w) ∈ ball (0 : ℂ) r₁ :=
          hB0_map _ (hB1_sub hy.2.2.1)
        have hmem_tgt : c₀ p + L0 (ε • complexToE2.symm (locE'.symm w)) ∈ c₀.target :=
          hr₀_sub (ball_subset_closedBall (hr₁_sub (ball_subset_closedBall hmem_r1)).1)
        change locE' (ε⁻¹ • complexToE2 (L0.symm (c₀ (c₀.symm (c₀ p + L0 (ε • complexToE2.symm (locE'.symm w)))) - c₀ p))) = w
        rw [c₀.right_inv hmem_tgt, add_sub_cancel_left, L0.symm_apply_apply,
          map_smul, complexToE2.apply_symm_apply, smul_smul, inv_mul_cancel₀ hε_pos.ne', one_smul]
        exact locE'.right_inv hw
      open_source := hpre_src_open
      open_target := locE'.open_target
      continuousOn_toFun := locE'.continuousOn.comp (hpre_contOn.mono inter_subset_left) (fun _ hx ↦ hx.2)
      continuousOn_invFun := fun w hw ↦ by
        have hy : locE'.symm w ∈ locE'.source := locE'.map_target hw
        have hmem_r1 : ε • complexToE2.symm (locE'.symm w) ∈ ball (0 : ℂ) r₁ :=
          hB0_map _ (hB1_sub hy.2.2.1)
        have hlin_c : Continuous (fun y : E2 ↦ ε • complexToE2.symm y) :=
          complexToE2.symm.continuous.const_smul ε
        have hpre_c : ContinuousAt preInv (locE'.symm w) :=
          ContinuousAt.comp (g := q₀) (f := fun y : E2 ↦ ε • complexToE2.symm y)
            ((hdq₀_at _ (ball_subset_closedBall (hr₁_sub (ball_subset_closedBall hmem_r1)).1)).continuousAt)
            hlin_c.continuousAt
        exact (hpre_c.comp (locE'.continuousOn_symm.continuousAt (locE'.open_target.mem_nhds hw))).continuousWithinAt }
  let e : PartialDiffeomorph I2 I2 (DoubleE2 C) E2 ∞ :=
    { toPartialEquiv := eHom.toPartialEquiv
      open_source := eHom.open_source
      open_target := eHom.open_target
      contMDiffOn_toFun := by
        intro x hx
        have hpre_sm : ContMDiffAt I2 I2 ∞ preMap x := by
          have hc_at : ContMDiffAt I2 I2 ∞ c₀ x :=
            (contMDiffOn_extChartAt (I := I2) (n := ∞) (x := p)).contMDiffAt
              (((chartAt E2 p).open_source).mem_nhds (by have := hx.1; rwa [extChartAt_source] at this))
          have haff_sm : ContDiff ℝ ∞ (fun t : E2 ↦ ε⁻¹ • complexToE2 (L0.symm (t - c₀ p))) :=
            (complexToE2.toContinuousLinearEquiv.contDiff.comp
              (L0.symm.contDiff.comp (contDiff_id.sub contDiff_const))).const_smul ε⁻¹
          exact (haff_sm.contMDiff.contMDiffAt).comp x hc_at
        exact ((hloc'_d.contDiffAt (locE'.open_source.mem_nhds hx.2)).contMDiffAt.comp x hpre_sm).contMDiffWithinAt
      contMDiffOn_invFun := by
        intro w hw
        have hy : locE'.symm w ∈ locE'.source := locE'.map_target hw
        have hmem_r1 : ε • complexToE2.symm (locE'.symm w) ∈ ball (0 : ℂ) r₁ :=
          hB0_map _ (hB1_sub hy.2.2.1)
        have hlin_sm : ContMDiffAt I2 IC ∞ (fun y : E2 ↦ ε • complexToE2.symm y) (locE'.symm w) :=
          ((complexToE2.symm.toContinuousLinearEquiv.contDiff.const_smul ε).contMDiff).contMDiffAt
        have hpre_sm : ContMDiffAt I2 I2 ∞ preInv (locE'.symm w) :=
          ContMDiffAt.comp (g := q₀) (f := fun y : E2 ↦ ε • complexToE2.symm y) (locE'.symm w)
            (hdq₀_at _ (ball_subset_closedBall (hr₁_sub (ball_subset_closedBall hmem_r1)).1)) hlin_sm
        exact (hpre_sm.comp w (hloc'_inv_d.contDiffAt (locE'.open_target.mem_nhds hw)).contMDiffAt).contMDiffWithinAt }
  have hp_e : p ∈ e.source := ⟨hp_src, by change preMap p ∈ locE'.source; simp only [preMap, sub_self, map_zero, smul_zero]; exact ⟨h0_src, h0_W'⟩⟩
  have hep_zero : e p = 0 := by change locE' (preMap p) = 0; simp only [preMap, sub_self, map_zero, smul_zero]; exact hψE_zero
  -- Conformal factor `lam y := S.metric.inner (e.symm y) (mfderiv e.symm y e₁) (mfderiv e.symm y e₁)`.
  let e1E : E2 := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let lam : E2 → ℝ := fun y ↦ S.metric.inner (e.symm y) (mfderiv I2 I2 e.symm y e1E) (mfderiv I2 I2 e.symm y e1E)
  refine ⟨e, lam, hp_e, hep_zero, ?_, ?_⟩
  · intro y hy
    have hne : mfderiv I2 I2 e.symm y e1E ≠ 0 := by
      intro h0
      have hd1 : MDifferentiableAt I2 I2 e.symm y :=
        (e.symm.contMDiffOn.contMDiffAt (e.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
      have hd2 : MDifferentiableAt I2 I2 e (e.symm y) :=
        (e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds (e.map_target hy))).mdifferentiableAt (by simp)
      have hid : (e ∘ e.symm) =ᶠ[𝓝 y] id :=
        Filter.Eventually.mono (e.open_target.mem_nhds hy) fun w hw ↦ e.toPartialEquiv.right_inv hw
      have heq := (hid.mfderiv_eq (I := I2) (I' := I2)).symm.trans (mfderiv_comp y hd2 hd1)
      rw [mfderiv_id] at heq
      have h1 : e1E = 0 := by
        have := congrArg (fun T : E2 →L[ℝ] E2 ↦ T e1E) heq
        have hstep : (tangentSpaceCast I2 (id y) ((e.toPartialEquiv ∘ e.symm.toPartialEquiv) y)) e1E =
            mfderiv I2 I2 e (e.symm y) (mfderiv I2 I2 e.symm y e1E) := this
        rw [h0, map_zero] at hstep
        have hcast : (tangentSpaceCast I2 (id y) ((e.toPartialEquiv ∘ e.symm.toPartialEquiv) y)) e1E = e1E := by
          have hr : (e.toPartialEquiv ∘ e.symm.toPartialEquiv) y = id y := e.toPartialEquiv.right_inv hy
          generalize hq : (e.toPartialEquiv ∘ e.symm.toPartialEquiv) y = y' at hr ⊢
          subst hr; rfl
        rw [hcast] at hstep; exact hstep
      have : ‖e1E‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0
      rw [h1, norm_zero] at this; norm_num at this
    exact S.metric.pos (e.symm y) _ hne
  · intro y hy v w
    let u₀ : E2 := locE'.symm y
    have hu₀ : u₀ ∈ locE'.source := locE'.map_target hy
    have hu₀_B1 : u₀ ∈ (B1 : Set E2) := hu₀.2.2.1
    let z : ℂ := complexToE2.symm u₀
    have hz_half : ‖z‖ ≤ 1 / 2 := by
      rw [complexToE2.symm.norm_map]
      have : ‖u₀‖ < 1 / 8 := by simpa [B1, mem_ball_zero_iff] using hu₀_B1
      linarith
    have hz_cb : z ∈ closedBall (0 : ℂ) 1 := by rw [mem_closedBall_zero_iff]; linarith
    have hE_p := hEε_pos u₀ (hB1_sub hu₀_B1)
    have hdet_p := hdetε_pos u₀ (hB1_sub hu₀_B1)
    set D := Real.sqrt (Eε u₀ * Kε u₀ - Fε u₀ ^ 2)
    have hD_pos : 0 < D := Real.sqrt_pos.mpr hdet_p
    have hD2 : D ^ 2 = Eε u₀ * Kε u₀ - Fε u₀ ^ 2 := Real.sq_sqrt hdet_p.le
    -- Pushforward of `g` along `preInv ∘ complexToE2` gives the metric `[[Eε, Fε], [Fε, Kε]]` scaled by `ε²`.
    -- `dψC` maps `Jε z` to `i`, so `dψC` maps any `Jε`-orthogonal equal-length pair `{a, Jε z a}`
    -- to an `i`-orthogonal equal-length pair `{dψC a, i dψC a}`!
    have hconf_C (a b : ℂ) :
        ε ^ 2 * (Eε u₀ * a.re * b.re + Fε u₀ * (a.re * b.im + a.im * b.re) + Kε u₀ * a.im * b.im) =
          (ε ^ 2 * Eε u₀ / Complex.normSq (fderiv ℝ ψC z 1)) *
            ((fderiv ℝ ψC z a).re * (fderiv ℝ ψC z b).re +
              (fderiv ℝ ψC z a).im * (fderiv ℝ ψC z b).im) := by
      let Jz := metricACS (Eε u₀) (Fε u₀) (Kε u₀) hE_p hdet_p
      have hJε_eq : Jε z = Jz := by simp only [Jε, hφ_cut_id z hz_half, Eε, Fε, Kε, z, Jz]
      have hcl := hψ_clin z hz_cb
      have hJz1 : Jz 1 = ⟨-Fε u₀ / D, Eε u₀ / D⟩ := by apply Complex.ext <;> simp [Jz, metricACS, D]
      have hJ1 : fderiv ℝ ψC z (Jz 1) = Complex.I * fderiv ℝ ψC z 1 := by
        have := hcl.apply 1; rw [hJε_eq] at this
        simpa [TauCeti.AlmostComplexStructure.ofComplexModule_apply] using this
      have hdecomp (t : ℂ) : t = (t.re + Fε u₀ / Eε u₀ * t.im) • (1 : ℂ) + (D / Eε u₀ * t.im) • (Jz 1) := by
        rw [hJz1]; apply Complex.ext
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, mul_one, sub_zero, zero_mul]
          field_simp [hE_p.ne', hD_pos.ne']; ring
        · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, mul_one, add_zero, zero_mul]
          field_simp [hE_p.ne', hD_pos.ne']; ring
      have hft (t : ℂ) : fderiv ℝ ψC z t =
          (((t.re + Fε u₀ / Eε u₀ * t.im) : ℝ) + Complex.I * ((D / Eε u₀ * t.im) : ℝ)) * fderiv ℝ ψC z 1 := by
        conv_lhs => rw [hdecomp t]
        rw [map_add, map_smul, map_smul, hJ1]
        simp [Complex.real_smul]; ring
      have hnorm_ne : Complex.normSq (fderiv ℝ ψC z 1) ≠ 0 := by
        intro h0
        have hz1 : fderiv ℝ ψC z 1 = 0 := Complex.normSq_eq_zero.mp h0
        have hdet0 : detFn u₀ = 0 := by
          have hb0 : fderiv ℝ ψE u₀ (bE 0) = 0 := by
            have hdψ : DifferentiableAt ℝ ψC z :=
              (hψ_C1.contDiffAt (isOpen_ball.mem_nhds (hB0_sub_ball u₀ (hB1_sub hu₀_B1)))).differentiableAt one_ne_zero
            have hc := (complexToE2.toContinuousLinearEquiv.hasFDerivAt.comp u₀
              (hdψ.hasFDerivAt.comp u₀ complexToE2.symm.toContinuousLinearEquiv.hasFDerivAt)).fderiv
            have hap := congrArg (fun L : E2 →L[ℝ] E2 ↦ L (complexToE2 1)) hc
            have hc1 : complexToE2 1 = bE 0 := by
              apply (EuclideanSpace.equiv (Fin 2) ℝ).injective; ext i
              fin_cases i <;> simp [bE, EuclideanSpace.basisFun_apply]
            have hsym1 : complexToE2.symm (bE 0) = 1 := by rw [← hc1, complexToE2.symm_apply_apply]
            have hfeq : (⇑(complexToE2.toContinuousLinearEquiv) ∘ ψC ∘ ⇑(complexToE2.symm.toContinuousLinearEquiv)) = ψE := rfl
            rw [hfeq, hc1] at hap
            change fderiv ℝ ψE u₀ (bE 0) = complexToE2 (fderiv ℝ ψC z (complexToE2.symm (bE 0))) at hap
            rw [hsym1, hz1, complexToE2.map_zero] at hap
            exact hap
          simp [detFn, hb0]
        exact hu₀.2.2.2 hdet0
      rw [hft a, hft b]
      have hmul (c₁ c₂ d : ℂ) :
          (c₁ * d).re * (c₂ * d).re + (c₁ * d).im * (c₂ * d).im =
            Complex.normSq d * (c₁.re * c₂.re + c₁.im * c₂.im) := by
        simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]; ring
      rw [hmul]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero,
        one_mul, zero_add, add_zero]
      field_simp [hnorm_ne, hE_p.ne', hD_pos.ne']
      rw [show D ^ 2 = Eε u₀ * Kε u₀ - Fε u₀ ^ 2 from hD2]
      ring
    have hpull (ξ : TangentSpace I2 (e.symm y)) :
        mfderiv I2 I2 e (e.symm y) ξ =
          complexToE2 (fderiv ℝ ψC z (ε⁻¹ • L0.symm (mfderiv I2 I2 c₀ (e.symm y) ξ))) := by
      have hxs : e.symm y ∈ c₀.source := (e.map_target hy).1
      have hc_at : MDifferentiableAt I2 I2 c₀ (e.symm y) :=
        ((contMDiffOn_extChartAt (I := I2) (n := ∞) (x := p)).contMDiffAt
          (((chartAt E2 p).open_source).mem_nhds (by rwa [extChartAt_source] at hxs))).mdifferentiableAt (by simp)
      let aff : E2 → E2 := fun t ↦ ε⁻¹ • complexToE2 (L0.symm (t - c₀ p))
      have haff_d_at : MDifferentiableAt I2 I2 aff (c₀ (e.symm y)) :=
        (((complexToE2.toContinuousLinearEquiv.contDiff.comp
          (L0.symm.contDiff.comp (contDiff_id.sub contDiff_const))).const_smul ε⁻¹).of_le le_top).contMDiff (n := ∞)
          |>.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
      have h1 : MDifferentiableAt I2 I2 preMap (e.symm y) := haff_d_at.comp (e.symm y) hc_at
      have h2 : MDifferentiableAt I2 I2 locE' (preMap (e.symm y)) :=
        (hloc'_d.contDiffAt (locE'.open_source.mem_nhds (e.map_target hy).2)).contMDiffAt.mdifferentiableAt (by simp)
      have hcomp := mfderiv_comp (e.symm y) h2 h1
      have hap := congrArg (fun L : TangentSpace I2 (e.symm y) →L[ℝ] E2 ↦ L ξ) hcomp
      change mfderiv I2 I2 (↑locE' ∘ preMap) (e.symm y) ξ = _ at hap
      have hpre_eq : preMap (e.symm y) = u₀ := by
        change ε⁻¹ • complexToE2 (L0.symm (c₀ (q₀ (ε • complexToE2.symm u₀)) - c₀ p)) = u₀
        have hr1 : ε • complexToE2.symm u₀ ∈ ball (0 : ℂ) r₁ := hB0_map _ (hB1_sub hu₀_B1)
        have htgt : c₀ p + L0 (ε • complexToE2.symm u₀) ∈ c₀.target :=
          hr₀_sub (ball_subset_closedBall (hr₁_sub (ball_subset_closedBall hr1)).1)
        rw [show q₀ (ε • complexToE2.symm u₀) = c₀.symm (c₀ p + L0 (ε • complexToE2.symm u₀)) from rfl,
          c₀.right_inv htgt, add_sub_cancel_left, L0.symm_apply_apply, map_smul,
          complexToE2.apply_symm_apply, smul_smul, inv_mul_cancel₀ hε_pos.ne', one_smul]
      have hloc_d : mfderiv I2 I2 locE' (preMap (e.symm y)) = fderiv ℝ ψE u₀ := by
        rw [hpre_eq, mfderiv_eq_fderiv]; rfl
      have hpre_d : mfderiv I2 I2 preMap (e.symm y) ξ =
          ε⁻¹ • complexToE2 (L0.symm (mfderiv I2 I2 c₀ (e.symm y) ξ)) := by
        have hcm2 := mfderiv_comp (e.symm y) haff_d_at hc_at
        have haff_d : mfderiv I2 I2 aff (c₀ (e.symm y)) =
            ε⁻¹ • (complexToE2.toContinuousLinearEquiv.toContinuousLinearMap.comp L0.symm.toContinuousLinearMap) := by
          rw [mfderiv_eq_fderiv]
          have h := (hasFDerivAt_id (𝕜 := ℝ) (c₀ (e.symm y))).sub (hasFDerivAt_const (𝕜 := ℝ) (c₀ p) (c₀ (e.symm y)))
          have h' := (complexToE2.toContinuousLinearEquiv.hasFDerivAt.comp (c₀ (e.symm y))
            (L0.symm.hasFDerivAt.comp (c₀ (e.symm y)) h)).const_smul ε⁻¹
          have hfd_eq : fderiv ℝ aff (c₀ (e.symm y)) =
              ε⁻¹ • (complexToE2.toContinuousLinearEquiv.toContinuousLinearMap.comp L0.symm.toContinuousLinearMap) := by
            refine (h'.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by rfl) |>.congr_fderiv ?_).fderiv
            ext v; simp
          ext v; exact congrArg (fun L : E2 →L[ℝ] E2 ↦ L v) hfd_eq
        have hstep := congrArg (fun L : TangentSpace I2 (e.symm y) →L[ℝ] E2 ↦ L ξ) hcm2
        have hstep' : mfderiv I2 I2 (aff ∘ c₀) (e.symm y) ξ =
            mfderiv I2 I2 aff (c₀ (e.symm y)) (mfderiv I2 I2 c₀ (e.symm y) ξ) := hstep
        rw [haff_d] at hstep'
        exact hstep'
      change mfderiv I2 I2 (↑locE' ∘ preMap) (e.symm y) ξ = _
      have hap' : mfderiv I2 I2 (↑locE' ∘ preMap) (e.symm y) ξ =
          fderiv ℝ ψE u₀ (ε⁻¹ • complexToE2 (L0.symm (mfderiv I2 I2 c₀ (e.symm y) ξ))) := by
        have hstep : mfderiv I2 I2 (↑locE' ∘ preMap) (e.symm y) ξ =
            mfderiv I2 I2 locE' (preMap (e.symm y)) (mfderiv I2 I2 preMap (e.symm y) ξ) := hap
        rw [hstep, hloc_d, hpre_d]; rfl
      have hdψ : DifferentiableAt ℝ ψC z :=
        (hψ_C1.contDiffAt (isOpen_ball.mem_nhds (hB0_sub_ball u₀ (hB1_sub hu₀_B1)))).differentiableAt one_ne_zero
      have hψE_d := (complexToE2.toContinuousLinearEquiv.hasFDerivAt.comp u₀
        (hdψ.hasFDerivAt.comp u₀ complexToE2.symm.toContinuousLinearEquiv.hasFDerivAt)).fderiv
      have hstep_d := congrArg (fun L : E2 →L[ℝ] E2 ↦ L (ε⁻¹ • complexToE2 (L0.symm (mfderiv I2 I2 c₀ (e.symm y) ξ)))) hψE_d
      have hzeq : complexToE2.symm u₀ = z := rfl
      refine hap'.trans ?_
      change fderiv ℝ (⇑(complexToE2.toContinuousLinearEquiv) ∘ ψC ∘ ⇑(complexToE2.symm.toContinuousLinearEquiv)) u₀ _ = _
      rw [hstep_d]
      change complexToE2 (fderiv ℝ ψC (complexToE2.symm u₀)
        (complexToE2.symm (ε⁻¹ • complexToE2 (L0.symm (mfderiv I2 I2 c₀ (e.symm y) ξ))))) = _
      rw [hzeq, map_smul, complexToE2.symm_apply_apply]
    have hpush_g (ξ₁ ξ₂ : TangentSpace I2 (e.symm y)) :
        let a := ε⁻¹ • L0.symm (mfderiv I2 I2 c₀ (e.symm y) ξ₁)
        let b := ε⁻¹ • L0.symm (mfderiv I2 I2 c₀ (e.symm y) ξ₂)
        S.metric.inner (e.symm y) ξ₁ ξ₂ =
          ε ^ 2 * (Eε u₀ * a.re * b.re + Fε u₀ * (a.re * b.im + a.im * b.re) + Kε u₀ * a.im * b.im) := by
      intro a b
      have hxs : e.symm y ∈ c₀.source := (e.map_target hy).1
      have hq_eq : q₀ (ε • z) = e.symm y := rfl
      have hcast_eq : ∀ {a₁ b₁ : DoubleE2 C} (h : a₁ = b₁) (u : TangentSpace I2 a₁),
          tangentSpaceCast I2 a₁ b₁ u = h ▸ u := by
        rintro a₁ _ rfl _; rfl
      have hinv (ξ : TangentSpace I2 (e.symm y)) :
          mfderiv IC I2 q₀ (ε • z) (ε • (ε⁻¹ • L0.symm (mfderiv I2 I2 c₀ (e.symm y) ξ))) =
            tangentSpaceCast I2 (e.symm y) (q₀ (ε • z)) ξ := by
        rw [smul_smul, mul_inv_cancel₀ hε_pos.ne', one_smul]
        have hr1 : ε • z ∈ ball (0 : ℂ) r₁ := hB0_map _ (hB1_sub hu₀_B1)
        have h1 : MDifferentiableAt IC I2 (fun t : ℂ ↦ c₀ p + L0 t) (ε • z) :=
          ((contDiff_const.add L0.contDiff).contMDiff (n := ∞)).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
        have h2 : MDifferentiableAt I2 I2 c₀.symm (c₀ p + L0 (ε • z)) :=
          ((contMDiffOn_extChartAt_symm (I := I2) (n := ∞) p).contMDiffAt
            ((isOpen_extChartAt_target p).mem_nhds
              (hr₀_sub (ball_subset_closedBall (hr₁_sub (ball_subset_closedBall hr1)).1)))).mdifferentiableAt (by simp)
        have hcm := mfderiv_comp (ε • z) h2 h1
        have hap := congrArg (fun L : ℂ →L[ℝ] TangentSpace I2 (q₀ (ε • z)) ↦ L (L0.symm (mfderiv I2 I2 c₀ (e.symm y) ξ))) hcm
        have haff : mfderiv IC I2 (fun t : ℂ ↦ c₀ p + L0 t) (ε • z) (L0.symm (mfderiv I2 I2 c₀ (e.symm y) ξ)) =
            mfderiv I2 I2 c₀ (e.symm y) ξ := by
          rw [mfderiv_eq_fderiv]
          have hd := ((hasFDerivAt_const (c₀ p) (ε • z)).add L0.hasFDerivAt).fderiv
          have hfeq : fderiv ℝ (fun t : ℂ ↦ c₀ p + L0 t) (ε • z) = L0.toContinuousLinearMap := by
            have hd' : fderiv ℝ (fun t : ℂ ↦ c₀ p + L0 t) (ε • z) = (0 : ℂ →L[ℝ] E2) + L0.toContinuousLinearMap := hd
            rwa [zero_add] at hd'
          change fderiv ℝ (fun t : ℂ ↦ c₀ p + L0 t) (ε • z) (L0.symm (mfderiv I2 I2 c₀ (e.symm y) ξ)) = _
          rw [hfeq]; exact L0.apply_symm_apply _
        have hce : c₀ (e.symm y) = c₀ p + L0 (ε • z) := by
          have hr1' := hr₀_sub (ball_subset_closedBall (hr₁_sub (ball_subset_closedBall hr1)).1)
          exact c₀.right_inv hr1'
        have hid : (c₀.symm ∘ c₀) =ᶠ[𝓝 (e.symm y)] id :=
          Filter.Eventually.mono ((isOpen_extChartAt_source p).mem_nhds hxs) fun q hq ↦ c₀.left_inv hq
        have hc_d : MDifferentiableAt I2 I2 c₀ (e.symm y) :=
          ((contMDiffOn_extChartAt (I := I2) (n := ∞) (x := p)).contMDiffAt
            (((chartAt E2 p).open_source).mem_nhds (by rwa [extChartAt_source] at hxs))).mdifferentiableAt (by simp)
        have hcs_d : MDifferentiableAt I2 I2 c₀.symm (c₀ (e.symm y)) := by rwa [hce]
        have hcm_id := (hid.mfderiv_eq (I := I2) (I' := I2)).symm.trans (mfderiv_comp (e.symm y) hcs_d hc_d)
        rw [mfderiv_id] at hcm_id
        have h_id := congrArg (fun L : TangentSpace I2 (e.symm y) →L[ℝ] TangentSpace I2 (e.symm y) ↦ L ξ) hcm_id
        have h_id' : mfderiv I2 I2 c₀.symm (c₀ (e.symm y)) (mfderiv I2 I2 c₀ (e.symm y) ξ) =
            tangentSpaceCast I2 (e.symm y) (c₀.symm (c₀ (e.symm y))) ξ := h_id.symm
        have hap_step : mfderiv IC I2 (↑c₀.symm ∘ fun t : ℂ ↦ c₀ p + L0 t) (ε • z) (L0.symm (mfderiv I2 I2 c₀ (e.symm y) ξ)) =
            mfderiv I2 I2 c₀.symm (c₀ p + L0 (ε • z))
              (mfderiv IC I2 (fun t : ℂ ↦ c₀ p + L0 t) (ε • z) (L0.symm (mfderiv I2 I2 c₀ (e.symm y) ξ))) := hap
        rw [haff] at hap_step
        refine hap_step.trans ?_
        exact (show ∀ (t : E2), c₀ (e.symm y) = t →
            mfderiv I2 I2 c₀.symm (c₀ (e.symm y)) (mfderiv I2 I2 c₀ (e.symm y) ξ) =
              tangentSpaceCast I2 (e.symm y) (c₀.symm (c₀ (e.symm y))) ξ →
            mfderiv I2 I2 c₀.symm t (mfderiv I2 I2 c₀ (e.symm y) ξ) =
              tangentSpaceCast I2 (e.symm y) (c₀.symm t) ξ
          from fun t ht h ↦ by cases ht; exact h) _ hce h_id'
      have hexp (t : ℂ) : mfderiv IC I2 q₀ (ε • z) (ε • t) =
          (ε * t.re) • mfderiv IC I2 q₀ (ε • z) (v1 (ε • z)) +
            (ε * t.im) • mfderiv IC I2 q₀ (ε • z) (vI (ε • z)) := by
        have ht : (ε • t : TangentSpace IC (ε • z)) =
            (ε * t.re) • v1 (ε • z) + (ε * t.im) • vI (ε • z) := by
          change ε • t = (ε * t.re) • (1 : ℂ) + (ε * t.im) • Complex.I
          apply Complex.ext <;> simp
        rw [ht, map_add, map_smul, map_smul]
      have h1 := hinv ξ₁; have h2 := hinv ξ₂
      rw [hcast_eq hq_eq.symm ξ₁] at h1
      rw [hcast_eq hq_eq.symm ξ₂] at h2
      change S.metric.inner (q₀ (ε • z)) (hq_eq.symm ▸ ξ₁) (hq_eq.symm ▸ ξ₂) = _
      rw [← h1, ← h2, hexp a, hexp b]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, Eε, Fε, Kε, Efn, Ffn, Kfn, z]
      have hsymm_FK : S.metric.inner (q₀ (ε • complexToE2.symm u₀))
          (mfderiv IC I2 q₀ (ε • complexToE2.symm u₀) (vI (ε • complexToE2.symm u₀)))
          (mfderiv IC I2 q₀ (ε • complexToE2.symm u₀) (v1 (ε • complexToE2.symm u₀))) =
          S.metric.inner (q₀ (ε • complexToE2.symm u₀))
          (mfderiv IC I2 q₀ (ε • complexToE2.symm u₀) (v1 (ε • complexToE2.symm u₀)))
          (mfderiv IC I2 q₀ (ε • complexToE2.symm u₀) (vI (ε • complexToE2.symm u₀))) := S.metric.symm _ _ _
      rw [hsymm_FK]; ring
    have hlam_eq : lam y = ε ^ 2 * Eε u₀ / Complex.normSq (fderiv ℝ ψC z 1) := by
      have h1 := hpush_g (mfderiv I2 I2 e.symm y e1E) (mfderiv I2 I2 e.symm y e1E)
      have h2 := hconf_C (ε⁻¹ • L0.symm (mfderiv I2 I2 c₀ (e.symm y) (mfderiv I2 I2 e.symm y e1E)))
        (ε⁻¹ • L0.symm (mfderiv I2 I2 c₀ (e.symm y) (mfderiv I2 I2 e.symm y e1E)))
      have he_inv : mfderiv I2 I2 e (e.symm y) (mfderiv I2 I2 e.symm y e1E) = e1E := by
        have hd1 : MDifferentiableAt I2 I2 e.symm y :=
          (e.symm.contMDiffOn.contMDiffAt (e.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
        have hd2 : MDifferentiableAt I2 I2 e (e.symm y) :=
          (e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds (e.map_target hy))).mdifferentiableAt (by simp)
        have hid : (e ∘ e.symm) =ᶠ[𝓝 y] id :=
          Filter.Eventually.mono (e.open_target.mem_nhds hy) fun w hw ↦ e.toPartialEquiv.right_inv hw
        have heq := (hid.mfderiv_eq (I := I2) (I' := I2)).symm.trans (mfderiv_comp y hd2 hd1)
        rw [mfderiv_id] at heq
        exact (congrArg (fun T : E2 →L[ℝ] E2 ↦ T e1E) heq).symm
      have hp1 := hpull (mfderiv I2 I2 e.symm y e1E)
      rw [he_inv] at hp1
      have hf1 : fderiv ℝ ψC z (ε⁻¹ • L0.symm (mfderiv I2 I2 c₀ (e.symm y) (mfderiv I2 I2 e.symm y e1E))) = 1 := by
        have := congrArg complexToE2.symm hp1
        have hsy1 : complexToE2.symm e1E = (1 : ℂ) := by
          apply Complex.ext <;> simp [e1E, EuclideanSpace.basisFun_apply]
        simpa [hsy1] using this.symm
      rw [hf1] at h2
      dsimp only [lam]
      simpa using h1.trans h2
    rw [hpush_g v w, hconf_C, ← hlam_eq, hpull v, hpull w, Fin.sum_univ_two]
    simp [complexToE2_apply_zero, complexToE2_apply_one]

end IsothermalCoordinates

end LeanGeometry.Ilmanen1995
