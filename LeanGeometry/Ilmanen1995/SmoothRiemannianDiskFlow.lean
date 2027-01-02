module

public import LeanGeometry.Ilmanen1995.SmoothRiemannianDiskRecognition
public import LeanGeometry.Ilmanen1995.SmoothCircleDiskExtension
public import TauCeti.Geometry.Manifold.Morse.EulerCharacteristic
public import TauCeti.Geometry.Manifold.Morse.Deformation.Normalized
public import TauCeti.Geometry.Manifold.Morse.Hessian
public import TauCeti.Geometry.Manifold.Morse.Index
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # Smooth Riemannian disk recognition: critical-point vanishing, gradient flow, and collar gluing

Completing the proof of the smooth Riemannian disk recognition theorem on top of
`SmoothRiemannianDiskRecognition`:

* **Section 1 (Step C3)**: Weak harmonicity of `greenFn S` on `W₀ := {S.xPos, S.xNeg}ᶜ`.
* **Section 2 (Step C4)**: Connectedness of `W₀`, conformal pole normal chart `ζ_pos`
  with `greenFn S (ζ_pos.symm y) = log ‖y‖`, and local holomorphic normal form
  `greenFn S (ζ.symm y) = greenFn S p + Re((complexToE2.symm y) ^ k)` (`k ≥ 1`) at every
  point `p ∈ W₀`.
* **Section 3 (Step C5)**: Finiteness of critical points in `W₀`, smooth radial capping of
  `xPos` (index 0) and `xNeg` (index 2), explicit saddle perturbation `Re(z^k + a z)`
  (`k - 1` index-1 saddles), and Morse Euler-characteristic contradiction using
  `DoubleE2.eulerChar_eq = 2` to prove `mgradient I2 (greenFn S) ≠ 0` everywhere on `W₀`.
* **Section 4 (Step D1)**: Level-set geometry (`greenFn S < 0` on `innerU`, `= 0` on
  `Fix(swap)`, `> 0` outside), normalized descending gradient flow in `ζ_pos`-coordinates
  (`y ↦ e^{-t} y`), and holonomy untwisting via `SmoothCircleDiskExtension`.
* **Section 5 (Step D2)**: Two-step disjoint collar gluing (circle-preserving angular map
  followed by ray-preserving radial map) yielding
  `CollaredRegion.exists_diffeomorph_ball_agreeing_on_outerCollar`.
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

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace Plane M] [IsManifold IP ∞ M]
  {C : CollaredRegion M}

/-! ## Section 1 (Step C3): Weak harmonicity of `greenFn S` off the poles -/

section WeakHarmonicity

variable (S : C.SymmetricFlatMetricData)

/-- The canonical embedding `↥C.U → DoubleE2 C` into the first (`false`) sheet. -/
noncomputable def doubleSheetPos (x : ↥C.U) : DoubleE2 C :=
  ⟨C.doubleι false x⟩

/-- The canonical embedding `↥C.U → DoubleE2 C` into the second (`true`) sheet. -/
noncomputable def doubleSheetNeg (x : ↥C.U) : DoubleE2 C :=
  ⟨C.doubleι true x⟩

@[simp]
theorem swap_doubleSheetPos (x : ↥C.U) :
    DoubleE2.swap (doubleSheetPos x) = doubleSheetNeg x := by
  ext; exact C.doubleSwap_ι false x

@[simp]
theorem swap_doubleSheetNeg (x : ↥C.U) :
    DoubleE2.swap (doubleSheetNeg x) = doubleSheetPos x := by
  ext; exact C.doubleSwap_ι true x

/-- Helper: `doubleSheetPos` is an open embedding. -/
theorem isOpenEmbedding_doubleSheetPos : IsOpenEmbedding (doubleSheetPos (C := C)) :=
  (DoubleE2.homeomorph (C := C)).symm.isOpenEmbedding.comp (C.doubleGlueData.ι_isOpenEmbedding ⟨false⟩)

/-- Helper: `doubleSheetPos` is continuous. -/
theorem continuous_doubleSheetPos : Continuous (doubleSheetPos (C := C)) :=
  (isOpenEmbedding_doubleSheetPos (C := C)).continuous

/-- Helper: `doubleSheetPos` is smooth (`IP → I2`). -/
theorem contMDiff_doubleSheetPos : ContMDiff IP I2 ∞ (doubleSheetPos (C := C)) := by
  intro x
  have h1 : ContMDiffAt IP IP ∞ (C.doubleι false) x :=
    (C.isCompatible_doubleGlueData.contMDiff_ι (I := IP) (n := ∞) ⟨false⟩) x
  have h2 : ContMDiffAt IP I2 ∞ (fun p : C.doubleSpace ↦ (⟨p⟩ : DoubleE2 C)) (C.doubleι false x) := by
    rw [contMDiffAt_iff]
    refine ⟨(DoubleE2.homeomorph (C := C)).symm.continuous.continuousAt, ?_⟩
    have hx_tgt : extChartAt IP (C.doubleι false x) (C.doubleι false x) ∈ (chartAt Plane (C.doubleι false x)).target :=
      (chartAt Plane (C.doubleι false x)).map_source (mem_chart_source Plane (C.doubleι false x))
    have heq : (extChartAt I2 (⟨C.doubleι false x⟩ : DoubleE2 C) ∘
        (fun p : C.doubleSpace ↦ (⟨p⟩ : DoubleE2 C)) ∘
        (extChartAt IP (C.doubleι false x)).symm) =ᶠ[𝓝 (extChartAt IP (C.doubleι false x) (C.doubleι false x))]
        doublePlaneToE2 := by
      filter_upwards [(chartAt Plane (C.doubleι false x)).open_target.mem_nhds hx_tgt] with p hp
      change doublePlaneToE2 (chartAt Plane (C.doubleι false x) ((chartAt Plane (C.doubleι false x)).symm p)) = doublePlaneToE2 p
      exact congrArg doublePlaneToE2 ((chartAt Plane (C.doubleι false x)).right_inv hp)
    exact doublePlaneToE2.contDiff.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq
      (nhdsWithin_le_nhds heq) (by
        change doublePlaneToE2 (chartAt Plane (C.doubleι false x) ((chartAt Plane (C.doubleι false x)).symm _)) = _
        exact congrArg doublePlaneToE2 ((chartAt Plane (C.doubleι false x)).right_inv hx_tgt))
  exact h2.comp x h1

/-- Transfer of an `E2`-integral of a compactly supported `C¹` derivative. -/
private theorem integral_fderiv_e2_zero_of_compact {f : E2 → ℝ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (i : Fin 2) :
    ∫ x : E2, fderiv ℝ f x (EuclideanSpace.basisFun (Fin 2) ℝ i) ∂volume = 0 := by
  let eL : (ℝ × ℝ) ≃L[ℝ] E2 :=
    { toFun := fun p ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p.1, p.2]
      invFun := fun x ↦ (x 0, x 1)
      left_inv := fun ⟨a, b⟩ ↦ by simp
      right_inv := fun x ↦ by ext j; fin_cases j <;> simp
      map_add' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ by ext j; fin_cases j <;> simp
      map_smul' := fun r ⟨a, b⟩ ↦ by ext j; fin_cases j <;> simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hmp : MeasurePreserving eL volume volume := by
    have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) volume volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
    have h2 : MeasurePreserving (fun p : ℝ × ℝ ↦ (![p.1, p.2] : Fin 2 → ℝ)) volume volume := by
      have heq : (fun p : ℝ × ℝ ↦ (![p.1, p.2] : Fin 2 → ℝ)) =
          (MeasurableEquiv.finTwoArrow.symm : ℝ × ℝ ≃ᵐ (Fin 2 → ℝ)) := by
        funext ⟨a, b⟩; ext j; fin_cases j <;> simp
      rw [heq]
      exact (volume_preserving_finTwoArrow ℝ).symm
    exact h1.comp h2
  have hg_sm : ContDiff ℝ 1 (f ∘ eL) := hf.comp eL.contDiff
  have hgc : HasCompactSupport (f ∘ eL) := hfc.comp_homeomorph eL.toHomeomorph
  obtain ⟨R, hR⟩ := hgc.isBounded.subset_closedBall (0 : ℝ × ℝ)
  have hg_zero : ∀ p : ℝ × ℝ, R < ‖p‖ → (f ∘ eL) p = 0 := fun p hp ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦
      (not_le_of_gt hp) (by simpa [mem_closedBall_zero_iff] using hR hm)
  have hint : Integrable (fun x : E2 ↦ fderiv ℝ f x (EuclideanSpace.basisFun (Fin 2) ℝ i)) volume := by
    have hc : Continuous (fun x : E2 ↦ fderiv ℝ f x (EuclideanSpace.basisFun (Fin 2) ℝ i)) :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 2) ℝ i)).continuous.comp
        (hf.continuous_fderiv one_ne_zero)
    refine hc.integrable_of_hasCompactSupport ?_
    have hsub : tsupport (fun x : E2 ↦ fderiv ℝ f x (EuclideanSpace.basisFun (Fin 2) ℝ i)) ⊆ tsupport f :=
      closure_minimal (fun x hx ↦ by
        by_contra hnt
        have hev : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnt
        exact hx (by simp [hev.fderiv_eq])) isClosed_closure
    exact hfc.of_isClosed_subset isClosed_closure hsub
  rw [← hmp.integral_comp eL.toHomeomorph.measurableEmbedding]
  have hint_p : Integrable (fun p : ℝ × ℝ ↦ fderiv ℝ f (eL p) (EuclideanSpace.basisFun (Fin 2) ℝ i)) volume :=
    hmp.integrable_comp_emb eL.toHomeomorph.measurableEmbedding |>.mpr hint
  fin_cases i
  · rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun b ↦ ?_)
    have hdeq : ∀ a : ℝ, fderiv ℝ f (eL (a, b)) (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
        deriv (fun t : ℝ ↦ (f ∘ eL) (t, b)) a := fun a ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (t, b)) ((1 : ℝ), (0 : ℝ)) a :=
        (hasDerivAt_id a).prodMk (hasDerivAt_const a b)
      have h2 := ((hf.differentiable one_ne_zero (eL (a, b))).hasFDerivAt.comp_hasDerivAt a
        (eL.hasFDerivAt.comp_hasDerivAt a h1))
      have hb0 : (eL.toContinuousLinearMap) (1, 0) = EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
        ext j; fin_cases j <;> simp [eL]
      rw [hb0] at h2; exact h2.deriv.symm
    change ∫ x : ℝ, fderiv ℝ f (eL (x, b)) (EuclideanSpace.basisFun (Fin 2) ℝ 0) = 0
    rw [integral_congr_ae (Eventually.of_forall hdeq)]
    have hφ : ContDiff ℝ 1 (fun t : ℝ ↦ (f ∘ eL) (t, b)) :=
      hg_sm.comp (contDiff_id.prodMk contDiff_const)
    let M0 : ℝ := max R 0 + 2
    have hIcc := intervalIntegral.integral_deriv_eq_sub
      (a := -M0) (b := M0) (fun t _ ↦ hφ.differentiable one_ne_zero t)
      ((hφ.continuous_deriv le_rfl).intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le (by dsimp [M0]; linarith [le_max_right R 0])] at hIcc
    have hsupp : ∫ t : ℝ, deriv (fun s : ℝ ↦ (f ∘ eL) (s, b)) t ∂volume =
        ∫ t in Ioc (-M0) M0, deriv (fun s : ℝ ↦ (f ∘ eL) (s, b)) t ∂volume := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
      have hgt : R < |t| := by
        by_contra hle; push Not at hle
        have := abs_le.mp hle
        exact ht ⟨by dsimp [M0]; linarith [le_max_left R 0], by dsimp [M0]; linarith [le_max_left R 0]⟩
      have hev : (fun s : ℝ ↦ (f ∘ eL) (s, b)) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with s hs
        exact hg_zero (s, b) (lt_of_lt_of_le hs (le_max_left |s| |b|))
      rw [hev.deriv_eq, deriv_const]
    rw [hsupp, hIcc,
      hg_zero (M0, b) (lt_of_lt_of_le (by rw [Real.norm_eq_abs, abs_of_pos (by dsimp [M0]; linarith [le_max_right R 0])]; dsimp [M0]; linarith [le_max_left R 0]) (le_max_left _ _)),
      hg_zero (-M0, b) (lt_of_lt_of_le (by rw [Real.norm_eq_abs, abs_neg, abs_of_pos (by dsimp [M0]; linarith [le_max_right R 0])]; dsimp [M0]; linarith [le_max_left R 0]) (le_max_left _ _)),
      sub_self]
  · rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ (by rwa [← Measure.volume_eq_prod])]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun a ↦ ?_)
    have hdeq : ∀ b : ℝ, fderiv ℝ f (eL (a, b)) (EuclideanSpace.basisFun (Fin 2) ℝ 1) =
        deriv (fun t : ℝ ↦ (f ∘ eL) (a, t)) b := fun b ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (a, t)) ((0 : ℝ), (1 : ℝ)) b :=
        (hasDerivAt_const b a).prodMk (hasDerivAt_id b)
      have h2 := ((hf.differentiable one_ne_zero (eL (a, b))).hasFDerivAt.comp_hasDerivAt b
        (eL.hasFDerivAt.comp_hasDerivAt b h1))
      have hb1 : (eL.toContinuousLinearMap) (0, 1) = EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
        ext j; fin_cases j <;> simp [eL]
      rw [hb1] at h2; exact h2.deriv.symm
    change ∫ y : ℝ, fderiv ℝ f (eL (a, y)) (EuclideanSpace.basisFun (Fin 2) ℝ 1) = 0
    rw [integral_congr_ae (Eventually.of_forall hdeq)]
    have hφ : ContDiff ℝ 1 (fun t : ℝ ↦ (f ∘ eL) (a, t)) :=
      hg_sm.comp (contDiff_const.prodMk contDiff_id)
    let M0 : ℝ := max R 0 + 2
    have hIcc := intervalIntegral.integral_deriv_eq_sub
      (a := -M0) (b := M0) (fun t _ ↦ hφ.differentiable one_ne_zero t)
      ((hφ.continuous_deriv le_rfl).intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le (by dsimp [M0]; linarith [le_max_right R 0])] at hIcc
    have hsupp : ∫ t : ℝ, deriv (fun s : ℝ ↦ (f ∘ eL) (a, s)) t ∂volume =
        ∫ t in Ioc (-M0) M0, deriv (fun s : ℝ ↦ (f ∘ eL) (a, s)) t ∂volume := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
      have hgt : R < |t| := by
        by_contra hle; push Not at hle
        have := abs_le.mp hle
        exact ht ⟨by dsimp [M0]; linarith [le_max_left R 0], by dsimp [M0]; linarith [le_max_left R 0]⟩
      have hev : (fun s : ℝ ↦ (f ∘ eL) (a, s)) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with s hs
        exact hg_zero (a, s) (lt_of_lt_of_le hs (le_max_right |a| |s|))
      rw [hev.deriv_eq, deriv_const]
    rw [hsupp, hIcc,
      hg_zero (a, M0) (lt_of_lt_of_le (by rw [Real.norm_eq_abs, abs_of_pos (by dsimp [M0]; linarith [le_max_right R 0])]; dsimp [M0]; linarith [le_max_left R 0]) (le_max_right _ _)),
      hg_zero (a, -M0) (lt_of_lt_of_le (by rw [Real.norm_eq_abs, abs_neg, abs_of_pos (by dsimp [M0]; linarith [le_max_right R 0])]; dsimp [M0]; linarith [le_max_left R 0]) (le_max_right _ _)),
      sub_self]

/-- Green's first identity on `E2`: for `C²` `u` and compactly supported `C¹` `v`,
`∫ ⟪∇u, ∇v⟫ = -∫ v * Δu`. -/
private theorem integral_inner_grad_eq_neg_mul_laplacian_e2 {u v : E2 → ℝ}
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
    have hd_fd : DifferentiableAt ℝ (fderiv ℝ u) x := hu1.differentiable one_ne_zero x
    change (fderiv ℝ (fderiv ℝ u) x (b i)) (b i) =
      fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (b i)) ∘ fderiv ℝ u) x (b i)
    rw [fderiv_comp x (ContinuousLinearMap.differentiableAt _) hd_fd,
      ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply]
  have hprod (i : Fin 2) :
      ∫ x : E2, (fderiv ℝ u x (b i) * fderiv ℝ v x (b i) +
        v x * fderiv ℝ (fun y : E2 ↦ fderiv ℝ u y (b i)) x (b i)) ∂volume = 0 := by
    have hfg : ContDiff ℝ 1 (fun x : E2 ↦ v x * fderiv ℝ u x (b i)) := hv.mul (hdu i)
    have hfgc : HasCompactSupport (fun x : E2 ↦ v x * fderiv ℝ u x (b i)) := hvc.mul_right
    have heq : (fun x : E2 ↦ fderiv ℝ u x (b i) * fderiv ℝ v x (b i) +
          v x * fderiv ℝ (fun y : E2 ↦ fderiv ℝ u y (b i)) x (b i)) =
        fun x : E2 ↦ fderiv ℝ (fun y : E2 ↦ v y * fderiv ℝ u y (b i)) x (b i) := by
      funext x
      have h1 := (hv.differentiable one_ne_zero x).hasFDerivAt
      have h2 := ((hdu i).differentiable one_ne_zero x).hasFDerivAt
      have hm := h1.mul h2
      have h3 : fderiv ℝ (fun y : E2 ↦ v y * fderiv ℝ u y (b i)) x (b i) =
          v x * fderiv ℝ (fun y : E2 ↦ fderiv ℝ u y (b i)) x (b i) +
            fderiv ℝ u x (b i) * fderiv ℝ v x (b i) := by
        simpa [Pi.mul_def] using congrArg (fun L : E2 →L[ℝ] ℝ ↦ L (b i)) hm.fderiv
      linarith
    rw [heq]; exact integral_fderiv_e2_zero_of_compact hfg hfgc i
  have hsum_int (i : Fin 2) :
      Integrable (fun x : E2 ↦ fderiv ℝ u x (b i) * fderiv ℝ v x (b i)) volume ∧
      Integrable (fun x : E2 ↦ v x * fderiv ℝ (fun y : E2 ↦ fderiv ℝ u y (b i)) x (b i)) volume := by
    have h1c : Continuous (fun x : E2 ↦ fderiv ℝ u x (b i) * fderiv ℝ v x (b i)) :=
      (hdu i).continuous.mul ((ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp (hv.continuous_fderiv one_ne_zero))
    have h2c : Continuous (fun x : E2 ↦ v x * fderiv ℝ (fun y : E2 ↦ fderiv ℝ u y (b i)) x (b i)) :=
      hv.continuous.mul ((ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp ((hdu i).continuous_fderiv one_ne_zero))
    refine ⟨h1c.integrable_of_hasCompactSupport ?_, h2c.integrable_of_hasCompactSupport hvc.mul_right⟩
    have hsub : tsupport (fun x : E2 ↦ fderiv ℝ u x (b i) * fderiv ℝ v x (b i)) ⊆ tsupport v :=
      closure_minimal (fun x hx ↦ by
        by_contra hnt
        have hev : v =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnt
        exact hx (by simp [hev.fderiv_eq])) isClosed_closure
    exact hvc.of_isClosed_subset isClosed_closure hsub
  simp_rw [hinner, hΔ, Finset.mul_sum, Fin.sum_univ_two]
  rw [integral_add (hsum_int 0).1 (hsum_int 1).1,
    integral_add (hsum_int 0).2 (hsum_int 1).2]
  have hp0 := hprod 0; have hp1 := hprod 1
  rw [integral_add (hsum_int 0).1 (hsum_int 0).2] at hp0
  rw [integral_add (hsum_int 1).1 (hsum_int 1).2] at hp1
  linarith

set_option maxHeartbeats 800000 in
/-- Single-chart Green's first identity on `S.zPos.symm '' ball 0 1 ∩ (chartAt E2 α).source`:
if `u` is `C²` on `ball 0 1` and `v` is smooth with `tsupport v` inside that single chart
intersection, then `∫ ⟪∇u, ∇v⟫ dV = -∫ v * (Δ (u ∘ zPos.symm) ∘ zPos) dV`. -/
private theorem integral_inner_mgradient_flat_single_chart
    (S : C.SymmetricFlatMetricData) (α : DoubleE2 C)
    {u : DoubleE2 C → ℝ} {v : DoubleE2 C → ℝ}
    (hu : ContMDiffOn I2 𝓘(ℝ) 2 u (S.zPos.symm '' ball (0 : E2) 1))
    (hv : ContMDiff I2 𝓘(ℝ) ∞ v)
    (hv_supp : tsupport v ⊆ (chartAt E2 α).source ∩ S.zPos.symm '' ball (0 : E2) 1) :
    let := doubleRiemannianBundle S
    let := isContinuousRiemannianBundle_double S
    let : MeasurableSpace (DoubleE2 C) := borel (DoubleE2 C)
    let : BorelSpace (DoubleE2 C) := ⟨rfl⟩
    ∫ x, ⟪TauCeti.Manifold.mgradient I2 u x, TauCeti.Manifold.mgradient I2 v x⟫
        ∂TauCeti.riemannianVolume I2 (DoubleE2 C) =
      -∫ x, v x * Δ (u ∘ S.zPos.symm) (S.zPos x)
        ∂TauCeti.riemannianVolume I2 (DoubleE2 C) := by
  let := doubleRiemannianBundle S
  have := isContMDiffRiemannianBundle_double S
  have := isContinuousRiemannianBundle_double S
  let : MeasurableSpace (DoubleE2 C) := borel (DoubleE2 C)
  have : BorelSpace (DoubleE2 C) := ⟨rfl⟩
  let := TauCeti.extChartAtMeasurableSpaceE (E := E2)
  have := TauCeti.extChartAtBorelSpaceE (E := E2)
  have hzr : ∀ {y : E2}, y ∈ S.zPos.target → S.zPos (S.zPos.symm y) = y := fun hy ↦ S.zPos.right_inv hy
  have hzl : ∀ {x : DoubleE2 C}, x ∈ S.zPos.source → S.zPos.symm (S.zPos x) = x := fun hx ↦ S.zPos.left_inv hx
  let W : Set (DoubleE2 C) := (chartAt E2 α).source ∩ S.zPos.symm '' ball (0 : E2) 1
  have hB_open : IsOpen (S.zPos.symm '' ball (0 : E2) 1) := by
    have : S.zPos.symm '' ball (0 : E2) 1 = S.zPos.source ∩ S.zPos ⁻¹' ball (0 : E2) 1 := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩
        have hyt : y ∈ S.zPos.target := S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hy
        exact ⟨S.zPos.map_target hyt, by rw [mem_preimage]; exact (S.zPos.right_inv hyt).symm ▸ hy⟩
      · rintro ⟨hxs, hxb⟩; exact ⟨S.zPos x, hxb, S.zPos.left_inv hxs⟩
    rw [this]
    exact S.zPos.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage S.zPos.open_source isOpen_ball
  have hW_open : IsOpen W := (chartAt E2 α).open_source.inter hB_open
  let bFin := Module.finBasis ℝ E2
  let bStd := EuclideanSpace.basisFun (Fin 2) ℝ
  obtain ⟨cVol, hcVol⟩ : ∃ c : ℝ≥0, (volume : Measure E2) = c • bFin.addHaar :=
    ⟨Measure.addHaarScalarFactor volume bFin.addHaar,
      Measure.isAddLeftInvariant_eq_smul volume bFin.addHaar⟩
  have hball_pos : 0 < (volume : Measure E2) (ball (0 : E2) 1) :=
    isOpen_ball.measure_pos (volume : Measure E2) (nonempty_ball.2 zero_lt_one)
  have hcVol_pos : (0 : ℝ) < (cVol : ℝ) := by
    by_contra hle; push Not at hle
    have h0 : cVol = 0 := by exact_mod_cast le_antisymm hle cVol.coe_nonneg
    rw [h0, zero_smul] at hcVol
    rw [hcVol] at hball_pos; simp at hball_pos
  let σ : Fin (Module.finrank ℝ E2) ≃ Fin 2 := finCongr finrank_euclideanSpace_fin
  let Bmat : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ (bFin (σ.symm j)).ofLp i
  have hBdet_ne : Bmat.det ≠ 0 := by
    intro h0
    obtain ⟨v0, hv0, hBv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hsum0 : ∑ j : Fin (Module.finrank ℝ E2), v0 (σ j) • bFin j = 0 := by
      ext i
      have hi := congrFun hBv i
      have hre : (∑ j : Fin (Module.finrank ℝ E2), v0 (σ j) • bFin j).ofLp i =
          ∑ k : Fin 2, Bmat i k * v0 k := by
        have h1 : (∑ j : Fin (Module.finrank ℝ E2), v0 (σ j) • bFin j).ofLp i =
            ∑ j : Fin (Module.finrank ℝ E2), v0 (σ j) * (bFin j).ofLp i := by
          change (WithLp.ofLp (∑ j, v0 (σ j) • bFin j)) i = _
          rw [WithLp.ofLp_sum, Finset.sum_apply]; rfl
        rw [h1]
        exact (Equiv.sum_comp σ.symm (fun j ↦ v0 (σ j) * (bFin j).ofLp i)).symm.trans (by
          refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [σ.apply_symm_apply, mul_comm])
      rw [hre]
      simpa [Matrix.mulVec, dotProduct] using hi
    have hall := Fintype.linearIndependent_iff.mp bFin.linearIndependent (fun j ↦ v0 (σ j)) hsum0
    exact hv0 (funext fun k ↦ by simpa [σ.apply_symm_apply] using hall (σ.symm k))
  have hBdet_pos : 0 < |Bmat.det| := abs_pos.mpr hBdet_ne
  let c := extChartAt I2 α
  let sC : Set E2 := c '' W
  have hsC_open : IsOpen sC := by
    have : sC = c.target ∩ c.symm ⁻¹' W := by
      ext p; constructor
      · rintro ⟨x, hx, rfl⟩
        have hxc : x ∈ c.source := by rw [extChartAt_source]; exact hx.1
        exact ⟨c.map_source hxc, by rw [mem_preimage, c.left_inv hxc]; exact hx⟩
      · rintro ⟨hp, hpW⟩; exact ⟨c.symm p, hpW, c.right_inv hp⟩
    rw [this]
    exact (continuousOn_extChartAt_symm α).isOpen_inter_preimage (isOpen_extChartAt_target α) hW_open
  let τ : E2 → E2 := S.zPos ∘ c.symm
  have hτ_fderiv : ∀ p ∈ sC, HasFDerivWithinAt τ (fderiv ℝ τ p) sC p := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := hp
    have hxc : x ∈ c.source := by rw [extChartAt_source]; exact hx.1
    have hxs : x ∈ S.zPos.source := by
      obtain ⟨y, hy, rfl⟩ := hx.2
      exact S.zPos.map_target (S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hy)
    have hd1 : ContMDiffAt I2 I2 ∞ c.symm (c x) :=
      (contMDiffOn_extChartAt_symm (I := I2) (n := ∞) α).contMDiffAt
        ((isOpen_extChartAt_target α).mem_nhds (c.map_source hxc))
    have hd2 : ContMDiffAt I2 I2 ∞ S.zPos (c.symm (c x)) := by
      rw [c.left_inv hxc]
      exact S.zPos.contMDiffOn_toFun.contMDiffAt (S.zPos.open_source.mem_nhds hxs)
    exact ((hd2.comp (c x) hd1).contDiffAt.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hτ_inj : InjOn τ sC := by
    rintro p₁ ⟨x₁, hx₁, rfl⟩ p₂ ⟨x₂, hx₂, rfl⟩ heq
    have h1 : x₁ ∈ c.source := by rw [extChartAt_source]; exact hx₁.1
    have h2 : x₂ ∈ c.source := by rw [extChartAt_source]; exact hx₂.1
    have hs1 : x₁ ∈ S.zPos.source := by
      obtain ⟨y, hy, rfl⟩ := hx₁.2
      exact S.zPos.map_target (S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hy)
    have hs2 : x₂ ∈ S.zPos.source := by
      obtain ⟨y, hy, rfl⟩ := hx₂.2
      exact S.zPos.map_target (S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hy)
    dsimp only [τ, Function.comp_apply] at heq
    rw [c.left_inv h1, c.left_inv h2] at heq
    rw [S.zPos.injOn hs1 hs2 heq]
  have hdens : ∀ p ∈ sC, TauCeti.chartVolumeDensity (I := I2) α (c.symm p) =
      |Bmat.det| * |(fderiv ℝ τ p).det| := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := hp
    have hxc : x ∈ c.source := by rw [extChartAt_source]; exact hx.1
    have hxe : x ∈ S.zPos.source := by
      obtain ⟨y, hy, rfl⟩ := hx.2
      exact S.zPos.map_target (S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hy)
    have hx_cb : S.zPos x ∈ closedBall (0 : E2) 1 := by
      obtain ⟨y, hy, rfl⟩ := hx.2
      have hyt : y ∈ S.zPos.target := S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hy
      have hr : S.zPos (S.zPos.symm y) = y := S.zPos.right_inv hyt
      rw [hr]; exact ball_subset_closedBall hy
    have hflat := S.hmetric_flat_pos x hxe hx_cb
    let A : Matrix (Fin 2) (Fin 2) ℝ := fun k l ↦ (fderiv ℝ τ (c x) (bStd l)).ofLp k
    have hG_eq : Matrix.reindex σ σ (Riemannian.Tensor.chartGramMatrix (I := I2) α (c.symm (c x))) =
        (A * Bmat).transpose * (A * Bmat) := by
      ext i j
      have hcs : c.symm (c x) = x := c.left_inv hxc
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
      have h1 : Riemannian.Tensor.chartGramMatrix (I := I2) α (c.symm (c x)) (σ.symm i) (σ.symm j) =
          S.metric.inner x (mfderiv I2 I2 c.symm (c x) (bFin (σ.symm i)))
            (mfderiv I2 I2 c.symm (c x) (bFin (σ.symm j))) := by
        rw [Riemannian.Tensor.chartGramMatrix_apply]
        have hb (k : Fin 2) :
            Riemannian.Tensor.chartLocalFrame (I := I2) α (σ.symm k) (c.symm (c x)) =
              mfderiv I2 I2 c.symm (c x) (bFin (σ.symm k)) := by
          have hxs : c.symm (c x) ∈ (chartAt E2 α).source := by
            rw [hcs]; simpa [c, extChartAt_source] using hxc
          rw [Riemannian.Tensor.chartLocalFrame_eq_symmL,
            TangentBundle.symmL_trivializationAt hxs,
            ModelWithCorners.range_eq_univ I2, mfderivWithin_univ]
          have hrc : c (c.symm (c x)) = c x := c.right_inv (c.map_source hxc)
          exact congrArg (fun p ↦ mfderiv I2 I2 c.symm p (bFin (σ.symm k))) hrc
        change S.metric.inner (c.symm (c x)) _ _ = _
        rw [hb i, hb j]
        generalize hq : c.symm (c x) = q at hcs; subst hcs; rfl
      rw [h1]
      change S.metric.inner x (mfderiv I2 I2 c.symm (c x) (bFin (σ.symm i)))
          (mfderiv I2 I2 c.symm (c x) (bFin (σ.symm j))) = _
      rw [show S.metric.inner x (mfderiv I2 I2 c.symm (c x) (bFin (σ.symm i)))
            (mfderiv I2 I2 c.symm (c x) (bFin (σ.symm j))) =
          ⟪mfderiv I2 I2 S.zPos x (mfderiv I2 I2 c.symm (c x) (bFin (σ.symm i))),
            mfderiv I2 I2 S.zPos x (mfderiv I2 I2 c.symm (c x) (bFin (σ.symm j)))⟫
        from hflat _ _]
      have hmf (k : Fin 2) : mfderiv I2 I2 S.zPos x (mfderiv I2 I2 c.symm (c x) (bFin (σ.symm k))) =
          fderiv ℝ τ (c x) (bFin (σ.symm k)) := by
        have hd1 : MDifferentiableAt I2 I2 c.symm (c x) :=
          ((contMDiffOn_extChartAt_symm (I := I2) (n := ∞) α).contMDiffAt
            ((isOpen_extChartAt_target α).mem_nhds (c.map_source hxc))).mdifferentiableAt (by simp)
        have hd2 : MDifferentiableAt I2 I2 S.zPos (c.symm (c x)) := by
          rw [hcs]
          exact (S.zPos.contMDiffOn_toFun.contMDiffAt (S.zPos.open_source.mem_nhds hxe)).mdifferentiableAt (by simp)
        have hcm := mfderiv_comp (c x) hd2 hd1
        have := congrArg (fun L : E2 →L[ℝ] E2 ↦ L (bFin (σ.symm k))) hcm
        rw [mfderiv_eq_fderiv] at this
        generalize hq : c.symm (c x) = q at hcs this; subst hcs; exact this.symm
      rw [hmf i, hmf j]
      change inner ℝ (fderiv ℝ τ (c x) (bFin (σ.symm i)) : E2) (fderiv ℝ τ (c x) (bFin (σ.symm j)) : E2) = _
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
      have hAB (l k : Fin 2) : (fderiv ℝ τ (c x) (bFin (σ.symm l))).ofLp k =
          ∑ m : Fin 2, A k m * Bmat m l := by
        have hb_exp : bFin (σ.symm l) = ∑ m : Fin 2, Bmat m l • bStd m := by
          ext m; fin_cases m <;> simp [Bmat, bStd, Fin.sum_univ_two, EuclideanSpace.basisFun_apply]
        rw [hb_exp, map_sum]; simp [A, mul_comm]
      rw [hAB i 0, hAB i 1, hAB j 0, hAB j 1]; simp only [Fin.sum_univ_two]; ring
    have hdetG : (Riemannian.Tensor.chartGramMatrix (I := I2) α (c.symm (c x))).det =
        (|Bmat.det| * |(fderiv ℝ τ (c x)).det|) ^ 2 := by
      have hre := Matrix.det_reindex_self σ (Riemannian.Tensor.chartGramMatrix (I := I2) α (c.symm (c x)))
      rw [← hre, hG_eq, Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul]
      have hdetA : A.det = (fderiv ℝ τ (c x)).det := by
        have hA_eq : A = LinearMap.toMatrix bStd.toBasis bStd.toBasis (fderiv ℝ τ (c x)).toLinearMap := by
          ext k l; simp [A, LinearMap.toMatrix_apply, bStd, EuclideanSpace.basisFun_repr]
        rw [hA_eq, LinearMap.det_toMatrix]
      rw [hdetA, mul_pow, sq_abs, sq_abs]; ring
    rw [TauCeti.chartVolumeDensity_def, hdetG, Real.sqrt_sq (by positivity)]
  -- Convert both manifold integrals to `E2` integrals over `ball 0 1` via `τ`!
  let h : E2 → ℝ := u ∘ S.zPos.symm
  let ψ : E2 → ℝ := fun y ↦ by
    classical exact if y ∈ ball (0 : E2) 1 then v (S.zPos.symm y) else 0
  have htr_gen (F : DoubleE2 C → ℝ) (hF_supp : ∀ x ∉ W, F x = 0) :
      ∫ x, F x ∂TauCeti.riemannianVolume I2 (DoubleE2 C) =
        (|Bmat.det| / (cVol : ℝ)) * ∫ y in S.zPos '' W, F (S.zPos.symm y) ∂volume := by
    have h1 : ∫ x, F x ∂TauCeti.riemannianVolume I2 (DoubleE2 C) =
        ∫ x in W, F x ∂TauCeti.riemannianVolume I2 (DoubleE2 C) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hF_supp).symm
    have hW_sub_src : W ⊆ (chartAt E2 α).source := fun _ hx ↦ hx.1
    rw [h1, TauCeti.setIntegral_riemannianVolume_of_subset (I := I2) (α := α)
      hW_sub_src hW_open.measurableSet F]
    have hcongr : ∫ p in sC, TauCeti.chartVolumeDensity (I := I2) α (c.symm p) • F (c.symm p) ∂bFin.addHaar =
        ∫ p in sC, |Bmat.det| * (|(fderiv ℝ τ p).det| • F (S.zPos.symm (τ p))) ∂bFin.addHaar := by
      refine setIntegral_congr_fun hsC_open.measurableSet fun p hp ↦ ?_
      obtain ⟨x, hx, rfl⟩ := hp
      have hxc : x ∈ c.source := by rw [extChartAt_source]; exact hx.1
      have hxs : x ∈ S.zPos.source := by
        obtain ⟨y, hy, rfl⟩ := hx.2
        exact S.zPos.map_target (S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hy)
      rw [hdens (c x) ⟨x, hx, rfl⟩, smul_eq_mul, smul_eq_mul, mul_assoc]
      congr 2
      dsimp only [τ, Function.comp_apply]
      rw [c.left_inv hxc, hzl hxs]
    change ∫ p in sC, _ ∂bFin.addHaar = _
    rw [hcongr, integral_const_mul]
    have hsm : ∫ p in sC, |(fderiv ℝ τ p).det| • F (S.zPos.symm (τ p)) ∂volume =
        (cVol : ℝ) * ∫ p in sC, |(fderiv ℝ τ p).det| • F (S.zPos.symm (τ p)) ∂bFin.addHaar := by
      rw [hcVol, Measure.restrict_smul, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
    have hjac := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
      (volume : Measure E2) hsC_open.measurableSet hτ_fderiv hτ_inj (fun y ↦ F (S.zPos.symm y))
    have hτ_img : τ '' sC = S.zPos '' W := by
      ext y; constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        have hxc : x ∈ c.source := by rw [extChartAt_source]; exact hx.1
        exact ⟨x, hx, by simp [τ, c.left_inv hxc]⟩
      · rintro ⟨x, hx, rfl⟩
        have hxc : x ∈ c.source := by rw [extChartAt_source]; exact hx.1
        exact ⟨c x, ⟨x, hx, rfl⟩, by simp [τ, c.left_inv hxc]⟩
    rw [hτ_img] at hjac
    have hdiv : ∫ p in sC, |(fderiv ℝ τ p).det| • F (S.zPos.symm (τ p)) ∂bFin.addHaar =
        (cVol : ℝ)⁻¹ * ∫ y in S.zPos '' W, F (S.zPos.symm y) ∂volume := by
      rw [hjac, hsm, inv_mul_cancel_left₀ hcVol_pos.ne']
    rw [hdiv]; ring
  -- Rewrite LHS and RHS using `htr_gen`.
  have hW_v : ∀ x ∉ W, v x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun ht ↦ hx (hv_supp ht)
  have hW_dv : ∀ x ∉ W, TauCeti.Manifold.mgradient I2 v x = 0 := fun x hx ↦ by
    have hev : v =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun ht ↦ hx (hv_supp ht)
    rw [TauCeti.Manifold.mgradient_eq_zero_iff]
    exact hev.mvfderiv_eq.trans (by simp)
  dsimp only
  rw [htr_gen (fun x ↦ ⟪TauCeti.Manifold.mgradient I2 u x, TauCeti.Manifold.mgradient I2 v x⟫)
      (fun x hx ↦ by rw [hW_dv x hx, inner_zero_right]),
    htr_gen (fun x ↦ v x * Δ h (S.zPos x)) (fun x hx ↦ by rw [hW_v x hx, zero_mul]), ← mul_neg]
  congr 1
  -- Inside `S.zPos '' W ⊆ ball 0 1`, `⟪mgradient u, mgradient v⟫ = ⟪∇ h, ∇ ψ⟫`.
  have hK_ψ : IsCompact (S.zPos '' tsupport v) := by
    have hts_comp : IsCompact (tsupport v) :=
      IsCompact.of_isClosed_subset
        ((isCompact_closedBall (0 : E2) 1).image_of_continuousOn
          (S.zPos.contMDiffOn_invFun.continuousOn.mono (S.hzPos_target.symm ▸ closedBall_subset_ball (by norm_num))))
        isClosed_closure (fun x hx ↦ by
          obtain ⟨y, hy, rfl⟩ := (hv_supp hx).2
          exact ⟨y, ball_subset_closedBall hy, rfl⟩)
    exact hts_comp.image_of_continuousOn (S.zPos.contMDiffOn_toFun.continuousOn.mono fun x hx ↦ by
      obtain ⟨y, hy, rfl⟩ := (hv_supp hx).2
      exact S.zPos.map_target (S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hy))
  have hK_sub : S.zPos '' tsupport v ⊆ ball (0 : E2) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := (hv_supp hx).2
    have hyt : y ∈ S.zPos.target := S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hy
    have hr : S.zPos (S.zPos.symm y) = y := S.zPos.right_inv hyt
    rwa [hr]
  have hψ_sm : ContDiff ℝ ∞ ψ := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hy : y ∈ ball (0 : E2) 1
    · have hev : ψ =ᶠ[𝓝 y] (v ∘ S.zPos.symm) := by
        filter_upwards [isOpen_ball.mem_nhds hy] with w hw; dsimp only [ψ]; exact ite_eq_left hw
      have hyt : y ∈ S.zPos.target := S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hy
      exact ((hv (S.zPos.symm y)).comp y (S.zPos.contMDiffOn_invFun.contMDiffAt
        (S.zPos.open_target.mem_nhds hyt))).contDiffAt.congr_of_eventuallyEq hev
    · have hny : y ∉ S.zPos '' tsupport v := fun ⟨x, hx, hxy⟩ ↦ hy (hxy ▸ hK_sub ⟨x, hx, rfl⟩)
      have hev : ψ =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [hK_ψ.isClosed.isOpen_compl.mem_nhds hny] with w hw
        dsimp only [ψ]; split_ifs with hwb
        · exact image_eq_zero_of_notMem_tsupport fun ht ↦ hw ⟨S.zPos.symm w, ht,
            hzr (S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hwb)⟩
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hψ_c : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact hK_ψ fun y hy ↦ by
      by_contra hnt; apply hy; dsimp only [ψ]; split_ifs with hwb
      · exact image_eq_zero_of_notMem_tsupport fun ht ↦ hnt ⟨S.zPos.symm y, ht,
          hzr (S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hwb)⟩
      · rfl
  obtain ⟨r_cut, hr_cut1, hr_cut2⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ S.zPos '' tsupport v ⊆ ball (0 : E2) r := by
    by_cases hne : (S.zPos '' tsupport v).Nonempty
    · obtain ⟨y₀, hy₀, hmax⟩ := hK_ψ.exists_isMaxOn hne continuous_norm.continuousOn
      have hlt : ‖y₀‖ < 1 := by simpa [mem_ball_zero_iff] using hK_sub hy₀
      refine ⟨(‖y₀‖ + 1) / 2, by linarith [norm_nonneg y₀], by linarith, fun y hy ↦ ?_⟩
      rw [mem_ball_zero_iff]; linarith [show ‖y‖ ≤ ‖y₀‖ from hmax hy]
    · exact ⟨1 / 2, by norm_num, by norm_num, by rw [not_nonempty_iff_eq_empty.mp hne]; exact empty_subset _⟩
  let χ : E2 → ℝ := fun y ↦ 1 - Real.smoothTransition ((‖y‖ - r_cut) / ((1 - r_cut) / 2))
  have hχ_sm : ContDiff ℝ ∞ χ := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hy : ‖y‖ < r_cut
    · have hev : χ =ᶠ[𝓝 y] fun _ ↦ 1 := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with w hw
        have hle0 : (‖w‖ - r_cut) / ((1 - r_cut) / 2) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith [show ‖w‖ < r_cut from hw]) (by linarith)
        dsimp [χ]; rw [Real.smoothTransition.zero_of_nonpos hle0, sub_zero]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hne : y ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr_cut1 (not_lt.mp hy))
      exact contDiffAt_const.sub (Real.smoothTransition.contDiff.contDiffAt.comp y
        (((contDiffAt_norm ℝ hne).sub contDiffAt_const).div_const _))
  let hExt : E2 → ℝ := fun y ↦ χ y * h y
  have hh_sm : ContDiffOn ℝ 2 h (ball (0 : E2) 1) :=
    (hu.comp (S.zPos.contMDiffOn_invFun.mono (S.hzPos_target.symm ▸ ball_subset_ball (by norm_num)) |>.of_le (by simp))
      (fun y hy ↦ ⟨y, hy, rfl⟩)).contDiffOn
  have hhExt_sm : ContDiff ℝ 2 hExt := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hy : y ∈ ball (0 : E2) 1
    · exact (hχ_sm.of_le (by simp)).contDiffAt.mul (hh_sm.contDiffAt (isOpen_ball.mem_nhds hy))
    · have hge : (1 + r_cut) / 2 < ‖y‖ := by
        have : 1 ≤ ‖y‖ := by simpa [mem_ball_zero_iff] using hy
        linarith
      have hev : hExt =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hge] with w hw
        have h1 : 1 ≤ (‖w‖ - r_cut) / ((1 - r_cut) / 2) := by
          rw [le_div_iff₀ (by linarith)]; linarith
        simp [hExt, χ, Real.smoothTransition.one_of_one_le h1]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hinner_pt : ∀ y ∈ S.zPos '' W,
      ⟪TauCeti.Manifold.mgradient I2 u (S.zPos.symm y),
        TauCeti.Manifold.mgradient I2 v (S.zPos.symm y)⟫ = ⟪∇ hExt y, ∇ ψ y⟫ := by
    intro y hyW
    have hyB : y ∈ ball (0 : E2) 1 := by
      obtain ⟨x, hx, rfl⟩ := hyW
      obtain ⟨y', hy', rfl⟩ := hx.2
      rwa [hzr (S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hy')]
    by_cases hyr : y ∈ ball (0 : E2) r_cut
    · have hyt : y ∈ S.zPos.target := S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hyB
      have hxs : S.zPos.symm y ∈ S.zPos.source := S.zPos.map_target hyt
      have hcb : S.zPos (S.zPos.symm y) ∈ closedBall (0 : E2) 1 := by
        rw [hzr hyt]; exact ball_subset_closedBall hyB
      have hflat := S.hmetric_flat_pos (S.zPos.symm y) hxs hcb
      have hde_inv (w : E2) : mfderiv I2 I2 S.zPos (S.zPos.symm y) (mfderiv I2 I2 S.zPos.symm y w) = w := by
        have hcid : (S.zPos ∘ S.zPos.symm) =ᶠ[𝓝 y] id :=
          Filter.Eventually.mono (S.zPos.open_target.mem_nhds hyt) fun w' hw' ↦ hzr hw'
        have hd1 : MDifferentiableAt I2 I2 S.zPos.symm y :=
          (S.zPos.contMDiffOn_invFun.contMDiffAt (S.zPos.open_target.mem_nhds hyt)).mdifferentiableAt (by simp)
        have hd2 : MDifferentiableAt I2 I2 S.zPos (S.zPos.symm y) :=
          (S.zPos.contMDiffOn_toFun.contMDiffAt (S.zPos.open_source.mem_nhds hxs)).mdifferentiableAt (by simp)
        have heq := (hcid.mfderiv_eq (I := I2) (I' := I2)).symm.trans (mfderiv_comp y hd2 hd1)
        rw [mfderiv_id] at heq
        exact (congrArg (fun L : E2 →L[ℝ] E2 ↦ L w) heq).symm
      let bE : Fin 2 → TangentSpace I2 (S.zPos.symm y) := fun k ↦ mfderiv I2 I2 S.zPos.symm y (bStd k)
      have hbE_on : Orthonormal ℝ bE := by
        rw [orthonormal_iff_ite]; intro i j
        change S.metric.inner (S.zPos.symm y) (bE i) (bE j) = _
        rw [hflat, hde_inv, hde_inv]; exact orthonormal_iff_ite.mp bStd.orthonormal i j
      let onb : OrthonormalBasis (Fin 2) ℝ (TangentSpace I2 (S.zPos.symm y)) :=
        OrthonormalBasis.mkOfOrthogonalEqBot hbE_on (by
          have hfin : Module.finrank ℝ (TangentSpace I2 (S.zPos.symm y)) = 2 := finrank_euclideanSpace_fin
          rw [hbE_on.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [hfin]),
            Submodule.top_orthogonal_eq_bot])
      rw [← onb.sum_inner_mul_inner, ← bStd.sum_inner_mul_inner (∇ hExt y) (∇ ψ y)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hev_h : hExt =ᶠ[𝓝 y] h := by
        filter_upwards [isOpen_ball.mem_nhds hyr] with w hw
        have hlt : ‖w‖ < r_cut := by simpa [mem_ball_zero_iff] using hw
        have hle0 : (‖w‖ - r_cut) / ((1 - r_cut) / 2) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        dsimp only [hExt, χ]; rw [Real.smoothTransition.zero_of_nonpos hle0, sub_zero, one_mul]
      have hev_ψ : ψ =ᶠ[𝓝 y] (v ∘ S.zPos.symm) := by
        filter_upwards [isOpen_ball.mem_nhds hyB] with w hw; dsimp only [ψ]; exact ite_eq_left hw
      have honb_k : onb k = mfderiv I2 I2 S.zPos.symm y (bStd k) := by
        simp [onb, bE]
      have h1 : ⟪TauCeti.Manifold.mgradient I2 u (S.zPos.symm y), onb k⟫ = ⟪∇ hExt y, bStd k⟫ := by
        rw [real_inner_comm, TauCeti.Manifold.inner_mgradient_right, honb_k,
          gradient, ← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply,
          hev_h.fderiv_eq]
        have hu_d : MDifferentiableAt I2 𝓘(ℝ) u (S.zPos.symm y) :=
          (hu.contMDiffAt (hB_open.mem_nhds ⟨y, hyB, rfl⟩)).mdifferentiableAt (by norm_num)
        have he_s : MDifferentiableAt I2 I2 S.zPos.symm y :=
          (S.zPos.contMDiffOn_invFun.contMDiffAt (S.zPos.open_target.mem_nhds hyt)).mdifferentiableAt (by simp)
        have hcm := congrArg (fun L : TangentSpace I2 y →L[ℝ] ℝ ↦ L (bStd k)) (mfderiv_comp y hu_d he_s)
        rw [mfderiv_eq_fderiv] at hcm; exact hcm.symm
      have h2 : ⟪onb k, TauCeti.Manifold.mgradient I2 v (S.zPos.symm y)⟫ = ⟪bStd k, ∇ ψ y⟫ := by
        rw [TauCeti.Manifold.inner_mgradient_right, honb_k,
          real_inner_comm, gradient, ← InnerProductSpace.toDual_apply_apply,
          LinearIsometryEquiv.apply_symm_apply, hev_ψ.fderiv_eq]
        have hv_d : MDifferentiableAt I2 𝓘(ℝ) v (S.zPos.symm y) := hv.mdifferentiableAt (by simp)
        have he_s : MDifferentiableAt I2 I2 S.zPos.symm y :=
          (S.zPos.contMDiffOn_invFun.contMDiffAt (S.zPos.open_target.mem_nhds hyt)).mdifferentiableAt (by simp)
        have hcm := congrArg (fun L : TangentSpace I2 y →L[ℝ] ℝ ↦ L (bStd k)) (mfderiv_comp y hv_d he_s)
        rw [mfderiv_eq_fderiv] at hcm; exact hcm.symm
      rw [h1, h2]
    · have hny : y ∉ S.zPos '' tsupport v := fun hm ↦ hyr (hr_cut2.2 hm)
      have hev_v : v =ᶠ[𝓝 (S.zPos.symm y)] 0 := notMem_tsupport_iff_eventuallyEq.mp fun ht ↦ hny
        ⟨S.zPos.symm y, ht, hzr (S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hyB)⟩
      have hev_ψ : ψ =ᶠ[𝓝 y] 0 := by
        filter_upwards [hK_ψ.isClosed.isOpen_compl.mem_nhds hny] with w hw
        dsimp only [ψ]; split_ifs with hwb
        · exact image_eq_zero_of_notMem_tsupport fun ht ↦ hw ⟨S.zPos.symm w, ht,
            hzr (S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hwb)⟩
        · rfl
      have hgv : TauCeti.Manifold.mgradient I2 v (S.zPos.symm y) = 0 := by
        rw [TauCeti.Manifold.mgradient_eq_zero_iff]; exact hev_v.mvfderiv_eq.trans (by simp)
      have hgψ : ∇ ψ y = 0 := by simp [gradient, hev_ψ.fderiv_eq]
      rw [hgv, hgψ, inner_zero_right, inner_zero_right]
  have hrhs_pt : ∀ y ∈ S.zPos '' W,
      v (S.zPos.symm y) * Δ h (S.zPos (S.zPos.symm y)) = ψ y * Δ hExt y := by
    intro y hyW
    have hyB : y ∈ ball (0 : E2) 1 := by
      obtain ⟨x, hx, rfl⟩ := hyW
      obtain ⟨y', hy', rfl⟩ := hx.2
      rwa [hzr (S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hy')]
    have hyt : y ∈ S.zPos.target := S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hyB
    rw [hzr hyt]
    by_cases hyr : y ∈ ball (0 : E2) r_cut
    · have hev_h : hExt =ᶠ[𝓝 y] h := by
        filter_upwards [isOpen_ball.mem_nhds hyr] with w hw
        have hlt : ‖w‖ < r_cut := by simpa [mem_ball_zero_iff] using hw
        have hle0 : (‖w‖ - r_cut) / ((1 - r_cut) / 2) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        dsimp only [hExt, χ]; rw [Real.smoothTransition.zero_of_nonpos hle0, sub_zero, one_mul]
      have hΔ_eq : Δ h y = Δ hExt y := by
        rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis h bStd) y,
          congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis hExt bStd) y]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [(hev_h.symm.iteratedFDeriv ℝ 2).eq_of_nhds]
      dsimp only [ψ]; rw [ite_eq_left hyB, hΔ_eq]
    · have hv0 : v (S.zPos.symm y) = 0 :=
        image_eq_zero_of_notMem_tsupport fun ht ↦ hyr (hr_cut2.2 ⟨S.zPos.symm y, ht, hzr hyt⟩)
      dsimp only [ψ]; rw [ite_eq_left hyB, hv0, zero_mul, zero_mul]
  have hSZW_open : IsOpen (S.zPos '' W) := by
    have : S.zPos '' W = ball (0 : E2) 1 ∩ S.zPos.symm ⁻¹' (chartAt E2 α).source := by
      ext y; constructor
      · rintro ⟨x, ⟨hxc, y', hy', rfl⟩, rfl⟩
        have hyt : y' ∈ S.zPos.target := S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hy'
        rw [hzr hyt]; refine ⟨hy', ?_⟩
        rw [mem_preimage]; simpa [hzl (S.zPos.map_target hyt)] using hxc
      · rintro ⟨hy, hys⟩
        have hyt : y ∈ S.zPos.target := S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hy
        exact ⟨S.zPos.symm y, ⟨hys, y, hy, rfl⟩, hzr hyt⟩
    rw [this]
    exact (S.zPos.contMDiffOn_invFun.continuousOn.mono
      (S.hzPos_target.symm ▸ ball_subset_ball (by norm_num))).isOpen_inter_preimage isOpen_ball (chartAt E2 α).open_source
  rw [setIntegral_congr_fun hSZW_open.measurableSet hinner_pt,
    setIntegral_congr_fun hSZW_open.measurableSet hrhs_pt]
  have hL_full : ∫ y in S.zPos '' W, ⟪∇ hExt y, ∇ ψ y⟫ ∂volume = ∫ y : E2, ⟪∇ hExt y, ∇ ψ y⟫ ∂volume :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      have hny : y ∉ S.zPos '' tsupport v := fun ⟨x, hx, hxy⟩ ↦ hy ⟨x, hv_supp hx, hxy⟩
      have hev_ψ : ψ =ᶠ[𝓝 y] 0 := by
        filter_upwards [hK_ψ.isClosed.isOpen_compl.mem_nhds hny] with w hw
        dsimp only [ψ]; split_ifs with hwb
        · exact image_eq_zero_of_notMem_tsupport fun ht ↦ hw ⟨S.zPos.symm w, ht,
            hzr (S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hwb)⟩
        · rfl
      simp [gradient, hev_ψ.fderiv_eq]
  have hR_full : ∫ y in S.zPos '' W, ψ y * Δ hExt y ∂volume = ∫ y : E2, ψ y * Δ hExt y ∂volume :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      have hψ0 : ψ y = 0 := by
        dsimp only [ψ]; split_ifs with hwb
        · exact image_eq_zero_of_notMem_tsupport fun ht ↦ hy ⟨S.zPos.symm y, hv_supp ht,
            hzr (S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hwb)⟩
        · rfl
      simp [hψ0]
  rw [hL_full, hR_full]
  have hborel_eq : ∀ (m₁ m₂ : MeasurableSpace E2) (b₁ : @BorelSpace E2 _ m₁) (b₂ : @BorelSpace E2 _ m₂)
      (g₁ g₂ : E2 → ℝ),
      (@integral E2 ℝ _ _ m₁ (@volume E2 (@measureSpaceOfInnerProductSpace E2 _ _ _ m₁ b₁)) g₁ =
        -@integral E2 ℝ _ _ m₁ (@volume E2 (@measureSpaceOfInnerProductSpace E2 _ _ _ m₁ b₁)) g₂) →
      (@integral E2 ℝ _ _ m₂ (@volume E2 (@measureSpaceOfInnerProductSpace E2 _ _ _ m₂ b₂)) g₁ =
        -@integral E2 ℝ _ _ m₂ (@volume E2 (@measureSpaceOfInnerProductSpace E2 _ _ _ m₂ b₂)) g₂) := by
    intro m₁ m₂ b₁ b₂ g₁ g₂ hg
    have hm : m₁ = m₂ := b₁.measurable_eq.trans b₂.measurable_eq.symm
    subst hm; have hb : b₁ = b₂ := Subsingleton.elim b₁ b₂; subst hb; exact hg
  exact hborel_eq _ _ _ _ _ _
    (integral_inner_grad_eq_neg_mul_laplacian_e2 hhExt_sm (hψ_sm.of_le (by simp)) hψ_c)

set_option maxHeartbeats 800000 in
/-- **Weak harmonicity of `greenFn S`** on `W₀ := {S.xPos, S.xNeg}ᶜ`. -/
theorem weak_harmonic_greenFn (φ : C^∞⟮I2, DoubleE2 C; ℝ⟯)
    (hφ : tsupport (φ : DoubleE2 C → ℝ) ⊆ ({S.xPos, S.xNeg}ᶜ : Set (DoubleE2 C))) :
    let := doubleRiemannianBundle S
    let := isContinuousRiemannianBundle_double S
    let : MeasurableSpace (DoubleE2 C) := borel (DoubleE2 C)
    let : BorelSpace (DoubleE2 C) := ⟨rfl⟩
    ∫ x, ⟪TauCeti.Manifold.mgradient I2 (greenFn S) x,
        TauCeti.Manifold.mgradient I2 φ x⟫
      ∂TauCeti.riemannianVolume I2 (DoubleE2 C) = 0 := by
  classical
  let := doubleRiemannianBundle S
  have := isContMDiffRiemannianBundle_double S
  have := isContinuousRiemannianBundle_double S
  let : MeasurableSpace (DoubleE2 C) := borel (DoubleE2 C)
  have : BorelSpace (DoubleE2 C) := ⟨rfl⟩
  have hM2 : IsManifold I2 2 (DoubleE2 C) := IsManifold.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have : IsManifold I2 ((1 : ℕ∞ω) + 1) (DoubleE2 C) := by
    rw [one_add_one_eq_two]; exact hM2
  have hzr : ∀ {y : E2}, y ∈ S.zPos.target → S.zPos (S.zPos.symm y) = y := fun hy ↦ S.zPos.right_inv hy
  have hzl : ∀ {x : DoubleE2 C}, x ∈ S.zPos.source → S.zPos.symm (S.zPos x) = x := fun hx ↦ S.zPos.left_inv hx
  have hsum_int_eq : ∀ (s : Finset (DoubleE2 C)) (f : DoubleE2 C → DoubleE2 C → ℝ),
      (∀ i ∈ s, Integrable (f i) (TauCeti.riemannianVolume I2 (DoubleE2 C))) →
      Integrable (fun x ↦ ∑ i ∈ s, f i x) (TauCeti.riemannianVolume I2 (DoubleE2 C)) ∧
      ∫ x, (∑ i ∈ s, f i x) ∂TauCeti.riemannianVolume I2 (DoubleE2 C) =
        ∑ i ∈ s, ∫ x, f i x ∂TauCeti.riemannianVolume I2 (DoubleE2 C) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      have ⟨hint_t, heq_t⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hint_a := hf a (Finset.mem_insert_self a t)
      have hfun : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x :=
        funext fun x ↦ Finset.sum_insert ha
      rw [hfun, Finset.sum_insert ha]
      exact ⟨hint_a.add hint_t, (integral_add hint_a hint_t).trans (congrArg _ heq_t)⟩
  -- It suffices to prove `∫ ⟪∇u₀, ∇φ⟫ = -∫ φ * greenRHS0` (then add `integral_inner_mgradient_greenCorrection`).
  have hpot_part : ∀ (ψ : C^∞⟮I2, DoubleE2 C; ℝ⟯),
      tsupport (ψ : DoubleE2 C → ℝ) ⊆ S.zPos.symm '' ball (0 : E2) 1 →
      S.xPos ∉ tsupport (ψ : DoubleE2 C → ℝ) →
      ∫ x, ⟪TauCeti.Manifold.mgradient I2 (greenPotential0 S) x,
          TauCeti.Manifold.mgradient I2 ψ x⟫
        ∂TauCeti.riemannianVolume I2 (DoubleE2 C) =
      -∫ x, ψ x * greenRHS0 S x ∂TauCeti.riemannianVolume I2 (DoubleE2 C) := by
    intro ψ hψ_B hψ_nopole
    have hK_comp : IsCompact (tsupport (ψ : DoubleE2 C → ℝ)) := isClosed_closure.isCompact
    -- Finite smooth partition of unity subordinate to `{ (chartAt E2 α).source ∩ B1 }`.
    let Uα (α : DoubleE2 C) : Set (DoubleE2 C) :=
      if α ∈ tsupport (ψ : DoubleE2 C → ℝ)
      then (chartAt E2 α).source ∩ S.zPos.symm '' ball (0 : E2) 1
      else (tsupport (ψ : DoubleE2 C → ℝ))ᶜ
    have hB_open : IsOpen (S.zPos.symm '' ball (0 : E2) 1) := by
      have : S.zPos.symm '' ball (0 : E2) 1 = S.zPos.source ∩ S.zPos ⁻¹' ball (0 : E2) 1 := by
        ext x; constructor
        · rintro ⟨y, hy, rfl⟩
          have hyt : y ∈ S.zPos.target := S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hy
          exact ⟨S.zPos.map_target hyt, by rw [mem_preimage]; exact (hzr hyt).symm ▸ hy⟩
        · rintro ⟨hxs, hxb⟩; exact ⟨S.zPos x, hxb, S.zPos.left_inv hxs⟩
      rw [this]
      exact S.zPos.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage S.zPos.open_source isOpen_ball
    have hU_open : ∀ α, IsOpen (Uα α) := fun α ↦ by
      dsimp only [Uα]; split_ifs
      · exact (chartAt E2 α).open_source.inter hB_open
      · exact isClosed_closure.isOpen_compl
    have hU_cov : (univ : Set (DoubleE2 C)) ⊆ ⋃ α, Uα α := fun x _ ↦ by
      by_cases hx : x ∈ tsupport (ψ : DoubleE2 C → ℝ)
      · exact mem_iUnion.mpr ⟨x, by simp only [Uα, ite_eq_left hx]; exact ⟨mem_chart_source E2 x, hψ_B hx⟩⟩
      · exact mem_iUnion.mpr ⟨x, by simp only [Uα, ite_eq_right hx]; exact hx⟩
    obtain ⟨ρ, hρ_sub⟩ :=
      SmoothPartitionOfUnity.exists_isSubordinate I2 (s := (univ : Set (DoubleE2 C)))
        isClosed_univ Uα hU_open hU_cov
    -- By compactness of `DoubleE2 C`, only finitely many `ρ α` have nonempty support.
    have hfin_supp : {α : DoubleE2 C | (Function.support (ρ α)).Nonempty}.Finite := by
      have hlf := ρ.locallyFinite
      obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
        (fun x : DoubleE2 C ↦ interior (hlf x).choose)
        (fun x ↦ isOpen_interior)
        (fun x _ ↦ mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hlf x).choose_spec.1⟩)
      refine (t.finite_toSet.biUnion fun x _ ↦ (hlf x).choose_spec.2).subset ?_
      intro α ⟨y, hy⟩
      obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp (ht (mem_univ y))
      exact mem_biUnion hx ⟨y, hy, interior_subset hyx⟩
    let fin_t : Finset (DoubleE2 C) := hfin_supp.toFinset
    let fin_pos : Finset (DoubleE2 C) := fin_t.filter (fun α ↦ α ∈ tsupport (ψ : DoubleE2 C → ℝ))
    have hsum_pos : ∀ x ∈ tsupport (ψ : DoubleE2 C → ℝ), ∑ α ∈ fin_pos, ρ α x = 1 := by
      intro x hx
      have h1 : ∑ᶠ α, ρ α x = 1 := ρ.sum_eq_one (mem_univ x)
      have hsub : Function.support (fun α ↦ ρ α x) ⊆ (fin_pos : Set (DoubleE2 C)) := by
        intro α hα
        have hmem_t : α ∈ fin_t := hfin_supp.mem_toFinset.mpr ⟨x, hα⟩
        have hmem_ts : α ∈ tsupport (ψ : DoubleE2 C → ℝ) := by
          by_contra hnt
          have hsub_c : tsupport (ρ α) ⊆ (tsupport (ψ : DoubleE2 C → ℝ))ᶜ := by
            simpa [Uα, hnt] using hρ_sub α
          exact hsub_c (subset_closure hα) hx
        exact Finset.mem_filter.mpr ⟨hmem_t, hmem_ts⟩
      rw [← h1, finsum_eq_sum_of_support_subset _ hsub]
    have hsum_ev : ∀ x, (∑ α ∈ fin_pos, ρ α x * ψ x) = ψ x := fun x ↦ by
      rw [← Finset.sum_mul]
      by_cases hx : x ∈ tsupport (ψ : DoubleE2 C → ℝ)
      · rw [hsum_pos x hx, one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
    -- For every `α ∈ fin_pos`, `ρ α * ψ` is supported inside `(chartAt E2 α).source ∩ B1` and misses `xPos`.
    have hterm (α : DoubleE2 C) (hα : α ∈ fin_pos) :
        ∫ x, ⟪TauCeti.Manifold.mgradient I2 (greenPotential0 S) x,
            TauCeti.Manifold.mgradient I2 (fun y ↦ ρ α y * ψ y) x⟫
          ∂TauCeti.riemannianVolume I2 (DoubleE2 C) =
        -∫ x, (ρ α x * ψ x) * greenRHS0 S x ∂TauCeti.riemannianVolume I2 (DoubleE2 C) := by
      have hα_ts : α ∈ tsupport (ψ : DoubleE2 C → ℝ) := (Finset.mem_filter.mp hα).2
      have hsub_W : tsupport (fun y ↦ ρ α y * ψ y) ⊆ (chartAt E2 α).source ∩ S.zPos.symm '' ball (0 : E2) 1 := by
        have h1 : tsupport (fun y ↦ ρ α y * ψ y) ⊆ tsupport (ρ α) :=
          closure_mono fun y hy h0 ↦ hy (by simp [h0])
        exact h1.trans (by simpa [Uα, hα_ts] using hρ_sub α)
      have hsm_p : ContMDiff I2 𝓘(ℝ) ∞ (fun y ↦ ρ α y * ψ y) := (ρ α).contMDiff.mul ψ.contMDiff
      -- Apply `integral_inner_mgradient_flat_single_chart` using a smooth radial cutoff near `xPos`!
      have hnp_p : S.xPos ∉ tsupport (fun y ↦ ρ α y * ψ y) := fun ht ↦
        hψ_nopole (closure_mono (show Function.support (fun y ↦ ρ α y * ψ y) ⊆ Function.support (ψ : DoubleE2 C → ℝ) from
          fun y hy h0 ↦ hy (by dsimp only; rw [h0, mul_zero])) ht)
      have hK_p : IsCompact (S.zPos '' tsupport (fun y ↦ ρ α y * ψ y)) := by
        have hc1 : IsCompact (tsupport (fun y ↦ ρ α y * ψ y)) := isClosed_closure.isCompact
        exact hc1.image_of_continuousOn (S.zPos.contMDiffOn_toFun.continuousOn.mono fun x hx ↦ by
          obtain ⟨y, hy, rfl⟩ := (hsub_W hx).2
          exact S.zPos.map_target (S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hy))
      obtain ⟨r_in, hr_in_pos, hr_in_lt, hr_in_out⟩ :
          ∃ r : ℝ, 0 < r ∧ r < 1 / 4 ∧ ∀ y ∈ S.zPos '' tsupport (fun y ↦ ρ α y * ψ y), r < ‖y‖ := by
        by_cases hne : (S.zPos '' tsupport (fun y ↦ ρ α y * ψ y)).Nonempty
        · obtain ⟨y₀, hy₀, hmin⟩ := hK_p.exists_isMinOn hne continuous_norm.continuousOn
          have hy₀_pos : 0 < ‖y₀‖ := norm_pos_iff.mpr fun h0 ↦ by
            obtain ⟨x, hx, hxy⟩ := hy₀
            have hxs : x ∈ S.zPos.source := by
              obtain ⟨y, hy, rfl⟩ := (hsub_W hx).2
              exact S.zPos.map_target (S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hy)
            have hx_eq : x = S.xPos := S.zPos.injOn hxs (S.hzPos_source.symm ▸ S.hxPos_mem) (by rw [hxy, h0, S.hzPos_center])
            exact hnp_p (hx_eq ▸ hx)
          refine ⟨min (‖y₀‖ / 2) (1 / 8), by positivity, by linarith [min_le_right (‖y₀‖ / 2) (1 / 8)], fun y hy ↦ ?_⟩
          have : ‖y₀‖ ≤ ‖y‖ := hmin hy
          linarith [min_le_left (‖y₀‖ / 2) (1 / 8)]
        · exact ⟨1 / 8, by norm_num, by norm_num, fun y hy ↦ absurd ⟨y, hy⟩ hne⟩
      let u_reg : DoubleE2 C → ℝ := fun x ↦ by
        classical exact if x ∈ S.VPos then
          (Real.smoothTransition ((‖S.zPos x‖ - r_in / 2) / (r_in / 2))) * euclideanLogCutoff (S.zPos x)
        else 0
      have hu_reg_sm : ContMDiffOn I2 𝓘(ℝ) 2 u_reg (S.zPos.symm '' ball (0 : E2) 1) := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := hx
        have hyt : y ∈ S.zPos.target := S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hy
        have hxV : S.zPos.symm y ∈ S.VPos := S.hzPos_source ▸ S.zPos.map_target hyt
        have hsm_e : ContDiffAt ℝ 2 (fun w : E2 ↦
            Real.smoothTransition ((‖w‖ - r_in / 2) / (r_in / 2)) * euclideanLogCutoff w) y := by
          by_cases hlt : ‖y‖ < r_in / 2
          · have hev : (fun w : E2 ↦ Real.smoothTransition ((‖w‖ - r_in / 2) / (r_in / 2)) * euclideanLogCutoff w) =ᶠ[𝓝 y] 0 := by
              filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with w hw
              have hle0 : (‖w‖ - r_in / 2) / (r_in / 2) ≤ 0 :=
                div_nonpos_of_nonpos_of_nonneg (by linarith [show ‖w‖ < r_in / 2 from hw]) (by linarith)
              dsimp only [Pi.zero_apply]; rw [Real.smoothTransition.zero_of_nonpos hle0, zero_mul]
            exact contDiffAt_const.congr_of_eventuallyEq hev
          · have hne : y ≠ 0 := norm_pos_iff.mp (by linarith [not_lt.mp hlt])
            have h1 : ContDiffAt ℝ ∞ (fun w : E2 ↦ Real.smoothTransition ((‖w‖ - r_in / 2) / (r_in / 2))) y :=
              Real.smoothTransition.contDiff.contDiffAt.comp y
                (((contDiffAt_norm ℝ hne).sub contDiffAt_const).div_const _)
            exact (h1.mul (contDiffAt_euclideanLogCutoff hne)).of_le (by simp)
        have hev : u_reg =ᶠ[𝓝 (S.zPos.symm y)] fun x' ↦
            Real.smoothTransition ((‖S.zPos x'‖ - r_in / 2) / (r_in / 2)) * euclideanLogCutoff (S.zPos x') := by
          filter_upwards [S.hVPos_open.mem_nhds hxV] with x' hx'; simp [u_reg, hx']
        have hz_src : S.zPos.symm y ∈ S.zPos.source := by rw [S.hzPos_source]; exact hxV
        have hz_at : ContMDiffAt I2 I2 2 S.zPos (S.zPos.symm y) :=
          (S.zPos.contMDiffOn_toFun.contMDiffAt (S.zPos.open_source.mem_nhds hz_src)).of_le (by simp)
        have hr : S.zPos (S.zPos.symm y) = y := hzr hyt
        have hsm_at : ContMDiffAt I2 𝓘(ℝ) 2 (fun w : E2 ↦
            Real.smoothTransition ((‖w‖ - r_in / 2) / (r_in / 2)) * euclideanLogCutoff w) (S.zPos (S.zPos.symm y)) := by
          rw [hr]; exact hsm_e.contMDiffAt
        have hcomp := hsm_at.comp (S.zPos.symm y) hz_at
        exact (hcomp.congr_of_eventuallyEq hev).contMDiffWithinAt
      have hsc := integral_inner_mgradient_flat_single_chart S α hu_reg_sm hsm_p hsub_W
      have heq_L : ∫ x, ⟪TauCeti.Manifold.mgradient I2 (greenPotential0 S) x,
            TauCeti.Manifold.mgradient I2 (fun y ↦ ρ α y * ψ y) x⟫
          ∂TauCeti.riemannianVolume I2 (DoubleE2 C) =
          ∫ x, ⟪TauCeti.Manifold.mgradient I2 u_reg x,
            TauCeti.Manifold.mgradient I2 (fun y ↦ ρ α y * ψ y) x⟫
          ∂TauCeti.riemannianVolume I2 (DoubleE2 C) := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ tsupport (fun y ↦ ρ α y * ψ y)
        · obtain ⟨y, hy, rfl⟩ := (hsub_W hx).2
          have hyt : y ∈ S.zPos.target := S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hy
          have hgt : r_in < ‖y‖ := hr_in_out y ⟨S.zPos.symm y, hx, hzr hyt⟩
          have hev : greenPotential0 S =ᶠ[𝓝 (S.zPos.symm y)] u_reg := by
            have hopen_an : IsOpen (S.zPos.source ∩ S.zPos ⁻¹' ({w : E2 | r_in < ‖w‖} ∩ {w : E2 | ‖w‖ < 1})) :=
              S.zPos.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage S.zPos.open_source
                ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
            have hmem_an : S.zPos.symm y ∈ S.zPos.source ∩ S.zPos ⁻¹' ({w : E2 | r_in < ‖w‖} ∩ {w : E2 | ‖w‖ < 1}) :=
              ⟨S.zPos.map_target hyt, by
                show r_in < ‖S.zPos (S.zPos.symm y)‖ ∧ ‖S.zPos (S.zPos.symm y)‖ < 1
                rw [hzr hyt]
                exact ⟨hgt, by simpa [mem_ball_zero_iff] using hy⟩⟩
            filter_upwards [hopen_an.mem_nhds hmem_an] with x' ⟨hxs', hgt', hlt'⟩
            have hwV : x' ∈ S.VPos := S.hzPos_source ▸ hxs'
            rw [greenPotential0_eq_of_mem_VPos S hwV]
            simp only [u_reg, hwV, ite_true]
            have hge1 : 1 ≤ (‖S.zPos x'‖ - r_in / 2) / (r_in / 2) := by
              rw [le_div_iff₀ (by linarith)]; linarith [show r_in < ‖S.zPos x'‖ from hgt']
            rw [Real.smoothTransition.one_of_one_le hge1, one_mul]
          have hg_eq : TauCeti.Manifold.mgradient I2 (greenPotential0 S) (S.zPos.symm y) =
              TauCeti.Manifold.mgradient I2 u_reg (S.zPos.symm y) := by
            refine ext_inner_right ℝ fun v ↦ ?_
            rw [TauCeti.Manifold.inner_mgradient, TauCeti.Manifold.inner_mgradient]
            exact congrArg (fun L : TangentSpace I2 _ →L[ℝ] ℝ ↦ L v) hev.mvfderiv_eq
          dsimp only; rw [hg_eq]
        · have h0 : TauCeti.Manifold.mgradient I2 (fun y ↦ ρ α y * ψ y) x = 0 := by
            rw [TauCeti.Manifold.mgradient_eq_zero_iff]
            exact (notMem_tsupport_iff_eventuallyEq.mp hx).mvfderiv_eq.trans (by simp)
          simp [h0]
      have heq_R : ∫ x, (ρ α x * ψ x) * Δ (u_reg ∘ S.zPos.symm) (S.zPos x)
            ∂TauCeti.riemannianVolume I2 (DoubleE2 C) =
          ∫ x, (ρ α x * ψ x) * greenRHS0 S x
            ∂TauCeti.riemannianVolume I2 (DoubleE2 C) := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ tsupport (fun y ↦ ρ α y * ψ y)
        · obtain ⟨y, hy, rfl⟩ := (hsub_W hx).2
          have hyt : y ∈ S.zPos.target := S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hy
          have hgt : r_in < ‖y‖ := hr_in_out y ⟨S.zPos.symm y, hx, hzr hyt⟩
          have hxV : S.zPos.symm y ∈ S.VPos := S.hzPos_source ▸ S.zPos.map_target hyt
          dsimp only; rw [greenRHS0_eq_of_mem_VPos S hxV, hzr hyt]
          congr 1
          have hev : (u_reg ∘ S.zPos.symm) =ᶠ[𝓝 y] euclideanLogCutoff := by
            filter_upwards [((isOpen_lt continuous_const continuous_norm).inter isOpen_ball).mem_nhds ⟨hgt, hy⟩] with w ⟨hw1, hw2⟩
            have hwt : w ∈ S.zPos.target := S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hw2
            have hwV : S.zPos.symm w ∈ S.VPos := S.hzPos_source ▸ S.zPos.map_target hwt
            simp only [Function.comp_apply, u_reg, hwV, ite_true, hzr hwt]
            have hge1 : 1 ≤ (‖w‖ - r_in / 2) / (r_in / 2) := by
              rw [le_div_iff₀ (by linarith)]; linarith [show r_in < ‖w‖ from hw1]
            rw [Real.smoothTransition.one_of_one_le hge1, one_mul]
          have hΔ : Δ (u_reg ∘ S.zPos.symm) y = Δ euclideanLogCutoff y := by
            rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 2) ℝ)) y,
              congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 2) ℝ)) y]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [(hev.iteratedFDeriv ℝ 2).eq_of_nhds]
          rw [hΔ]; unfold euclideanLogRHS
          rw [ite_eq_right (norm_pos_iff.mp (lt_trans hr_in_pos hgt))]
        · simp [image_eq_zero_of_notMem_tsupport hx]
      rw [heq_L, hsc, heq_R]
    -- Sum `hterm` over `α ∈ fin_pos`.
    have hL_sum : ∫ x, ⟪TauCeti.Manifold.mgradient I2 (greenPotential0 S) x,
          TauCeti.Manifold.mgradient I2 ψ x⟫ ∂TauCeti.riemannianVolume I2 (DoubleE2 C) =
        ∑ α ∈ fin_pos, ∫ x, ⟪TauCeti.Manifold.mgradient I2 (greenPotential0 S) x,
          TauCeti.Manifold.mgradient I2 (fun y ↦ ρ α y * ψ y) x⟫
          ∂TauCeti.riemannianVolume I2 (DoubleE2 C) := by
      have hterm_int : ∀ α ∈ fin_pos, Integrable (fun x ↦
          ⟪TauCeti.Manifold.mgradient I2 (greenPotential0 S) x,
            TauCeti.Manifold.mgradient I2 (fun y ↦ ρ α y * ψ y) x⟫)
          (TauCeti.riemannianVolume I2 (DoubleE2 C)) := by
        intro α hα
        have hα_ts : α ∈ tsupport (ψ : DoubleE2 C → ℝ) := (Finset.mem_filter.mp hα).2
        have hsm_p : ContMDiff I2 𝓘(ℝ) ∞ (fun y ↦ ρ α y * ψ y) := (ρ α).contMDiff.mul ψ.contMDiff
        refine Continuous.integrable_of_hasCompactSupport ?_ (isClosed_closure.isCompact)
        rw [continuous_iff_continuousAt]; intro x
        by_cases hx : x ∈ tsupport (fun y ↦ ρ α y * ψ y)
        · have hsub_ρ : tsupport (fun y ↦ ρ α y * ψ y) ⊆ tsupport (ρ α) :=
            closure_mono (show Function.support (fun y ↦ ρ α y * ψ y) ⊆ Function.support (ρ α) from
              fun y hy h0 ↦ hy (by dsimp only; rw [h0, zero_mul]))
          have hsub_ψ : tsupport (fun y ↦ ρ α y * ψ y) ⊆ tsupport (ψ : DoubleE2 C → ℝ) :=
            closure_mono (show Function.support (fun y ↦ ρ α y * ψ y) ⊆ Function.support (ψ : DoubleE2 C → ℝ) from
              fun y hy h0 ↦ hy (by dsimp only; rw [h0, mul_zero]))
          have hsub_W : x ∈ (chartAt E2 α).source ∩ S.zPos.symm '' ball (0 : E2) 1 :=
            (hsub_ρ.trans (by simpa [Uα, hα_ts] using hρ_sub α)) hx
          have hne_p : x ≠ S.xPos := fun h ↦ hψ_nopole (h ▸ hsub_ψ hx)
          have hne_n : x ≠ S.xNeg := fun h ↦ by
            obtain ⟨y, hy, hyx⟩ := hsub_W.2
            have hxV : x ∈ S.VPos := hyx ▸ S.hzPos_source ▸ S.zPos.map_target (S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hy)
            exact S.hV_disjoint.le_bot ⟨hxV, S.xPos, S.hxPos_mem, h ▸ S.hx_swap⟩
          have hg1 := TauCeti.Manifold.contMDiffAt_mgradient (I := I2) (n := 1)
            ((contMDiffAt_greenPotential0 S hne_p hne_n).of_le (by simp))
          have hg2 := TauCeti.Manifold.contMDiff_mgradient (I := I2) (n := 1) (hsm_p.of_le (by simp)) x
          exact (ContMDiffAt.inner_bundle (IB := I2) (F := E2) (E := fun y : DoubleE2 C ↦ TangentSpace I2 y) (b := id)
            (hg1.of_le (by norm_num : (0 : ℕ∞ω) ≤ 1)) (hg2.of_le (by norm_num : (0 : ℕ∞ω) ≤ 1))).continuousAt
        · have hev : (fun y ↦ ⟪TauCeti.Manifold.mgradient I2 (greenPotential0 S) y,
              TauCeti.Manifold.mgradient I2 (fun z ↦ ρ α z * ψ z) y⟫) =ᶠ[𝓝 x] fun _ ↦ 0 := by
            filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
            have h0 : TauCeti.Manifold.mgradient I2 (fun z ↦ ρ α z * ψ z) y = 0 := by
              rw [TauCeti.Manifold.mgradient_eq_zero_iff]
              exact (notMem_tsupport_iff_eventuallyEq.mp hy).mvfderiv_eq.trans (by simp)
            simp [h0]
          exact continuousAt_const.congr hev.symm
      rw [← (hsum_int_eq fin_pos (fun α x ↦
          ⟪TauCeti.Manifold.mgradient I2 (greenPotential0 S) x,
            TauCeti.Manifold.mgradient I2 (fun y ↦ ρ α y * ψ y) x⟫) hterm_int).2]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have hgd : TauCeti.Manifold.mgradient I2 ψ x =
          ∑ α ∈ fin_pos, TauCeti.Manifold.mgradient I2 (fun y ↦ ρ α y * ψ y) x := by
        refine ext_inner_right ℝ fun v ↦ ?_
        rw [TauCeti.Manifold.inner_mgradient, sum_inner]
        have hsum_md : mvfderiv I2 ψ x = ∑ α ∈ fin_pos, mvfderiv I2 (fun y ↦ ρ α y * ψ y) x := by
          have hfin_md : ∀ s : Finset (DoubleE2 C),
              MDifferentiableAt I2 𝓘(ℝ) (fun y ↦ ∑ α ∈ s, ρ α y * ψ y) x ∧
              mvfderiv I2 (fun y ↦ ∑ α ∈ s, ρ α y * ψ y) x =
                ∑ α ∈ s, mvfderiv I2 (fun y ↦ ρ α y * ψ y) x := fun s ↦ by
            induction s using Finset.induction_on with
            | empty =>
              refine ⟨mdifferentiableAt_const, ?_⟩
              simp [mvfderiv_const]
            | @insert a t ha ih =>
              have hfun : (fun y ↦ ∑ α ∈ insert a t, ρ α y * ψ y) =
                  (fun y ↦ ρ a y * ψ y) + (fun y ↦ ∑ α ∈ t, ρ α y * ψ y) :=
                funext fun y ↦ Finset.sum_insert ha
              have hd_a : MDifferentiableAt I2 𝓘(ℝ) (fun y ↦ ρ a y * ψ y) x :=
                ((ρ a).contMDiff.mul ψ.contMDiff).mdifferentiableAt (by simp)
              refine ⟨hfun ▸ hd_a.add ih.1, ?_⟩
              rw [hfun, Finset.sum_insert ha, mvfderiv_add hd_a ih.1, ih.2]
          have h := (hfin_md fin_pos).2
          rwa [show (fun y ↦ ∑ α ∈ fin_pos, ρ α y * ψ y) = ψ from funext hsum_ev] at h
        rw [hsum_md, sum_apply]
        refine Finset.sum_congr rfl fun α _ ↦ (TauCeti.Manifold.inner_mgradient v).symm
      dsimp only; rw [hgd, inner_sum]
    have hR_sum : ∫ x, ψ x * greenRHS0 S x ∂TauCeti.riemannianVolume I2 (DoubleE2 C) =
        ∑ α ∈ fin_pos, ∫ x, (ρ α x * ψ x) * greenRHS0 S x ∂TauCeti.riemannianVolume I2 (DoubleE2 C) := by
      rw [← (hsum_int_eq fin_pos (fun α x ↦ (ρ α x * ψ x) * greenRHS0 S x) (fun α _ ↦
        (((ρ α).contMDiff.mul ψ.contMDiff).mul (contMDiff_greenRHS0 S)).continuous.integrable_of_hasCompactSupport
          isClosed_closure.isCompact)).2]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [← Finset.sum_mul, hsum_ev x]
    rw [hL_sum, hR_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl hterm
  -- Split `φ` using smooth radial cutoffs around `xPos` and `xNeg` supported in `ball 0 (7/8)`.
  have hχ1_sm : ContDiff ℝ ∞ (fun y : E2 ↦ 1 - Real.smoothTransition ((‖y‖ - 3 / 4) / (1 / 8))) := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hy : ‖y‖ < 3 / 4
    · have hev : (fun y : E2 ↦ 1 - Real.smoothTransition ((‖y‖ - 3 / 4) / (1 / 8))) =ᶠ[𝓝 y] fun _ ↦ 1 := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with w hw
        rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hne : y ≠ 0 := norm_pos_iff.mp (by linarith [not_lt.mp hy])
      exact contDiffAt_const.sub (Real.smoothTransition.contDiff.contDiffAt.comp y
        (((contDiffAt_norm ℝ hne).sub contDiffAt_const).div_const _))
  let ηPos : DoubleE2 C → ℝ := fun x ↦ by
    classical exact if x ∈ S.VPos then 1 - Real.smoothTransition ((‖S.zPos x‖ - 3 / 4) / (1 / 8)) else 0
  let ηNeg : DoubleE2 C → ℝ := fun x ↦ ηPos (DoubleE2.swap x)
  have hηPos_sm : ContMDiff I2 𝓘(ℝ) ∞ ηPos := fun x ↦ by
    by_cases hx : x ∈ S.VPos
    · have hev : ηPos =ᶠ[𝓝 x] fun w ↦ 1 - Real.smoothTransition ((‖S.zPos w‖ - 3 / 4) / (1 / 8)) := by
        filter_upwards [S.hVPos_open.mem_nhds hx] with w hw; simp [ηPos, hw]
      have hsrc : x ∈ S.zPos.source := by rw [S.hzPos_source]; exact hx
      exact (hχ1_sm.contMDiff.contMDiffAt.comp x
        (S.zPos.contMDiffOn_toFun.contMDiffAt (S.zPos.open_source.mem_nhds hsrc))).congr_of_eventuallyEq hev
    · have hcl : IsClosed (S.zPos.symm '' closedBall (0 : E2) (7 / 8)) :=
        ((isCompact_closedBall (0 : E2) (7 / 8)).image_of_continuousOn
          (S.zPos.contMDiffOn_invFun.continuousOn.mono (S.hzPos_target.symm ▸ closedBall_subset_ball (by norm_num)))).isClosed
      have hnx : x ∉ S.zPos.symm '' closedBall (0 : E2) (7 / 8) := fun ⟨y, hy, hxy⟩ ↦
        hx (hxy ▸ S.hzPos_source ▸ S.zPos.map_target (S.hzPos_target.symm ▸ closedBall_subset_ball (by norm_num) hy))
      have hev : ηPos =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [hcl.isOpen_compl.mem_nhds hnx] with w hw
        dsimp only [ηPos]; split_ifs with hwV
        · have hge : 7 / 8 < ‖S.zPos w‖ := by
            by_contra hle; push Not at hle
            exact hw ⟨S.zPos w, by simpa [mem_closedBall_zero_iff] using hle, S.zPos.left_inv (S.hzPos_source.symm ▸ hwV)⟩
          rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]
        · rfl
      exact contMDiffAt_const.congr_of_eventuallyEq hev
  have hηNeg_sm : ContMDiff I2 𝓘(ℝ) ∞ ηNeg := hηPos_sm.comp DoubleE2.swap.contMDiff
  let φPos : C^∞⟮I2, DoubleE2 C; ℝ⟯ := ⟨fun x ↦ ηPos x * φ x, hηPos_sm.mul φ.contMDiff⟩
  let φNeg : C^∞⟮I2, DoubleE2 C; ℝ⟯ := ⟨fun x ↦ ηNeg x * φ x, hηNeg_sm.mul φ.contMDiff⟩
  have hφPos_B : tsupport (φPos : DoubleE2 C → ℝ) ⊆ S.zPos.symm '' ball (0 : E2) 1 := by
    have hcl : IsClosed (S.zPos.symm '' closedBall (0 : E2) (7 / 8)) :=
      ((isCompact_closedBall (0 : E2) (7 / 8)).image_of_continuousOn
        (S.zPos.contMDiffOn_invFun.continuousOn.mono (S.hzPos_target.symm ▸ closedBall_subset_ball (by norm_num)))).isClosed
    refine (closure_minimal ?_ hcl).trans (image_mono (closedBall_subset_ball (by norm_num)))
    intro x hx
    by_contra hnt; apply hx; change ηPos x * φ x = 0
    have : ηPos x = 0 := by
      dsimp only [ηPos]; split_ifs with hwV
      · have hge : 7 / 8 < ‖S.zPos x‖ := by
          by_contra hle; push Not at hle
          exact hnt ⟨S.zPos x, by simpa [mem_closedBall_zero_iff] using hle, S.zPos.left_inv (S.hzPos_source.symm ▸ hwV)⟩
        rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]
      · rfl
    rw [this, zero_mul]
  have hφPos_np : S.xPos ∉ tsupport (φPos : DoubleE2 C → ℝ) := fun ht ↦
    (hφ (closure_mono (show Function.support (φPos : DoubleE2 C → ℝ) ⊆ Function.support (φ : DoubleE2 C → ℝ) from
      fun x hx h0 ↦ hx (by change ηPos x * φ x = 0; rw [h0, mul_zero])) ht)) (by simp)
  have h_pos := hpot_part φPos hφPos_B hφPos_np
  -- Deduce `φNeg` identity by `swap`-isometry invariance.
  let φNegSwap : C^∞⟮I2, DoubleE2 C; ℝ⟯ :=
    ⟨fun x ↦ φNeg (DoubleE2.swap x), φNeg.contMDiff.comp DoubleE2.swap.contMDiff⟩
  have hφNegSwap_B : tsupport (φNegSwap : DoubleE2 C → ℝ) ⊆ S.zPos.symm '' ball (0 : E2) 1 := by
    have hcl : IsClosed (S.zPos.symm '' closedBall (0 : E2) (7 / 8)) :=
      ((isCompact_closedBall (0 : E2) (7 / 8)).image_of_continuousOn
        (S.zPos.contMDiffOn_invFun.continuousOn.mono (S.hzPos_target.symm ▸ closedBall_subset_ball (by norm_num)))).isClosed
    refine (closure_minimal ?_ hcl).trans (image_mono (closedBall_subset_ball (by norm_num)))
    intro x hx
    by_contra hnt; apply hx
    change ηPos (DoubleE2.swap (DoubleE2.swap x)) * φ (DoubleE2.swap x) = 0
    rw [DoubleE2.swap_involutive]
    have : ηPos x = 0 := by
      dsimp only [ηPos]; split_ifs with hwV
      · have hge : 7 / 8 < ‖S.zPos x‖ := by
          by_contra hle; push Not at hle
          exact hnt ⟨S.zPos x, by simpa [mem_closedBall_zero_iff] using hle, S.zPos.left_inv (S.hzPos_source.symm ▸ hwV)⟩
        rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]
      · rfl
    rw [this, zero_mul]
  have hφNegSwap_np : S.xPos ∉ tsupport (φNegSwap : DoubleE2 C → ℝ) := fun ht ↦ by
    have hsub : tsupport (φNegSwap : DoubleE2 C → ℝ) ⊆ DoubleE2.swap ⁻¹' tsupport (φ : DoubleE2 C → ℝ) :=
      closure_minimal (fun x (hx : _ ≠ 0) ↦ subset_closure fun h0 ↦ hx (by
        change ηNeg (DoubleE2.swap x) * φ (DoubleE2.swap x) = 0; rw [h0, mul_zero]))
        (isClosed_closure.preimage DoubleE2.swap.continuous)
    have hmem : S.xNeg ∈ tsupport (φ : DoubleE2 C → ℝ) := by
      simpa [S.hx_swap] using hsub ht
    exact hφ hmem (by simp)
  have h_neg_sw := hpot_part φNegSwap hφNegSwap_B hφNegSwap_np
  have hswap_iso : TauCeti.IsLocalRiemannianIsometry I2 I2 (DoubleE2.swap (C := C)) :=
    { contMDiff := DoubleE2.swap.contMDiff
      isInvertible_mfderiv := fun x ↦ by
        let L := mfderiv I2 I2 (DoubleE2.swap (C := C)) x
        have hinj : Function.Injective L := fun v w hvw ↦ by
          have hcm := mfderiv_comp x
            (DoubleE2.swap.contMDiff.mdifferentiableAt (by simp))
            (DoubleE2.swap.contMDiff.mdifferentiableAt (by simp))
          have hid : (DoubleE2.swap (C := C) ∘ DoubleE2.swap) = id := funext DoubleE2.swap_involutive
          rw [hid, mfderiv_id] at hcm
          have h1 := congrArg (fun T ↦ T v) hcm.symm
          have h2 := congrArg (fun T ↦ T w) hcm.symm
          exact h1.symm.trans ((congrArg (mfderiv I2 I2 (DoubleE2.swap (C := C)) (DoubleE2.swap x)) hvw).trans h2)
        have hbij : Function.Bijective L.toLinearMap :=
          ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rfl)).mp hinj⟩
        exact ⟨(LinearEquiv.ofBijective L.toLinearMap hbij).toContinuousLinearEquiv, rfl⟩
      inner_mfderiv := fun x v w ↦ S.hmetric_swap x v w }
  have h_neg : ∫ x, ⟪TauCeti.Manifold.mgradient I2 (greenPotential0 S) x,
        TauCeti.Manifold.mgradient I2 φNeg x⟫
      ∂TauCeti.riemannianVolume I2 (DoubleE2 C) =
      -∫ x, φNeg x * greenRHS0 S x ∂TauCeti.riemannianVolume I2 (DoubleE2 C) := by
    have hmp := DoubleE2.swap.toHomeomorph.measurePreserving_riemannianVolume (I := I2) (I' := I2)
      (fun x v w ↦ S.hmetric_swap x v w)
    have hL : ∫ x, ⟪TauCeti.Manifold.mgradient I2 (greenPotential0 S) x,
          TauCeti.Manifold.mgradient I2 φNeg x⟫ ∂TauCeti.riemannianVolume I2 (DoubleE2 C) =
        -∫ x, ⟪TauCeti.Manifold.mgradient I2 (greenPotential0 S) x,
          TauCeti.Manifold.mgradient I2 φNegSwap x⟫ ∂TauCeti.riemannianVolume I2 (DoubleE2 C) := by
      have hcomp := hmp.integral_comp DoubleE2.swap.toHomeomorph.measurableEmbedding
        (fun x ↦ ⟪TauCeti.Manifold.mgradient I2 (greenPotential0 S) x,
          TauCeti.Manifold.mgradient I2 φNeg x⟫)
      rw [← hcomp, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hxp : x ∈ ({S.xPos, S.xNeg}ᶜ : Set (DoubleE2 C))
      · have hne : x ≠ S.xPos ∧ x ≠ S.xNeg := by simpa [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] using hxp
        have hsw_ne : DoubleE2.swap x ≠ S.xPos ∧ DoubleE2.swap x ≠ S.xNeg := by
          refine ⟨fun h ↦ hne.2 ?_, fun h ↦ hne.1 ?_⟩
          · rw [← DoubleE2.swap_involutive x, h, S.hx_swap]
          · rw [← DoubleE2.swap_involutive x, h, ← S.hx_swap, DoubleE2.swap_involutive]
        have h1 : ⟪TauCeti.Manifold.mgradient I2 (greenPotential0 S) (DoubleE2.swap x),
            TauCeti.Manifold.mgradient I2 φNeg (DoubleE2.swap x)⟫ =
            ⟪TauCeti.Manifold.mgradient I2 (greenPotential0 S ∘ DoubleE2.swap) x,
            TauCeti.Manifold.mgradient I2 (φNeg ∘ DoubleE2.swap) x⟫ :=
          (hswap_iso.inner_mgradient_comp_comp
            ((contMDiffAt_greenPotential0 S hsw_ne.1 hsw_ne.2).mdifferentiableAt (by simp))
            (φNeg.contMDiff.contMDiffAt.mdifferentiableAt (by simp))).symm
        change ⟪TauCeti.Manifold.mgradient I2 (greenPotential0 S) (DoubleE2.swap x),
            TauCeti.Manifold.mgradient I2 φNeg (DoubleE2.swap x)⟫ = _
        rw [h1, show greenPotential0 S ∘ DoubleE2.swap = -greenPotential0 S from funext (greenPotential0_swap S),
          TauCeti.Manifold.mgradient_neg, inner_neg_left]; rfl
      · have hmem_p : x = S.xPos ∨ x = S.xNeg := by
          simpa [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_not, or_iff_not_imp_left] using hxp
        have hnt : x ∉ tsupport (φNegSwap : DoubleE2 C → ℝ) := by
          rcases hmem_p with rfl | rfl
          · exact hφNegSwap_np
          · intro ht
            have hsub : tsupport (φNegSwap : DoubleE2 C → ℝ) ⊆ DoubleE2.swap ⁻¹' tsupport (φ : DoubleE2 C → ℝ) :=
              closure_minimal (fun y (hy : _ ≠ 0) ↦ subset_closure fun h0 ↦ hy (by
                change ηNeg (DoubleE2.swap y) * φ (DoubleE2.swap y) = 0; rw [h0, mul_zero]))
                (isClosed_closure.preimage DoubleE2.swap.continuous)
            have hmem : S.xPos ∈ tsupport (φ : DoubleE2 C → ℝ) := by
              have h' := hsub ht
              rw [mem_preimage, ← S.hx_swap, DoubleE2.swap_involutive] at h'; exact h'
            exact hφ hmem (by simp)
        have hnt' : DoubleE2.swap x ∉ tsupport (φNeg : DoubleE2 C → ℝ) := fun ht ↦ hnt (by
          have hpre : DoubleE2.swap ⁻¹' tsupport (φNeg : DoubleE2 C → ℝ) = tsupport (φNegSwap : DoubleE2 C → ℝ) := by
            change DoubleE2.swap.toHomeomorph ⁻¹' closure (Function.support (φNeg : DoubleE2 C → ℝ)) = _
            rw [DoubleE2.swap.toHomeomorph.preimage_closure]; rfl
          rw [← hpre]; exact ht)
        have h0a : TauCeti.Manifold.mgradient I2 φNeg (DoubleE2.swap x) = 0 := by
          rw [TauCeti.Manifold.mgradient_eq_zero_iff]
          exact (notMem_tsupport_iff_eventuallyEq.mp hnt').mvfderiv_eq.trans (by simp)
        have h0b : TauCeti.Manifold.mgradient I2 φNegSwap x = 0 := by
          rw [TauCeti.Manifold.mgradient_eq_zero_iff]
          exact (notMem_tsupport_iff_eventuallyEq.mp hnt).mvfderiv_eq.trans (by simp)
        change ⟪TauCeti.Manifold.mgradient I2 (greenPotential0 S) (DoubleE2.swap x),
            TauCeti.Manifold.mgradient I2 φNeg (DoubleE2.swap x)⟫ =
          -⟪TauCeti.Manifold.mgradient I2 (greenPotential0 S) x,
            TauCeti.Manifold.mgradient I2 φNegSwap x⟫
        rw [h0a, h0b]; simp only [inner_zero_right, neg_zero]
    have hR : ∫ x, φNeg x * greenRHS0 S x ∂TauCeti.riemannianVolume I2 (DoubleE2 C) =
        -∫ x, φNegSwap x * greenRHS0 S x ∂TauCeti.riemannianVolume I2 (DoubleE2 C) := by
      rw [← hmp.integral_comp DoubleE2.swap.toHomeomorph.measurableEmbedding, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      change φNeg (DoubleE2.swap x) * greenRHS0 S (DoubleE2.swap x) = -(φNegSwap x * greenRHS0 S x)
      rw [greenRHS0_swap S]; change φNegSwap x * -greenRHS0 S x = _; ring
    rw [hL, h_neg_sw, hR, neg_neg]
  -- Combine `φPos` and `φNeg` (since `greenPotential0 S = 0` outside `{ηPos = 1} ∪ {ηNeg = 1}`).
  have hlin_u0 : ∫ x, ⟪TauCeti.Manifold.mgradient I2 (greenPotential0 S) x,
        TauCeti.Manifold.mgradient I2 φ x⟫
      ∂TauCeti.riemannianVolume I2 (DoubleE2 C) =
      -∫ x, φ x * greenRHS0 S x ∂TauCeti.riemannianVolume I2 (DoubleE2 C) := by
    have hL_eq : ∫ x, ⟪TauCeti.Manifold.mgradient I2 (greenPotential0 S) x,
          TauCeti.Manifold.mgradient I2 φ x⟫ ∂TauCeti.riemannianVolume I2 (DoubleE2 C) =
        (∫ x, ⟪TauCeti.Manifold.mgradient I2 (greenPotential0 S) x,
            TauCeti.Manifold.mgradient I2 φPos x⟫ ∂TauCeti.riemannianVolume I2 (DoubleE2 C)) +
        (∫ x, ⟪TauCeti.Manifold.mgradient I2 (greenPotential0 S) x,
            TauCeti.Manifold.mgradient I2 φNeg x⟫ ∂TauCeti.riemannianVolume I2 (DoubleE2 C)) := by
      rw [← integral_add]
      · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hxP : x ∈ S.VPos ∧ ‖S.zPos x‖ < 3 / 4
        · have hevP : (φPos : DoubleE2 C → ℝ) =ᶠ[𝓝 x] (φ : DoubleE2 C → ℝ) := by
            filter_upwards [(S.zPos.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage
              S.zPos.open_source (isOpen_lt continuous_norm continuous_const)).mem_nhds
              ⟨S.hzPos_source.symm ▸ hxP.1, hxP.2⟩] with w ⟨hws, hwlt⟩
            have hwV : w ∈ S.VPos := S.hzPos_source ▸ hws
            change ηPos w * φ w = φ w
            have hle0 : (‖S.zPos w‖ - 3 / 4) / (1 / 8) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by linarith [show ‖S.zPos w‖ < 3 / 4 from hwlt]) (by norm_num)
            dsimp only [ηPos]; rw [ite_eq_left hwV, Real.smoothTransition.zero_of_nonpos hle0, sub_zero, one_mul]
          have hevN : (φNeg : DoubleE2 C → ℝ) =ᶠ[𝓝 x] 0 := by
            filter_upwards [S.hVPos_open.mem_nhds hxP.1] with w hw
            have hns : DoubleE2.swap w ∉ S.VPos := fun hs ↦ S.hV_disjoint.le_bot ⟨hs, ⟨w, hw, rfl⟩⟩
            change ηPos (DoubleE2.swap w) * φ w = 0; simp [ηPos, hns]
          have hg1 : TauCeti.Manifold.mgradient I2 φPos x = TauCeti.Manifold.mgradient I2 φ x := by
            refine ext_inner_right ℝ fun v ↦ ?_
            rw [TauCeti.Manifold.inner_mgradient, TauCeti.Manifold.inner_mgradient]
            exact congrArg (fun L ↦ L v) hevP.mvfderiv_eq
          have hg2 : TauCeti.Manifold.mgradient I2 φNeg x = 0 := by
            rw [TauCeti.Manifold.mgradient_eq_zero_iff]
            exact hevN.mvfderiv_eq.trans (by simp)
          dsimp only; rw [hg1, hg2, inner_zero_right, add_zero]
        · by_cases hxN : DoubleE2.swap x ∈ S.VPos ∧ ‖S.zPos (DoubleE2.swap x)‖ < 3 / 4
          · have hevN : (φNeg : DoubleE2 C → ℝ) =ᶠ[𝓝 x] (φ : DoubleE2 C → ℝ) := by
              have hopen : IsOpen (DoubleE2.swap ⁻¹' (S.zPos.source ∩ S.zPos ⁻¹' {y : E2 | ‖y‖ < 3 / 4})) :=
                (S.zPos.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage
                  S.zPos.open_source (isOpen_lt continuous_norm continuous_const)).preimage DoubleE2.swap.continuous
              filter_upwards [hopen.mem_nhds ⟨S.hzPos_source.symm ▸ hxN.1, hxN.2⟩] with w ⟨hws, hwlt⟩
              have hwV : DoubleE2.swap w ∈ S.VPos := S.hzPos_source ▸ hws
              change ηPos (DoubleE2.swap w) * φ w = φ w
              have hle0 : (‖S.zPos (DoubleE2.swap w)‖ - 3 / 4) / (1 / 8) ≤ 0 :=
                div_nonpos_of_nonpos_of_nonneg (by linarith [show ‖S.zPos (DoubleE2.swap w)‖ < 3 / 4 from hwlt]) (by norm_num)
              dsimp only [ηPos]; rw [ite_eq_left hwV, Real.smoothTransition.zero_of_nonpos hle0, sub_zero, one_mul]
            have hevP : (φPos : DoubleE2 C → ℝ) =ᶠ[𝓝 x] 0 := by
              filter_upwards [(S.hVPos_open.preimage DoubleE2.swap.continuous).mem_nhds hxN.1] with w hw
              have hns : w ∉ S.VPos := fun hs ↦ S.hV_disjoint.le_bot ⟨hs, ⟨DoubleE2.swap w, hw, DoubleE2.swap_involutive w⟩⟩
              change ηPos w * φ w = 0; simp [ηPos, hns]
            have hg1 : TauCeti.Manifold.mgradient I2 φNeg x = TauCeti.Manifold.mgradient I2 φ x := by
              refine ext_inner_right ℝ fun v ↦ ?_
              rw [TauCeti.Manifold.inner_mgradient, TauCeti.Manifold.inner_mgradient]
              exact congrArg (fun L ↦ L v) hevN.mvfderiv_eq
            have hg2 : TauCeti.Manifold.mgradient I2 φPos x = 0 := by
              rw [TauCeti.Manifold.mgradient_eq_zero_iff]
              exact hevP.mvfderiv_eq.trans (by simp)
            dsimp only; rw [hg1, hg2, inner_zero_right, zero_add]
          · -- Outside `{‖zPos‖ < 3/4} ∪ {‖zNeg‖ < 3/4}`, `greenPotential0 S = 0` on a neighborhood!
            have hclP : IsClosed (S.zPos.symm '' closedBall (0 : E2) (3 / 4)) :=
              ((isCompact_closedBall (0 : E2) (3 / 4)).image_of_continuousOn
                (S.zPos.contMDiffOn_invFun.continuousOn.mono (S.hzPos_target.symm ▸ closedBall_subset_ball (by norm_num)))).isClosed
            have hclN : IsClosed (DoubleE2.swap ⁻¹' (S.zPos.symm '' closedBall (0 : E2) (3 / 4))) :=
              hclP.preimage DoubleE2.swap.continuous
            have h0_eq : TauCeti.Manifold.mgradient I2 (greenPotential0 S) x = 0 := by
              by_cases hbd : x ∈ S.zPos.symm '' closedBall (0 : E2) (3 / 4) ∨
                  DoubleE2.swap x ∈ S.zPos.symm '' closedBall (0 : E2) (3 / 4)
              · -- On `‖z‖ = 3/4`, `euclideanLogCutoff` has a local max (value 0, neighbors ≤ 0), so `fderiv = 0`.
                have hfd0_of_norm : ∀ y : E2, ‖y‖ = 3 / 4 → fderiv ℝ euclideanLogCutoff y = 0 := fun y hnorm ↦ by
                  have hmax : IsLocalMax euclideanLogCutoff y := by
                    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (by linarith : ‖y‖ < 1)] with w hw
                    rw [show euclideanLogCutoff y = 0 by simp [euclideanLogCutoff, diskPoleCutoff_eq_zero hnorm.ge]]
                    by_cases hpos : 0 < ‖w‖
                    · exact mul_nonpos_of_nonneg_of_nonpos
                        (by unfold diskPoleCutoff; linarith [Real.smoothTransition.le_one ((‖w‖ - 1 / 4) / (1 / 2))])
                        (Real.log_nonpos hpos.le hw.le)
                    · simp [euclideanLogCutoff, show ‖w‖ = 0 by linarith [norm_nonneg w]]
                  exact hmax.fderiv_eq_zero
                rcases hbd with ⟨y, hy, hxy⟩ | ⟨y, hy, hxy⟩
                · subst hxy
                  have hyt : y ∈ S.zPos.target := S.hzPos_target.symm ▸ closedBall_subset_ball (by norm_num) hy
                  have hr : S.zPos (S.zPos.symm y) = y := hzr hyt
                  have hnorm : ‖y‖ = 3 / 4 := le_antisymm (by simpa [mem_closedBall_zero_iff] using hy)
                    (not_lt.mp fun hlt ↦ hxP ⟨S.hzPos_source ▸ S.zPos.map_target hyt, by rwa [hr]⟩)
                  have hev_u0 : greenPotential0 S =ᶠ[𝓝 (S.zPos.symm y)] fun w ↦ euclideanLogCutoff (S.zPos w) := by
                    filter_upwards [S.hVPos_open.mem_nhds (S.hzPos_source ▸ S.zPos.map_target hyt)] with w hw
                    exact greenPotential0_eq_of_mem_VPos S hw
                  have hfd0 : fderiv ℝ euclideanLogCutoff (S.zPos (S.zPos.symm y)) = 0 := by
                    rw [hr]; exact hfd0_of_norm y hnorm
                  rw [TauCeti.Manifold.mgradient_eq_zero_iff, hev_u0.mvfderiv_eq]
                  have hd1 : MDifferentiableAt I2 𝓘(ℝ) euclideanLogCutoff (S.zPos (S.zPos.symm y)) := by
                    rw [hr]
                    exact (contDiffAt_euclideanLogCutoff (norm_pos_iff.mp (by linarith : 0 < ‖y‖))).contMDiffAt.mdifferentiableAt (by simp)
                  have hd2 : MDifferentiableAt I2 I2 S.zPos (S.zPos.symm y) :=
                    (S.zPos.contMDiffOn_toFun.contMDiffAt (S.zPos.open_source.mem_nhds (S.zPos.map_target hyt))).mdifferentiableAt (by simp)
                  change mvfderiv I2 (euclideanLogCutoff ∘ S.zPos) (S.zPos.symm y) = 0
                  rw [mvfderiv_comp (S.zPos.symm y) hd1 hd2, mvfderiv_eq_fderiv, hfd0]
                  ext v; simp
                · have hyt : y ∈ S.zPos.target := S.hzPos_target.symm ▸ closedBall_subset_ball (by norm_num) hy
                  have hzx : S.zPos (DoubleE2.swap x) = y := by rw [← hxy, hzr hyt]
                  have hnorm : ‖y‖ = 3 / 4 := le_antisymm (by simpa [mem_closedBall_zero_iff] using hy)
                    (not_lt.mp fun hlt ↦ hxN ⟨hxy ▸ S.hzPos_source ▸ S.zPos.map_target hyt, by rwa [hzx]⟩)
                  have hev_u0 : greenPotential0 S =ᶠ[𝓝 x] fun w ↦ -euclideanLogCutoff (S.zPos (DoubleE2.swap w)) := by
                    have hV : DoubleE2.swap x ∈ S.VPos := hxy ▸ S.hzPos_source ▸ S.zPos.map_target hyt
                    filter_upwards [(S.hVPos_open.preimage DoubleE2.swap.continuous).mem_nhds hV] with w hw
                    exact greenPotential0_eq_of_mem_VNeg S hw
                  have hfd0 : fderiv ℝ (-euclideanLogCutoff) (S.zPos (DoubleE2.swap x)) = 0 := by
                    rw [hzx, fderiv_neg, hfd0_of_norm y hnorm, neg_zero]
                  rw [TauCeti.Manifold.mgradient_eq_zero_iff, hev_u0.mvfderiv_eq]
                  have hd1 : MDifferentiableAt I2 𝓘(ℝ) (-euclideanLogCutoff) (S.zPos (DoubleE2.swap x)) := by
                    rw [hzx]
                    exact (contDiffAt_euclideanLogCutoff (norm_pos_iff.mp (by linarith : 0 < ‖y‖))).neg.contMDiffAt.mdifferentiableAt (by simp)
                  have hd2 : MDifferentiableAt I2 I2 (fun w ↦ S.zPos (DoubleE2.swap w)) x :=
                    ((S.zPos.contMDiffOn_toFun.contMDiffAt (S.zPos.open_source.mem_nhds (by rw [← hxy]; exact S.zPos.map_target hyt))).comp x
                      DoubleE2.swap.contMDiff.contMDiffAt).mdifferentiableAt (by simp)
                  change mvfderiv I2 ((-euclideanLogCutoff) ∘ (fun w ↦ S.zPos (DoubleE2.swap w))) x = 0
                  rw [mvfderiv_comp x hd1 hd2, mvfderiv_eq_fderiv, hfd0]
                  ext v; simp
              · push Not at hbd
                have hev : greenPotential0 S =ᶠ[𝓝 x] 0 := by
                  filter_upwards [(hclP.isOpen_compl.inter hclN.isOpen_compl).mem_nhds hbd] with w ⟨hwP, hwN⟩
                  by_cases hV : w ∈ S.VPos
                  · rw [greenPotential0_eq_of_mem_VPos S hV]
                    have hgt : 3 / 4 < ‖S.zPos w‖ := by
                      by_contra hle; push Not at hle
                      exact hwP ⟨S.zPos w, by simpa [mem_closedBall_zero_iff] using hle, S.zPos.left_inv (S.hzPos_source.symm ▸ hV)⟩
                    simp [euclideanLogCutoff, diskPoleCutoff_eq_zero hgt.le]
                  · by_cases hVN : DoubleE2.swap w ∈ S.VPos
                    · rw [greenPotential0_eq_of_mem_VNeg S hVN]
                      have hgt : 3 / 4 < ‖S.zPos (DoubleE2.swap w)‖ := by
                        by_contra hle; push Not at hle
                        exact hwN ⟨S.zPos (DoubleE2.swap w), by simpa [mem_closedBall_zero_iff] using hle, S.zPos.left_inv (S.hzPos_source.symm ▸ hVN)⟩
                      simp [euclideanLogCutoff, diskPoleCutoff_eq_zero hgt.le]
                    · exact greenPotential0_eq_zero_outside S hV hVN
                rw [TauCeti.Manifold.mgradient_eq_zero_iff]; exact hev.mvfderiv_eq.trans (by simp)
            simp [h0_eq]
      · refine Continuous.integrable_of_hasCompactSupport ?_ isClosed_closure.isCompact
        rw [continuous_iff_continuousAt]; intro x
        by_cases hx : x ∈ tsupport (φPos : DoubleE2 C → ℝ)
        · have hne_p : x ≠ S.xPos := fun h ↦ hφPos_np (h ▸ hx)
          have hne_n : x ≠ S.xNeg := fun h ↦ by
            obtain ⟨y, hy, hyx⟩ := hφPos_B hx
            have hxV : x ∈ S.VPos := hyx ▸ S.hzPos_source ▸ S.zPos.map_target (S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hy)
            exact S.hV_disjoint.le_bot ⟨hxV, S.xPos, S.hxPos_mem, h ▸ S.hx_swap⟩
          have hg1 := TauCeti.Manifold.contMDiffAt_mgradient (I := I2) (n := 1)
            ((contMDiffAt_greenPotential0 S hne_p hne_n).of_le (by simp))
          have hg2 := TauCeti.Manifold.contMDiff_mgradient (I := I2) (n := 1) (φPos.contMDiff.of_le (by simp)) x
          exact (ContMDiffAt.inner_bundle (IB := I2) (F := E2) (E := fun y : DoubleE2 C ↦ TangentSpace I2 y) (b := id)
            (hg1.of_le (by norm_num : (0 : ℕ∞ω) ≤ 1)) (hg2.of_le (by norm_num : (0 : ℕ∞ω) ≤ 1))).continuousAt
        · have hev : (fun y ↦ ⟪TauCeti.Manifold.mgradient I2 (greenPotential0 S) y,
              TauCeti.Manifold.mgradient I2 φPos y⟫) =ᶠ[𝓝 x] fun _ ↦ 0 := by
            filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
            have h0 : TauCeti.Manifold.mgradient I2 φPos y = 0 := by
              rw [TauCeti.Manifold.mgradient_eq_zero_iff]
              exact (notMem_tsupport_iff_eventuallyEq.mp hy).mvfderiv_eq.trans (by simp)
            simp [h0]
          exact continuousAt_const.congr hev.symm
      · refine Continuous.integrable_of_hasCompactSupport ?_ isClosed_closure.isCompact
        rw [continuous_iff_continuousAt]; intro x
        by_cases hx : x ∈ tsupport (φNeg : DoubleE2 C → ℝ)
        · have hne : x ≠ S.xPos ∧ x ≠ S.xNeg := by
            have := hφ (closure_mono (show Function.support (φNeg : DoubleE2 C → ℝ) ⊆ Function.support (φ : DoubleE2 C → ℝ) from
              fun y hy h0 ↦ hy (by change ηNeg y * φ y = 0; rw [h0, mul_zero])) hx)
            simpa [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] using this
          have hg1 := TauCeti.Manifold.contMDiffAt_mgradient (I := I2) (n := 1)
            ((contMDiffAt_greenPotential0 S hne.1 hne.2).of_le (by simp))
          have hg2 := TauCeti.Manifold.contMDiff_mgradient (I := I2) (n := 1) (φNeg.contMDiff.of_le (by simp)) x
          exact (ContMDiffAt.inner_bundle (IB := I2) (F := E2) (E := fun y : DoubleE2 C ↦ TangentSpace I2 y) (b := id)
            (hg1.of_le (by norm_num : (0 : ℕ∞ω) ≤ 1)) (hg2.of_le (by norm_num : (0 : ℕ∞ω) ≤ 1))).continuousAt
        · have hev : (fun y ↦ ⟪TauCeti.Manifold.mgradient I2 (greenPotential0 S) y,
              TauCeti.Manifold.mgradient I2 φNeg y⟫) =ᶠ[𝓝 x] fun _ ↦ 0 := by
            filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
            have h0 : TauCeti.Manifold.mgradient I2 φNeg y = 0 := by
              rw [TauCeti.Manifold.mgradient_eq_zero_iff]
              exact (notMem_tsupport_iff_eventuallyEq.mp hy).mvfderiv_eq.trans (by simp)
            simp [h0]
          exact continuousAt_const.congr hev.symm
    have hR_eq : ∫ x, φ x * greenRHS0 S x ∂TauCeti.riemannianVolume I2 (DoubleE2 C) =
        (∫ x, φPos x * greenRHS0 S x ∂TauCeti.riemannianVolume I2 (DoubleE2 C)) +
        (∫ x, φNeg x * greenRHS0 S x ∂TauCeti.riemannianVolume I2 (DoubleE2 C)) := by
      have hintP : Integrable (fun x ↦ φPos x * greenRHS0 S x) (TauCeti.riemannianVolume I2 (DoubleE2 C)) :=
        (φPos.contMDiff.mul (contMDiff_greenRHS0 S)).continuous.integrable_of_hasCompactSupport isClosed_closure.isCompact
      have hintN : Integrable (fun x ↦ φNeg x * greenRHS0 S x) (TauCeti.riemannianVolume I2 (DoubleE2 C)) :=
        (φNeg.contMDiff.mul (contMDiff_greenRHS0 S)).continuous.integrable_of_hasCompactSupport isClosed_closure.isCompact
      rw [← integral_add hintP hintN]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hxP : x ∈ S.VPos ∧ ‖S.zPos x‖ < 3 / 4
      · have hns : DoubleE2.swap x ∉ S.VPos := fun hs ↦ S.hV_disjoint.le_bot ⟨hs, ⟨x, hxP.1, rfl⟩⟩
        have hle0 : (‖S.zPos x‖ - 3 / 4) / (1 / 8) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith [hxP.2]) (by norm_num)
        change φ x * greenRHS0 S x = ηPos x * φ x * greenRHS0 S x + ηPos (DoubleE2.swap x) * φ x * greenRHS0 S x
        dsimp only [ηPos]; rw [ite_eq_left hxP.1, ite_eq_right hns, Real.smoothTransition.zero_of_nonpos hle0]; ring
      · by_cases hxN : DoubleE2.swap x ∈ S.VPos ∧ ‖S.zPos (DoubleE2.swap x)‖ < 3 / 4
        · have hns : x ∉ S.VPos := fun hs ↦ S.hV_disjoint.le_bot ⟨hs, ⟨DoubleE2.swap x, hxN.1, DoubleE2.swap_involutive x⟩⟩
          have hle0 : (‖S.zPos (DoubleE2.swap x)‖ - 3 / 4) / (1 / 8) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith [hxN.2]) (by norm_num)
          change φ x * greenRHS0 S x = ηPos x * φ x * greenRHS0 S x + ηPos (DoubleE2.swap x) * φ x * greenRHS0 S x
          dsimp only [ηPos]; rw [ite_eq_left hxN.1, ite_eq_right hns, Real.smoothTransition.zero_of_nonpos hle0]; ring
        · have hg0 : greenRHS0 S x = 0 := by
            by_cases hV : x ∈ S.VPos
            · rw [greenRHS0_eq_of_mem_VPos S hV]
              have hge : 3 / 4 ≤ ‖S.zPos x‖ := by by_contra hlt; exact hxP ⟨hV, lt_of_not_ge hlt⟩
              rcases hge.lt_or_eq with hgt | heq
              · exact euclideanLogRHS_eq_zero_of_ge hgt
              · have hlim : Tendsto (fun t : ℝ ↦ euclideanLogRHS (t • (‖S.zPos x‖⁻¹ • S.zPos x))) (𝓝[>] (3 / 4)) (𝓝 (euclideanLogRHS (S.zPos x))) := by
                  have hc := contDiff_euclideanLogRHS.continuous.continuousAt (x := S.zPos x)
                  have ht : Tendsto (fun t : ℝ ↦ t • (‖S.zPos x‖⁻¹ • S.zPos x)) (𝓝[>] (3 / 4)) (𝓝 (S.zPos x)) := by
                    have h1 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (3 / 4 : ℝ)) (𝓝 (3 / 4 : ℝ)) :=
                      tendsto_id.mono_left nhdsWithin_le_nhds
                    have h2 := h1.smul_const (‖S.zPos x‖⁻¹ • S.zPos x)
                    have hne : ‖S.zPos x‖ ≠ 0 := by linarith [heq]
                    have heq_pt : (3 / 4 : ℝ) • (‖S.zPos x‖⁻¹ • S.zPos x) = S.zPos x := by
                      rw [smul_smul, heq, mul_inv_cancel₀ hne, one_smul]
                    rwa [heq_pt] at h2
                  exact hc.tendsto.comp ht
                refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
                filter_upwards [self_mem_nhdsWithin] with t ht
                have hn : ‖t • (‖S.zPos x‖⁻¹ • S.zPos x)‖ = t := by
                  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [show 3 / 4 < t from ht]),
                    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (by linarith [heq.symm]), mul_one]
                exact (euclideanLogRHS_eq_zero_of_ge (by rwa [hn])).symm
            · by_cases hVN : DoubleE2.swap x ∈ S.VPos
              · rw [greenRHS0_eq_of_mem_VNeg S hVN]
                have hge : 3 / 4 ≤ ‖S.zPos (DoubleE2.swap x)‖ := by by_contra hlt; exact hxN ⟨hVN, lt_of_not_ge hlt⟩
                have h0 : euclideanLogRHS (S.zPos (DoubleE2.swap x)) = 0 := by
                  rcases hge.lt_or_eq with hgt | heq
                  · exact euclideanLogRHS_eq_zero_of_ge hgt
                  · have hlim : Tendsto (fun t : ℝ ↦ euclideanLogRHS (t • (‖S.zPos (DoubleE2.swap x)‖⁻¹ • S.zPos (DoubleE2.swap x))))
                        (𝓝[>] (3 / 4)) (𝓝 (euclideanLogRHS (S.zPos (DoubleE2.swap x)))) := by
                      have hc := contDiff_euclideanLogRHS.continuous.continuousAt (x := S.zPos (DoubleE2.swap x))
                      have ht : Tendsto (fun t : ℝ ↦ t • (‖S.zPos (DoubleE2.swap x)‖⁻¹ • S.zPos (DoubleE2.swap x)))
                          (𝓝[>] (3 / 4)) (𝓝 (S.zPos (DoubleE2.swap x))) := by
                        have h1 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (3 / 4 : ℝ)) (𝓝 (3 / 4 : ℝ)) :=
                          tendsto_id.mono_left nhdsWithin_le_nhds
                        have h2 := h1.smul_const (‖S.zPos (DoubleE2.swap x)‖⁻¹ • S.zPos (DoubleE2.swap x))
                        have hne : ‖S.zPos (DoubleE2.swap x)‖ ≠ 0 := by linarith [heq]
                        have heq_pt : (3 / 4 : ℝ) • (‖S.zPos (DoubleE2.swap x)‖⁻¹ • S.zPos (DoubleE2.swap x)) =
                            S.zPos (DoubleE2.swap x) := by
                          rw [smul_smul, heq, mul_inv_cancel₀ hne, one_smul]
                        rwa [heq_pt] at h2
                      exact hc.tendsto.comp ht
                    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
                    filter_upwards [self_mem_nhdsWithin] with t ht
                    have hn : ‖t • (‖S.zPos (DoubleE2.swap x)‖⁻¹ • S.zPos (DoubleE2.swap x))‖ = t := by
                      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [show 3 / 4 < t from ht]),
                        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (by linarith [heq.symm]), mul_one]
                    exact (euclideanLogRHS_eq_zero_of_ge (by rwa [hn])).symm
                rw [h0, neg_zero]
              · exact greenRHS0_eq_zero_outside S hV hVN
          simp [hg0]
    rw [hL_eq, h_pos, h_neg, hR_eq]; ring
  -- Add `integral_inner_mgradient_greenCorrection`!
  have hw_eq := integral_inner_mgradient_greenCorrection S φ
  have hadd : ∫ x, ⟪TauCeti.Manifold.mgradient I2 (greenFn S) x,
        TauCeti.Manifold.mgradient I2 φ x⟫
      ∂TauCeti.riemannianVolume I2 (DoubleE2 C) =
      (∫ x, ⟪TauCeti.Manifold.mgradient I2 (greenPotential0 S) x,
          TauCeti.Manifold.mgradient I2 φ x⟫
        ∂TauCeti.riemannianVolume I2 (DoubleE2 C)) +
      (∫ x, ⟪TauCeti.Manifold.mgradient I2 (greenCorrection S) x,
          TauCeti.Manifold.mgradient I2 φ x⟫
        ∂TauCeti.riemannianVolume I2 (DoubleE2 C)) := by
    have hpt : ∀ x, ⟪TauCeti.Manifold.mgradient I2 (greenFn S) x,
          TauCeti.Manifold.mgradient I2 φ x⟫ =
        ⟪TauCeti.Manifold.mgradient I2 (greenPotential0 S) x,
            TauCeti.Manifold.mgradient I2 φ x⟫ +
        ⟪TauCeti.Manifold.mgradient I2 (greenCorrection S) x,
            TauCeti.Manifold.mgradient I2 φ x⟫ := fun x ↦ by
      by_cases hx : x ∈ tsupport (φ : DoubleE2 C → ℝ)
      · have hne : x ≠ S.xPos ∧ x ≠ S.xNeg := by
          have := hφ hx; simpa [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] using this
        have h1 : MDifferentiableAt I2 𝓘(ℝ) (greenPotential0 S) x :=
          (contMDiffAt_greenPotential0 S hne.1 hne.2).mdifferentiableAt (by simp)
        have h2 : MDifferentiableAt I2 𝓘(ℝ) (greenCorrection S) x :=
          (contMDiff_greenCorrection S).contMDiffAt.mdifferentiableAt (by simp)
        have hg : TauCeti.Manifold.mgradient I2 (greenFn S) x =
            TauCeti.Manifold.mgradient I2 (greenPotential0 S) x +
              TauCeti.Manifold.mgradient I2 (greenCorrection S) x := by
          refine ext_inner_right ℝ fun v ↦ ?_
          rw [TauCeti.Manifold.inner_mgradient, inner_add_left,
            TauCeti.Manifold.inner_mgradient, TauCeti.Manifold.inner_mgradient]
          exact congrArg (fun L : TangentSpace I2 x →L[ℝ] ℝ ↦ L v) (mvfderiv_add h1 h2)
        rw [hg, inner_add_left]
      · have hev : (φ : DoubleE2 C → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
        have h0 : TauCeti.Manifold.mgradient I2 φ x = 0 := by
          rw [TauCeti.Manifold.mgradient_eq_zero_iff]; exact hev.mvfderiv_eq.trans (by simp)
        simp [h0]
    simp_rw [hpt]
    refine integral_add ?_ ?_
    · refine Continuous.integrable_of_hasCompactSupport ?_ (IsCompact.of_isClosed_subset isClosed_univ.isCompact isClosed_closure (subset_univ _))
      rw [continuous_iff_continuousAt]; intro x
      by_cases hx : x ∈ tsupport (φ : DoubleE2 C → ℝ)
      · have hne : x ≠ S.xPos ∧ x ≠ S.xNeg := by
          have := hφ hx; simpa [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] using this
        have hopen : IsOpen ({S.xPos, S.xNeg}ᶜ : Set (DoubleE2 C)) := (isClosed_singleton.union isClosed_singleton).isOpen_compl
        have h1 : ContMDiffAt I2 𝓘(ℝ) 2 (greenPotential0 S) x := (contMDiffAt_greenPotential0 S hne.1 hne.2).of_le (by simp)
        have hg1 := TauCeti.Manifold.contMDiffAt_mgradient (I := I2) (n := 1) h1
        have hg2 := TauCeti.Manifold.contMDiff_mgradient (I := I2) (n := 1) (φ.contMDiff.of_le (by simp)) x
        exact (ContMDiffAt.inner_bundle (IB := I2) (F := E2) (E := fun y : DoubleE2 C ↦ TangentSpace I2 y) (b := id)
          (hg1.of_le (by norm_num : (0 : ℕ∞ω) ≤ 1)) (hg2.of_le (by norm_num : (0 : ℕ∞ω) ≤ 1))).continuousAt
      · have hev : (fun y ↦ ⟪TauCeti.Manifold.mgradient I2 (greenPotential0 S) y, TauCeti.Manifold.mgradient I2 φ y⟫) =ᶠ[𝓝 x] fun _ ↦ 0 := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
          have h0 : TauCeti.Manifold.mgradient I2 φ y = 0 := by
            rw [TauCeti.Manifold.mgradient_eq_zero_iff]
            exact (notMem_tsupport_iff_eventuallyEq.mp hy).mvfderiv_eq.trans (by simp)
          simp [h0]
        exact continuousAt_const.congr hev.symm
    · exact (TauCeti.Manifold.continuous_inner_mgradient (I := I2)
        ((contMDiff_greenCorrection S).of_le (by simp)) (φ.contMDiff.of_le (by simp))).integrable_of_hasCompactSupport
        (IsCompact.of_isClosed_subset isClosed_univ.isCompact isClosed_closure (subset_univ _))
  dsimp only
  rw [hadd, hlin_u0, hw_eq]
  have hcomm : ∫ x, greenRHS0 S x * φ x ∂TauCeti.riemannianVolume I2 (DoubleE2 C) =
      ∫ x, φ x * greenRHS0 S x ∂TauCeti.riemannianVolume I2 (DoubleE2 C) :=
    integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
  rw [hcomm, neg_add_cancel]

end WeakHarmonicity

/-! ## Section 2 (Step C4): Connectedness of `W₀`, pole normal chart, and holomorphic normal form -/

section HolomorphicNormalForm

variable (S : C.SymmetricFlatMetricData)

/-- Helper: `IsPreconnected.subset_left_or_subset_right` via disjoint open cover. -/
private theorem isPreconnected_subset_or {X : Type*} [TopologicalSpace X] {s u v : Set X}
    (hs : IsPreconnected s) (hu : IsOpen u) (hv : IsOpen v) (hcov : s ⊆ u ∪ v)
    (hdisj : s ∩ (u ∩ v) = ∅) : s ⊆ u ∨ s ⊆ v := by
  by_contra h
  push Not at h
  obtain ⟨x, hxs, hxu⟩ := not_subset.mp h.1
  obtain ⟨y, hys, hyv⟩ := not_subset.mp h.2
  have hne_v : (s ∩ v).Nonempty := ⟨x, hxs, (hcov hxs).resolve_left hxu⟩
  have hne_u : (s ∩ u).Nonempty := ⟨y, hys, (hcov hys).resolve_right hyv⟩
  have hne := hs u v hu hv hcov hne_u hne_v
  rw [hdisj] at hne
  exact hne.ne_empty rfl

/-- Helper: removing `0` from an open ball in `E2` leaves a connected set. -/
private theorem isConnected_ball_diff_zero {R : ℝ} (hR : 0 < R) :
    IsConnected (ball (0 : E2) R \ {0}) := by
  have hrank : 1 < Module.rank ℝ E2 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  have hsph : IsPreconnected (sphere (0 : E2) (R / 2)) :=
    isPreconnected_sphere hrank 0 (R / 2)
  refine ⟨⟨(R / 2) • EuclideanSpace.basisFun (Fin 2) ℝ 0, by
    refine ⟨by rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith),
        (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0, mul_one]; linarith, ?_⟩
    intro h0
    have hn := congrArg norm h0
    rw [norm_smul, Real.norm_of_nonneg (by linarith),
      (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0, mul_one, norm_zero] at hn
    linarith⟩, ?_⟩
  rw [isPreconnected_iff_subset_of_disjoint]
  intro U V hU hV hcov hdisj
  have hsph_sub : sphere (0 : E2) (R / 2) ⊆ ball (0 : E2) R \ {0} := fun y hy ↦ by
    have hn : ‖y‖ = R / 2 := by simpa [mem_sphere_zero_iff_norm] using hy
    exact ⟨by rw [mem_ball_zero_iff, hn]; linarith, norm_pos_iff.mp (by linarith)⟩
  have hrad : ∀ y ∈ ball (0 : E2) R \ {0},
      ((R / 2) / ‖y‖) • y ∈ sphere (0 : E2) (R / 2) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ((1 - t) + t * ((R / 2) / ‖y‖)) • y ∈ ball (0 : E2) R \ {0}) := by
    intro y ⟨hyB, hy0⟩
    have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hlt : ‖y‖ < R := by simpa [mem_ball_zero_iff] using hyB
    refine ⟨by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hn.ne'], fun t ⟨ht0, ht1⟩ ↦ ?_⟩
    have hc_pos : 0 < (1 - t) + t * ((R / 2) / ‖y‖) := by
      have : 0 ≤ (1 - t) := by linarith
      have : 0 ≤ t * ((R / 2) / ‖y‖) := by positivity
      by_cases ht : t = 0
      · subst ht; norm_num
      · have : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
        have : 0 < t * ((R / 2) / ‖y‖) := by positivity
        linarith
    have hc_lt : ((1 - t) + t * ((R / 2) / ‖y‖)) * ‖y‖ < R := by
      have heq : ((1 - t) + t * ((R / 2) / ‖y‖)) * ‖y‖ = (1 - t) * ‖y‖ + t * (R / 2) := by
        field_simp
      rw [heq]; nlinarith
    refine ⟨by rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hc_pos.le]; exact hc_lt, ?_⟩
    exact smul_ne_zero hc_pos.ne' hy0
  rcases isPreconnected_subset_or hsph hU hV (hsph_sub.trans hcov)
      (eq_empty_iff_forall_notMem.mpr fun x ⟨hxs, hxUV⟩ ↦
        (eq_empty_iff_forall_notMem.mp hdisj) x ⟨hsph_sub hxs, hxUV⟩) with hSU | hSV
  · left; intro y hy
    rcases hcov hy with hU' | hV'
    · exact hU'
    · exfalso
      let γ : ℝ → E2 := fun t ↦ ((1 - t) + t * ((R / 2) / ‖y‖)) • y
      have hγ_c : Continuous γ := by fun_prop
      have hγ_sub : γ '' Icc 0 1 ⊆ ball (0 : E2) R \ {0} := by
        rintro _ ⟨t, ht, rfl⟩; exact (hrad y hy).2 t ht
      have hγ_pre : IsPreconnected (γ '' Icc 0 1) := isPreconnected_Icc.image γ hγ_c.continuousOn
      rcases isPreconnected_subset_or hγ_pre hU hV (hγ_sub.trans hcov)
          (eq_empty_iff_forall_notMem.mpr fun x ⟨hxs, hxUV⟩ ↦
            (eq_empty_iff_forall_notMem.mp hdisj) x ⟨hγ_sub hxs, hxUV⟩) with h1 | h2
      · have h0 : y ∈ U := h1 ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [γ]⟩
        exact (eq_empty_iff_forall_notMem.mp hdisj) y ⟨hy, h0, hV'⟩
      · have h1' : ((R / 2) / ‖y‖) • y ∈ V := h2 ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [γ]⟩
        have h1U : ((R / 2) / ‖y‖) • y ∈ U := hSU (hrad y hy).1
        exact (eq_empty_iff_forall_notMem.mp hdisj) _ ⟨hsph_sub (hrad y hy).1, h1U, h1'⟩
  · right; intro y hy
    rcases hcov hy with hU' | hV'
    · exfalso
      let γ : ℝ → E2 := fun t ↦ ((1 - t) + t * ((R / 2) / ‖y‖)) • y
      have hγ_c : Continuous γ := by fun_prop
      have hγ_sub : γ '' Icc 0 1 ⊆ ball (0 : E2) R \ {0} := by
        rintro _ ⟨t, ht, rfl⟩; exact (hrad y hy).2 t ht
      have hγ_pre : IsPreconnected (γ '' Icc 0 1) := isPreconnected_Icc.image γ hγ_c.continuousOn
      rcases isPreconnected_subset_or hγ_pre hU hV (hγ_sub.trans hcov)
          (eq_empty_iff_forall_notMem.mpr fun x ⟨hxs, hxUV⟩ ↦
            (eq_empty_iff_forall_notMem.mp hdisj) x ⟨hγ_sub hxs, hxUV⟩) with h1 | h2
      · have h1' : ((R / 2) / ‖y‖) • y ∈ U := h1 ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [γ]⟩
        have h1V : ((R / 2) / ‖y‖) • y ∈ V := hSV (hrad y hy).1
        exact (eq_empty_iff_forall_notMem.mp hdisj) _ ⟨hsph_sub (hrad y hy).1, h1', h1V⟩
      · have h0 : y ∈ V := h2 ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [γ]⟩
        exact (eq_empty_iff_forall_notMem.mp hdisj) y ⟨hy, hU', h0⟩
    · exact hV'

/-- Helper: removing a point from a connected subset of a 2-manifold that contains a coordinate
ball around that point leaves a connected set. -/
private theorem isConnected_diff_singleton_of_chart {s : Set (DoubleE2 C)} (hs : IsConnected s)
    {p : DoubleE2 C} (e : PartialDiffeomorph I2 I2 (DoubleE2 C) E2 ∞)
    {R : ℝ} (hR : 0 < R) (hp : p ∈ e.source) (hep : e p = 0)
    (hB_tgt : ball (0 : E2) R ⊆ e.target) (hB_sub : e.symm '' ball (0 : E2) R ⊆ s) :
    IsConnected (s \ {p}) := by
  have he_r : ∀ {y : E2}, y ∈ e.target → e (e.symm y) = y := fun hy ↦ e.right_inv hy
  have he_l : ∀ {x : DoubleE2 C}, x ∈ e.source → e.symm (e x) = x := fun hx ↦ e.left_inv hx
  let B : Set (DoubleE2 C) := e.symm '' ball (0 : E2) R
  have hB_open : IsOpen B := by
    have : B = e.source ∩ e ⁻¹' ball (0 : E2) R := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩
        have hyt : y ∈ e.target := hB_tgt hy
        exact ⟨e.map_target hyt, by rw [mem_preimage, he_r hyt]; exact hy⟩
      · rintro ⟨hxs, hxb⟩; exact ⟨e x, hxb, he_l hxs⟩
    rw [this]
    exact e.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball
  have hp_B : p ∈ B := ⟨0, mem_ball_self hR, by rw [← hep]; exact he_l hp⟩
  have hBp_eq : B \ {p} = e.symm '' (ball (0 : E2) R \ {0}) := by
    ext x; constructor
    · rintro ⟨⟨y, hy, rfl⟩, hne⟩
      refine ⟨y, ⟨hy, fun h0 ↦ hne ?_⟩, rfl⟩
      have h0' : y = 0 := h0
      subst h0'; rw [← hep]; exact he_l hp
    · rintro ⟨y, ⟨hy, hy0⟩, rfl⟩
      refine ⟨⟨y, hy, rfl⟩, fun hp' ↦ hy0 ?_⟩
      have hyt : y ∈ e.target := hB_tgt hy
      have hp_eq : e.symm y = p := hp'
      have : y = 0 := by rw [← he_r hyt, hp_eq, hep]
      exact this
  have hBp_conn : IsConnected (B \ {p}) := by
    rw [hBp_eq]
    exact (isConnected_ball_diff_zero hR).image e.symm
      (e.contMDiffOn_invFun.continuousOn.mono (sdiff_subset.trans hB_tgt))
  refine ⟨hBp_conn.nonempty.mono (sdiff_subset_sdiff_left hB_sub), ?_⟩
  rw [isPreconnected_iff_subset_of_disjoint]
  intro U V hU hV hcov hdisj
  have hBp_sub : B \ {p} ⊆ s \ {p} := sdiff_subset_sdiff_left hB_sub
  rcases isPreconnected_subset_or hBp_conn.isPreconnected hU hV (hBp_sub.trans hcov)
      (eq_empty_iff_forall_notMem.mpr fun x ⟨hxs, hxUV⟩ ↦
        (eq_empty_iff_forall_notMem.mp hdisj) x ⟨hBp_sub hxs, hxUV⟩) with h1 | h2
  · left
    let V' : Set (DoubleE2 C) := V \ {p}
    have hs_cov : s ⊆ (U ∪ B) ∪ V' := fun x hx ↦ by
      by_cases hxp : x = p
      · exact Or.inl (Or.inr (hxp ▸ hp_B))
      · rcases hcov ⟨hx, hxp⟩ with hxU | hxV
        · exact Or.inl (Or.inl hxU)
        · exact Or.inr ⟨hxV, hxp⟩
    have hs_disj : s ∩ ((U ∪ B) ∩ V') = ∅ := eq_empty_iff_forall_notMem.mpr fun x ⟨hxs, hxUB, hxV, hxp⟩ ↦ by
      rcases hxUB with hxU | hxB
      · exact (eq_empty_iff_forall_notMem.mp hdisj) x ⟨⟨hxs, hxp⟩, hxU, hxV⟩
      · exact (eq_empty_iff_forall_notMem.mp hdisj) x ⟨⟨hxs, hxp⟩, h1 ⟨hxB, hxp⟩, hxV⟩
    rcases isPreconnected_subset_or hs.isPreconnected (hU.union hB_open) (hV.sdiff isClosed_singleton)
        hs_cov hs_disj with hL | hR
    · intro x hx
      rcases hcov hx with hxU | hxV
      · exact hxU
      · exfalso
        have : x ∈ s ∩ ((U ∪ B) ∩ V') := ⟨hx.1, hL hx.1, hxV, hx.2⟩
        rw [hs_disj] at this; exact this
    · exfalso
      obtain ⟨x₀, hx₀⟩ := hBp_conn.nonempty
      have : x₀ ∈ s ∩ ((U ∪ B) ∩ V') := ⟨hB_sub hx₀.1, Or.inr hx₀.1, hR (hB_sub hx₀.1)⟩
      rw [hs_disj] at this; exact this
  · right
    let U' : Set (DoubleE2 C) := U \ {p}
    have hs_cov : s ⊆ U' ∪ (V ∪ B) := fun x hx ↦ by
      by_cases hxp : x = p
      · exact Or.inr (Or.inr (hxp ▸ hp_B))
      · rcases hcov ⟨hx, hxp⟩ with hxU | hxV
        · exact Or.inl ⟨hxU, hxp⟩
        · exact Or.inr (Or.inl hxV)
    have hs_disj : s ∩ (U' ∩ (V ∪ B)) = ∅ := eq_empty_iff_forall_notMem.mpr fun x ⟨hxs, ⟨hxU, hxp⟩, hxVB⟩ ↦ by
      rcases hxVB with hxV | hxB
      · exact (eq_empty_iff_forall_notMem.mp hdisj) x ⟨⟨hxs, hxp⟩, hxU, hxV⟩
      · exact (eq_empty_iff_forall_notMem.mp hdisj) x ⟨⟨hxs, hxp⟩, hxU, h2 ⟨hxB, hxp⟩⟩
    rcases isPreconnected_subset_or hs.isPreconnected (hU.sdiff isClosed_singleton) (hV.union hB_open)
        hs_cov hs_disj with hL | hR
    · exfalso
      exact (hL (hB_sub hp_B)).2 rfl
    · intro x hx
      rcases hcov hx with hxU | hxV
      · exfalso
        have : x ∈ s ∩ (U' ∩ (V ∪ B)) := ⟨hx.1, ⟨hxU, hx.2⟩, hR hx.1⟩
        rw [hs_disj] at this; exact this
      · exact hxV

/-- **`W₀ := {S.xPos, S.xNeg}ᶜ` is connected** (removing two points from the connected 2-manifold
`DoubleE2 C`). -/
theorem isConnected_compl_pair [ConnectedSpace (DoubleE2 C)] :
    IsConnected ({S.xPos, S.xNeg}ᶜ : Set (DoubleE2 C)) := by
  have huniv : IsConnected (univ : Set (DoubleE2 C)) := isConnected_univ
  have h1 : IsConnected ({S.xPos}ᶜ : Set (DoubleE2 C)) := by
    have := isConnected_diff_singleton_of_chart huniv S.zPos (R := 1) one_pos
      (S.hzPos_source.symm ▸ S.hxPos_mem) S.hzPos_center
      (S.hzPos_target.symm ▸ ball_subset_ball (by norm_num)) (subset_univ _)
    simpa [compl_eq_univ_sdiff] using this
  have hz_r : ∀ {y : E2}, y ∈ S.zPos.target → S.zPos (S.zPos.symm y) = y := fun hy ↦ S.zPos.right_inv hy
  have hz_l : ∀ {x : DoubleE2 C}, x ∈ S.zPos.source → S.zPos.symm (S.zPos x) = x := fun hx ↦ S.zPos.left_inv hx
  let zNeg_pe : PartialEquiv (DoubleE2 C) E2 :=
    { toFun := fun x ↦ S.zPos (DoubleE2.swap x)
      invFun := fun y ↦ DoubleE2.swap (S.zPos.symm y)
      source := DoubleE2.swap ⁻¹' S.zPos.source
      target := S.zPos.target
      map_source' := fun _ hx ↦ S.zPos.map_source hx
      map_target' := fun y hy ↦ by
        show DoubleE2.swap (DoubleE2.swap (S.zPos.symm y)) ∈ S.zPos.source
        rw [DoubleE2.swap_involutive]; exact S.zPos.map_target hy
      left_inv' := fun x hx ↦ by
        show DoubleE2.swap (S.zPos.symm (S.zPos (DoubleE2.swap x))) = x
        rw [hz_l hx, DoubleE2.swap_involutive]
      right_inv' := fun y hy ↦ by
        show S.zPos (DoubleE2.swap (DoubleE2.swap (S.zPos.symm y))) = y
        rw [DoubleE2.swap_involutive, hz_r hy] }
  let zNeg : PartialDiffeomorph I2 I2 (DoubleE2 C) E2 ∞ :=
    { toPartialEquiv := zNeg_pe
      open_source := S.zPos.open_source.preimage DoubleE2.swap.continuous
      open_target := S.zPos.open_target
      contMDiffOn_toFun := S.zPos.contMDiffOn_toFun.comp DoubleE2.swap.contMDiff.contMDiffOn
        (fun _ hx ↦ hx)
      contMDiffOn_invFun := fun y hy ↦
        (DoubleE2.swap.contMDiff (S.zPos.symm y)).comp_contMDiffWithinAt y
          (S.zPos.contMDiffOn_invFun y hy) }
  have hzNeg_src : S.xNeg ∈ zNeg.source := by
    show DoubleE2.swap S.xNeg ∈ S.zPos.source
    rw [← S.hx_swap, DoubleE2.swap_involutive, S.hzPos_source]; exact S.hxPos_mem
  have hzNeg_c : zNeg S.xNeg = 0 := by
    show S.zPos (DoubleE2.swap S.xNeg) = 0
    rw [← S.hx_swap, DoubleE2.swap_involutive, S.hzPos_center]
  have hzNeg_sub : zNeg.symm '' ball (0 : E2) 1 ⊆ ({S.xPos}ᶜ : Set (DoubleE2 C)) := by
    rintro _ ⟨y, hy, rfl⟩ hp
    have hyt : y ∈ S.zPos.target := S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hy
    have hV : S.zPos.symm y ∈ S.VPos := S.hzPos_source ▸ S.zPos.map_target hyt
    have : S.xPos ∈ DoubleE2.swap '' S.VPos := ⟨S.zPos.symm y, hV, hp⟩
    exact S.hV_disjoint.le_bot ⟨S.hxPos_mem, this⟩
  have h2 := isConnected_diff_singleton_of_chart h1 zNeg (R := 1) one_pos hzNeg_src hzNeg_c
    (S.hzPos_target.symm ▸ ball_subset_ball (by norm_num)) hzNeg_sub
  convert h2 using 1
  ext x; simp [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]

/-- Helper: a holomorphic map `F : ℂ → ℂ` on an open neighborhood of `0` with `F 0 = 0` and
`deriv F 0 ≠ 0` restricts to a smooth `PartialDiffeomorph I2 I2 E2 E2 ∞` centered at `0`. -/
private theorem exists_partialDiffeomorph_of_holomorphic {R : ℝ} (hR : 0 < R)
    {F : ℂ → ℂ} (hF_hol : DifferentiableOn ℂ F (ball (0 : ℂ) R))
    (hF0 : F 0 = 0) (hd0 : deriv F 0 ≠ 0) :
    ∃ (Φ : PartialDiffeomorph I2 I2 E2 E2 ∞) (ρ : ℝ),
      0 < ρ ∧ ρ < R ∧
      (0 : E2) ∈ Φ.source ∧ Φ 0 = 0 ∧
      Φ.source ⊆ ball (0 : E2) R ∧
      closedBall (0 : E2) ρ ⊆ Φ.target ∧
      (∀ y ∈ Φ.source, Φ y = complexToE2 (F (complexToE2.symm y))) ∧
      (∀ y ∈ Φ.source, deriv F (complexToE2.symm y) ≠ 0) := by
  have hF_an : AnalyticOnNhd ℂ F (ball (0 : ℂ) R) :=
    (Complex.analyticOnNhd_iff_differentiableOn isOpen_ball).mpr hF_hol
  have hF_sm : ContDiffAt ℝ ∞ F 0 :=
    (hF_an 0 (mem_ball_self hR)).contDiffAt.restrict_scalars ℝ
  let L : ℂ ≃L[ℝ] ℂ :=
    { toFun := fun z ↦ deriv F 0 * z
      invFun := fun z ↦ (deriv F 0)⁻¹ * z
      left_inv := fun z ↦ by field_simp [hd0]
      right_inv := fun z ↦ by field_simp [hd0]
      map_add' := fun z w ↦ mul_add _ _ _
      map_smul' := fun r z ↦ by simp [Algebra.smul_def]; ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hfd_C : HasFDerivAt F L.toContinuousLinearMap 0 := by
    have hd : HasDerivAt F (deriv F 0) 0 :=
      (hF_hol.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))).hasDerivAt
    have hmul : L.toContinuousLinearMap =
        (ContinuousLinearMap.toSpanSingleton ℂ (deriv F 0)).restrictScalars ℝ := by
      ext z; change deriv F 0 * z = z * deriv F 0; ring
    rw [hmul]; exact hd.hasFDerivAt.restrictScalars ℝ
  have hfd_L : HasStrictFDerivAt F L.toContinuousLinearMap 0 :=
    hF_sm.hasStrictFDerivAt hfd_C (by decide)
  let eC := hfd_L.toOpenPartialHomeomorph F
  have h0_src : (0 : ℂ) ∈ eC.source := hfd_L.mem_toOpenPartialHomeomorph_source
  have hsm_all : ∀ z ∈ ball (0 : ℂ) R, ContDiffAt ℝ ∞ F z := fun z hz ↦
    (hF_an z hz).contDiffAt.restrict_scalars ℝ
  have hderiv_cont : ContinuousAt (deriv F) 0 :=
    (hF_an 0 (mem_ball_self hR)).deriv.continuousAt
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp
    (eC.open_source.inter isOpen_ball) 0 ⟨h0_src, mem_ball_self hR⟩
  have hev_nz : ∀ᶠ z in 𝓝 (0 : ℂ), deriv F z ≠ 0 :=
    hderiv_cont.eventually_ne hd0
  obtain ⟨r₂, hr₂_pos, hr₂_nz⟩ := Metric.eventually_nhds_iff.mp hev_nz
  let r₀ := min r₁ r₂
  have hr₀_pos : 0 < r₀ := lt_min hr₁_pos hr₂_pos
  have hsrc_sub : ball (0 : ℂ) r₀ ⊆ eC.source ∩ ball (0 : ℂ) R := fun z hz ↦
    hr₁_sub (by
      rw [mem_ball_zero_iff] at hz ⊢
      exact lt_of_lt_of_le hz (min_le_left _ _))
  let eC_r := eC.restrOpen (ball (0 : ℂ) r₀) isOpen_ball
  have h0_rsrc : (0 : ℂ) ∈ eC_r.source := ⟨h0_src, mem_ball_self hr₀_pos⟩
  have h0_rtgt : (0 : ℂ) ∈ eC_r.target := by
    have heq : eC_r 0 = 0 := hF0
    rw [← heq]; exact eC_r.map_source h0_rsrc
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.isOpen_iff.mp eC_r.open_target 0 h0_rtgt
  let ρ := ρ₀ / 2
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith
  have hρ_sub : closedBall (0 : ℂ) ρ ⊆ eC_r.target := fun w hw ↦
    hρ₀_sub (by
      have hd : dist w 0 ≤ ρ := by simpa [mem_closedBall] using hw
      rw [mem_ball]; dsimp only [ρ] at hd; linarith)
  have hsm_to : ContDiffOn ℝ ∞ F eC_r.source := fun z hz ↦
    (hsm_all z (hsrc_sub hz.2).2).contDiffWithinAt
  have hsm_inv : ContDiffOn ℝ ∞ eC_r.symm eC_r.target := by
    intro w hw
    let z := eC_r.symm w
    have hzs : z ∈ eC_r.source := eC_r.map_target hw
    have hzd_ne : deriv F z ≠ 0 := hr₂_nz (by
      rw [dist_zero_right]
      exact lt_of_lt_of_le (mem_ball_zero_iff.mp hzs.2) (min_le_right _ _))
    let Lz : ℂ ≃L[ℝ] ℂ :=
      { toFun := fun u ↦ deriv F z * u
        invFun := fun u ↦ (deriv F z)⁻¹ * u
        left_inv := fun u ↦ by field_simp [hzd_ne]
        right_inv := fun u ↦ by field_simp [hzd_ne]
        map_add' := fun u v ↦ mul_add _ _ _
        map_smul' := fun r u ↦ by simp [Algebra.smul_def]; ring
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have hFz_sm : ContDiffAt ℝ ∞ F z := hsm_all z (hsrc_sub hzs.2).2
    have hFz_fd : HasFDerivAt F Lz.toContinuousLinearMap z := by
      have hd : HasDerivAt F (deriv F z) z :=
        (hF_hol.differentiableAt (isOpen_ball.mem_nhds (hsrc_sub hzs.2).2)).hasDerivAt
      have heq : Lz.toContinuousLinearMap =
          (ContinuousLinearMap.toSpanSingleton ℂ (deriv F z)).restrictScalars ℝ := by
        ext u; change deriv F z * u = u * deriv F z; ring
      rw [heq]; exact hd.hasFDerivAt.restrictScalars ℝ
    have hst : HasStrictFDerivAt F Lz.toContinuousLinearMap z :=
      hFz_sm.hasStrictFDerivAt hFz_fd (by decide)
    have hinv_sm : ContDiffAt ℝ ∞ (hFz_sm.localInverse hFz_fd (by decide)) (F z) :=
      hFz_sm.to_localInverse hFz_fd (by decide)
    have hloc_eq : eC_r.symm =ᶠ[𝓝 w] hFz_sm.localInverse hFz_fd (by decide) := by
      have hw_eq : F z = w := eC_r.right_inv hw
      have hleft : ∀ᶠ z' in 𝓝 z, hFz_sm.localInverse hFz_fd (by decide) (F z') = z' :=
        hst.eventually_left_inverse
      have hcont : Tendsto eC_r.symm (𝓝 w) (𝓝 z) :=
        eC_r.continuousOn_symm.continuousAt (eC_r.open_target.mem_nhds hw)
      filter_upwards [eC_r.open_target.mem_nhds hw, hcont.eventually hleft] with w' hw' hl'
      have hr' : F (eC_r.symm w') = w' := eC_r.right_inv hw'
      rw [hr'] at hl'
      exact hl'.symm
    have hw_eq : F z = w := eC_r.right_inv hw
    rw [hw_eq] at hinv_sm
    exact (hinv_sm.congr_of_eventuallyEq hloc_eq).contDiffWithinAt
  let Φ_pe : PartialEquiv E2 E2 :=
    { toFun := fun y ↦ complexToE2 (eC_r (complexToE2.symm y))
      invFun := fun y ↦ complexToE2 (eC_r.symm (complexToE2.symm y))
      source := complexToE2.symm ⁻¹' eC_r.source
      target := complexToE2.symm ⁻¹' eC_r.target
      map_source' := fun _ hy ↦ by
        change complexToE2.symm (complexToE2 (eC_r (complexToE2.symm _))) ∈ eC_r.target
        rw [complexToE2.symm_apply_apply]; exact eC_r.map_source hy
      map_target' := fun _ hy ↦ by
        change complexToE2.symm (complexToE2 (eC_r.symm (complexToE2.symm _))) ∈ eC_r.source
        rw [complexToE2.symm_apply_apply]; exact eC_r.map_target hy
      left_inv' := fun y hy ↦ by
        rw [complexToE2.symm_apply_apply, eC_r.left_inv hy, complexToE2.apply_symm_apply]
      right_inv' := fun y hy ↦ by
        rw [complexToE2.symm_apply_apply, eC_r.right_inv hy, complexToE2.apply_symm_apply] }
  let Φ : PartialDiffeomorph I2 I2 E2 E2 ∞ :=
    { toPartialEquiv := Φ_pe
      open_source := eC_r.open_source.preimage complexToE2.symm.continuous
      open_target := eC_r.open_target.preimage complexToE2.symm.continuous
      contMDiffOn_toFun := (complexToE2.contDiff.comp_contDiffOn
        (hsm_to.comp complexToE2.symm.contDiff.contDiffOn (fun _ hy ↦ hy))).contMDiffOn
      contMDiffOn_invFun := (complexToE2.contDiff.comp_contDiffOn
        (hsm_inv.comp complexToE2.symm.contDiff.contDiffOn (fun _ hy ↦ hy))).contMDiffOn }
  refine ⟨Φ, min ρ (R / 2), lt_min hρ_pos (by linarith), lt_of_le_of_lt (min_le_right _ _) (by linarith),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show complexToE2.symm 0 ∈ eC_r.source; rwa [complexToE2.symm.map_zero]
  · show complexToE2 (F (complexToE2.symm 0)) = 0
    rw [complexToE2.symm.map_zero, hF0, complexToE2.map_zero]
  · intro y hy
    rw [mem_ball_zero_iff, ← complexToE2.symm.norm_map y]
    exact mem_ball_zero_iff.mp (hsrc_sub hy.2).2
  · intro y hy
    show complexToE2.symm y ∈ eC_r.target
    refine hρ_sub ?_
    rw [mem_closedBall_zero_iff, complexToE2.symm.norm_map]
    exact le_trans (by simpa [mem_closedBall_zero_iff] using hy) (min_le_left _ _)
  · intro y _; rfl
  · intro y hy
    have hmem : complexToE2.symm y ∈ ball (0 : ℂ) r₀ := hy.2
    exact hr₂_nz (by
      rw [dist_zero_right]
      exact lt_of_lt_of_le (mem_ball_zero_iff.mp hmem) (min_le_right _ _))

/-- Helper: compose two smooth `PartialDiffeomorph`s with direct `toFun`/`invFun` definitions
(avoids `PartialEquiv.trans` unfolding overhead). -/
private noncomputable def partialDiffeomorphTrans {X Y Z : Type*}
    [TopologicalSpace X] [ChartedSpace E2 X] [IsManifold I2 ∞ X]
    [TopologicalSpace Y] [ChartedSpace E2 Y] [IsManifold I2 ∞ Y]
    [TopologicalSpace Z] [ChartedSpace E2 Z] [IsManifold I2 ∞ Z]
    (e : PartialDiffeomorph I2 I2 X Y ∞) (Φ : PartialDiffeomorph I2 I2 Y Z ∞) :
    PartialDiffeomorph I2 I2 X Z ∞ where
  toPartialEquiv :=
    { toFun := fun x ↦ Φ (e x)
      invFun := fun z ↦ e.symm (Φ.symm z)
      source := e.source ∩ e ⁻¹' Φ.source
      target := Φ.target ∩ Φ.symm ⁻¹' e.target
      map_source' := fun x ⟨hx1, hx2⟩ ↦
        ⟨Φ.map_source hx2, by
          show Φ.symm (Φ (e x)) ∈ e.target
          have hΦ_l : Φ.symm (Φ (e x)) = e x := Φ.left_inv hx2
          rw [hΦ_l]; exact e.map_source hx1⟩
      map_target' := fun z ⟨hz1, hz2⟩ ↦
        ⟨e.map_target hz2, by
          show e (e.symm (Φ.symm z)) ∈ Φ.source
          have he_r : e (e.symm (Φ.symm z)) = Φ.symm z := e.right_inv hz2
          rw [he_r]; exact Φ.map_target hz1⟩
      left_inv' := fun x ⟨hx1, hx2⟩ ↦ by
        show e.symm (Φ.symm (Φ (e x))) = x
        have hΦ_l : Φ.symm (Φ (e x)) = e x := Φ.left_inv hx2
        have he_l : e.symm (e x) = x := e.left_inv hx1
        rw [hΦ_l, he_l]
      right_inv' := fun z ⟨hz1, hz2⟩ ↦ by
        show Φ (e (e.symm (Φ.symm z))) = z
        have he_r : e (e.symm (Φ.symm z)) = Φ.symm z := e.right_inv hz2
        have hΦ_r : Φ (Φ.symm z) = z := Φ.right_inv hz1
        rw [he_r, hΦ_r] }
  open_source := e.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage e.open_source Φ.open_source
  open_target := Φ.toOpenPartialHomeomorph.continuousOn_symm.isOpen_inter_preimage Φ.open_target e.open_target
  contMDiffOn_toFun := Φ.contMDiffOn_toFun.comp (e.contMDiffOn_toFun.mono inter_subset_left) inter_subset_right
  contMDiffOn_invFun := e.contMDiffOn_invFun.comp (Φ.contMDiffOn_invFun.mono inter_subset_left) inter_subset_right

/-- Helper: complex multiplication preserves angles and scales the `E2` inner product by `‖c‖ ^ 2`. -/
private theorem inner_fderiv_holomorphic {R : ℝ} {F : ℂ → ℂ} {z : ℂ}
    (hF_hol : DifferentiableOn ℂ F (ball (0 : ℂ) R)) (hz : z ∈ ball (0 : ℂ) R)
    (v w : E2) :
    inner ℝ (fderiv ℝ (fun y : E2 ↦ complexToE2 (F (complexToE2.symm y))) (complexToE2 z) v)
      (fderiv ℝ (fun y : E2 ↦ complexToE2 (F (complexToE2.symm y))) (complexToE2 z) w) =
      ‖deriv F z‖ ^ 2 * inner ℝ v w := by
  have hd : HasDerivAt F (deriv F z) z :=
    (hF_hol.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hfd_F : HasFDerivAt F ((ContinuousLinearMap.toSpanSingleton ℂ (deriv F z)).restrictScalars ℝ) z :=
    hd.hasFDerivAt.restrictScalars ℝ
  let L_tot : E2 →L[ℝ] E2 :=
    complexToE2.toContinuousLinearMap.comp
      (((ContinuousLinearMap.toSpanSingleton ℂ (deriv F z)).restrictScalars ℝ).comp
        complexToE2.symm.toContinuousLinearMap)
  have hfd : HasFDerivAt (fun y : E2 ↦ complexToE2 (F (complexToE2.symm y))) L_tot (complexToE2 z) := by
    have hfd_F' : HasFDerivAt F ((ContinuousLinearMap.toSpanSingleton ℂ (deriv F z)).restrictScalars ℝ)
        (complexToE2.symm (complexToE2 z)) := by
      rwa [complexToE2.symm_apply_apply]
    have h1 := (complexToE2.hasFDerivAt (x := F (complexToE2.symm (complexToE2 z)))).comp
      (complexToE2 z) (hfd_F'.comp (complexToE2 z) complexToE2.symm.hasFDerivAt)
    have heq_clm : ∀ u : E2, L_tot u = complexToE2 (complexToE2.symm u * deriv F z) := fun _ ↦ rfl
    refine h1.congr_fderiv ?_
    ext u i
    exact congrArg (fun x : E2 ↦ x.ofLp i) (heq_clm u).symm
  rw [hfd.fderiv]
  have happ : ∀ u : E2,
      (complexToE2.toContinuousLinearMap.comp
        (((ContinuousLinearMap.toSpanSingleton ℂ (deriv F z)).restrictScalars ℝ).comp
          complexToE2.symm.toContinuousLinearMap)) u =
      complexToE2 (complexToE2.symm u * deriv F z) := fun u ↦ rfl
  rw [happ v, happ w, complexToE2.inner_map_map]
  have hre : ∀ a b : ℂ, inner ℝ a b = a.re * b.re + a.im * b.im := fun a b ↦ by
    simp [Complex.inner, mul_comm]
  rw [hre, ← complexToE2.symm.inner_map_map v w, hre]
  have hnorm : ‖deriv F z‖ ^ 2 = (deriv F z).re ^ 2 + (deriv F z).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hnorm]
  simp only [Complex.mul_re, Complex.mul_im]
  ring

/-- Helper: `inner ℝ v w` equals the coordinate sum used by `laplacian_eq_zero_of_conformal_chart`
and `exists_smooth_isothermal_chart`. -/
private theorem inner_e2_eq_sum (v w : E2) :
    inner ℝ v w = ∑ k : Fin 2, v.ofLp k * w.ofLp k := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [mul_comm]

/-- Helper: `mfderiv` of a composition `Φ ∘ e` of smooth `PartialDiffeomorph`s. -/
private theorem mfderiv_partialDiffeomorphTrans {X : Type*}
    [TopologicalSpace X] [ChartedSpace E2 X] [IsManifold I2 ∞ X]
    (e : PartialDiffeomorph I2 I2 X E2 ∞) (Φ : PartialDiffeomorph I2 I2 E2 E2 ∞)
    {x : X} (hx : x ∈ (partialDiffeomorphTrans e Φ).source) :
    mfderiv I2 I2 (partialDiffeomorphTrans e Φ) x =
      (mfderiv I2 I2 Φ (e x)).comp (mfderiv I2 I2 e x) := by
  have he : MDifferentiableAt I2 I2 e x :=
    (e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds hx.1)).mdifferentiableAt (by simp)
  have hΦ : MDifferentiableAt I2 I2 Φ (e x) :=
    (Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hx.2)).mdifferentiableAt (by simp)
  exact mfderiv_comp x hΦ he

/-- Helper: pullback conformality when composing a conformal chart `e` with a holomorphic
`PartialDiffeomorph` `Φ`. -/
private theorem conformal_partialDiffeomorphTrans {R : ℝ}
    (e : PartialDiffeomorph I2 I2 (DoubleE2 C) E2 ∞)
    {F : ℂ → ℂ} (hF_hol : DifferentiableOn ℂ F (ball (0 : ℂ) R))
    (Φ : PartialDiffeomorph I2 I2 E2 E2 ∞)
    (hΦ_sub : Φ.source ⊆ ball (0 : E2) R)
    (hΦ_eq : ∀ y ∈ Φ.source, Φ y = complexToE2 (F (complexToE2.symm y)))
    (hΦ_nz : ∀ y ∈ Φ.source, deriv F (complexToE2.symm y) ≠ 0)
    {lam_e : E2 → ℝ} (hlam_e_pos : ∀ z ∈ e.target, 0 < lam_e z)
    (hconf_e : ∀ z ∈ e.target, ∀ v w : TangentSpace I2 (e.symm z),
      S.metric.inner (e.symm z) v w =
        lam_e z * inner ℝ (mfderiv I2 I2 e (e.symm z) v) (mfderiv I2 I2 e (e.symm z) w)) :
    let ζ := partialDiffeomorphTrans e Φ
    let lam : E2 → ℝ := fun y ↦ lam_e (Φ.symm y) / ‖deriv F (complexToE2.symm (Φ.symm y))‖ ^ 2
    (∀ y ∈ ζ.target, 0 < lam y) ∧
    (∀ y ∈ ζ.target, ∀ v w : TangentSpace I2 (ζ.symm y),
      S.metric.inner (ζ.symm y) v w =
        lam y * inner ℝ (mfderiv I2 I2 ζ (ζ.symm y) v) (mfderiv I2 I2 ζ (ζ.symm y) w)) := by
  intro ζ lam
  have he_r : ∀ {z : E2}, z ∈ e.target → e (e.symm z) = z := fun hz ↦ e.right_inv hz
  refine ⟨fun y hy ↦ div_pos (hlam_e_pos _ hy.2) (sq_pos_of_pos (norm_pos_iff.mpr (hΦ_nz _ (Φ.map_target hy.1)))),
    fun y hy v w ↦ ?_⟩
  have hs : Φ.symm y ∈ Φ.source := Φ.map_target hy.1
  have ht : Φ.symm y ∈ e.target := hy.2
  have hxs : ζ.symm y ∈ ζ.source := ζ.map_target hy
  have hζ_eq : ζ.symm y = e.symm (Φ.symm y) := rfl
  have he_x : e (ζ.symm y) = Φ.symm y := by rw [hζ_eq]; exact he_r ht
  have hmd := mfderiv_partialDiffeomorphTrans e Φ hxs
  have hmd_Φ : mfderiv I2 I2 Φ (Φ.symm y) =
      fderiv ℝ (fun z : E2 ↦ complexToE2 (F (complexToE2.symm z))) (Φ.symm y) := by
    have hev : (Φ : E2 → E2) =ᶠ[𝓝 (Φ.symm y)] (fun z : E2 ↦ complexToE2 (F (complexToE2.symm z))) := by
      filter_upwards [Φ.open_source.mem_nhds hs] with z hz
      exact hΦ_eq z hz
    have h1 : mfderiv I2 I2 Φ (Φ.symm y) = fderiv ℝ (Φ : E2 → E2) (Φ.symm y) := mfderiv_eq_fderiv
    exact h1.trans hev.fderiv_eq
  have hinner : inner ℝ (mfderiv I2 I2 ζ (ζ.symm y) v) (mfderiv I2 I2 ζ (ζ.symm y) w) =
      ‖deriv F (complexToE2.symm (Φ.symm y))‖ ^ 2 *
        inner ℝ (mfderiv I2 I2 e (ζ.symm y) v) (mfderiv I2 I2 e (ζ.symm y) w) := by
    have hv : mfderiv I2 I2 ζ (ζ.symm y) v = mfderiv I2 I2 Φ (Φ.symm y) (mfderiv I2 I2 e (ζ.symm y) v) := by
      rw [hmd, ← he_x]; rfl
    have hw : mfderiv I2 I2 ζ (ζ.symm y) w = mfderiv I2 I2 Φ (Φ.symm y) (mfderiv I2 I2 e (ζ.symm y) w) := by
      rw [hmd, ← he_x]; rfl
    rw [hv, hw, hmd_Φ]
    have hz_mem : complexToE2.symm (Φ.symm y) ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, complexToE2.symm.norm_map]; exact mem_ball_zero_iff.mp (hΦ_sub hs)
    have := inner_fderiv_holomorphic hF_hol hz_mem
      (mfderiv I2 I2 e (ζ.symm y) v) (mfderiv I2 I2 e (ζ.symm y) w)
    rw [complexToE2.apply_symm_apply] at this
    exact this
  have hnz : ‖deriv F (complexToE2.symm (Φ.symm y))‖ ^ 2 ≠ 0 :=
    (sq_pos_of_pos (norm_pos_iff.mpr (hΦ_nz _ hs))).ne'
  dsimp only [lam]
  rw [hinner, hζ_eq, hconf_e _ ht v w]
  calc lam_e (Φ.symm y) *
          inner ℝ (mfderiv I2 I2 e (e.symm (Φ.symm y)) v) (mfderiv I2 I2 e (e.symm (Φ.symm y)) w)
      = (lam_e (Φ.symm y) / ‖deriv F (complexToE2.symm (Φ.symm y))‖ ^ 2) *
          (‖deriv F (complexToE2.symm (Φ.symm y))‖ ^ 2 *
            inner ℝ (mfderiv I2 I2 e (e.symm (Φ.symm y)) v) (mfderiv I2 I2 e (e.symm (Φ.symm y)) w)) := by
        rw [← mul_assoc, div_mul_cancel₀ _ hnz]

section
set_option maxHeartbeats 1200000

/-- **Conformal pole normal chart** around `S.xPos`: there is a smooth conformal chart `ζ`
centered at `S.xPos` with `greenFn S (ζ.symm y) = Real.log ‖y‖` for all `y ∈ ζ.target \ {0}`. -/
theorem exists_pole_normal_chart :
    ∃ (ζ : PartialDiffeomorph I2 I2 (DoubleE2 C) E2 ∞) (δ₀ : ℝ),
      0 < δ₀ ∧ S.xPos ∈ ζ.source ∧ ζ S.xPos = 0 ∧
      ζ.source ⊆ S.zPos.symm '' ball (0 : E2) (1 / 4) ∧
      closedBall (0 : E2) δ₀ ⊆ ζ.target ∧
      (∀ y ∈ ζ.target, y ≠ 0 → greenFn S (ζ.symm y) = Real.log ‖y‖) ∧
      ∃ lam : E2 → ℝ, (∀ y ∈ ζ.target, 0 < lam y) ∧
        (∀ y ∈ ζ.target, ∀ v w : TangentSpace I2 (ζ.symm y),
          S.metric.inner (ζ.symm y) v w =
            lam y * inner ℝ (mfderiv I2 I2 ζ (ζ.symm y) v) (mfderiv I2 I2 ζ (ζ.symm y) w)) := by
  have hz_r : ∀ {y : E2}, y ∈ S.zPos.target → S.zPos (S.zPos.symm y) = y := fun hy ↦ S.zPos.right_inv hy
  have hz_l : ∀ {x : DoubleE2 C}, x ∈ S.zPos.source → S.zPos.symm (S.zPos x) = x := fun hx ↦ S.zPos.left_inv hx
  let h₀ : ℂ → ℝ := fun z ↦ greenCorrection S (S.zPos.symm (complexToE2 z))
  have hh₀_sm : ContDiffOn ℝ ∞ h₀ (ball (0 : ℂ) (1 / 4)) := by
    have hz_sm : ContMDiffOn I2 I2 ∞ S.zPos.symm (ball (0 : E2) (1 / 4)) :=
      S.zPos.contMDiffOn_invFun.mono (S.hzPos_target.symm ▸ ball_subset_ball (by norm_num))
    have hc_sm : ContMDiffOn I2 𝓘(ℝ) ∞ (greenCorrection S ∘ S.zPos.symm) (ball (0 : E2) (1 / 4)) :=
      fun y hy ↦ (contMDiff_greenCorrection S _).comp_contMDiffWithinAt y (hz_sm y hy)
    exact hc_sm.contDiffOn.comp complexToE2.contDiff.contDiffOn fun z hz ↦ by
      rw [mem_ball_zero_iff, complexToE2.norm_map]; exact mem_ball_zero_iff.mp hz
  have hh₀_harm : ∀ z ∈ ball (0 : ℂ) (1 / 4), Δ (h₀ ∘ complexToE2.symm) (complexToE2 z) = 0 := by
    intro z hz
    have hcomp : h₀ ∘ complexToE2.symm = greenCorrection S ∘ S.zPos.symm := funext fun y ↦ by
      dsimp only [Function.comp_apply, h₀]
      rw [complexToE2.apply_symm_apply]
    rw [hcomp]
    exact laplacian_greenCorrection_comp_zPos_symm S (by
      rw [mem_ball_zero_iff, complexToE2.norm_map]; exact mem_ball_zero_iff.mp hz)
  obtain ⟨v, _, _, hg_hol⟩ := exists_harmonic_conjugate_ball (by norm_num : (0 : ℝ) < 1 / 4) hh₀_sm hh₀_harm
  let g : ℂ → ℂ := fun z ↦ (h₀ z : ℂ) + Complex.I * (v z : ℂ)
  let F : ℂ → ℂ := fun z ↦ z * Complex.exp (g z)
  have hF_hol : DifferentiableOn ℂ F (ball (0 : ℂ) (1 / 4)) :=
    differentiableOn_id.mul (Complex.differentiable_exp.comp_differentiableOn hg_hol)
  have hF0 : F 0 = 0 := by simp [F]
  have hd0 : deriv F 0 = Complex.exp (g 0) := by
    have hg_d : DifferentiableAt ℂ g 0 := hg_hol.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))
    have h := (hasDerivAt_id (0 : ℂ)).mul (Complex.hasDerivAt_exp (g 0) |>.comp 0 hg_d.hasDerivAt)
    have heq : (id * (Complex.exp ∘ g)) = F := funext fun _ ↦ rfl
    rw [heq] at h
    simpa using h.deriv
  obtain ⟨Φ, δ₀, hδ₀_pos, _, hΦ0_src, hΦ0, hΦ_sub, hΦ_tgt, hΦ_eq, hΦ_nz⟩ :=
    exists_partialDiffeomorph_of_holomorphic (by norm_num : (0 : ℝ) < 1 / 4) hF_hol hF0
      (hd0 ▸ Complex.exp_ne_zero _)
  have hΦ_r : ∀ {y : E2}, y ∈ Φ.target → Φ (Φ.symm y) = y := fun hy ↦ Φ.right_inv hy
  let e_pe : PartialEquiv (DoubleE2 C) E2 :=
    { toFun := S.zPos
      invFun := S.zPos.symm
      source := S.zPos.source ∩ S.zPos ⁻¹' ball (0 : E2) (1 / 4)
      target := ball (0 : E2) (1 / 4)
      map_source' := fun _ hx ↦ hx.2
      map_target' := fun y hy ↦ by
        have hyt : y ∈ S.zPos.target := S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hy
        refine ⟨S.zPos.map_target hyt, ?_⟩
        change S.zPos (S.zPos.symm y) ∈ ball 0 (1 / 4)
        rw [hz_r hyt]; exact hy
      left_inv' := fun _ hx ↦ hz_l hx.1
      right_inv' := fun y hy ↦ hz_r (S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hy) }
  let e_flat : PartialDiffeomorph I2 I2 (DoubleE2 C) E2 ∞ :=
    { toPartialEquiv := e_pe
      open_source := S.zPos.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage
        S.zPos.open_source isOpen_ball
      open_target := isOpen_ball
      contMDiffOn_toFun := S.zPos.contMDiffOn_toFun.mono inter_subset_left
      contMDiffOn_invFun := S.zPos.contMDiffOn_invFun.mono
        (S.hzPos_target.symm ▸ ball_subset_ball (by norm_num)) }
  have hflat_e : ∀ z ∈ e_flat.target, ∀ v w : TangentSpace I2 (e_flat.symm z),
      S.metric.inner (e_flat.symm z) v w =
        (1 : ℝ) * inner ℝ (mfderiv I2 I2 e_flat (e_flat.symm z) v) (mfderiv I2 I2 e_flat (e_flat.symm z) w) := by
    intro z hz v w
    have hzt : z ∈ S.zPos.target := S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hz
    have hxs : S.zPos.symm z ∈ S.zPos.source := S.zPos.map_target hzt
    have hcb : S.zPos (S.zPos.symm z) ∈ closedBall (0 : E2) 1 := by
      rw [hz_r hzt]; exact closedBall_subset_closedBall (by norm_num) (ball_subset_closedBall hz)
    have hflat := S.hmetric_flat_pos (S.zPos.symm z) hxs hcb v w
    rw [one_mul]; exact hflat
  obtain ⟨hlam_pos, hconf⟩ :=
    conformal_partialDiffeomorphTrans S e_flat hF_hol Φ hΦ_sub hΦ_eq hΦ_nz
      (lam_e := fun _ ↦ 1) (fun _ _ ↦ one_pos) hflat_e
  let ζ := partialDiffeomorphTrans e_flat Φ
  have hζ_src_sub : ζ.source ⊆ S.zPos.symm '' ball (0 : E2) (1 / 4) := fun x hx ↦
    ⟨S.zPos x, hx.1.2, hz_l hx.1.1⟩
  have hζ_tgt : closedBall (0 : E2) δ₀ ⊆ ζ.target := fun y hy ↦ by
    have hyt : y ∈ Φ.target := hΦ_tgt hy
    exact ⟨hyt, hΦ_sub (Φ.map_target hyt)⟩
  have hζ_green : ∀ y ∈ ζ.target, y ≠ 0 → greenFn S (ζ.symm y) = Real.log ‖y‖ := by
    intro y hy hne
    have hΦs : Φ.symm y ∈ Φ.source := Φ.map_target hy.1
    have hball : Φ.symm y ∈ ball (0 : E2) (1 / 4) := hΦ_sub hΦs
    have hz_tgt : Φ.symm y ∈ S.zPos.target := S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hball
    have hz_ne : Φ.symm y ≠ 0 := by
      intro h0
      have h1 := hΦ_eq _ hΦs
      rw [hΦ_r hy.1, h0, complexToE2.symm.map_zero, hF0, complexToE2.map_zero] at h1
      exact hne h1
    have hxV : S.zPos.symm (Φ.symm y) ∈ S.VPos := S.hzPos_source ▸ S.zPos.map_target hz_tgt
    have hzx : S.zPos (S.zPos.symm (Φ.symm y)) = Φ.symm y := hz_r hz_tgt
    have hy_eq : y = complexToE2 (F (complexToE2.symm (Φ.symm y))) :=
      (hΦ_r hy.1).symm.trans (hΦ_eq _ hΦs)
    have hnorm_y : ‖y‖ = ‖Φ.symm y‖ * Real.exp (h₀ (complexToE2.symm (Φ.symm y))) := by
      conv_lhs => rw [hy_eq]
      rw [complexToE2.norm_map]
      dsimp only [F]
      rw [norm_mul, Complex.norm_exp, complexToE2.symm.norm_map]
      congr 1
      dsimp only [g]; simp
    have hnorm_pos : 0 < ‖Φ.symm y‖ := norm_pos_iff.mpr hz_ne
    have hh₀_val : h₀ (complexToE2.symm (Φ.symm y)) = greenCorrection S (S.zPos.symm (Φ.symm y)) := by
      dsimp only [h₀]; rw [complexToE2.apply_symm_apply]
    have hζ_symm_y : ζ.symm y = S.zPos.symm (Φ.symm y) := rfl
    rw [hζ_symm_y, greenFn, greenPotential0_eq_of_mem_VPos S hxV, hzx,
      euclideanLogCutoff_eq_log (mem_ball_zero_iff.mp hball),
      hnorm_y, hh₀_val, Real.log_mul hnorm_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  refine ⟨ζ, δ₀, hδ₀_pos, ?_, ?_, hζ_src_sub, hζ_tgt, hζ_green, _, hlam_pos, hconf⟩
  · refine ⟨⟨S.hzPos_source.symm ▸ S.hxPos_mem, ?_⟩, ?_⟩
    · change S.zPos S.xPos ∈ ball (0 : E2) (1 / 4); rw [S.hzPos_center]; exact mem_ball_self (by norm_num)
    · change S.zPos S.xPos ∈ Φ.source; rw [S.hzPos_center]; exact hΦ0_src
  · show Φ (S.zPos S.xPos) = 0; rw [S.hzPos_center, hΦ0]

end

/-- Helper: restrict a smooth `PartialDiffeomorph I2 I2 (DoubleE2 C) E2 ∞` centered at `p` to an
open coordinate ball `ball 0 R` whose preimage lies in `W`. -/
private theorem exists_isothermal_ball (p : DoubleE2 C)
    {W : Set (DoubleE2 C)} (hW : IsOpen W) (hp : p ∈ W) :
    ∃ (e : PartialDiffeomorph I2 I2 (DoubleE2 C) E2 ∞) (R : ℝ) (lam : E2 → ℝ),
      0 < R ∧ p ∈ e.source ∧ e p = 0 ∧
      e.source ⊆ W ∧ e.target = ball (0 : E2) R ∧
      (∀ y ∈ e.target, 0 < lam y) ∧
      (∀ y ∈ e.target, ∀ v w : TangentSpace I2 (e.symm y),
        S.metric.inner (e.symm y) v w =
          lam y * inner ℝ (mfderiv I2 I2 e (e.symm y) v) (mfderiv I2 I2 e (e.symm y) w)) := by
  obtain ⟨e₀, lam, hp_src, he₀_p, hlam_pos, hconf⟩ := exists_smooth_isothermal_chart S p
  have he₀_r : ∀ {y : E2}, y ∈ e₀.target → e₀ (e₀.symm y) = y := fun hy ↦ e₀.right_inv hy
  have he₀_l : ∀ {x : DoubleE2 C}, x ∈ e₀.source → e₀.symm (e₀ x) = x := fun hx ↦ e₀.left_inv hx
  have hopen_tgt : IsOpen (e₀.target ∩ e₀.symm ⁻¹' W) :=
    e₀.toOpenPartialHomeomorph.continuousOn_symm.isOpen_inter_preimage e₀.open_target hW
  have h0_mem : (0 : E2) ∈ e₀.target ∩ e₀.symm ⁻¹' W := by
    refine ⟨by rw [← he₀_p]; exact e₀.map_source hp_src, ?_⟩
    rw [mem_preimage, ← he₀_p, he₀_l hp_src]; exact hp
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hopen_tgt 0 h0_mem
  let e_pe : PartialEquiv (DoubleE2 C) E2 :=
    { toFun := e₀
      invFun := e₀.symm
      source := e₀.source ∩ e₀ ⁻¹' ball (0 : E2) R
      target := ball (0 : E2) R
      map_source' := fun _ hx ↦ hx.2
      map_target' := fun y hy ↦
        have hyt : y ∈ e₀.target := (hR_sub hy).1
        ⟨e₀.map_target hyt, by rw [mem_preimage, he₀_r hyt]; exact hy⟩
      left_inv' := fun _ hx ↦ he₀_l hx.1
      right_inv' := fun y hy ↦ he₀_r (hR_sub hy).1 }
  let e : PartialDiffeomorph I2 I2 (DoubleE2 C) E2 ∞ :=
    { toPartialEquiv := e_pe
      open_source := e₀.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage e₀.open_source isOpen_ball
      open_target := isOpen_ball
      contMDiffOn_toFun := e₀.contMDiffOn_toFun.mono inter_subset_left
      contMDiffOn_invFun := e₀.contMDiffOn_invFun.mono (fun y hy ↦ (hR_sub hy).1) }
  refine ⟨e, R, lam, hR_pos, ⟨hp_src, by rw [mem_preimage, he₀_p]; exact mem_ball_self hR_pos⟩,
    he₀_p, ?_, rfl, fun y hy ↦ hlam_pos y (hR_sub hy).1, ?_⟩
  · intro x hx
    have hmem : e₀ x ∈ ball (0 : E2) R := hx.2
    have := (hR_sub hmem).2
    rw [mem_preimage, he₀_l hx.1] at this
    exact this
  · intro y hy v w
    have hyt : y ∈ e₀.target := (hR_sub hy).1
    have hc := hconf y hyt v w
    have hev : (e : DoubleE2 C → E2) = e₀ := rfl
    rw [hev]
    exact hc.trans (by congr 1; exact (inner_e2_eq_sum _ _).symm)

/-- Helper: `greenFn S` is smooth on `W₀ := {S.xPos, S.xNeg}ᶜ`. -/
private theorem contMDiffOn_greenFn :
    ContMDiffOn I2 𝓘(ℝ) ∞ (greenFn S) ({S.xPos, S.xNeg}ᶜ : Set (DoubleE2 C)) := fun _ hx ↦
  (contMDiffAt_greenFn S
    (fun h ↦ hx (Or.inl h)) (fun h ↦ hx (Or.inr h))).contMDiffWithinAt

/-- Helper: `greenFn S` is not locally constant at any point of `W₀ := {S.xPos, S.xNeg}ᶜ`. -/
private theorem greenFn_not_eventuallyEq_const [ConnectedSpace (DoubleE2 C)]
    {p : DoubleE2 C} (hp : p ∈ ({S.xPos, S.xNeg}ᶜ : Set (DoubleE2 C))) :
    ¬ (greenFn S =ᶠ[𝓝 p] fun _ ↦ greenFn S p) := by
  intro hev_p
  have hz_r : ∀ {y : E2}, y ∈ S.zPos.target → S.zPos (S.zPos.symm y) = y := fun hy ↦ S.zPos.right_inv hy
  let W₀ : Set (DoubleE2 C) := {S.xPos, S.xNeg}ᶜ
  have hW₀_open : IsOpen W₀ := (isClosed_singleton.union isClosed_singleton).isOpen_compl
  let c : ℝ := greenFn S p
  let A : Set (DoubleE2 C) := {x ∈ W₀ | greenFn S =ᶠ[𝓝 x] fun _ ↦ c}
  have hA_open : IsOpen A := isOpen_iff_mem_nhds.mpr fun x ⟨hxW, hxe⟩ ↦ by
    filter_upwards [hW₀_open.mem_nhds hxW, hxe.eventually_nhds] with y hyW hye
    exact ⟨hyW, hye⟩
  have hA_closed : IsOpen (W₀ \ A) := isOpen_iff_mem_nhds.mpr fun q ⟨hqW, hqA⟩ ↦ by
    obtain ⟨e, R, lam, hR_pos, hq_src, _, he_sub, he_tgt, hlam_pos, hconf⟩ :=
      exists_isothermal_ball S q hW₀_open hqW
    have he_l : ∀ {x : DoubleE2 C}, x ∈ e.source → e.symm (e x) = x := fun hx ↦ e.left_inv hx
    have hharm_e : ∀ y ∈ ball (0 : E2) R, Δ (greenFn S ∘ e.symm) y = 0 := fun y hy ↦
      laplacian_eq_zero_of_conformal_chart S hW₀_open (contMDiffOn_greenFn S)
        (fun φ hφ ↦ weak_harmonic_greenFn S φ hφ)
        e he_sub hlam_pos
        (fun z hz v w ↦ (hconf z hz v w).trans (by congr 1; exact inner_e2_eq_sum _ _))
        (by rwa [he_tgt])
    let h : ℂ → ℝ := fun z ↦ greenFn S (e.symm (complexToE2 z))
    have hh_sm : ContDiffOn ℝ ∞ h (ball (0 : ℂ) R) := by
      have he_sm : ContMDiffOn I2 I2 ∞ e.symm (ball (0 : E2) R) := he_tgt ▸ e.contMDiffOn_invFun
      have hcomp_sm := (contMDiffOn_greenFn S).comp he_sm
        (fun y hy ↦ he_sub (e.map_target (he_tgt.symm ▸ hy)))
      exact hcomp_sm.contDiffOn.comp complexToE2.contDiff.contDiffOn fun z hz ↦ by
        rw [mem_ball_zero_iff, complexToE2.norm_map]; simpa [mem_ball_zero_iff] using hz
    have hh_harm : ∀ z ∈ ball (0 : ℂ) R, Δ (h ∘ complexToE2.symm) (complexToE2 z) = 0 := fun z hz ↦ by
      have hcomp : h ∘ complexToE2.symm = greenFn S ∘ e.symm := funext fun y ↦ by
        dsimp only [Function.comp_apply, h]; rw [complexToE2.apply_symm_apply]
      rw [hcomp]
      exact hharm_e (complexToE2 z) (by rw [mem_ball_zero_iff, complexToE2.norm_map]; simpa [mem_ball_zero_iff] using hz)
    obtain ⟨v, _, _, hF_hol⟩ := exists_harmonic_conjugate_ball hR_pos hh_sm hh_harm
    let F : ℂ → ℂ := fun z ↦ (h z : ℂ) + Complex.I * (v z : ℂ)
    have hF_an : AnalyticOnNhd ℂ F (ball (0 : ℂ) R) :=
      (Complex.analyticOnNhd_iff_differentiableOn isOpen_ball).mpr hF_hol
    filter_upwards [e.open_source.mem_nhds hq_src] with x hxs
    refine ⟨he_sub hxs, fun hxA ↦ hqA ?_⟩
    have hz_in : complexToE2.symm (e x) ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, complexToE2.symm.norm_map, ← mem_ball_zero_iff, ← he_tgt]
      exact e.map_source hxs
    have hev_h : h =ᶠ[𝓝 (complexToE2.symm (e x))] fun _ ↦ c := by
      have h1 : ContinuousAt e.symm (e x) :=
        e.contMDiffOn_invFun.continuousOn.continuousAt (e.open_target.mem_nhds (e.map_source hxs))
      have h2 : ContinuousAt (fun z : ℂ ↦ e.symm (complexToE2 z)) (complexToE2.symm (e x)) :=
        ContinuousAt.comp (by rwa [complexToE2.apply_symm_apply]) complexToE2.continuousAt
      have hpt : e.symm (complexToE2 (complexToE2.symm (e x))) = x := by
        rw [complexToE2.apply_symm_apply, he_l hxs]
      filter_upwards [h2.eventually (hpt ▸ hxA.2)] with z hz
      exact hz
    have hderiv_zero_ev : deriv F =ᶠ[𝓝 (complexToE2.symm (e x))] 0 := by
      filter_upwards [hev_h.eventually_nhds, isOpen_ball.mem_nhds hz_in] with z hz_ev hz_ball
      have hfd_F := (hF_hol.differentiableAt (isOpen_ball.mem_nhds hz_ball)).hasDerivAt
      have hfd_re : HasFDerivAt (fun w : ℂ ↦ (F w).re)
          (Complex.reCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ (deriv F z)).restrictScalars ℝ)) z :=
        Complex.reCLM.hasFDerivAt.comp z (hfd_F.hasFDerivAt.restrictScalars ℝ)
      have hre_eq : (fun w : ℂ ↦ (F w).re) =ᶠ[𝓝 z] fun _ ↦ c := by
        filter_upwards [hz_ev] with w hw; simpa [F] using hw
      have h0 : fderiv ℝ (fun w : ℂ ↦ (F w).re) z = 0 := by
        rw [hre_eq.fderiv_eq]; simp
      have heq_clm := hfd_re.fderiv.symm.trans h0
      have hre_1 : (deriv F z).re = 0 := by
        have := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L 1) heq_clm
        simpa using this
      have him_1 : (deriv F z).im = 0 := by
        have := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L Complex.I) heq_clm
        simpa using this
      exact Complex.ext hre_1 him_1
    have hderiv_zero_all : ∀ z ∈ ball (0 : ℂ) R, deriv F z = 0 := by
      have hdan : AnalyticOnNhd ℂ (deriv F) (ball (0 : ℂ) R) := fun z hz ↦ (hF_an z hz).deriv
      exact hdan.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 R).isPreconnected hz_in
        hderiv_zero_ev
    have hF_const : ∀ z ∈ ball (0 : ℂ) R, F z = F 0 := fun z hz ↦
      (convex_ball 0 R).is_const_of_fderivWithin_eq_zero
        (hF_hol.restrictScalars ℝ)
        (fun w hw ↦ by
          rw [fderivWithin_of_isOpen isOpen_ball hw]
          have hd := (hF_hol.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
          rw [hderiv_zero_all w hw] at hd
          have := hd.hasFDerivAt.restrictScalars ℝ
          rw [this.fderiv]; ext u; simp)
        hz (mem_ball_self hR_pos)
    have hc_eq : c = h 0 := by
      have hre := congrArg Complex.re (hF_const _ hz_in)
      have hre_z : (F (complexToE2.symm (e x))).re = c := by simpa [F] using hev_h.self_of_nhds
      have hre_0 : (F 0).re = h 0 := by simp [F]
      exact hre_z.symm.trans (hre.trans hre_0)
    refine ⟨hqW, ?_⟩
    filter_upwards [e.open_source.mem_nhds hq_src] with y hys
    have hz_y : complexToE2.symm (e y) ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, complexToE2.symm.norm_map, ← mem_ball_zero_iff, ← he_tgt]
      exact e.map_source hys
    have := congrArg Complex.re (hF_const _ hz_y)
    have hgy : greenFn S y = h (complexToE2.symm (e y)) := by
      dsimp only [h]; rw [complexToE2.apply_symm_apply, he_l hys]
    rw [hgy, hc_eq]; simpa [F] using this
  have hW₀_conn : IsConnected W₀ := isConnected_compl_pair S
  have hA_eq : W₀ ⊆ A := by
    rcases isPreconnected_subset_or hW₀_conn.isPreconnected hA_open hA_closed
      (fun x hx ↦ by by_cases hxA : x ∈ A; exact Or.inl hxA; exact Or.inr ⟨hx, hxA⟩)
      (eq_empty_iff_forall_notMem.mpr fun x ⟨_, hxA, _, hxn⟩ ↦ hxn hxA) with hL | hR
    · exact hL
    · exfalso; exact (hR hp).2 ⟨hp, hev_p⟩
  have hV_sub : S.zPos.symm '' (ball (0 : E2) (1 / 4) \ {0}) ⊆ W₀ := by
    rintro _ ⟨y, ⟨hyB, hy0⟩, rfl⟩ hp'
    have hyt : y ∈ S.zPos.target := S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hyB
    rcases hp' with hpos | hneg
    · have hpos' : S.zPos.symm y = S.xPos := hpos
      have := congrArg S.zPos hpos'
      rw [hz_r hyt, S.hzPos_center] at this
      exact hy0 this
    · have hV : S.zPos.symm y ∈ S.VPos := S.hzPos_source ▸ S.zPos.map_target hyt
      have hnegV : S.xNeg ∈ DoubleE2.swap '' S.VPos := ⟨S.xPos, S.hxPos_mem, S.hx_swap⟩
      have : S.xNeg ∈ S.VPos := hneg ▸ hV
      exact S.hV_disjoint.le_bot ⟨this, hnegV⟩
  have hlim : ∃ y ∈ ball (0 : E2) (1 / 4) \ {0},
      Real.log ‖y‖ + greenCorrection S (S.zPos.symm y) < c := by
    have hcont : ContinuousAt (fun y : E2 ↦ greenCorrection S (S.zPos.symm y)) 0 :=
      (contMDiff_greenCorrection S (S.zPos.symm 0)).continuousAt.comp
        (S.zPos.contMDiffOn_invFun.continuousOn.continuousAt
          (S.zPos.open_target.mem_nhds (S.hzPos_target.symm ▸ mem_ball_self (by norm_num))))
    let B : ℝ := |greenCorrection S (S.zPos.symm 0)| + 1
    obtain ⟨δ, hδ_pos, hδ_bd⟩ := Metric.continuousAt_iff.mp hcont 1 one_pos
    let t : ℝ := min (min (δ / 2) (1 / 8)) (Real.exp (c - B - 1))
    have ht_pos : 0 < t := lt_min (lt_min (by linarith) (by norm_num)) (Real.exp_pos _)
    let y : E2 := t • EuclideanSpace.basisFun (Fin 2) ℝ 0
    have hy_norm : ‖y‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le,
        (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0, mul_one]
    refine ⟨y, ⟨by rw [mem_ball_zero_iff, hy_norm]; exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by norm_num),
      norm_pos_iff.mp (by rwa [hy_norm])⟩, ?_⟩
    have hdist : dist y 0 < δ := by
      rw [dist_zero_right, hy_norm]
      exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
    have hcorr_lt : greenCorrection S (S.zPos.symm y) < B := by
      have := hδ_bd hdist
      rw [Real.dist_eq] at this
      have hab := abs_lt.mp this
      have hle := le_abs_self (greenCorrection S (S.zPos.symm 0))
      dsimp only [B]; linarith
    have hlog_le : Real.log ‖y‖ ≤ c - B - 1 := by
      rw [hy_norm]
      calc Real.log t ≤ Real.log (Real.exp (c - B - 1)) :=
            Real.log_le_log ht_pos (min_le_right _ _)
        _ = c - B - 1 := Real.log_exp _
    linarith
  obtain ⟨y, ⟨hyB, hy0⟩, hlt⟩ := hlim
  have hmem_W : S.zPos.symm y ∈ W₀ := hV_sub ⟨y, ⟨hyB, hy0⟩, rfl⟩
  have hval_c : greenFn S (S.zPos.symm y) = c := (hA_eq hmem_W).2.self_of_nhds
  have hyt : y ∈ S.zPos.target := S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hyB
  have hV : S.zPos.symm y ∈ S.VPos := S.hzPos_source ▸ S.zPos.map_target hyt
  have hval : greenFn S (S.zPos.symm y) = Real.log ‖y‖ + greenCorrection S (S.zPos.symm y) := by
    dsimp only [greenFn]
    rw [greenPotential0_eq_of_mem_VPos S hV, hz_r hyt,
      euclideanLogCutoff_eq_log (by simpa [mem_ball_zero_iff] using hyB)]
  linarith

/-- **Local holomorphic normal form** of `greenFn S` off the poles `{S.xPos, S.xNeg}`:
near every `p ∈ W₀`, there is a conformal chart `ζ` centered at `p` and an integer `k ≥ 1`
such that `greenFn S (ζ.symm y) = greenFn S p + ((complexToE2.symm y) ^ k).re`. -/
theorem exists_local_holomorphic_normal_form [ConnectedSpace (DoubleE2 C)]
    {p : DoubleE2 C} (hp : p ∈ ({S.xPos, S.xNeg}ᶜ : Set (DoubleE2 C))) :
    ∃ (ζ : PartialDiffeomorph I2 I2 (DoubleE2 C) E2 ∞) (k : ℕ) (s : ℝ),
      1 ≤ k ∧ 0 < s ∧ p ∈ ζ.source ∧ ζ p = 0 ∧
      ζ.source ⊆ ({S.xPos, S.xNeg}ᶜ : Set (DoubleE2 C)) ∧
      closedBall (0 : E2) s ⊆ ζ.target ∧
      (∀ y ∈ ζ.target, greenFn S (ζ.symm y) = greenFn S p + ((complexToE2.symm y) ^ k).re) ∧
      ∃ lam : E2 → ℝ, (∀ y ∈ ζ.target, 0 < lam y) ∧
        (∀ y ∈ ζ.target, ∀ v w : TangentSpace I2 (ζ.symm y),
          S.metric.inner (ζ.symm y) v w =
            lam y * inner ℝ (mfderiv I2 I2 ζ (ζ.symm y) v) (mfderiv I2 I2 ζ (ζ.symm y) w)) := by
  let W₀ : Set (DoubleE2 C) := {S.xPos, S.xNeg}ᶜ
  have hW₀_open : IsOpen W₀ := (isClosed_singleton.union isClosed_singleton).isOpen_compl
  obtain ⟨e, R, lam_e, hR_pos, hp_src, hep, he_sub, he_tgt, hlam_e_pos, hconf_e⟩ :=
    exists_isothermal_ball S p hW₀_open hp
  have he_l : ∀ {x : DoubleE2 C}, x ∈ e.source → e.symm (e x) = x := fun hx ↦ e.left_inv hx
  let h : ℂ → ℝ := fun z ↦ greenFn S (e.symm (complexToE2 z))
  have hh_sm : ContDiffOn ℝ ∞ h (ball (0 : ℂ) R) := by
    have he_sm : ContMDiffOn I2 I2 ∞ e.symm (ball (0 : E2) R) := he_tgt ▸ e.contMDiffOn_invFun
    have hcomp_sm := (contMDiffOn_greenFn S).comp he_sm
      (fun y hy ↦ he_sub (e.map_target (he_tgt.symm ▸ hy)))
    exact hcomp_sm.contDiffOn.comp complexToE2.contDiff.contDiffOn fun z hz ↦ by
      rw [mem_ball_zero_iff, complexToE2.norm_map]; simpa [mem_ball_zero_iff] using hz
  have hh_harm : ∀ z ∈ ball (0 : ℂ) R, Δ (h ∘ complexToE2.symm) (complexToE2 z) = 0 := fun z hz ↦ by
    have hcomp : h ∘ complexToE2.symm = greenFn S ∘ e.symm := funext fun y ↦ by
      dsimp only [Function.comp_apply, h]; rw [complexToE2.apply_symm_apply]
    rw [hcomp]
    exact laplacian_eq_zero_of_conformal_chart S hW₀_open (contMDiffOn_greenFn S)
      (fun φ hφ ↦ weak_harmonic_greenFn S φ hφ)
      e he_sub hlam_e_pos
      (fun w hw v₁ v₂ ↦ (hconf_e w hw v₁ v₂).trans (by congr 1; exact inner_e2_eq_sum _ _))
      (he_tgt.symm ▸ (by rw [mem_ball_zero_iff, complexToE2.norm_map]; simpa [mem_ball_zero_iff] using hz))
  obtain ⟨v, hv0, _, hF_hol⟩ := exists_harmonic_conjugate_ball hR_pos hh_sm hh_harm
  let G : ℂ → ℂ := fun z ↦ ((h z - h 0 : ℝ) : ℂ) + Complex.I * (v z : ℂ)
  have hG_hol : DifferentiableOn ℂ G (ball (0 : ℂ) R) := by
    have hsub : G = fun z ↦ ((h z : ℂ) + Complex.I * (v z : ℂ)) - (h 0 : ℂ) := by
      ext z; dsimp only [G]; push_cast; ring
    rw [hsub]; exact hF_hol.sub (differentiableOn_const _)
  have hG0 : G 0 = 0 := by simp [G, hv0]
  have hG_an : AnalyticAt ℂ G 0 :=
    ((Complex.analyticOnNhd_iff_differentiableOn isOpen_ball).mpr hG_hol) 0 (mem_ball_self hR_pos)
  have hG_ne_top : analyticOrderAt G 0 ≠ ⊤ := by
    intro htop
    have hG_ev0 : ∀ᶠ z in 𝓝 (0 : ℂ), G z = 0 := analyticOrderAt_eq_top.mp htop
    apply greenFn_not_eventuallyEq_const S hp
    have hcont : ContinuousAt (fun x ↦ complexToE2.symm (e x)) p :=
      complexToE2.symm.continuousAt.comp (e.contMDiffOn_toFun.continuousOn.continuousAt (e.open_source.mem_nhds hp_src))
    have hpt0 : complexToE2.symm (e p) = 0 := by rw [hep, complexToE2.symm.map_zero]
    have hG_ev_p : ∀ᶠ x in 𝓝 p, G (complexToE2.symm (e x)) = 0 :=
      hcont.eventually (by change ∀ᶠ z in 𝓝 (complexToE2.symm (e p)), G z = 0; rwa [hpt0])
    filter_upwards [e.open_source.mem_nhds hp_src, hG_ev_p] with x hxs hgx
    have hre : (G (complexToE2.symm (e x))).re = 0 := by
      rw [hgx]; rfl
    have hgx' : h (complexToE2.symm (e x)) = h 0 := by
      have : h (complexToE2.symm (e x)) - h 0 = 0 := by simpa [G] using hre
      linarith
    have h1 : h (complexToE2.symm (e x)) = greenFn S x := by
      dsimp only [h]; rw [complexToE2.apply_symm_apply, he_l hxs]
    have h2 : h 0 = greenFn S p := by
      dsimp only [h]; rw [complexToE2.map_zero, ← hep, he_l hp_src]
    rw [← h1, ← h2, hgx']
  obtain ⟨k, hk_ord⟩ := WithTop.ne_top_iff_exists.mp hG_ne_top
  obtain ⟨H, hH_an, hH0, hG_fact⟩ := hG_an.analyticOrderAt_eq_natCast.mp hk_ord.symm
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    have := hG_fact.self_of_nhds
    simp [hG0] at this
    exact hH0 this.symm
  let Q : ℂ → ℂ := fun z ↦ Complex.exp ((Complex.log (H 0) + Complex.log (H z / H 0)) / (k : ℂ))
  let ψ : ℂ → ℂ := fun z ↦ z * Q z
  have hH_div_0 : H 0 / H 0 = 1 := div_self hH0
  have hH_slit_ev : ∀ᶠ z in 𝓝 (0 : ℂ), H z / H 0 ∈ Complex.slitPlane :=
    (hH_an.continuousAt.div_const (H 0)).eventually
      (Complex.isOpen_slitPlane.mem_nhds (by change H 0 / H 0 ∈ Complex.slitPlane; rw [hH_div_0]; exact Complex.one_mem_slitPlane))
  have hH_an_ev : ∀ᶠ z in 𝓝 (0 : ℂ), AnalyticAt ℂ H z := hH_an.eventually_analyticAt
  obtain ⟨r_q, hr_q_pos, hr_q_prop⟩ := Metric.eventually_nhds_iff.mp
    (hH_slit_ev.and (hH_an_ev.and (hG_fact.and (isOpen_ball.mem_nhds (mem_ball_self hR_pos)))))
  have hQ_hol : DifferentiableOn ℂ Q (ball (0 : ℂ) r_q) := fun z hz ↦ by
    have hz_d : dist z 0 < r_q := by rw [dist_zero_right]; exact mem_ball_zero_iff.mp hz
    have hslit : H z / H 0 ∈ Complex.slitPlane := (hr_q_prop hz_d).1
    have han : AnalyticAt ℂ H z := (hr_q_prop hz_d).2.1
    have hlog_d : DifferentiableAt ℂ (fun w ↦ Complex.log (H w / H 0)) z :=
      DifferentiableAt.comp (g := Complex.log) (f := fun w ↦ H w / H 0) z
        (Complex.differentiableAt_log hslit) (han.differentiableAt.div_const (H 0))
    exact ((Complex.differentiableAt_exp.comp z
      ((hlog_d.const_add _).div_const (k : ℂ)))).differentiableWithinAt
  have hψ_hol : DifferentiableOn ℂ ψ (ball (0 : ℂ) r_q) :=
    differentiableOn_id.mul hQ_hol
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hdψ0 : deriv ψ 0 ≠ 0 := by
    have hQ_d : DifferentiableAt ℂ Q 0 := hQ_hol.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr_q_pos))
    have h := (hasDerivAt_id (0 : ℂ)).mul hQ_d.hasDerivAt
    have hd : deriv ψ 0 = Q 0 := by
      have heq : (id * Q) = ψ := funext fun _ ↦ rfl
      rw [heq] at h; simpa using h.deriv
    rw [hd]; exact Complex.exp_ne_zero _
  obtain ⟨Φ, s, hs_pos, _, hΦ0_src, hΦ0, hΦ_sub, hΦ_tgt, hΦ_eq, hΦ_nz⟩ :=
    exists_partialDiffeomorph_of_holomorphic hr_q_pos hψ_hol hψ0 hdψ0
  have hΦ_r : ∀ {w : E2}, w ∈ Φ.target → Φ (Φ.symm w) = w := fun hw ↦ Φ.right_inv hw
  let ζ := partialDiffeomorphTrans e Φ
  have hζ_src_sub : ζ.source ⊆ W₀ := fun x hx ↦ he_sub hx.1
  have hζ_tgt : closedBall (0 : E2) s ⊆ ζ.target := fun y hy ↦ by
    have hyt : y ∈ Φ.target := hΦ_tgt hy
    have hys : Φ.symm y ∈ ball (0 : E2) r_q := hΦ_sub (Φ.map_target hyt)
    have hdist_rq : dist (complexToE2.symm (Φ.symm y)) 0 < r_q := by
      rw [dist_zero_right, complexToE2.symm.norm_map]
      exact mem_ball_zero_iff.mp hys
    have hdist_R : dist (complexToE2.symm (Φ.symm y)) 0 < R :=
      (hr_q_prop hdist_rq).2.2.2
    have hballR : Φ.symm y ∈ ball (0 : E2) R := by
      rw [mem_ball_zero_iff, ← complexToE2.symm.norm_map]
      exact dist_zero_right (complexToE2.symm (Φ.symm y)) ▸ hdist_R
    exact ⟨hyt, he_tgt.symm ▸ hballR⟩
  have hζ_form : ∀ y ∈ ζ.target, greenFn S (ζ.symm y) = greenFn S p + ((complexToE2.symm y) ^ k).re := by
    intro y hy
    have hΦs : Φ.symm y ∈ Φ.source := Φ.map_target hy.1
    let z : ℂ := complexToE2.symm (Φ.symm y)
    have hz_rq : dist z 0 < r_q := by
      rw [dist_zero_right, complexToE2.symm.norm_map]
      exact mem_ball_zero_iff.mp (hΦ_sub hΦs)
    have hfact_z : G z = z ^ k * H z := by
      simpa [sub_zero, smul_eq_mul] using (hr_q_prop hz_rq).2.2.1
    have hHz_ne : H z ≠ 0 := fun h0 ↦ by
      have hslit := (hr_q_prop hz_rq).1
      rw [h0, zero_div] at hslit
      exact Complex.zero_notMem_slitPlane hslit
    have hpow_Q : Q z ^ k = H z := by
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      change Complex.exp ((Complex.log (H 0) + Complex.log (H z / H 0)) / (k : ℂ)) ^ k = H z
      rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hk_ne, Complex.exp_add,
        Complex.exp_log hH0, Complex.exp_log (div_ne_zero hHz_ne hH0), mul_div_cancel₀ _ hH0]
    have hψ_pow : ψ z ^ k = G z := by
      dsimp only [ψ]; rw [mul_pow, hpow_Q, hfact_z]
    have hy_eq : complexToE2.symm y = ψ z := by
      have := hΦ_eq _ hΦs
      rw [hΦ_r hy.1] at this
      exact (congrArg complexToE2.symm this).trans (complexToE2.symm_apply_apply _)
    have hre : ((complexToE2.symm y) ^ k).re = h z - h 0 := by
      rw [hy_eq, hψ_pow]; simp [G]
    have h1 : h z = greenFn S (ζ.symm y) := by
      show greenFn S (e.symm (complexToE2 (complexToE2.symm (Φ.symm y)))) = greenFn S (e.symm (Φ.symm y))
      rw [complexToE2.apply_symm_apply]
    have h2 : h 0 = greenFn S p := by
      dsimp only [h]; rw [complexToE2.map_zero, ← hep, he_l hp_src]
    linarith
  have ⟨hlam_pos, hconf⟩ := conformal_partialDiffeomorphTrans S e hψ_hol Φ hΦ_sub hΦ_eq hΦ_nz
    (fun z hz ↦ hlam_e_pos z hz) hconf_e
  refine ⟨ζ, k, s, hk_pos, hs_pos,
    ⟨hp_src, by change e p ∈ Φ.source; rw [hep]; exact hΦ0_src⟩,
    by show Φ (e p) = 0; rw [hep, hΦ0],
    hζ_src_sub, hζ_tgt, hζ_form,
    fun y ↦ lam_e (Φ.symm y) / ‖deriv ψ (complexToE2.symm (Φ.symm y))‖ ^ 2, hlam_pos, hconf⟩

end HolomorphicNormalForm

/-! ## Section 3 (Step C5): Morse critical-point vanishing on `W₀` -/

section CriticalPointVanishing

open TauCeti

variable (S : C.SymmetricFlatMetricData)

/-- Helper: every smooth `PartialDiffeomorph I2 I2 (DoubleE2 C) E2 ∞` defines a chart in the
`C^∞` maximal atlas of `DoubleE2 C`. -/
private theorem partialDiffeomorph_mem_maximalAtlas
    (ζ : PartialDiffeomorph I2 I2 (DoubleE2 C) E2 ∞) :
    ζ.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas I2 ∞ (DoubleE2 C) := by
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
  exact ⟨ζ.contMDiffOn_toFun, ζ.contMDiffOn_invFun⟩

/-- Helper: `fderiv` of `y ↦ ((complexToE2.symm y) ^ k).re` at `y` applied to `v` equals
`(k * (complexToE2.symm y) ^ (k - 1) * complexToE2.symm v).re`. -/
private theorem hasFDerivAt_re_pow (k : ℕ) (y : E2) :
    HasFDerivAt (fun w : E2 ↦ ((complexToE2.symm w) ^ k).re)
      ((Complex.reCLM.comp
        ((ContinuousLinearMap.toSpanSingleton ℂ ((k : ℂ) * (complexToE2.symm y) ^ (k - 1))).restrictScalars ℝ)).comp
        complexToE2.symm.toContinuousLinearMap) y := by
  have hd : HasDerivAt (fun z : ℂ ↦ z ^ k) ((k : ℂ) * (complexToE2.symm y) ^ (k - 1)) (complexToE2.symm y) :=
    hasDerivAt_pow k (complexToE2.symm y)
  have h1 := Complex.reCLM.hasFDerivAt.comp (complexToE2.symm y) (hd.hasFDerivAt.restrictScalars ℝ)
  exact h1.comp y complexToE2.symm.hasFDerivAt

/-- Helper: for `1 ≤ k`, `fderiv (y ↦ ((complexToE2.symm y) ^ k).re) y = 0` iff
`complexToE2.symm y ^ (k - 1) = 0`. -/
private theorem fderiv_re_pow_eq_zero_iff (k : ℕ) (hk : 1 ≤ k) (y : E2) :
    fderiv ℝ (fun w : E2 ↦ ((complexToE2.symm w) ^ k).re) y = 0 ↔
      (complexToE2.symm y) ^ (k - 1) = 0 := by
  have hfd := (hasFDerivAt_re_pow k y).fderiv
  rw [hfd]
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · intro h0
    let c : ℂ := (k : ℂ) * (complexToE2.symm y) ^ (k - 1)
    have hre_eval : ∀ w : ℂ, (w * c).re = 0 := fun w ↦ by
      have := congrArg (fun L : E2 →L[ℝ] ℝ ↦ L (complexToE2 w)) h0
      have hsym : complexToE2.symm (complexToE2 w) = w := complexToE2.symm_apply_apply w
      change ((complexToE2.symm (complexToE2 w)) • c).re = 0 at this
      rw [hsym, smul_eq_mul] at this
      exact this
    have hc_re : c.re = 0 := by simpa using hre_eval 1
    have hc_im : c.im = 0 := by have := hre_eval Complex.I; simp at this; linarith
    have hc0 : c = 0 := Complex.ext hc_re hc_im
    exact (mul_eq_zero.mp hc0).resolve_left hk_ne
  · intro hp
    ext u
    change (complexToE2.symm u * ((k : ℂ) * (complexToE2.symm y) ^ (k - 1))).re = 0
    rw [hp]; simp

/-- Helper: for `p(z) = z^k + a * z` (`k ≥ 2`), the Hessian quadratic form of
`y ↦ (p (complexToE2.symm y)).re` at `y` is `v ↦ (k * (k - 1) * z^(k - 2) * v^2).re`. -/
private theorem hessian_re_poly (k : ℕ) (hk : 2 ≤ k) (a : ℝ) (y v : E2) :
    hessianQuadraticForm (fun w : E2 ↦ ((complexToE2.symm w) ^ k + (a : ℂ) * complexToE2.symm w).re) y v =
      ((k : ℂ) * ((k - 1 : ℕ) : ℂ) * (complexToE2.symm y) ^ (k - 2) * (complexToE2.symm v) ^ 2).re := by
  let g : E2 → ℝ := fun w ↦ ((complexToE2.symm w) ^ k + (a : ℂ) * complexToE2.symm w).re
  have hg_fd : ∀ w : E2, fderiv ℝ g w =
      (Complex.reCLM.comp
        ((ContinuousLinearMap.toSpanSingleton ℂ ((k : ℂ) * (complexToE2.symm w) ^ (k - 1) + (a : ℂ))).restrictScalars ℝ)).comp
        complexToE2.symm.toContinuousLinearMap := fun w ↦ by
    have hd : HasDerivAt (fun z : ℂ ↦ z ^ k + (a : ℂ) * z)
        ((k : ℂ) * (complexToE2.symm w) ^ (k - 1) + (a : ℂ)) (complexToE2.symm w) := by
      have h1 := hasDerivAt_pow k (complexToE2.symm w)
      have h2 := (hasDerivAt_id (complexToE2.symm w)).const_mul (a : ℂ)
      have h3 := h1.add h2
      have hf : ((fun x : ℂ ↦ x ^ k) + fun y : ℂ ↦ (a : ℂ) * id y) = fun z : ℂ ↦ z ^ k + (a : ℂ) * z := by
        funext z; rfl
      simpa only [hf, mul_one] using h3
    have h1 := Complex.reCLM.hasFDerivAt.comp (complexToE2.symm w) (hd.hasFDerivAt.restrictScalars ℝ)
    exact (h1.comp w complexToE2.symm.hasFDerivAt).fderiv
  have hev_v : (fun w : E2 ↦ fderiv ℝ g w v) =
      fun w : E2 ↦ (complexToE2.symm v * ((k : ℂ) * (complexToE2.symm w) ^ (k - 1) + (a : ℂ))).re :=
    funext fun w ↦ by
      rw [hg_fd w]
      change ((complexToE2.symm v) • ((k : ℂ) * (complexToE2.symm w) ^ (k - 1) + (a : ℂ))).re = _
      rw [smul_eq_mul]
  rw [hessianQuadraticForm_apply]
  have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ g) y := by
    have hsm : ContDiff ℝ ∞ g := by
      have h1 : ContDiff ℝ ∞ (fun w : E2 ↦ complexToE2.symm w) := complexToE2.symm.contDiff
      exact Complex.reCLM.contDiff.comp ((h1.pow k).add (contDiff_const.mul h1))
    exact (hsm.contDiffAt.fderiv_right (by decide : (∞ : WithTop ℕ∞) ≥ 1 + 1)).differentiableAt (by decide)
  have happ : fderiv ℝ (fderiv ℝ g) y v v = fderiv ℝ (fun w : E2 ↦ fderiv ℝ g w v) y v := by
    have h1 := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp y hdiff_fd.hasFDerivAt
    exact (congrArg (fun L : E2 →L[ℝ] ℝ ↦ L v) h1.fderiv).symm
  rw [happ, hev_v]
  have hd2 : HasDerivAt (fun z : ℂ ↦ complexToE2.symm v * ((k : ℂ) * z ^ (k - 1) + (a : ℂ)))
      (complexToE2.symm v * ((k : ℂ) * (((k - 1 : ℕ) : ℂ) * (complexToE2.symm y) ^ (k - 2))))
      (complexToE2.symm y) := by
    have hp := (hasDerivAt_pow (k - 1) (complexToE2.symm y)).const_mul (k : ℂ)
    have hadd := hp.add_const (a : ℂ)
    have hmul := hadd.const_mul (complexToE2.symm v)
    have hk_sub : k - 1 - 1 = k - 2 := by omega
    rwa [hk_sub] at hmul
  have hfd2 := (Complex.reCLM.hasFDerivAt.comp (complexToE2.symm y)
    (hd2.hasFDerivAt.restrictScalars ℝ)).comp y complexToE2.symm.hasFDerivAt
  have hfd2_eq : fderiv ℝ (fun w : E2 ↦ (complexToE2.symm v * ((k : ℂ) * (complexToE2.symm w) ^ (k - 1) + (a : ℂ))).re) y =
      (Complex.reCLM.comp
        ((ContinuousLinearMap.toSpanSingleton ℂ
          (complexToE2.symm v * ((k : ℂ) * (((k - 1 : ℕ) : ℂ) * (complexToE2.symm y) ^ (k - 2))))).restrictScalars ℝ)).comp
        complexToE2.symm.toContinuousLinearMap := hfd2.fderiv
  rw [hfd2_eq]
  change (complexToE2.symm v * (complexToE2.symm v * ((k : ℂ) * (((k - 1 : ℕ) : ℂ) * (complexToE2.symm y) ^ (k - 2))))).re = _
  congr 1; ring

/-- Helper: a real quadratic form `Q(v) = (c * (complexToE2.symm v)^2).re` with `c ≠ 0` is
nondegenerate and has `sigNeg Q = 1`. -/
private theorem nondegenerate_and_sigNeg_re_mul_sq {c : ℂ} (hc : c ≠ 0) :
    let B : LinearMap.BilinForm ℝ E2 :=
      LinearMap.mk₂ ℝ (fun v w : E2 ↦ (c * complexToE2.symm v * complexToE2.symm w).re)
        (fun v₁ v₂ w ↦ by simp [map_add, add_mul]; ring)
        (fun r v w ↦ by simp [map_smul, Complex.real_smul]; ring)
        (fun v w₁ w₂ ↦ by simp [map_add, mul_add])
        (fun r v w ↦ by simp [map_smul, Complex.real_smul]; ring)
    let Q : QuadraticForm ℝ E2 := LinearMap.BilinMap.toQuadraticMap B
    Q.Nondegenerate ∧ sigNeg Q = 1 := by
  intro B Q
  have hQ_apply : ∀ v : E2, Q v = (c * (complexToE2.symm v) ^ 2).re := fun v ↦ by
    change (c * complexToE2.symm v * complexToE2.symm v).re = _
    congr 1; ring
  have hnd : Q.Nondegenerate := by
    rw [← QuadraticMap.nondegenerate_associated_iff,
      LinearMap.IsRefl.nondegenerate_iff_separatingLeft (fun x y ↦ congr($(QuadraticMap.associated_flip ℝ Q) x y).trans)]
    intro v hv
    have hassoc : ∀ w : E2, QuadraticMap.associated (R := ℝ) Q v w = (c * complexToE2.symm v * complexToE2.symm w).re := by
      intro w
      have h2 := congrArg ((2 : Module.End ℝ ℝ) • ·) (QuadraticMap.associated_apply ℝ Q v w)
      rw [smul_smul, mul_invOf_self, one_smul] at h2
      have h2L : (2 : Module.End ℝ ℝ) • QuadraticMap.associated (R := ℝ) Q v w =
          2 * QuadraticMap.associated (R := ℝ) Q v w := by
        rw [show (2 : Module.End ℝ ℝ) = 1 + 1 by norm_num, add_smul, one_smul, two_mul]
      rw [h2L] at h2
      have h1 : Q (v + w) = (c * (complexToE2.symm v + complexToE2.symm w) ^ 2).re := by
        rw [hQ_apply, map_add]
      rw [h1, hQ_apply, hQ_apply] at h2
      have hexp : c * (complexToE2.symm v + complexToE2.symm w) ^ 2 =
          c * (complexToE2.symm v) ^ 2 + c * (complexToE2.symm w) ^ 2 +
            2 * (c * complexToE2.symm v * complexToE2.symm w) := by ring
      rw [hexp, Complex.add_re, Complex.add_re] at h2
      have h2re : (2 * (c * complexToE2.symm v * complexToE2.symm w)).re =
          2 * (c * complexToE2.symm v * complexToE2.symm w).re := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
      rw [h2re] at h2
      linarith
    have hw := hv (complexToE2 (starRingEnd ℂ (c * complexToE2.symm v)))
    rw [hassoc, complexToE2.symm_apply_apply, Complex.mul_conj] at hw
    have hnsq : Complex.normSq (c * complexToE2.symm v) = 0 := by simpa using hw
    have hmul0 : c * complexToE2.symm v = 0 := Complex.normSq_eq_zero.mp hnsq
    have hv0 : complexToE2.symm v = 0 := (mul_eq_zero.mp hmul0).resolve_left hc
    exact complexToE2.symm.injective (hv0.trans (map_zero _).symm)
  let u : ℂ := Complex.exp (-(Complex.I * ((Complex.arg c / 2 : ℝ) : ℂ)))
  have hc_polar : c * u ^ 2 = ((‖c‖ : ℝ) : ℂ) := by
    dsimp only [u]
    rw [← Complex.exp_nat_mul]
    have hexp_eq : ((2 : ℕ) : ℂ) * -(Complex.I * ((Complex.arg c / 2 : ℝ) : ℂ)) =
        -((Complex.arg c : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hexp_eq]
    have hnorm := Complex.norm_mul_exp_arg_mul_I c
    calc c * Complex.exp (-((Complex.arg c : ℝ) : ℂ) * Complex.I)
        = ((‖c‖ : ℝ) : ℂ) * Complex.exp ((Complex.arg c : ℝ) * Complex.I) *
            Complex.exp (-((Complex.arg c : ℝ) : ℂ) * Complex.I) := by rw [hnorm]
      _ = ((‖c‖ : ℝ) : ℂ) * Complex.exp (((Complex.arg c : ℝ) : ℂ) * Complex.I +
            -((Complex.arg c : ℝ) : ℂ) * Complex.I) := by rw [mul_assoc, ← Complex.exp_add]
      _ = ((‖c‖ : ℝ) : ℂ) := by simp
  have hQ_pos : 0 < Q (complexToE2 u) := by
    rw [hQ_apply, complexToE2.symm_apply_apply, hc_polar]
    simpa using norm_pos_iff.mpr hc
  have hQ_neg : Q (complexToE2 (Complex.I * u)) < 0 := by
    rw [hQ_apply, complexToE2.symm_apply_apply, mul_pow, Complex.I_sq]
    have : c * (-1 * u ^ 2) = -(c * u ^ 2) := by ring
    rw [this, hc_polar]
    simpa using norm_pos_iff.mpr hc
  have hne0 : sigNeg Q ≠ 0 := by
    intro h0
    have hall := (QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero Q).mpr h0
    linarith [hall (complexToE2 (Complex.I * u))]
  have hne0_neg : sigNeg (-Q) ≠ 0 := by
    intro h0
    have hall := (QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero (-Q)).mpr h0
    have := hall (complexToE2 u)
    change 0 ≤ -Q (complexToE2 u) at this
    linarith
  have hsum : sigPos Q + sigNeg Q = Module.finrank ℝ E2 :=
    QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q hnd
  have hpos_eq : sigPos Q = sigNeg (-Q) := (sigNeg_neg (Q := Q)).symm
  rw [finrank_euclideanSpace_fin] at hsum
  refine ⟨hnd, ?_⟩
  omega

/-- Smooth transition slope on `ℝ` for the pole cap: `= 1` for `s ≤ δ²/8`, `= (2 s)⁻¹` for
`s ≥ δ²/4`, and strictly positive everywhere. -/
private noncomputable def poleCapSlope (δ s : ℝ) : ℝ :=
  if s ≤ δ ^ 2 / 8 then 1
  else
    let β := Real.smoothTransition ((s - δ ^ 2 / 8) / (δ ^ 2 / 8))
    (1 - β) + β * (2 * s)⁻¹

private theorem poleCapSlope_eq_one_of_le {δ s : ℝ} (hs : s ≤ δ ^ 2 / 8) :
    poleCapSlope δ s = 1 := ite_eq_left hs

private theorem poleCapSlope_eq_inv_of_ge {δ : ℝ} (hδ : 0 < δ) {s : ℝ} (hs : δ ^ 2 / 4 ≤ s) :
    poleCapSlope δ s = (2 * s)⁻¹ := by
  have hd : 0 < δ ^ 2 / 8 := by positivity
  have hnot : ¬ s ≤ δ ^ 2 / 8 := by linarith
  dsimp only [poleCapSlope]
  rw [ite_eq_right hnot]
  have hge1 : 1 ≤ (s - δ ^ 2 / 8) / (δ ^ 2 / 8) := by
    rw [one_le_div hd]; linarith
  rw [Real.smoothTransition.one_of_one_le hge1]; ring

private theorem poleCapSlope_pos {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    0 < poleCapSlope δ s := by
  dsimp only [poleCapSlope]
  split_ifs with hs
  · norm_num
  · have hpos : 0 < s := by linarith [show 0 < δ ^ 2 / 8 by positivity]
    set β : ℝ := Real.smoothTransition ((s - δ ^ 2 / 8) / (δ ^ 2 / 8))
    have h0 : 0 ≤ β := Real.smoothTransition.nonneg _
    have h1 : β ≤ 1 := Real.smoothTransition.le_one _
    have hinv : 0 < (2 * s)⁻¹ := by positivity
    rcases eq_or_lt_of_le h0 with hβ0 | hβpos
    · rw [← hβ0]; norm_num
    · have : 0 < β * (2 * s)⁻¹ := mul_pos hβpos hinv
      linarith

private theorem contDiff_poleCapSlope {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ ∞ (poleCapSlope δ) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  have hd : 0 < δ ^ 2 / 8 := by positivity
  by_cases hlt : s < δ ^ 2 / 8
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht
    exact poleCapSlope_eq_one_of_le (le_of_lt ht)
  · have hs_pos : 0 < s := lt_of_lt_of_le hd (not_lt.mp hlt)
    let β : ℝ → ℝ := fun t ↦ Real.smoothTransition ((t - δ ^ 2 / 8) / (δ ^ 2 / 8))
    have hβ_sm : ContDiffAt ℝ ∞ β s :=
      Real.smoothTransition.contDiff.contDiffAt.comp s
        ((contDiffAt_id.sub contDiffAt_const).div_const _)
    have hinv_sm : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (2 * t)⁻¹) s :=
      (contDiffAt_const.mul contDiffAt_id).inv (mul_ne_zero two_ne_zero hs_pos.ne')
    refine ((((contDiffAt_const (c := (1 : ℝ))).sub hβ_sm).add (hβ_sm.mul hinv_sm))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds (show 0 < s from hs_pos)] with t ht
    dsimp only [poleCapSlope]
    split_ifs with hle
    · have hle0 : (t - δ ^ 2 / 8) / (δ ^ 2 / 8) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
      simp [β, Real.smoothTransition.zero_of_nonpos hle0]
    · rfl

/-- Smooth pole-capping function: `poleCap δ (‖y‖^2) = Real.log ‖y‖` for `‖y‖ ≥ δ / 2`,
and `= poleCap δ 0 + ‖y‖^2` for `‖y‖ ≤ δ / √8`, strictly increasing everywhere. -/
private noncomputable def poleCap (δ s : ℝ) : ℝ :=
  Real.log (δ / 2) + ∫ t in (δ ^ 2 / 4)..s, poleCapSlope δ t

private theorem hasDerivAt_poleCap {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    HasDerivAt (poleCap δ) (poleCapSlope δ s) s := by
  have hc : Continuous (poleCapSlope δ) := (contDiff_poleCapSlope hδ).continuous
  have h1 := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (δ ^ 2 / 4) s)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have h2 := h1.const_add (Real.log (δ / 2))
  exact h2

private theorem contDiff_poleCap {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ ∞ (poleCap δ) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_poleCap hδ s).differentiableAt, ?_⟩
  have hder : deriv (poleCap δ) = poleCapSlope δ := funext fun s ↦ (hasDerivAt_poleCap hδ s).deriv
  rw [hder]; exact contDiff_poleCapSlope hδ

private theorem poleCap_eq_log_of_ge {δ : ℝ} (hδ : 0 < δ) {y : E2} (hy : δ / 2 ≤ ‖y‖) :
    poleCap δ (‖y‖ ^ 2) = Real.log ‖y‖ := by
  have hsq : δ ^ 2 / 4 ≤ ‖y‖ ^ 2 := by nlinarith
  have hcongr : ∫ t in (δ ^ 2 / 4)..(‖y‖ ^ 2), poleCapSlope δ t =
      ∫ t in (δ ^ 2 / 4)..(‖y‖ ^ 2), (2 * t)⁻¹ :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hsq] at ht
      exact poleCapSlope_eq_inv_of_ge hδ ht.1
  have hftc : ∫ t in (δ ^ 2 / 4)..(‖y‖ ^ 2), (2 * t)⁻¹ =
      (1 / 2 : ℝ) * Real.log (‖y‖ ^ 2) - (1 / 2 : ℝ) * Real.log (δ ^ 2 / 4) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log t)
      (fun t ht ↦ ?_) (ContinuousOn.intervalIntegrable ?_)
    · rw [uIcc_of_le hsq] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
      have h := (Real.hasDerivAt_log ht_pos.ne').const_mul (1 / 2 : ℝ)
      convert h using 1; field_simp
    · rw [uIcc_of_le hsq]
      exact (continuousOn_const.mul continuousOn_id).inv₀ fun t ht ↦ by
        have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
        exact mul_ne_zero two_ne_zero ht_pos.ne'
  dsimp only [poleCap]
  rw [hcongr, hftc]
  have hlog_sq : Real.log (‖y‖ ^ 2) = 2 * Real.log ‖y‖ := by rw [Real.log_pow]; norm_num
  have hlog_d : Real.log (δ ^ 2 / 4) = 2 * Real.log (δ / 2) := by
    have : δ ^ 2 / 4 = (δ / 2) ^ 2 := by ring
    rw [this, Real.log_pow]; norm_num
  rw [hlog_sq, hlog_d]; ring

private theorem poleCap_eq_add_of_le {δ s : ℝ} (hδ : 0 < δ) (hs : s ≤ δ ^ 2 / 8) :
    poleCap δ s = poleCap δ 0 + s := by
  have hc : Continuous (poleCapSlope δ) := (contDiff_poleCapSlope hδ).continuous
  have h : (∫ t in (δ ^ 2 / 4)..(0 : ℝ), poleCapSlope δ t) +
      (∫ t in (0 : ℝ)..s, poleCapSlope δ t) =
      ∫ t in (δ ^ 2 / 4)..s, poleCapSlope δ t :=
    intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (δ ^ 2 / 4) 0)
      (hc.intervalIntegrable 0 s)
  have h0s : ∫ t in (0 : ℝ)..s, poleCapSlope δ t = s := by
    have hci : ∫ t in (0 : ℝ)..s, poleCapSlope δ t = ∫ _ in (0 : ℝ)..s, (1 : ℝ) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [mem_uIcc] at ht
        rcases ht with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact poleCapSlope_eq_one_of_le (le_trans h2 hs)
        · exact poleCapSlope_eq_one_of_le (le_trans h2 (by positivity))
    rw [hci, intervalIntegral.integral_const]; simp
  dsimp only [poleCap]
  rw [← h, h0s]; ring

private theorem hasFDerivAt_norm_sq_e2 (y : E2) :
    HasFDerivAt (fun w : E2 ↦ ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) y := by
  have h := (hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)
  have h' : HasFDerivAt (fun w : E2 ↦ ‖w‖ ^ 2) _ y :=
    h.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ (real_inner_self_eq_norm_sq w).symm)
  refine h'.congr_fderiv ?_
  ext u; simp [real_inner_comm]; ring

private theorem fderiv_poleCap_norm_sq_ne_zero {δ : ℝ} (hδ : 0 < δ) {y : E2} (hy : y ≠ 0) :
    fderiv ℝ (fun w : E2 ↦ poleCap δ (‖w‖ ^ 2)) y ≠ 0 := by
  have hcomp : HasFDerivAt (fun w : E2 ↦ poleCap δ (‖w‖ ^ 2))
      (poleCapSlope δ (‖y‖ ^ 2) • (2 : ℝ) • innerSL ℝ y) y :=
    (hasDerivAt_poleCap hδ (‖y‖ ^ 2)).comp_hasFDerivAt (f := fun w : E2 ↦ ‖w‖ ^ 2) y
      (hasFDerivAt_norm_sq_e2 y)
  intro h0
  rw [hcomp.fderiv] at h0
  have heval := congrArg (fun L : E2 →L[ℝ] ℝ ↦ L y) h0
  simp only [smul_apply, zero_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul] at heval
  have hp : 0 < poleCapSlope δ (‖y‖ ^ 2) := poleCapSlope_pos hδ _
  have hn : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
  nlinarith

private theorem isNondegenerate_and_morseIndex_poleCap_zero {δ : ℝ} (hδ : 0 < δ) :
    IsNondegenerateCriticalPoint (fun w : E2 ↦ poleCap δ (‖w‖ ^ 2)) 0 ∧
      morseIndex (fun w : E2 ↦ poleCap δ (‖w‖ ^ 2)) 0 = 0 := by
  have hev : (fun w : E2 ↦ poleCap δ (‖w‖ ^ 2)) =ᶠ[𝓝 (0 : E2)] fun w : E2 ↦ poleCap δ 0 + ‖w‖ ^ 2 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (show 0 < δ / 4 by linarith))] with w hw
    have hn : ‖w‖ < δ / 4 := mem_ball_zero_iff.mp hw
    have hsq : ‖w‖ ^ 2 < δ ^ 2 / 16 := by nlinarith [norm_nonneg w]
    exact poleCap_eq_add_of_le hδ (by linarith [sq_nonneg δ])
  have hfd_sq : ∀ w : E2, HasFDerivAt (fun u : E2 ↦ poleCap δ 0 + ‖u‖ ^ 2) ((2 : ℝ) • innerSL ℝ w) w := fun w ↦
    (hasFDerivAt_norm_sq_e2 w).const_add (poleCap δ 0)
  have hcrit : fderiv ℝ (fun u : E2 ↦ poleCap δ 0 + ‖u‖ ^ 2) 0 = 0 := by
    rw [(hfd_sq 0).fderiv]; simp
  have hhess : ∀ v : E2, hessianQuadraticForm (fun u : E2 ↦ poleCap δ 0 + ‖u‖ ^ 2) 0 v = 2 * ‖v‖ ^ 2 := fun v ↦ by
    rw [hessianQuadraticForm_apply]
    have hfun : fderiv ℝ (fun u : E2 ↦ poleCap δ 0 + ‖u‖ ^ 2) = fun w : E2 ↦ (2 : ℝ) • innerSL ℝ w :=
      funext fun w ↦ (hfd_sq w).fderiv
    rw [hfun]
    have hd : HasFDerivAt (fun w : E2 ↦ (2 : ℝ) • innerSL ℝ w) ((2 : ℝ) • innerSL ℝ) 0 :=
      (innerSL ℝ).hasFDerivAt.const_smul (2 : ℝ)
    rw [hd.fderiv]
    change 2 * inner ℝ v v = 2 * ‖v‖ ^ 2
    rw [real_inner_self_eq_norm_sq]
  have hpd : (hessianQuadraticForm (fun u : E2 ↦ poleCap δ 0 + ‖u‖ ^ 2) 0).PosDef := fun v hv ↦ by
    rw [hhess v]; exact mul_pos two_pos (sq_pos_of_pos (norm_pos_iff.mpr hv))
  have hsm_sq : ContDiffAt ℝ 2 (fun u : E2 ↦ poleCap δ 0 + ‖u‖ ^ 2) 0 := by
    have : (fun u : E2 ↦ poleCap δ 0 + ‖u‖ ^ 2) = fun u : E2 ↦ poleCap δ 0 + inner ℝ u u :=
      funext fun u ↦ by rw [real_inner_self_eq_norm_sq]
    rw [this]
    exact (contDiff_const.add (contDiff_id.inner ℝ contDiff_id)).contDiffAt
  have hnd_sq : IsNondegenerateCriticalPoint (fun u : E2 ↦ poleCap δ 0 + ‖u‖ ^ 2) 0 := by
    rw [isNondegenerateCriticalPoint_iff_hessianQuadraticForm_nondegenerate]
    refine ⟨hsm_sq, hcrit, ?_⟩
    rw [← QuadraticMap.nondegenerate_associated_iff,
      LinearMap.IsRefl.nondegenerate_iff_separatingLeft
        (fun x y ↦ congr($(QuadraticMap.associated_flip ℝ _) x y).trans)]
    intro v hv
    by_contra hne
    have hpos := hpd v hne
    have h0 : QuadraticMap.associated (R := ℝ) (hessianQuadraticForm (fun u : E2 ↦ poleCap δ 0 + ‖u‖ ^ 2) 0) v v = 0 :=
      hv v
    have hdiag : QuadraticMap.associated (R := ℝ) (hessianQuadraticForm (fun u : E2 ↦ poleCap δ 0 + ‖u‖ ^ 2) 0) v v =
        hessianQuadraticForm (fun u : E2 ↦ poleCap δ 0 + ‖u‖ ^ 2) 0 v :=
      QuadraticMap.associated_eq_self_apply ℝ _ v
    linarith
  have hidx_sq : morseIndex (fun u : E2 ↦ poleCap δ 0 + ‖u‖ ^ 2) 0 = 0 := by
    rw [morseIndex_def]
    exact (QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero _).mp fun v ↦ by
      rw [hhess v]; positivity
  exact ⟨hnd_sq.congr_of_eventuallyEq hev.symm, (morseIndex_congr_of_eventuallyEq hev).trans hidx_sq⟩

/-- Smooth radial cutoff equal to `1` for `t ≤ 1/2` and `0` for `t ≥ 3/4`. -/
private noncomputable def saddleBump (t : ℝ) : ℝ :=
  1 - Real.smoothTransition ((t - 1 / 2) / (1 / 4))

private theorem saddleBump_eq_one {t : ℝ} (ht : t ≤ 1 / 2) : saddleBump t = 1 := by
  have hle : (t - 1 / 2) / (1 / 4) ≤ 0 := by linarith
  dsimp only [saddleBump]
  rw [Real.smoothTransition.zero_of_nonpos hle]; ring

private theorem saddleBump_eq_zero {t : ℝ} (ht : 3 / 4 ≤ t) : saddleBump t = 0 := by
  have hge : 1 ≤ (t - 1 / 2) / (1 / 4) := by linarith
  dsimp only [saddleBump]
  rw [Real.smoothTransition.one_of_one_le hge]; ring

private theorem contDiff_saddlePerturb (k : ℕ) {s : ℝ} (hs : 0 < s) (a : ℝ) :
    ContDiff ℝ ∞ (fun y : E2 ↦ ((complexToE2.symm y) ^ k).re + a * saddleBump (‖y‖ / s) * (complexToE2.symm y).re) := by
  have h1 : ContDiff ℝ ∞ (fun y : E2 ↦ ((complexToE2.symm y) ^ k).re) :=
    Complex.reCLM.contDiff.comp (complexToE2.symm.contDiff.pow k)
  have hbump : ContDiff ℝ ∞ (fun y : E2 ↦ saddleBump (‖y‖ / s)) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases h0 : ‖y‖ < s / 4
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr h0)] with w hw
      have hle : ‖w‖ / s ≤ 1 / 2 := by rw [div_le_iff₀ hs]; linarith [mem_ball_zero_iff.mp hw]
      exact saddleBump_eq_one hle
    · have hne : y ≠ 0 := norm_pos_iff.mp (by linarith [not_lt.mp h0])
      exact (contDiff_const.sub Real.smoothTransition.contDiff).contDiffAt.comp y
        ((((contDiffAt_norm ℝ hne).div_const s).sub contDiffAt_const).div_const _)
  exact h1.add ((contDiff_const.mul hbump).mul (Complex.reCLM.contDiff.comp complexToE2.symm.contDiff))

/-- For each `k ≥ 2` and `s > 0`, there is a small perturbation parameter `a > 0` such that
`g(y) := Re(z^k) + a * saddleBump(‖y‖/s) * Re(z)` equals `Re(z^k)` for `‖y‖ ≥ 3s/4`,
and inside `ball 0 s` has **exact** `k - 1` critical points, all nondegenerate of Morse index `1`. -/
private theorem exists_saddlePerturb_param (k : ℕ) (hk : 2 ≤ k) {s : ℝ} (hs : 0 < s) :
    let g : ℝ → E2 → ℝ := fun a y ↦ ((complexToE2.symm y) ^ k).re + a * saddleBump (‖y‖ / s) * (complexToE2.symm y).re
    ∃ (a : ℝ) (pts : Fin (k - 1) → E2),
      0 < a ∧
      Function.Injective pts ∧
      (∀ j, ‖pts j‖ < s / 2) ∧
      (∀ y, 3 * s / 4 ≤ ‖y‖ → g a y = ((complexToE2.symm y) ^ k).re) ∧
      (∀ y, ‖y‖ < s → (fderiv ℝ (g a) y = 0 ↔ ∃ j : Fin (k - 1), y = pts j)) ∧
      (∀ j, IsNondegenerateCriticalPoint (g a) (pts j) ∧ morseIndex (g a) (pts j) = 1) := by
  intro g
  let η : E2 → ℝ := fun y ↦ saddleBump (‖y‖ / s) * (complexToE2.symm y).re
  have hη_sm : ContDiff ℝ ∞ η := by
    have := contDiff_saddlePerturb k hs 1
    have hpow : ContDiff ℝ ∞ (fun y : E2 ↦ ((complexToE2.symm y) ^ k).re) :=
      Complex.reCLM.contDiff.comp (complexToE2.symm.contDiff.pow k)
    have hsub := this.sub hpow
    convert hsub using 1; ext y; simp [η]
  -- Bound `‖fderiv ℝ η y‖` on the compact annulus `A := {y | s / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 3 * s / 4}`.
  let A : Set E2 := closedBall (0 : E2) (3 * s / 4) \ ball (0 : E2) (s / 2)
  have hA_comp : IsCompact A := (isCompact_closedBall (0 : E2) (3 * s / 4)).diff isOpen_ball
  have hfd_η_cont : Continuous (fun y : E2 ↦ ‖fderiv ℝ η y‖) :=
    (hη_sm.continuous_fderiv (by decide)).norm
  obtain ⟨M₀, hM₀⟩ := hA_comp.exists_bound_of_continuousOn hfd_η_cont.continuousOn
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  let c_lo : ℝ := (k : ℝ) * (s / 2) ^ (k - 1)
  have hc_lo_pos : 0 < c_lo := by positivity
  let a₁ : ℝ := c_lo / (2 * M)
  let a₂ : ℝ := (k : ℝ) * (s / 4) ^ (k - 1)
  let a : ℝ := min a₁ a₂
  have ha_pos : 0 < a := lt_min (by positivity) (by positivity)
  have ha_lt_lo : a * M < c_lo := by
    have h1 : a ≤ c_lo / (2 * M) := min_le_left _ _
    have h2 : a * M ≤ c_lo / 2 := by
      calc a * M ≤ (c_lo / (2 * M)) * M := mul_le_mul_of_nonneg_right h1 hM_pos.le
        _ = c_lo / 2 := by field_simp [hM_pos.ne']
    linarith
  have hr_pow_lt : a / (k : ℝ) < (s / 2) ^ (k - 1) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have h1 : a ≤ (k : ℝ) * (s / 4) ^ (k - 1) := min_le_right _ _
    have h2 : a / (k : ℝ) ≤ (s / 4) ^ (k - 1) := (div_le_iff₀ hk_pos).mpr (by linarith)
    have h3 : (s / 4) ^ (k - 1) < (s / 2) ^ (k - 1) :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by omega)
    exact lt_of_le_of_lt h2 h3
  let r_a : ℝ := (a / (k : ℝ)) ^ (((k - 1 : ℕ) : ℝ)⁻¹)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have hr_a_pos : 0 < r_a := Real.rpow_pos_of_pos (by positivity) _
  have hr_a_pow : r_a ^ (k - 1) = a / (k : ℝ) := by
    dsimp only [r_a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hk1_pos.ne', Real.rpow_one]
  have hr_a_lt : r_a < s / 2 := by
    by_contra hge
    have h1 : (s / 2) ^ (k - 1) ≤ r_a ^ (k - 1) :=
      pow_le_pow_left₀ (by positivity) (not_lt.mp hge) (k - 1)
    linarith [hr_a_pow]
  let z_pt : Fin (k - 1) → ℂ := fun j ↦
    (r_a : ℂ) * Complex.exp (Complex.I * (((Real.pi + 2 * Real.pi * (j : ℝ)) / ((k - 1 : ℕ) : ℝ) : ℝ) : ℂ))
  let pts : Fin (k - 1) → E2 := fun j ↦ complexToE2 (z_pt j)
  have hz_norm : ∀ j, ‖z_pt j‖ = r_a := fun j ↦ by
    simp only [z_pt, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_a_pos.le]
    have harg : Complex.I * (((Real.pi + 2 * Real.pi * (j : ℝ)) / ((k - 1 : ℕ) : ℝ) : ℝ) : ℂ) =
        (((Real.pi + 2 * Real.pi * (j : ℝ)) / ((k - 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := mul_comm _ _
    rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz_pow : ∀ j, z_pt j ^ (k - 1) = -((a / (k : ℝ) : ℝ) : ℂ) := fun j ↦ by
    dsimp only [z_pt]
    rw [mul_pow, ← Complex.exp_nat_mul]
    have hnat : (r_a : ℂ) ^ (k - 1) = ((a / (k : ℝ) : ℝ) : ℂ) := by
      exact_mod_cast hr_a_pow
    have hexp_eq : ((k - 1 : ℕ) : ℂ) * (Complex.I * (((Real.pi + 2 * Real.pi * (j : ℝ)) / ((k - 1 : ℕ) : ℝ) : ℝ) : ℂ)) =
        Real.pi * Complex.I + ((j : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hne' : ((k - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hk1_pos.ne'
      simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_natCast]
      field_simp [hne']
    rw [hnat, hexp_eq, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_nat_mul,
      Complex.exp_two_pi_mul_I, one_pow, mul_one, mul_neg_one]
  have hz_inj : Function.Injective z_pt := by
    intro j₁ j₂ heq
    have hr_ne : (r_a : ℂ) ≠ 0 := by exact_mod_cast hr_a_pos.ne'
    have hexp := mul_left_cancel₀ hr_ne heq
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨m, hm⟩ := hexp
    have hm_r : (Real.pi + 2 * Real.pi * (j₁ : ℝ)) / ((k - 1 : ℕ) : ℝ) =
        (Real.pi + 2 * Real.pi * (j₂ : ℝ)) / ((k - 1 : ℕ) : ℝ) + (m : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im hm
      simpa [Complex.mul_im, mul_comm] using him
    have hdiff : ((j₁ : ℝ) - (j₂ : ℝ)) = (m : ℝ) * ((k - 1 : ℕ) : ℝ) := by
      have hk1 : ((k - 1 : ℕ) : ℝ) ≠ 0 := hk1_pos.ne'
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hk1, hpi] at hm_r
      linarith
    have hj1 : (j₁ : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast j₁.isLt
    have hj2 : (j₂ : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast j₂.isLt
    have hlt_abs : |(m : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith [show (0 : ℝ) ≤ (j₁ : ℝ) by positivity, show (0 : ℝ) ≤ (j₂ : ℝ) by positivity]
    have hm0 : m = 0 := by
      have h1 : (-1 : ℝ) < (m : ℝ) ∧ (m : ℝ) < 1 := abs_lt.mp hlt_abs
      have h2 : (-1 : ℤ) < m := by exact_mod_cast h1.1
      have h3 : m < 1 := by exact_mod_cast h1.2
      omega
    subst hm0
    have heq_r : (j₁ : ℝ) = (j₂ : ℝ) := by simp at hdiff; linarith
    exact Fin.ext (by exact_mod_cast heq_r)
  have hpts_inj : Function.Injective pts := fun j₁ j₂ h ↦ hz_inj (complexToE2.injective h)
  have hpts_norm : ∀ j, ‖pts j‖ < s / 2 := fun j ↦ by
    show ‖complexToE2 (z_pt j)‖ < s / 2
    rw [complexToE2.norm_map, hz_norm j]; exact hr_a_lt
  have hpow_iff : ∀ z : ℂ, (k : ℂ) * z ^ (k - 1) + (a : ℂ) = 0 ↔ ∃ j : Fin (k - 1), z = z_pt j := by
    intro z
    constructor
    · intro h0
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hz_p : z ^ (k - 1) = -((a / (k : ℝ) : ℝ) : ℂ) := by
        have h1 : (k : ℂ) * z ^ (k - 1) = -(a : ℂ) := eq_neg_of_add_eq_zero_left h0
        push_cast
        rw [← neg_div, eq_div_iff hk_ne, mul_comm]
        exact h1
      have hn : ‖z‖ = r_a := by
        have hnp : ‖z‖ ^ (k - 1) = r_a ^ (k - 1) := by
          have := congrArg norm hz_p
          simpa [norm_pow, Real.norm_of_nonneg ha_pos.le, hr_a_pow] using this
        have := congrArg (fun t : ℝ ↦ t ^ (((k - 1 : ℕ) : ℝ)⁻¹)) hnp
        simpa [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z), ← Real.rpow_mul hr_a_pos.le,
          mul_inv_cancel₀ hk1_pos.ne'] using this
      have hdiv : (z / z_pt ⟨0, by omega⟩) ^ (k - 1) = 1 := by
        have hz0_ne : z_pt ⟨0, by omega⟩ ≠ 0 := norm_pos_iff.mp (by rw [hz_norm]; exact hr_a_pos)
        rw [div_pow, hz_p, hz_pow ⟨0, by omega⟩, div_self (by
          have : (a / (k : ℝ) : ℝ) ≠ 0 := by positivity
          exact neg_ne_zero.mpr (by exact_mod_cast this))]
      set w : ℂ := z / z_pt ⟨0, by omega⟩
      have hw_norm : ‖w‖ = 1 := by
        simp [w, hn, hz_norm, hr_a_pos.ne']
      have hw_exp : w = Complex.exp ((Complex.arg w : ℝ) * Complex.I) := by
        have := Complex.norm_mul_exp_arg_mul_I w
        rw [hw_norm, Complex.ofReal_one, one_mul] at this
        exact this.symm
      rw [hw_exp, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at hdiv
      obtain ⟨m, hm⟩ := hdiv
      have hm_eq : ((k - 1 : ℕ) : ℝ) * Complex.arg w = (m : ℝ) * (2 * Real.pi) := by
        have him := congrArg Complex.im hm
        simpa [Complex.mul_im, mul_comm] using him
      let j_nat : ℕ := (m % ((k - 1 : ℕ) : ℤ)).toNat
      have hj_lt : j_nat < k - 1 := by
        have hpos : (0 : ℤ) < ((k - 1 : ℕ) : ℤ) := by omega
        have := Int.emod_lt_of_pos m hpos
        have := Int.emod_nonneg m hpos.ne'
        omega
      refine ⟨⟨j_nat, hj_lt⟩, ?_⟩
      have hz0_ne : z_pt ⟨0, by omega⟩ ≠ 0 := norm_pos_iff.mp (by rw [hz_norm]; exact hr_a_pos)
      have hz_eq : z = w * z_pt ⟨0, by omega⟩ := (div_mul_cancel₀ z hz0_ne).symm
      rw [hz_eq, hw_exp]
      dsimp only [z_pt]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 1
      have harg_eq : (Complex.arg w : ℝ) = (m : ℝ) * (2 * Real.pi) / ((k - 1 : ℕ) : ℝ) := by
        rw [eq_div_iff hk1_pos.ne']; linarith
      have hm_mod : (m : ℝ) = (j_nat : ℝ) + ((m / ((k - 1 : ℕ) : ℤ) : ℤ) : ℝ) * ((k - 1 : ℕ) : ℝ) := by
        have hpos : (0 : ℤ) < ((k - 1 : ℕ) : ℤ) := by omega
        have h1 : (j_nat : ℤ) = m % ((k - 1 : ℕ) : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg m hpos.ne')
        have h2 := Int.emod_add_mul_ediv m ((k - 1 : ℕ) : ℤ)
        have h3 : (m : ℤ) = (j_nat : ℤ) + (m / ((k - 1 : ℕ) : ℤ)) * ((k - 1 : ℕ) : ℤ) := by linarith
        exact_mod_cast h3
      rw [harg_eq, hm_mod]
      have hsum_exp : ((((j_nat : ℝ) + ↑(m / ↑(k - 1)) * ↑(k - 1)) * (2 * Real.pi) / ↑(k - 1) : ℝ) : ℂ) * Complex.I +
            Complex.I * (((Real.pi + 2 * Real.pi * (0 : ℝ)) / ↑(k - 1) : ℝ) : ℂ) =
          Complex.I * (((Real.pi + 2 * Real.pi * (j_nat : ℝ)) / ↑(k - 1) : ℝ) : ℂ) +
            ((m / ↑(k - 1) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
          Complex.ofReal_natCast, Complex.ofReal_intCast, Complex.ofReal_zero]
        have hk1_c' : ((k - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hk1_pos.ne'
        field_simp [hk1_c']
        ring
      have h1 : Complex.exp ((((j_nat : ℝ) + ↑(m / ↑(k - 1)) * ↑(k - 1)) * (2 * Real.pi) / ↑(k - 1) : ℝ) * Complex.I +
            Complex.I * (((Real.pi + 2 * Real.pi * (0 : ℝ)) / ↑(k - 1) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (((Real.pi + 2 * Real.pi * (j_nat : ℝ)) / ↑(k - 1) : ℝ) : ℂ) +
            ((m / ↑(k - 1) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) :=
        congrArg Complex.exp hsum_exp
      rw [show (Nat.cast (0 : ℕ) : ℝ) = 0 by norm_num]
      refine h1.trans ?_
      rw [Complex.exp_add, show Complex.exp (((m / ↑(k - 1) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 from by
          have := Complex.exp_int_mul_two_pi_mul_I (m / ↑(k - 1))
          convert this using 2, mul_one]
    · rintro ⟨j, rfl⟩
      rw [hz_pow j]
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hk_ne]; ring
  have hge_eq : ∀ y, 3 * s / 4 ≤ ‖y‖ → g a y = ((complexToE2.symm y) ^ k).re := fun y hy ↦ by
    have h1 : 3 / 4 ≤ ‖y‖ / s := by rw [le_div_iff₀ hs]; linarith
    simp [g, saddleBump_eq_zero h1]
  have hle_eq : ∀ y, ‖y‖ ≤ s / 2 → g a y = ((complexToE2.symm y) ^ k + (a : ℂ) * complexToE2.symm y).re := fun y hy ↦ by
    have h1 : ‖y‖ / s ≤ 1 / 2 := by rw [div_le_iff₀ hs]; linarith
    simp [g, saddleBump_eq_one h1]
  have hcrit_iff : ∀ y, ‖y‖ < s → (fderiv ℝ (g a) y = 0 ↔ ∃ j : Fin (k - 1), y = pts j) := by
    intro y hy
    by_cases hlt_in : ‖y‖ < s / 2
    · have hev : g a =ᶠ[𝓝 y] fun w : E2 ↦ ((complexToE2.symm w) ^ k + (a : ℂ) * complexToE2.symm w).re := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt_in)] with w hw
        exact hle_eq w (mem_ball_zero_iff.mp hw).le
      rw [hev.fderiv_eq]
      have hd : HasDerivAt (fun z : ℂ ↦ z ^ k + (a : ℂ) * z)
          ((k : ℂ) * (complexToE2.symm y) ^ (k - 1) + (a : ℂ)) (complexToE2.symm y) := by
        have h1 := hasDerivAt_pow k (complexToE2.symm y)
        have h2 := (hasDerivAt_id (complexToE2.symm y)).const_mul (a : ℂ)
        have h3 := h1.add h2
        have hf : ((fun x : ℂ ↦ x ^ k) + fun y : ℂ ↦ (a : ℂ) * id y) = fun z : ℂ ↦ z ^ k + (a : ℂ) * z := by
          funext z; rfl
        simpa only [hf, mul_one] using h3
      have hfd := (Complex.reCLM.hasFDerivAt.comp (complexToE2.symm y) (hd.hasFDerivAt.restrictScalars ℝ)).comp y complexToE2.symm.hasFDerivAt
      have hfd_eq : fderiv ℝ (fun w : E2 ↦ ((complexToE2.symm w) ^ k + (a : ℂ) * complexToE2.symm w).re) y =
          (Complex.reCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ
            ((k : ℂ) * (complexToE2.symm y) ^ (k - 1) + (a : ℂ))).restrictScalars ℝ)).comp
            complexToE2.symm.toContinuousLinearMap := hfd.fderiv
      rw [hfd_eq]
      let c : ℂ := (k : ℂ) * (complexToE2.symm y) ^ (k - 1) + (a : ℂ)
      have hzero : ((Complex.reCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ)).comp
          complexToE2.symm.toContinuousLinearMap = 0) ↔ c = 0 := by
        constructor
        · intro h0
          have he1 : (1 * c).re = 0 := by
            have := congrArg (fun L : E2 →L[ℝ] ℝ ↦ L (complexToE2 1)) h0
            simpa [c, complexToE2.symm_apply_apply] using this
          have heI : (Complex.I * c).re = 0 := by
            have := congrArg (fun L : E2 →L[ℝ] ℝ ↦ L (complexToE2 Complex.I)) h0
            simpa [c, complexToE2.symm_apply_apply] using this
          exact Complex.ext (by simpa using he1) (by simpa using heI)
        · intro hc0; ext u; simp [hc0]
      rw [hzero, hpow_iff]
      constructor
      · rintro ⟨j, hj⟩; exact ⟨j, by dsimp only [pts]; rw [← hj, complexToE2.apply_symm_apply]⟩
      · rintro ⟨j, rfl⟩; exact ⟨j, complexToE2.symm_apply_apply _⟩
    · by_cases hgt_out : 3 * s / 4 < ‖y‖
      · have hev : g a =ᶠ[𝓝 y] fun w : E2 ↦ ((complexToE2.symm w) ^ k).re := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt_out] with w hw
          exact hge_eq w (le_of_lt hw)
        rw [hev.fderiv_eq, fderiv_re_pow_eq_zero_iff k (by omega) y]
        have hy_ne : complexToE2.symm y ≠ 0 := by
          rw [← norm_pos_iff, complexToE2.symm.norm_map]; linarith
        refine ⟨fun h0 ↦ absurd (eq_zero_of_pow_eq_zero h0) hy_ne, ?_⟩
        rintro ⟨j, rfl⟩; linarith [hpts_norm j, not_lt.mp hlt_in]
      · -- Annulus `s / 2 ≤ ‖y‖ ≤ 3 * s / 4`: perturbation gradient strictly smaller than `c_lo`.
        have hyA : y ∈ A := ⟨mem_closedBall_zero_iff.mpr (not_lt.mp hgt_out),
          by rw [mem_ball_zero_iff]; exact hlt_in⟩
        have hfd_pow := hasFDerivAt_re_pow k y
        have hfd_η : HasFDerivAt η (fderiv ℝ η y) y :=
          (hη_sm.differentiable (by decide) y).hasFDerivAt
        have hfd_g : HasFDerivAt (g a)
            (fderiv ℝ (fun w : E2 ↦ ((complexToE2.symm w) ^ k).re) y + a • fderiv ℝ η y) y := by
          have h := hfd_pow.add (hfd_η.const_mul a)
          have heq : ((fun w : E2 ↦ ((complexToE2.symm w) ^ k).re) + fun w : E2 ↦ a * η w) = g a := by
            funext w; dsimp only [Pi.add_apply, g, η]; ring
          rw [heq, ← hfd_pow.fderiv] at h
          exact h
        have hnorm_pow : c_lo ≤ ‖fderiv ℝ (fun w : E2 ↦ ((complexToE2.symm w) ^ k).re) y‖ := by
          rw [hfd_pow.fderiv]
          let c : ℂ := (k : ℂ) * (complexToE2.symm y) ^ (k - 1)
          have hnorm_c : c_lo ≤ ‖c‖ := by
            simp only [c, norm_mul, Complex.norm_natCast, norm_pow, complexToE2.symm.norm_map]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (not_lt.mp hlt_in) _) (by positivity)
          have hc_ne : c ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc_lo_pos hnorm_c)
          let u : E2 := complexToE2 (starRingEnd ℂ c / ‖c‖)
          have hu_norm : ‖u‖ = 1 := by
            simp [u, complexToE2.norm_map, div_self (norm_pos_iff.mpr hc_ne).ne']
          have heval : ((Complex.reCLM.comp
              ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ)).comp
              complexToE2.symm.toContinuousLinearMap) u = ‖c‖ := by
            have hu_sym : complexToE2.symm u = starRingEnd ℂ c / (‖c‖ : ℂ) :=
              complexToE2.symm_apply_apply _
            change (complexToE2.symm u * c).re = ‖c‖
            rw [hu_sym]
            have : starRingEnd ℂ c / (‖c‖ : ℂ) * c = ((‖c‖ : ℝ) : ℂ) := by
              have hne : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hc_ne).ne'
              rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
              push_cast; field_simp [hne]
            rw [this]; simp
          calc c_lo ≤ ‖c‖ := hnorm_c
            _ = ‖((Complex.reCLM.comp
                ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ)).comp
                complexToE2.symm.toContinuousLinearMap) u‖ := by
                rw [heval, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr hc_ne)]
            _ ≤ ‖(Complex.reCLM.comp
                ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ)).comp
                complexToE2.symm.toContinuousLinearMap‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ u
            _ = ‖(Complex.reCLM.comp
                ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ)).comp
                complexToE2.symm.toContinuousLinearMap‖ := by rw [hu_norm, mul_one]
        have hnorm_η : ‖fderiv ℝ η y‖ ≤ M := le_trans (by simpa using hM₀ y hyA) (le_max_left _ _)
        have hne_zero : fderiv ℝ (g a) y ≠ 0 := by
          intro h0
          rw [hfd_g.fderiv] at h0
          have heq : fderiv ℝ (fun w : E2 ↦ ((complexToE2.symm w) ^ k).re) y = -(a • fderiv ℝ η y) :=
            eq_neg_of_add_eq_zero_left h0
          have hle : ‖fderiv ℝ (fun w : E2 ↦ ((complexToE2.symm w) ^ k).re) y‖ ≤ a * M := by
            rw [heq, norm_neg, norm_smul, Real.norm_of_nonneg ha_pos.le]
            exact mul_le_mul_of_nonneg_left hnorm_η ha_pos.le
          linarith
        refine ⟨fun h0 ↦ absurd h0 hne_zero, ?_⟩
        rintro ⟨j, rfl⟩; linarith [hpts_norm j, not_lt.mp hlt_in]
  have hnd_idx : ∀ j, IsNondegenerateCriticalPoint (g a) (pts j) ∧ morseIndex (g a) (pts j) = 1 := by
    intro j
    have hev : g a =ᶠ[𝓝 (pts j)] fun w : E2 ↦ ((complexToE2.symm w) ^ k + (a : ℂ) * complexToE2.symm w).re := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hpts_norm j))] with w hw
      exact hle_eq w (mem_ball_zero_iff.mp hw).le
    let c_j : ℂ := (k : ℂ) * ((k - 1 : ℕ) : ℂ) * (z_pt j) ^ (k - 2)
    have hcj_ne : c_j ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ?_ ?_) (pow_ne_zero _ ?_)
      · exact Nat.cast_ne_zero.mpr (by omega)
      · exact Nat.cast_ne_zero.mpr (by omega)
      · exact norm_pos_iff.mp (by rw [hz_norm j]; exact hr_a_pos)
    have ⟨hQ_nd, hQ_idx⟩ := nondegenerate_and_sigNeg_re_mul_sq hcj_ne
    have hQ_eq : hessianQuadraticForm (fun w : E2 ↦ ((complexToE2.symm w) ^ k + (a : ℂ) * complexToE2.symm w).re) (pts j) =
        LinearMap.BilinMap.toQuadraticMap
          (LinearMap.mk₂ ℝ (fun v w : E2 ↦ (c_j * complexToE2.symm v * complexToE2.symm w).re)
            (fun v₁ v₂ w ↦ by simp [map_add, add_mul]; ring)
            (fun r v w ↦ by simp [map_smul, Complex.real_smul]; ring)
            (fun v w₁ w₂ ↦ by simp [map_add, mul_add])
            (fun r v w ↦ by simp [map_smul, Complex.real_smul]; ring)) := by
      ext v
      rw [hessian_re_poly k hk a (pts j) v]
      change _ = (c_j * complexToE2.symm v * complexToE2.symm v).re
      simp only [pts, c_j, complexToE2.symm_apply_apply]
      congr 1; ring
    have hsm_p : ContDiffAt ℝ 2 (fun w : E2 ↦ ((complexToE2.symm w) ^ k + (a : ℂ) * complexToE2.symm w).re) (pts j) :=
      (Complex.reCLM.contDiff.comp ((complexToE2.symm.contDiff.pow k).add
        (contDiff_const.mul complexToE2.symm.contDiff))).contDiffAt
    have hcrit_p : fderiv ℝ (fun w : E2 ↦ ((complexToE2.symm w) ^ k + (a : ℂ) * complexToE2.symm w).re) (pts j) = 0 := by
      rw [← hev.fderiv_eq]
      exact (hcrit_iff (pts j) (by linarith [hpts_norm j])).mpr ⟨j, rfl⟩
    have hnd_p : IsNondegenerateCriticalPoint (fun w : E2 ↦ ((complexToE2.symm w) ^ k + (a : ℂ) * complexToE2.symm w).re) (pts j) :=
      isNondegenerateCriticalPoint_iff_hessianQuadraticForm_nondegenerate.mpr ⟨hsm_p, hcrit_p, by
        rw [hQ_eq]; exact hQ_nd⟩
    have hidx_p : morseIndex (fun w : E2 ↦ ((complexToE2.symm w) ^ k + (a : ℂ) * complexToE2.symm w).re) (pts j) = 1 := by
      rw [morseIndex_def, hQ_eq, hQ_idx]
    exact ⟨hnd_p.congr_of_eventuallyEq hev.symm, (morseIndex_congr_of_eventuallyEq hev).trans hidx_p⟩
  exact ⟨a, pts, ha_pos, hpts_inj, hpts_norm, hge_eq, hcrit_iff, hnd_idx⟩

/-- Helper: `mvfderiv I2 f x = 0` iff `fderiv ℝ (f ∘ ζ.symm) (ζ x) = 0` in any `PartialDiffeomorph`
chart `ζ` around `x`. -/
private theorem mvfderiv_eq_zero_iff_fderiv_comp_symm
    {f : DoubleE2 C → ℝ} (ζ : PartialDiffeomorph I2 I2 (DoubleE2 C) E2 ∞)
    {x : DoubleE2 C} (hx : x ∈ ζ.source) :
    mvfderiv I2 f x = 0 ↔ fderiv ℝ (f ∘ ζ.symm) (ζ x) = 0 := by
  have hζ_mem := partialDiffeomorph_mem_maximalAtlas ζ
  exact mvfderiv_eq_zero_iff_fderiv_comp_extend_symm_eq_zero
    (IsManifold.maximalAtlas_subset_of_le (by decide) hζ_mem) hx

/-- Helper: adding a constant preserves `IsNondegenerateCriticalPoint`. -/
private theorem isNondegenerateCriticalPoint_const_add {g : E2 → ℝ} {y : E2} (c : ℝ)
    (h : IsNondegenerateCriticalPoint g y) :
    IsNondegenerateCriticalPoint (fun w : E2 ↦ c + g w) y := by
  rw [isNondegenerateCriticalPoint_iff_hessianQuadraticForm_nondegenerate] at h ⊢
  have hf : fderiv ℝ (fun w : E2 ↦ c + g w) = fderiv ℝ g := funext fun w ↦ fderiv_const_add c
  refine ⟨contDiffAt_const.add h.1, by rw [hf]; exact h.2.1, ?_⟩
  have hq : hessianQuadraticForm (fun w : E2 ↦ c + g w) y = hessianQuadraticForm g y := by
    ext v; rw [hessianQuadraticForm_apply, hessianQuadraticForm_apply, hf]
  rw [hq]; exact h.2.2

/-- Helper: `isManifoldNondegenerateCriticalPoint_symm_of_mem_maximalAtlas` specialized to a
`PartialDiffeomorph I2 I2 (DoubleE2 C) E2 ∞`. -/
private theorem isManifoldNondegenerateCriticalPoint_symm_of_pd
    {f : DoubleE2 C → ℝ} (ζ : PartialDiffeomorph I2 I2 (DoubleE2 C) E2 ∞)
    {y : E2} (hy : y ∈ ζ.target)
    (h : IsNondegenerateCriticalPoint (f ∘ ζ.symm) y) :
    IsManifoldNondegenerateCriticalPoint I2 f (ζ.symm y) :=
  isManifoldNondegenerateCriticalPoint_symm_of_mem_maximalAtlas
    (e := ζ.toOpenPartialHomeomorph)
    (IsManifold.maximalAtlas_subset_of_le (by decide) (partialDiffeomorph_mem_maximalAtlas ζ))
    (by simpa [OpenPartialHomeomorph.extend] using hy) h

/-- Helper: `manifoldMorseIndex_symm_eq_morseIndex_of_mem_maximalAtlas` specialized to a
`PartialDiffeomorph I2 I2 (DoubleE2 C) E2 ∞`. -/
private theorem manifoldMorseIndex_symm_of_pd
    {f : DoubleE2 C → ℝ} (ζ : PartialDiffeomorph I2 I2 (DoubleE2 C) E2 ∞)
    {y : E2} (hy : y ∈ ζ.target)
    (h : IsNondegenerateCriticalPoint (f ∘ ζ.symm) y) :
    manifoldMorseIndex I2 f (ζ.symm y) = morseIndex (f ∘ ζ.symm) y :=
  manifoldMorseIndex_symm_eq_morseIndex_of_mem_maximalAtlas
    (e := ζ.toOpenPartialHomeomorph)
    (IsManifold.maximalAtlas_subset_of_le (by decide) (partialDiffeomorph_mem_maximalAtlas ζ))
    (by simpa [OpenPartialHomeomorph.extend] using hy) h

section
set_option maxHeartbeats 1200000

/-- **Zero critical points off the poles**: `greenFn S` has nonvanishing Riemannian gradient
everywhere on `W₀ := {S.xPos, S.xNeg}ᶜ`. -/
theorem greenFn_mgradient_ne_zero [ConnectedSpace (DoubleE2 C)]
    [FiniteCWType ↥C.SigmaBar] (hSigma_euler : eulerChar ↥C.SigmaBar = 1)
    {x : DoubleE2 C} (hxPos : x ≠ S.xPos) (hxNeg : x ≠ S.xNeg) :
    let := doubleRiemannianBundle S
    TauCeti.Manifold.mgradient I2 (greenFn S) x ≠ 0 := by
  classical
  let := doubleRiemannianBundle S
  have := isContinuousRiemannianBundle_double S
  let W₀ : Set (DoubleE2 C) := {S.xPos, S.xNeg}ᶜ
  have hxW₀ : x ∈ W₀ := fun h ↦ by rcases h with rfl | rfl <;> contradiction
  let Crit : Set (DoubleE2 C) := {p ∈ W₀ | mvfderiv I2 (greenFn S) p = 0}
  -- Step 1: obtain pole normal chart `ζ_pos` around `S.xPos` and `ζ_neg` around `S.xNeg`.
  obtain ⟨ζ_pos, δ₀, hδ₀_pos, hxp_src, hxp_c, hxp_sub, hδ₀_tgt, hxp_green, _⟩ :=
    exists_pole_normal_chart S
  let ζ_neg_pe : PartialEquiv (DoubleE2 C) E2 :=
    { toFun := fun q ↦ ζ_pos (DoubleE2.swap q)
      invFun := fun y ↦ DoubleE2.swap (ζ_pos.symm y)
      source := DoubleE2.swap ⁻¹' ζ_pos.source
      target := ζ_pos.target
      map_source' := fun _ hq ↦ ζ_pos.map_source hq
      map_target' := fun y hy ↦ by
        show DoubleE2.swap (DoubleE2.swap (ζ_pos.symm y)) ∈ ζ_pos.source
        rw [DoubleE2.swap_involutive]; exact ζ_pos.map_target hy
      left_inv' := fun q hq ↦ by
        show DoubleE2.swap (ζ_pos.symm (ζ_pos (DoubleE2.swap q))) = q
        have hl : ζ_pos.symm (ζ_pos (DoubleE2.swap q)) = DoubleE2.swap q := ζ_pos.left_inv hq
        rw [hl, DoubleE2.swap_involutive]
      right_inv' := fun y hy ↦ by
        show ζ_pos (DoubleE2.swap (DoubleE2.swap (ζ_pos.symm y))) = y
        have hr : ζ_pos (ζ_pos.symm y) = y := ζ_pos.right_inv hy
        rw [DoubleE2.swap_involutive, hr] }
  let ζ_neg : PartialDiffeomorph I2 I2 (DoubleE2 C) E2 ∞ :=
    { toPartialEquiv := ζ_neg_pe
      open_source := ζ_pos.open_source.preimage DoubleE2.swap.continuous
      open_target := ζ_pos.open_target
      contMDiffOn_toFun := ζ_pos.contMDiffOn_toFun.comp DoubleE2.swap.contMDiff.contMDiffOn (fun _ h ↦ h)
      contMDiffOn_invFun := fun y hy ↦
        (DoubleE2.swap.contMDiff (ζ_pos.symm y)).comp_contMDiffWithinAt y (ζ_pos.contMDiffOn_invFun y hy) }
  have hxn_src : S.xNeg ∈ ζ_neg.source := by
    show DoubleE2.swap S.xNeg ∈ ζ_pos.source
    rw [← S.hx_swap, DoubleE2.swap_involutive]; exact hxp_src
  have hxn_c : ζ_neg S.xNeg = 0 := by
    show ζ_pos (DoubleE2.swap S.xNeg) = 0
    rw [← S.hx_swap, DoubleE2.swap_involutive]; exact hxp_c
  have hxn_green : ∀ y ∈ ζ_neg.target, y ≠ 0 → greenFn S (ζ_neg.symm y) = -Real.log ‖y‖ := by
    intro y hy hne
    show greenFn S (DoubleE2.swap (ζ_pos.symm y)) = -Real.log ‖y‖
    rw [greenFn_swap S, hxp_green y hy hne]
  have hBpos_disj_neg : Disjoint (ζ_pos.symm '' closedBall (0 : E2) δ₀) (ζ_neg.symm '' closedBall (0 : E2) δ₀) := by
    rw [Set.disjoint_left]
    rintro q ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, h2⟩
    have hV1 : ζ_pos.symm y₁ ∈ S.VPos := by
      have hm : ζ_pos.symm y₁ ∈ ζ_pos.source := ζ_pos.map_target (hδ₀_tgt hy₁)
      obtain ⟨z, hz, heq⟩ := hxp_sub hm
      exact heq ▸ S.hzPos_source ▸ S.zPos.map_target (S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hz)
    have hV2 : ζ_pos.symm y₂ ∈ S.VPos := by
      have hm : ζ_pos.symm y₂ ∈ ζ_pos.source := ζ_pos.map_target (hδ₀_tgt hy₂)
      obtain ⟨z, hz, heq⟩ := hxp_sub hm
      exact heq ▸ S.hzPos_source ▸ S.zPos.map_target (S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hz)
    exact S.hV_disjoint.le_bot ⟨hV1, ⟨ζ_pos.symm y₂, hV2, h2⟩⟩
  -- Step 2: `Crit` is finite (closed discrete subset of compact complement of pole balls).
  have hCrit_disj_poles : ∀ q ∈ Crit,
      q ∉ ζ_pos.symm '' ball (0 : E2) δ₀ ∧ q ∉ ζ_neg.symm '' ball (0 : E2) δ₀ := by
    intro q ⟨hqW, hq0⟩
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hyt : y ∈ ζ_pos.target := hδ₀_tgt (ball_subset_closedBall hy)
      have hne : y ≠ 0 := fun h0 ↦ hqW (Or.inl (by
        rw [h0, ← hxp_c]; exact ζ_pos.left_inv hxp_src))
      have hqs : ζ_pos.symm y ∈ ζ_pos.source := ζ_pos.map_target hyt
      have hfd0 := (mvfderiv_eq_zero_iff_fderiv_comp_symm ζ_pos hqs).mp hq0
      have hr : ζ_pos (ζ_pos.symm y) = y := ζ_pos.right_inv hyt
      rw [hr] at hfd0
      have hev : (greenFn S ∘ ζ_pos.symm) =ᶠ[𝓝 y] fun w : E2 ↦ Real.log ‖w‖ := by
        filter_upwards [(ζ_pos.open_target.inter isOpen_compl_singleton).mem_nhds ⟨hyt, hne⟩] with w ⟨hwt, hw0⟩
        exact hxp_green w hwt hw0
      rw [hev.fderiv_eq] at hfd0
      have hlog : HasFDerivAt (fun w : E2 ↦ Real.log ‖w‖) ((‖y‖ ^ 2)⁻¹ • innerSL ℝ y) y := by
        have h1 := ((Real.hasDerivAt_log (sq_pos_of_pos (norm_pos_iff.mpr hne)).ne').const_mul (1 / 2 : ℝ)).comp_hasFDerivAt y (hasFDerivAt_norm_sq_e2 y)
        have h2 : HasFDerivAt (fun w : E2 ↦ Real.log ‖w‖) _ y :=
          h1.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
            change Real.log ‖w‖ = (1 / 2 : ℝ) * Real.log (‖w‖ ^ 2)
            rw [Real.log_pow]; ring)
        refine h2.congr_fderiv ?_; ext u; simp; ring
      rw [hlog.fderiv] at hfd0
      have heval := congrArg (fun L : E2 →L[ℝ] ℝ ↦ L y) hfd0
      simp only [smul_apply, zero_apply,
        innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul] at heval
      have : (‖y‖ ^ 2)⁻¹ * ‖y‖ ^ 2 = 1 := inv_mul_cancel₀ (sq_pos_of_pos (norm_pos_iff.mpr hne)).ne'
      linarith
    · rintro ⟨y, hy, rfl⟩
      have hyt : y ∈ ζ_neg.target := hδ₀_tgt (ball_subset_closedBall hy)
      have hne : y ≠ 0 := fun h0 ↦ hqW (Or.inr (by
        rw [h0, ← hxn_c]; exact ζ_neg.left_inv hxn_src))
      have hqs : ζ_neg.symm y ∈ ζ_neg.source := ζ_neg.map_target hyt
      have hfd0 := (mvfderiv_eq_zero_iff_fderiv_comp_symm ζ_neg hqs).mp hq0
      have hr : ζ_neg (ζ_neg.symm y) = y := ζ_neg.right_inv hyt
      rw [hr] at hfd0
      have hev : (greenFn S ∘ ζ_neg.symm) =ᶠ[𝓝 y] fun w : E2 ↦ -Real.log ‖w‖ := by
        filter_upwards [(ζ_neg.open_target.inter isOpen_compl_singleton).mem_nhds ⟨hyt, hne⟩] with w ⟨hwt, hw0⟩
        exact hxn_green w hwt hw0
      rw [hev.fderiv_eq] at hfd0
      have hlog : HasFDerivAt (fun w : E2 ↦ -Real.log ‖w‖) (-((‖y‖ ^ 2)⁻¹ • innerSL ℝ y)) y := by
        have h1 := (((Real.hasDerivAt_log (sq_pos_of_pos (norm_pos_iff.mpr hne)).ne').const_mul (1 / 2 : ℝ)).comp_hasFDerivAt y (hasFDerivAt_norm_sq_e2 y)).neg
        have h2 : HasFDerivAt (fun w : E2 ↦ -Real.log ‖w‖) _ y :=
          h1.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
            change -Real.log ‖w‖ = -((1 / 2 : ℝ) * Real.log (‖w‖ ^ 2))
            rw [Real.log_pow]; ring)
        refine h2.congr_fderiv ?_; ext u; simp; ring
      rw [hlog.fderiv] at hfd0
      have heval := congrArg (fun L : E2 →L[ℝ] ℝ ↦ L y) hfd0
      simp only [neg_apply, smul_apply, zero_apply,
        innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul] at heval
      have : (‖y‖ ^ 2)⁻¹ * ‖y‖ ^ 2 = 1 := inv_mul_cancel₀ (sq_pos_of_pos (norm_pos_iff.mpr hne)).ne'
      linarith
  have hCrit_open_iso : ∀ p ∈ W₀, ∃ U : Set (DoubleE2 C), IsOpen U ∧ p ∈ U ∧ U ⊆ W₀ ∧
      ∀ q ∈ U, q ∈ Crit → q = p := by
    intro p hpW
    obtain ⟨ζ, k, s, hk, hs, hps, hpc, hζ_sub, hs_tgt, hform, _⟩ := exists_local_holomorphic_normal_form S hpW
    refine ⟨ζ.source, ζ.open_source, hps, hζ_sub, fun q hqs ⟨hqW, hq0⟩ ↦ ?_⟩
    have hfd0 := (mvfderiv_eq_zero_iff_fderiv_comp_symm ζ hqs).mp hq0
    have hev : (greenFn S ∘ ζ.symm) =ᶠ[𝓝 (ζ q)] fun w : E2 ↦ greenFn S p + ((complexToE2.symm w) ^ k).re := by
      filter_upwards [ζ.open_target.mem_nhds (ζ.map_source hqs)] with w hw
      exact hform w hw
    rw [hev.fderiv_eq, fderiv_const_add, fderiv_re_pow_eq_zero_iff k hk (ζ q)] at hfd0
    by_cases hk1 : k = 1
    · subst hk1; simp at hfd0
    · have hz0 : complexToE2.symm (ζ q) = 0 := eq_zero_of_pow_eq_zero hfd0
      have hzq0 : ζ q = 0 := complexToE2.symm.injective (hz0.trans (map_zero _).symm)
      have hl : ζ.symm (ζ q) = q := ζ.left_inv hqs
      have hlp : ζ.symm (ζ p) = p := ζ.left_inv hps
      rw [← hl, hzq0, ← hpc, hlp]
  have hCrit_fin : Crit.Finite := by
    let Upos : Set (DoubleE2 C) := ζ_pos.symm '' ball (0 : E2) δ₀
    let Uneg : Set (DoubleE2 C) := ζ_neg.symm '' ball (0 : E2) δ₀
    have hopen_ball_img : ∀ (ζ : PartialDiffeomorph I2 I2 (DoubleE2 C) E2 ∞),
        ball (0 : E2) δ₀ ⊆ ζ.target → IsOpen (ζ.symm '' ball (0 : E2) δ₀) := fun ζ hsub ↦ by
      have heq : ζ.symm '' ball (0 : E2) δ₀ = ζ.source ∩ ζ ⁻¹' ball (0 : E2) δ₀ := by
        ext q; constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨ζ.map_target (hsub hy), by
            show ζ (ζ.symm y) ∈ ball 0 δ₀
            have hr : ζ (ζ.symm y) = y := ζ.right_inv (hsub hy)
            rwa [hr]⟩
        · rintro ⟨hqs, hqb⟩; exact ⟨ζ q, hqb, ζ.left_inv hqs⟩
      rw [heq]; exact ζ.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage ζ.open_source isOpen_ball
    let K : Set (DoubleE2 C) := (Upos ∪ Uneg)ᶜ
    have hK_comp : IsCompact K :=
      ((hopen_ball_img ζ_pos (ball_subset_closedBall.trans hδ₀_tgt)).union
        (hopen_ball_img ζ_neg (ball_subset_closedBall.trans hδ₀_tgt))).isClosed_compl.isCompact
    have hCrit_sub_K : Crit ⊆ K := fun q hq hU ↦ by
      rcases hU with h1 | h2
      · exact (hCrit_disj_poles q hq).1 h1
      · exact (hCrit_disj_poles q hq).2 h2
    choose U hU_open hp_U _ hU_iso using fun p : ↥K ↦ hCrit_open_iso p.val (by
      intro hp'
      rcases hp' with h1 | h2
      · exact p.property (Or.inl ⟨0, mem_ball_self hδ₀_pos, by rw [h1, ← hxp_c]; exact ζ_pos.left_inv hxp_src⟩)
      · exact p.property (Or.inr ⟨0, mem_ball_self hδ₀_pos, by rw [h2, ← hxn_c]; exact ζ_neg.left_inv hxn_src⟩))
    obtain ⟨t, ht⟩ := hK_comp.elim_finite_subcover U hU_open (fun q hq ↦ mem_iUnion.mpr ⟨⟨q, hq⟩, hp_U ⟨q, hq⟩⟩)
    refine (t.finite_toSet.image Subtype.val).subset fun q hq ↦ ?_
    obtain ⟨i, hit, hqi⟩ := mem_iUnion₂.mp (ht (hCrit_sub_K hq))
    exact ⟨i, hit, (hU_iso i q hqi hq).symm⟩
  -- Step 3: choose pairwise disjoint normal-form balls around the finitely many points of `Crit`.
  let critFin : Finset (DoubleE2 C) := hCrit_fin.toFinset
  have hmem_critFin : ∀ q, q ∈ critFin ↔ q ∈ Crit := fun q ↦ hCrit_fin.mem_toFinset
  choose ζ_c k_c s₀_c hk_c hs₀_c hp_src_c hp_c_c hζ_sub_c hs₀_tgt_c hform_c _ using
    fun p : ↥critFin ↦ exists_local_holomorphic_normal_form S (hmem_critFin p.val |>.mp p.property).1
  have hB_open_img : ∀ (ζ : PartialDiffeomorph I2 I2 (DoubleE2 C) E2 ∞) {r : ℝ},
      0 < r → ball (0 : E2) r ⊆ ζ.target → IsOpen (ζ.symm '' ball (0 : E2) r) := fun ζ {r} _ hsub ↦ by
    have heq : ζ.symm '' ball (0 : E2) r = ζ.source ∩ ζ ⁻¹' ball (0 : E2) r := by
      ext q; constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨ζ.map_target (hsub hy), by
          show ζ (ζ.symm y) ∈ ball 0 r
          have hr : ζ (ζ.symm y) = y := ζ.right_inv (hsub hy)
          rwa [hr]⟩
      · rintro ⟨hqs, hqb⟩; exact ⟨ζ q, hqb, ζ.left_inv hqs⟩
    rw [heq]; exact ζ.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage ζ.open_source isOpen_ball
  -- Shrink `δ` so pole closed balls miss `critFin`, and shrink `s_c` so all closed balls are pairwise disjoint.
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧
      (∀ p : ↥critFin, p.val ∉ ζ_pos.symm '' closedBall (0 : E2) δ) ∧
      (∀ p : ↥critFin, p.val ∉ ζ_neg.symm '' closedBall (0 : E2) δ) := by
    have hper : ∀ p : ↥critFin, ∃ r : ℝ, 0 < r ∧
        p.val ∉ ζ_pos.symm '' closedBall (0 : E2) r ∧ p.val ∉ ζ_neg.symm '' closedBall (0 : E2) r := by
      intro p
      have h1 : ∃ r₁ : ℝ, 0 < r₁ ∧ p.val ∉ ζ_pos.symm '' closedBall (0 : E2) r₁ := by
        by_cases hmem : p.val ∈ ζ_pos.source
        · have hne : ζ_pos p.val ≠ 0 := fun h0 ↦
            (hmem_critFin p.val).mp p.property |>.1 (Or.inl (by
              have hl : ζ_pos.symm (ζ_pos p.val) = p.val := ζ_pos.left_inv hmem
              have hlp : ζ_pos.symm (ζ_pos S.xPos) = S.xPos := ζ_pos.left_inv hxp_src
              rw [← hl, h0, ← hxp_c, hlp]))
          refine ⟨min (‖ζ_pos p.val‖ / 2) δ₀, lt_min (by positivity) hδ₀_pos, ?_⟩
          rintro ⟨y, hy, heq⟩
          have hyt : y ∈ ζ_pos.target := hδ₀_tgt (closedBall_subset_closedBall (min_le_right _ _) hy)
          have hr : ζ_pos (ζ_pos.symm y) = y := ζ_pos.right_inv hyt
          have : ‖y‖ = ‖ζ_pos p.val‖ := by rw [← hr, heq]
          have hle : ‖y‖ ≤ ‖ζ_pos p.val‖ / 2 :=
            le_trans (mem_closedBall_zero_iff.mp hy) (min_le_left _ _)
          linarith [norm_pos_iff.mpr hne]
        · exact ⟨δ₀, hδ₀_pos, fun ⟨y, hy, heq⟩ ↦ hmem (heq ▸ ζ_pos.map_target (hδ₀_tgt hy))⟩
      have h2 : ∃ r₂ : ℝ, 0 < r₂ ∧ p.val ∉ ζ_neg.symm '' closedBall (0 : E2) r₂ := by
        by_cases hmem : p.val ∈ ζ_neg.source
        · have hne : ζ_neg p.val ≠ 0 := fun h0 ↦
            (hmem_critFin p.val).mp p.property |>.1 (Or.inr (by
              have hl : ζ_neg.symm (ζ_neg p.val) = p.val := ζ_neg.left_inv hmem
              have hlp : ζ_neg.symm (ζ_neg S.xNeg) = S.xNeg := ζ_neg.left_inv hxn_src
              change p.val = S.xNeg
              rw [← hl, h0, ← hxn_c, hlp]))
          refine ⟨min (‖ζ_neg p.val‖ / 2) δ₀, lt_min (by positivity) hδ₀_pos, ?_⟩
          rintro ⟨y, hy, heq⟩
          have hyt : y ∈ ζ_neg.target := hδ₀_tgt (closedBall_subset_closedBall (min_le_right _ _) hy)
          have hr : ζ_neg (ζ_neg.symm y) = y := ζ_neg.right_inv hyt
          have : ‖y‖ = ‖ζ_neg p.val‖ := by rw [← hr, heq]
          have hle : ‖y‖ ≤ ‖ζ_neg p.val‖ / 2 :=
            le_trans (mem_closedBall_zero_iff.mp hy) (min_le_left _ _)
          linarith [norm_pos_iff.mpr hne]
        · exact ⟨δ₀, hδ₀_pos, fun ⟨y, hy, heq⟩ ↦ hmem (heq ▸ ζ_neg.map_target (hδ₀_tgt hy))⟩
      obtain ⟨r₁, hr₁, hp1⟩ := h1
      obtain ⟨r₂, hr₂, hp2⟩ := h2
      exact ⟨min r₁ r₂, lt_min hr₁ hr₂,
        fun ⟨y, hy, h⟩ ↦ hp1 ⟨y, closedBall_subset_closedBall (min_le_left _ _) hy, h⟩,
        fun ⟨y, hy, h⟩ ↦ hp2 ⟨y, closedBall_subset_closedBall (min_le_right _ _) hy, h⟩⟩
    choose r hr_pos hr1 hr2 using hper
    by_cases hne : critFin.Nonempty
    · let S_r : Finset ℝ := Finset.univ.image (fun p : ↥critFin ↦ r p)
      have hSr : S_r.Nonempty := ⟨r ⟨hne.choose, hne.choose_spec⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      let δ := min δ₀ (S_r.min' hSr)
      have hδ_pos : 0 < δ := lt_min hδ₀_pos (by
        obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (Finset.min'_mem S_r hSr)
        rw [← hp]; exact hr_pos p)
      refine ⟨δ, hδ_pos, min_le_left _ _, ?_, ?_⟩
      · intro p ⟨y, hy, h⟩
        have hle : δ ≤ r p := le_trans (min_le_right _ _) (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ p)))
        exact hr1 p ⟨y, closedBall_subset_closedBall hle hy, h⟩
      · intro p ⟨y, hy, h⟩
        have hle : δ ≤ r p := le_trans (min_le_right _ _) (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ p)))
        exact hr2 p ⟨y, closedBall_subset_closedBall hle hy, h⟩
    · refine ⟨δ₀, hδ₀_pos, le_rfl, fun p ↦ absurd ⟨p.val, p.property⟩ hne, fun p ↦ absurd ⟨p.val, p.property⟩ hne⟩
  obtain ⟨δ, hδ_pos, hδ_le, hδ_miss_pos, hδ_miss_neg⟩ := hδ_ex
  have hδ_tgt : closedBall (0 : E2) δ ⊆ ζ_pos.target :=
    (closedBall_subset_closedBall hδ_le).trans hδ₀_tgt
  have hδ_tgt_neg : closedBall (0 : E2) δ ⊆ ζ_neg.target := hδ_tgt
  let Bpos : Set (DoubleE2 C) := ζ_pos.symm '' closedBall (0 : E2) δ
  let Bneg : Set (DoubleE2 C) := ζ_neg.symm '' closedBall (0 : E2) δ
  have hBpos_cl : IsClosed Bpos :=
    ((isCompact_closedBall (0 : E2) δ).image_of_continuousOn
      (ζ_pos.contMDiffOn_invFun.continuousOn.mono hδ_tgt)).isClosed
  have hBneg_cl : IsClosed Bneg :=
    ((isCompact_closedBall (0 : E2) δ).image_of_continuousOn
      (ζ_neg.contMDiffOn_invFun.continuousOn.mono hδ_tgt_neg)).isClosed
  -- Shrink `s_c p` so each closed ball `Bc p` misses `Bpos ∪ Bneg` and all other `B_c p'`.
  have hs_ex : ∃ s_c : ↥critFin → ℝ, (∀ p, 0 < s_c p ∧ s_c p ≤ s₀_c p) ∧
      (∀ p, Disjoint ((ζ_c p).symm '' closedBall (0 : E2) (s_c p)) (Bpos ∪ Bneg)) ∧
      Pairwise fun p₁ p₂ ↦ Disjoint ((ζ_c p₁).symm '' closedBall (0 : E2) (s_c p₁))
        ((ζ_c p₂).symm '' closedBall (0 : E2) (s_c p₂)) := by
    have hex_pair_disj : ∀ (t : Finset ↥critFin), ∃ W : ↥critFin → Set (DoubleE2 C),
        (∀ p ∈ t, IsOpen (W p) ∧ p.val ∈ W p ∧ Disjoint (W p) (Bpos ∪ Bneg)) ∧
        ∀ p₁ ∈ t, ∀ p₂ ∈ t, p₁ ≠ p₂ → Disjoint (W p₁) (W p₂) := by
      intro t
      induction t using Finset.induction_on with
      | empty => exact ⟨fun _ ↦ ∅, fun _ h ↦ absurd h (Finset.notMem_empty _), fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
      | @insert a t ha ih =>
        obtain ⟨W₀, hW₀, hdisj₀⟩ := ih
        let rest : Set (DoubleE2 C) := Bpos ∪ Bneg ∪ (Subtype.val '' (t : Set ↥critFin))
        have hrest_cl : IsClosed rest :=
          (hBpos_cl.union hBneg_cl).union (t.finite_toSet.image Subtype.val).isClosed
        have ha_nrest : a.val ∉ rest := fun h ↦ by
          rcases h with (h1 | h2) | ⟨p', hp', heq⟩
          · exact hδ_miss_pos a h1
          · exact hδ_miss_neg a h2
          · exact ha ((Subtype.ext heq) ▸ hp')
        obtain ⟨Ua, Urest, hUa, hUrest, haU, hrestU, hdisjU⟩ :=
          normal_separation isClosed_singleton hrest_cl (Set.disjoint_singleton_left.mpr ha_nrest)
        let W : ↥critFin → Set (DoubleE2 C) := fun p ↦ if p = a then Ua else W₀ p ∩ Urest
        refine ⟨W, fun p hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ hne ↦ ?_⟩
        · rcases Finset.mem_insert.mp hp with rfl | hpt
          · simp only [W, ite_eq_left rfl]
            exact ⟨hUa, haU rfl, hdisjU.mono_right (subset_union_left.trans hrestU)⟩
          · have hne : p ≠ a := fun h ↦ ha (h ▸ hpt)
            simp only [W, ite_eq_right hne]
            exact ⟨(hW₀ p hpt).1.inter hUrest,
              ⟨(hW₀ p hpt).2.1, hrestU (Or.inr ⟨p, hpt, rfl⟩)⟩,
              (hW₀ p hpt).2.2.mono_left inter_subset_left⟩
        · rcases Finset.mem_insert.mp hp₁ with rfl | hp₁t <;> rcases Finset.mem_insert.mp hp₂ with rfl | hp₂t
          · exact absurd rfl hne
          · have hne2 : p₂ ≠ p₁ := hne.symm
            simp only [W, ite_eq_left rfl, ite_eq_right hne2]
            exact hdisjU.mono_right inter_subset_right
          · simp only [W, ite_eq_right hne, ite_eq_left rfl]
            exact hdisjU.symm.mono_left inter_subset_right
          · have hne1 : p₁ ≠ a := fun h ↦ ha (h ▸ hp₁t)
            have hne2 : p₂ ≠ a := fun h ↦ ha (h ▸ hp₂t)
            simp only [W, ite_eq_right hne1, ite_eq_right hne2]
            exact (hdisj₀ p₁ hp₁t p₂ hp₂t hne).mono inter_subset_left inter_subset_left
    obtain ⟨W, hW_prop, hW_disj⟩ := hex_pair_disj Finset.univ
    have hball_W : ∀ p : ↥critFin, ∃ r : ℝ, 0 < r ∧ r ≤ s₀_c p ∧
        (ζ_c p).symm '' closedBall (0 : E2) r ⊆ W p := fun p ↦ by
      have hcont : ContinuousAt (ζ_c p).symm 0 :=
        (ζ_c p).contMDiffOn_invFun.continuousOn.continuousAt
          ((ζ_c p).open_target.mem_nhds (hs₀_tgt_c p (mem_closedBall_self (hs₀_c p).le)))
      have hp_eq : (ζ_c p).symm 0 = p.val := by
        rw [← hp_c_c p]; exact (ζ_c p).left_inv (hp_src_c p)
      obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.eventually_nhds_iff.mp
        (hcont.eventually ((hW_prop p (Finset.mem_univ p)).1.mem_nhds (hp_eq ▸ (hW_prop p (Finset.mem_univ p)).2.1)))
      refine ⟨min (r₀ / 2) (s₀_c p), lt_min (by linarith) (hs₀_c p), min_le_right _ _, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact hr₀_sub (by
        rw [dist_zero_right]
        exact lt_of_le_of_lt (le_trans (mem_closedBall_zero_iff.mp hy) (min_le_left _ _)) (by linarith))
    choose s_c hs_pos hs_le hs_sub using hball_W
    refine ⟨s_c, fun p ↦ ⟨hs_pos p, hs_le p⟩,
      fun p ↦ (hW_prop p (Finset.mem_univ p)).2.2.mono_left (hs_sub p),
      fun p₁ p₂ hne ↦ (hW_disj p₁ (Finset.mem_univ p₁) p₂ (Finset.mem_univ p₂) hne).mono (hs_sub p₁) (hs_sub p₂)⟩
  obtain ⟨s_c, hs_bd, hs_disj_poles, hs_pair⟩ := hs_ex
  have hk_ge2 : ∀ p : ↥critFin, 2 ≤ k_c p := fun p ↦ by
    have hk1 := hk_c p
    by_contra hlt
    have hk_eq : k_c p = 1 := by omega
    have hq0 := ((hmem_critFin p.val).mp p.property).2
    have hfd0 := (mvfderiv_eq_zero_iff_fderiv_comp_symm (ζ_c p) (hp_src_c p)).mp hq0
    have hev : (greenFn S ∘ (ζ_c p).symm) =ᶠ[𝓝 (ζ_c p p.val)]
        fun w : E2 ↦ greenFn S p.val + ((complexToE2.symm w) ^ k_c p).re := by
      filter_upwards [(ζ_c p).open_target.mem_nhds ((ζ_c p).map_source (hp_src_c p))] with w hw
      exact hform_c p w hw
    rw [hev.fderiv_eq, fderiv_const_add, fderiv_re_pow_eq_zero_iff (k_c p) hk1 (ζ_c p p.val), hk_eq] at hfd0
    simp at hfd0
  -- Step 4: choose saddle perturbation parameters `(a_c p, pts_c p)` for every `p ∈ critFin`.
  choose a_c pts_c ha_pos hpts_inj hpts_norm hge_eq hcrit_loc hnd_loc using
    fun p : ↥critFin ↦ exists_saddlePerturb_param (k_c p) (hk_ge2 p) (hs_bd p).1
  let B_c : ↥critFin → Set (DoubleE2 C) := fun p ↦ (ζ_c p).symm '' closedBall (0 : E2) (s_c p)
  have hB_c_cl : ∀ p, IsClosed (B_c p) := fun p ↦
    ((isCompact_closedBall (0 : E2) (s_c p)).image_of_continuousOn
      ((ζ_c p).contMDiffOn_invFun.continuousOn.mono
        ((closedBall_subset_closedBall (hs_bd p).2).trans (hs₀_tgt_c p)))).isClosed
  -- Step 5: assemble the global smooth Morse function `f : DoubleE2 C → ℝ`.
  let f : DoubleE2 C → ℝ := fun q ↦
    if h1 : q ∈ Bpos then poleCap δ (‖ζ_pos q‖ ^ 2)
    else if h2 : q ∈ Bneg then -poleCap δ (‖ζ_neg q‖ ^ 2)
    else if h3 : ∃ p : ↥critFin, q ∈ B_c p then
      let p := h3.choose
      greenFn S p.val +
        (((complexToE2.symm (ζ_c p q)) ^ k_c p).re +
          a_c p * saddleBump (‖ζ_c p q‖ / s_c p) * (complexToE2.symm (ζ_c p q)).re)
    else greenFn S q
  -- Local agreement lemmas for `f`.
  have hf_on_pos : ∀ y ∈ ball (0 : E2) δ, f (ζ_pos.symm y) = poleCap δ (‖y‖ ^ 2) := fun y hy ↦ by
    have hmem : ζ_pos.symm y ∈ Bpos := ⟨y, ball_subset_closedBall hy, rfl⟩
    have hr : ζ_pos (ζ_pos.symm y) = y := ζ_pos.right_inv (hδ_tgt (ball_subset_closedBall hy))
    dsimp only [f]; rw [dite_eq_left hmem, hr]
  have hf_on_neg : ∀ y ∈ ball (0 : E2) δ, f (ζ_neg.symm y) = -poleCap δ (‖y‖ ^ 2) := fun y hy ↦ by
    have hmem : ζ_neg.symm y ∈ Bneg := ⟨y, ball_subset_closedBall hy, rfl⟩
    have hnot1 : ζ_neg.symm y ∉ Bpos := fun h1 ↦
      hBpos_disj_neg.le_bot ⟨by
        obtain ⟨y1, hy1, heq⟩ := h1
        exact ⟨y1, closedBall_subset_closedBall hδ_le hy1, heq⟩,
        ⟨y, closedBall_subset_closedBall hδ_le (ball_subset_closedBall hy), rfl⟩⟩
    have hr : ζ_neg (ζ_neg.symm y) = y := ζ_neg.right_inv (hδ_tgt_neg (ball_subset_closedBall hy))
    dsimp only [f]; rw [dite_eq_right hnot1, dite_eq_left hmem, hr]
  have hf_on_c : ∀ (p : ↥critFin) (y : E2), y ∈ ball (0 : E2) (s_c p) →
      f ((ζ_c p).symm y) = greenFn S p.val +
        (((complexToE2.symm y) ^ k_c p).re + a_c p * saddleBump (‖y‖ / s_c p) * (complexToE2.symm y).re) := by
    intro p y hy
    have hmem : (ζ_c p).symm y ∈ B_c p := ⟨y, ball_subset_closedBall hy, rfl⟩
    have hnot_poles : (ζ_c p).symm y ∉ Bpos ∪ Bneg := fun hp ↦ (hs_disj_poles p).le_bot ⟨hmem, hp⟩
    have hnot1 : (ζ_c p).symm y ∉ Bpos := fun h ↦ hnot_poles (Or.inl h)
    have hnot2 : (ζ_c p).symm y ∉ Bneg := fun h ↦ hnot_poles (Or.inr h)
    have hex : ∃ p' : ↥critFin, (ζ_c p).symm y ∈ B_c p' := ⟨p, hmem⟩
    have hch : hex.choose = p := by
      by_contra hne
      exact (hs_pair hne).le_bot ⟨hex.choose_spec, hmem⟩
    have hr : ζ_c p ((ζ_c p).symm y) = y :=
      (ζ_c p).right_inv ((closedBall_subset_closedBall (hs_bd p).2).trans (hs₀_tgt_c p) (ball_subset_closedBall hy))
    dsimp only [f]
    rw [dite_eq_right hnot1, dite_eq_right hnot2, dite_eq_left hex]
    rw [hch, hr]
  have hf_eq_green_out : ∀ q, q ∉ ζ_pos.symm '' closedBall (0 : E2) (δ / 2) →
      q ∉ ζ_neg.symm '' closedBall (0 : E2) (δ / 2) →
      (∀ p : ↥critFin, q ∉ (ζ_c p).symm '' closedBall (0 : E2) (3 * s_c p / 4)) →
      f q = greenFn S q := by
    intro q hn1 hn2 hn3
    dsimp only [f]
    split_ifs with h1 h2 h3
    · obtain ⟨y, hy, rfl⟩ := h1
      have hge : δ / 2 ≤ ‖y‖ := by
        by_contra hlt; exact hn1 ⟨y, mem_closedBall_zero_iff.mpr (not_le.mp hlt).le, rfl⟩
      have hr : ζ_pos (ζ_pos.symm y) = y := ζ_pos.right_inv (hδ_tgt hy)
      rw [hr, poleCap_eq_log_of_ge hδ_pos hge]
      exact (hxp_green y (hδ_tgt hy) (norm_pos_iff.mp (by linarith))).symm
    · obtain ⟨y, hy, rfl⟩ := h2
      have hge : δ / 2 ≤ ‖y‖ := by
        by_contra hlt; exact hn2 ⟨y, mem_closedBall_zero_iff.mpr (not_le.mp hlt).le, rfl⟩
      have hr : ζ_neg (ζ_neg.symm y) = y := ζ_neg.right_inv (hδ_tgt_neg hy)
      rw [hr, poleCap_eq_log_of_ge hδ_pos hge]
      exact (hxn_green y (hδ_tgt_neg hy) (norm_pos_iff.mp (by linarith))).symm
    · obtain ⟨y, hy, hyeq⟩ := h3.choose_spec
      set p := h3.choose
      have hge : 3 * s_c p / 4 ≤ ‖y‖ := by
        by_contra hlt; exact hn3 p ⟨y, mem_closedBall_zero_iff.mpr (not_le.mp hlt).le, hyeq⟩
      have hyt : y ∈ (ζ_c p).target := (closedBall_subset_closedBall (hs_bd p).2).trans (hs₀_tgt_c p) hy
      have hr : ζ_c p q = y := by rw [← hyeq]; exact (ζ_c p).right_inv hyt
      have hge_y := hge_eq p y hge
      dsimp only at hge_y
      rw [hr, hge_y, ← hyeq]
      exact (hform_c p y hyt).symm
    · rfl
  -- Smoothness of `f` everywhere on `DoubleE2 C`.
  have hf_sm : ContMDiff I2 𝓘(ℝ) ∞ f := by
    intro q
    by_cases h1 : q ∈ ζ_pos.symm '' ball (0 : E2) δ
    · have hopen := hB_open_img ζ_pos hδ_pos (ball_subset_closedBall.trans hδ_tgt)
      have hqs : q ∈ ζ_pos.source := by obtain ⟨y, hy, rfl⟩ := h1; exact ζ_pos.map_target (hδ_tgt (ball_subset_closedBall hy))
      have hev : f =ᶠ[𝓝 q] fun w ↦ poleCap δ (‖ζ_pos w‖ ^ 2) := by
        filter_upwards [hopen.mem_nhds h1] with w hw
        obtain ⟨y, hy, hwy⟩ := hw
        have hr : ζ_pos (ζ_pos.symm y) = y := ζ_pos.right_inv (hδ_tgt (ball_subset_closedBall hy))
        rw [← hwy, hf_on_pos y hy, hr]
      have hloc : ContMDiffAt I2 𝓘(ℝ) ∞ (fun w ↦ poleCap δ (‖ζ_pos w‖ ^ 2)) q := by
        have hnsq : ContDiff ℝ ∞ (fun y : E2 ↦ ‖y‖ ^ 2) := by
          have : (fun y : E2 ↦ ‖y‖ ^ 2) = fun y : E2 ↦ inner ℝ y y := funext fun y ↦ (real_inner_self_eq_norm_sq y).symm
          rw [this]; exact contDiff_id.inner ℝ contDiff_id
        exact ((contDiff_poleCap hδ_pos).comp hnsq).contDiffAt.contMDiffAt.comp q
          (ζ_pos.contMDiffOn_toFun.contMDiffAt (ζ_pos.open_source.mem_nhds hqs))
      exact hloc.congr_of_eventuallyEq hev
    · by_cases h2 : q ∈ ζ_neg.symm '' ball (0 : E2) δ
      · have hopen := hB_open_img ζ_neg hδ_pos (ball_subset_closedBall.trans hδ_tgt_neg)
        have hqs : q ∈ ζ_neg.source := by obtain ⟨y, hy, rfl⟩ := h2; exact ζ_neg.map_target (hδ_tgt_neg (ball_subset_closedBall hy))
        have hev : f =ᶠ[𝓝 q] fun w ↦ -poleCap δ (‖ζ_neg w‖ ^ 2) := by
          filter_upwards [hopen.mem_nhds h2] with w hw
          obtain ⟨y, hy, hwy⟩ := hw
          have hr : ζ_neg (ζ_neg.symm y) = y := ζ_neg.right_inv (hδ_tgt_neg (ball_subset_closedBall hy))
          rw [← hwy, hf_on_neg y hy, hr]
        have hloc : ContMDiffAt I2 𝓘(ℝ) ∞ (fun w ↦ -poleCap δ (‖ζ_neg w‖ ^ 2)) q := by
          have hnsq : ContDiff ℝ ∞ (fun y : E2 ↦ ‖y‖ ^ 2) := by
            have : (fun y : E2 ↦ ‖y‖ ^ 2) = fun y : E2 ↦ inner ℝ y y := funext fun y ↦ (real_inner_self_eq_norm_sq y).symm
            rw [this]; exact contDiff_id.inner ℝ contDiff_id
          exact (((contDiff_poleCap hδ_pos).comp hnsq).neg).contDiffAt.contMDiffAt.comp q
            (ζ_neg.contMDiffOn_toFun.contMDiffAt (ζ_neg.open_source.mem_nhds hqs))
        exact hloc.congr_of_eventuallyEq hev
      · by_cases h3 : ∃ p : ↥critFin, q ∈ (ζ_c p).symm '' ball (0 : E2) (s_c p)
        · obtain ⟨p, hpq⟩ := h3
          have hopen := hB_open_img (ζ_c p) (hs_bd p).1
            (ball_subset_closedBall.trans ((closedBall_subset_closedBall (hs_bd p).2).trans (hs₀_tgt_c p)))
          have hqs : q ∈ (ζ_c p).source := by
            obtain ⟨y, hy, rfl⟩ := hpq
            exact (ζ_c p).map_target ((closedBall_subset_closedBall (hs_bd p).2).trans (hs₀_tgt_c p) (ball_subset_closedBall hy))
          have hev : f =ᶠ[𝓝 q] fun w ↦ greenFn S p.val +
              (((complexToE2.symm (ζ_c p w)) ^ k_c p).re +
                a_c p * saddleBump (‖ζ_c p w‖ / s_c p) * (complexToE2.symm (ζ_c p w)).re) := by
            filter_upwards [hopen.mem_nhds hpq] with w hw
            obtain ⟨y, hy, hwy⟩ := hw
            have hyt := (closedBall_subset_closedBall (hs_bd p).2).trans (hs₀_tgt_c p) (ball_subset_closedBall hy)
            have hr : ζ_c p ((ζ_c p).symm y) = y := (ζ_c p).right_inv hyt
            rw [← hwy, hf_on_c p y hy, hr]
          have hloc := ((contDiff_const (c := greenFn S p.val)).add (contDiff_saddlePerturb (k_c p) (hs_bd p).1 (a_c p))).contDiffAt.contMDiffAt.comp q
            ((ζ_c p).contMDiffOn_toFun.contMDiffAt ((ζ_c p).open_source.mem_nhds hqs))
          exact hloc.congr_of_eventuallyEq hev
        · -- Outside all open balls, `f = greenFn S` on a neighborhood!
          have hcl_pos : IsClosed (ζ_pos.symm '' closedBall (0 : E2) (δ / 2)) :=
            ((isCompact_closedBall (0 : E2) (δ / 2)).image_of_continuousOn
              (ζ_pos.contMDiffOn_invFun.continuousOn.mono
                ((closedBall_subset_closedBall (by linarith)).trans hδ_tgt))).isClosed
          have hcl_neg : IsClosed (ζ_neg.symm '' closedBall (0 : E2) (δ / 2)) :=
            ((isCompact_closedBall (0 : E2) (δ / 2)).image_of_continuousOn
              (ζ_neg.contMDiffOn_invFun.continuousOn.mono
                ((closedBall_subset_closedBall (by linarith)).trans hδ_tgt_neg))).isClosed
          have hcl_c : IsClosed (⋃ p : ↥critFin, (ζ_c p).symm '' closedBall (0 : E2) (3 * s_c p / 4)) :=
            isClosed_iUnion_of_finite fun p ↦
              ((isCompact_closedBall (0 : E2) (3 * s_c p / 4)).image_of_continuousOn
                ((ζ_c p).contMDiffOn_invFun.continuousOn.mono
                  ((closedBall_subset_closedBall (by linarith [(hs_bd p).1])).trans
                    ((closedBall_subset_closedBall (hs_bd p).2).trans (hs₀_tgt_c p))))).isClosed
          have hq_not1 : q ∉ ζ_pos.symm '' closedBall (0 : E2) (δ / 2) := fun ⟨y, hy, heq⟩ ↦
            h1 ⟨y, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hy]), heq⟩
          have hq_not2 : q ∉ ζ_neg.symm '' closedBall (0 : E2) (δ / 2) := fun ⟨y, hy, heq⟩ ↦
            h2 ⟨y, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hy]), heq⟩
          have hq_not3 : q ∉ ⋃ p : ↥critFin, (ζ_c p).symm '' closedBall (0 : E2) (3 * s_c p / 4) := by
            rintro hmem
            obtain ⟨p, y, hy, heq⟩ := mem_iUnion.mp hmem
            exact h3 ⟨p, y, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hy, (hs_bd p).1]), heq⟩
          have hq_npoles : q ≠ S.xPos ∧ q ≠ S.xNeg :=
            ⟨fun h ↦ hq_not1 ⟨0, mem_closedBall_self (by linarith), by rw [h, ← hxp_c]; exact ζ_pos.left_inv hxp_src⟩,
             fun h ↦ hq_not2 ⟨0, mem_closedBall_self (by linarith), by rw [h, ← hxn_c]; exact ζ_neg.left_inv hxn_src⟩⟩
          have hev : f =ᶠ[𝓝 q] greenFn S := by
            filter_upwards [(hcl_pos.isOpen_compl.inter (hcl_neg.isOpen_compl.inter hcl_c.isOpen_compl)).mem_nhds
              ⟨hq_not1, hq_not2, hq_not3⟩] with w ⟨hw1, hw2, hw3⟩
            exact hf_eq_green_out w hw1 hw2 (fun p hp ↦ hw3 (mem_iUnion.mpr ⟨p, hp⟩))
          exact (contMDiffAt_greenFn S hq_npoles.1 hq_npoles.2).congr_of_eventuallyEq hev
  -- Step 6: verify `IsMorse I2 f` and exact critical-point classification by index.
  have hf_morse : IsMorse I2 f := by
    rw [isMorse_iff]
    refine ⟨hf_sm, fun q hcrit_q ↦ ?_⟩
    have hq_mvf : mvfderiv I2 f q = 0 := by
      have hch : chartAt E2 q ∈ IsManifold.maximalAtlas I2 ∞ (DoubleE2 C) :=
        IsManifold.chart_mem_maximalAtlas q
      exact (mvfderiv_eq_zero_iff_fderiv_comp_extend_symm_eq_zero
        (IsManifold.maximalAtlas_subset_of_le (by decide) hch) (mem_chart_source E2 q)).mpr hcrit_q
    by_cases h1 : q ∈ ζ_pos.symm '' ball (0 : E2) δ
    · obtain ⟨y, hy, rfl⟩ := h1
      have hyt := hδ_tgt (ball_subset_closedBall hy)
      have hqs := ζ_pos.map_target hyt
      have hfd0 := (mvfderiv_eq_zero_iff_fderiv_comp_symm ζ_pos hqs).mp hq_mvf
      have hr : ζ_pos (ζ_pos.symm y) = y := ζ_pos.right_inv hyt
      change fderiv ℝ (f ∘ ζ_pos.symm) (ζ_pos (ζ_pos.symm y)) = 0 at hfd0
      rw [hr] at hfd0
      have hev : (f ∘ ζ_pos.symm) =ᶠ[𝓝 y] fun w : E2 ↦ poleCap δ (‖w‖ ^ 2) := by
        filter_upwards [isOpen_ball.mem_nhds hy] with w hw; exact hf_on_pos w hw
      rw [hev.fderiv_eq] at hfd0
      have hy0 : y = 0 := by
        by_contra hne; exact fderiv_poleCap_norm_sq_ne_zero hδ_pos hne hfd0
      subst hy0
      have hnd := (isNondegenerate_and_morseIndex_poleCap_zero hδ_pos).1
      exact isManifoldNondegenerateCriticalPoint_symm_of_pd ζ_pos hyt (hnd.congr_of_eventuallyEq hev.symm)
    · by_cases h2 : q ∈ ζ_neg.symm '' ball (0 : E2) δ
      · obtain ⟨y, hy, rfl⟩ := h2
        have hyt := hδ_tgt_neg (ball_subset_closedBall hy)
        have hqs := ζ_neg.map_target hyt
        have hfd0 := (mvfderiv_eq_zero_iff_fderiv_comp_symm ζ_neg hqs).mp hq_mvf
        have hr : ζ_neg (ζ_neg.symm y) = y := ζ_neg.right_inv hyt
        change fderiv ℝ (f ∘ ζ_neg.symm) (ζ_neg (ζ_neg.symm y)) = 0 at hfd0
        rw [hr] at hfd0
        have hev : (f ∘ ζ_neg.symm) =ᶠ[𝓝 y] fun w : E2 ↦ -poleCap δ (‖w‖ ^ 2) := by
          filter_upwards [isOpen_ball.mem_nhds hy] with w hw; exact hf_on_neg w hw
        rw [hev.fderiv_eq] at hfd0
        change fderiv ℝ (-(fun w : E2 ↦ poleCap δ (‖w‖ ^ 2))) y = 0 at hfd0
        rw [fderiv_neg, neg_eq_zero] at hfd0
        have hy0 : y = 0 := by
          by_contra hne; exact fderiv_poleCap_norm_sq_ne_zero hδ_pos hne hfd0
        subst hy0
        have hnd : IsNondegenerateCriticalPoint (fun w : E2 ↦ -poleCap δ (‖w‖ ^ 2)) 0 :=
          (isNondegenerate_and_morseIndex_poleCap_zero hδ_pos).1.neg
        exact isManifoldNondegenerateCriticalPoint_symm_of_pd ζ_neg hyt (hnd.congr_of_eventuallyEq hev.symm)
      · by_cases h3 : ∃ p : ↥critFin, q ∈ (ζ_c p).symm '' ball (0 : E2) (s_c p)
        · obtain ⟨p, y, hy, rfl⟩ := h3
          have hyt := (closedBall_subset_closedBall (hs_bd p).2).trans (hs₀_tgt_c p) (ball_subset_closedBall hy)
          have hqs := (ζ_c p).map_target hyt
          have hfd0 := (mvfderiv_eq_zero_iff_fderiv_comp_symm (ζ_c p) hqs).mp hq_mvf
          have hr : ζ_c p ((ζ_c p).symm y) = y := (ζ_c p).right_inv hyt
          change fderiv ℝ (f ∘ (ζ_c p).symm) (ζ_c p ((ζ_c p).symm y)) = 0 at hfd0
          rw [hr] at hfd0
          have hev : (f ∘ (ζ_c p).symm) =ᶠ[𝓝 y] fun w : E2 ↦ greenFn S p.val +
              (((complexToE2.symm w) ^ k_c p).re + a_c p * saddleBump (‖w‖ / s_c p) * (complexToE2.symm w).re) := by
            filter_upwards [isOpen_ball.mem_nhds hy] with w hw; exact hf_on_c p w hw
          rw [hev.fderiv_eq, fderiv_const_add] at hfd0
          obtain ⟨j, rfl⟩ := (hcrit_loc p y (mem_ball_zero_iff.mp hy)).mp hfd0
          have hnd_j := isNondegenerateCriticalPoint_const_add (greenFn S p.val) (hnd_loc p j).1
          exact isManifoldNondegenerateCriticalPoint_symm_of_pd (ζ_c p) hyt (hnd_j.congr_of_eventuallyEq hev.symm)
        · -- Outside all open balls, `f = greenFn S`, so `q ∈ Crit`, contradiction!
          exfalso
          have hq_not1 : q ∉ ζ_pos.symm '' closedBall (0 : E2) (δ / 2) := fun ⟨y, hy, heq⟩ ↦
            h1 ⟨y, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hy]), heq⟩
          have hq_not2 : q ∉ ζ_neg.symm '' closedBall (0 : E2) (δ / 2) := fun ⟨y, hy, heq⟩ ↦
            h2 ⟨y, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hy]), heq⟩
          have hq_not3 : ∀ p : ↥critFin, q ∉ (ζ_c p).symm '' closedBall (0 : E2) (3 * s_c p / 4) := fun p ⟨y, hy, heq⟩ ↦
            h3 ⟨p, y, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hy, (hs_bd p).1]), heq⟩
          have hcl_pos : IsClosed (ζ_pos.symm '' closedBall (0 : E2) (δ / 2)) :=
            ((isCompact_closedBall (0 : E2) (δ / 2)).image_of_continuousOn
              (ζ_pos.contMDiffOn_invFun.continuousOn.mono
                ((closedBall_subset_closedBall (by linarith)).trans hδ_tgt))).isClosed
          have hcl_neg : IsClosed (ζ_neg.symm '' closedBall (0 : E2) (δ / 2)) :=
            ((isCompact_closedBall (0 : E2) (δ / 2)).image_of_continuousOn
              (ζ_neg.contMDiffOn_invFun.continuousOn.mono
                ((closedBall_subset_closedBall (by linarith)).trans hδ_tgt_neg))).isClosed
          have hcl_c : IsClosed (⋃ p : ↥critFin, (ζ_c p).symm '' closedBall (0 : E2) (3 * s_c p / 4)) :=
            isClosed_iUnion_of_finite fun p ↦
              ((isCompact_closedBall (0 : E2) (3 * s_c p / 4)).image_of_continuousOn
                ((ζ_c p).contMDiffOn_invFun.continuousOn.mono
                  ((closedBall_subset_closedBall (by linarith [(hs_bd p).1])).trans
                    ((closedBall_subset_closedBall (hs_bd p).2).trans (hs₀_tgt_c p))))).isClosed
          have hev : f =ᶠ[𝓝 q] greenFn S := by
            filter_upwards [(hcl_pos.isOpen_compl.inter (hcl_neg.isOpen_compl.inter hcl_c.isOpen_compl)).mem_nhds
              ⟨hq_not1, hq_not2, fun h ↦ by obtain ⟨p, hp⟩ := mem_iUnion.mp h; exact hq_not3 p hp⟩]
              with w ⟨hw1, hw2, hw3⟩
            exact hf_eq_green_out w hw1 hw2 (fun p hp ↦ hw3 (mem_iUnion.mpr ⟨p, hp⟩))
          have hq_nW : q ∈ W₀ := fun h ↦ by
            rcases h with rfl | rfl
            · exact hq_not1 ⟨0, mem_closedBall_self (by linarith), by rw [← hxp_c]; exact ζ_pos.left_inv hxp_src⟩
            · exact hq_not2 ⟨0, mem_closedBall_self (by linarith), by rw [← hxn_c]; exact ζ_neg.left_inv hxn_src⟩
          have hq_crit : q ∈ Crit := ⟨hq_nW, by rwa [← hev.mvfderiv_eq]⟩
          have hq_in : q ∈ critFin := (hmem_critFin q).mpr hq_crit
          exact h3 ⟨⟨q, hq_in⟩, 0, mem_ball_self (hs_bd ⟨q, hq_in⟩).1, by
            rw [← hp_c_c ⟨q, hq_in⟩]; exact (ζ_c ⟨q, hq_in⟩).left_inv (hp_src_c ⟨q, hq_in⟩)⟩
  -- Step 7: compute the Morse Euler characteristic sum and conclude `critFin = ∅`!
  let critSet : Finset (DoubleE2 C) :=
    insert S.xPos (insert S.xNeg (Finset.univ.biUnion fun p : ↥critFin ↦
      Finset.univ.image fun j : Fin (k_c p - 1) ↦ (ζ_c p).symm (pts_c p j)))
  have hxp_idx : manifoldMorseIndex I2 f S.xPos = 0 := by
    have hev : (f ∘ ζ_pos.symm) =ᶠ[𝓝 (0 : E2)] fun w : E2 ↦ poleCap δ (‖w‖ ^ 2) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ_pos)] with w hw; exact hf_on_pos w hw
    have h0_tgt : (0 : E2) ∈ ζ_pos.target := hδ_tgt (mem_closedBall_self hδ_pos.le)
    have hnd := (isNondegenerate_and_morseIndex_poleCap_zero hδ_pos).1.congr_of_eventuallyEq hev.symm
    have hidx := manifoldMorseIndex_symm_of_pd ζ_pos h0_tgt hnd
    have hxp_eq : ζ_pos.symm 0 = S.xPos := by rw [← hxp_c]; exact ζ_pos.left_inv hxp_src
    rw [hxp_eq] at hidx
    exact hidx.trans ((morseIndex_congr_of_eventuallyEq hev).trans (isNondegenerate_and_morseIndex_poleCap_zero hδ_pos).2)
  have hxn_idx : manifoldMorseIndex I2 f S.xNeg = 2 := by
    have hev : (f ∘ ζ_neg.symm) =ᶠ[𝓝 (0 : E2)] fun w : E2 ↦ -poleCap δ (‖w‖ ^ 2) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ_pos)] with w hw; exact hf_on_neg w hw
    have hev_neg : ((-f) ∘ ζ_neg.symm) =ᶠ[𝓝 (0 : E2)] fun w : E2 ↦ poleCap δ (‖w‖ ^ 2) := by
      filter_upwards [hev] with w hw
      change -f (ζ_neg.symm w) = poleCap δ (‖w‖ ^ 2)
      change f (ζ_neg.symm w) = -poleCap δ (‖w‖ ^ 2) at hw
      linarith
    have h0_tgt : (0 : E2) ∈ ζ_neg.target := hδ_tgt_neg (mem_closedBall_self hδ_pos.le)
    have hnd0 := (isNondegenerate_and_morseIndex_poleCap_zero hδ_pos).1.congr_of_eventuallyEq hev_neg.symm
    have hnd_neg := (isNondegenerate_and_morseIndex_poleCap_zero hδ_pos).1.neg.congr_of_eventuallyEq hev.symm
    have hnd_m := isManifoldNondegenerateCriticalPoint_symm_of_pd ζ_neg h0_tgt hnd_neg
    have hxn_eq : ζ_neg.symm 0 = S.xNeg := by rw [← hxn_c]; exact ζ_neg.left_inv hxn_src
    rw [hxn_eq] at hnd_m
    have hsum := hnd_m.manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
    have hneg_idx : manifoldMorseIndex I2 (-f) S.xNeg = 0 := by
      have hidx := manifoldMorseIndex_symm_of_pd ζ_neg h0_tgt hnd0
      rw [hxn_eq] at hidx
      exact hidx.trans ((morseIndex_congr_of_eventuallyEq hev_neg).trans
        (isNondegenerate_and_morseIndex_poleCap_zero hδ_pos).2)
    rw [hneg_idx, zero_add, finrank_euclideanSpace_fin] at hsum
    exact hsum
  have hsaddle_idx : ∀ (p : ↥critFin) (j : Fin (k_c p - 1)),
      manifoldMorseIndex I2 f ((ζ_c p).symm (pts_c p j)) = 1 := fun p j ↦ by
    have hj_b : pts_c p j ∈ ball (0 : E2) (s_c p) :=
      mem_ball_zero_iff.mpr (by have := hpts_norm p j; have := (hs_bd p).1; linarith)
    have hj_t := (closedBall_subset_closedBall (hs_bd p).2).trans (hs₀_tgt_c p) (ball_subset_closedBall hj_b)
    have hev : (f ∘ (ζ_c p).symm) =ᶠ[𝓝 (pts_c p j)] fun w : E2 ↦ greenFn S p.val +
        (((complexToE2.symm w) ^ k_c p).re + a_c p * saddleBump (‖w‖ / s_c p) * (complexToE2.symm w).re) := by
      filter_upwards [isOpen_ball.mem_nhds hj_b] with w hw; exact hf_on_c p w hw
    have hnd := (isNondegenerateCriticalPoint_const_add (greenFn S p.val) (hnd_loc p j).1).congr_of_eventuallyEq hev.symm
    have hidx := manifoldMorseIndex_symm_of_pd (ζ_c p) hj_t hnd
    have hconst_idx : morseIndex (fun w : E2 ↦ greenFn S p.val +
        (((complexToE2.symm w) ^ k_c p).re + a_c p * saddleBump (‖w‖ / s_c p) * (complexToE2.symm w).re)) (pts_c p j) = 1 := by
      have hf : fderiv ℝ (fun w : E2 ↦ greenFn S p.val +
          (((complexToE2.symm w) ^ k_c p).re + a_c p * saddleBump (‖w‖ / s_c p) * (complexToE2.symm w).re)) =
          fderiv ℝ (fun w : E2 ↦ ((complexToE2.symm w) ^ k_c p).re + a_c p * saddleBump (‖w‖ / s_c p) * (complexToE2.symm w).re) :=
        funext fun w ↦ fderiv_const_add _
      rw [← (hnd_loc p j).2, morseIndex_def, morseIndex_def]
      congr 1; ext v; rw [hessianQuadraticForm_apply, hessianQuadraticForm_apply, hf]
    exact hidx.trans ((morseIndex_congr_of_eventuallyEq hev).trans hconst_idx)
  have hcrit_eq : criticalPoints I2 f = (critSet : Set (DoubleE2 C)) := by
    ext q; simp only [mem_criticalPoints, Finset.mem_coe, critSet, Finset.mem_insert,
      Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hq0
      by_cases h1 : q ∈ ζ_pos.symm '' ball (0 : E2) δ
      · obtain ⟨y, hy, rfl⟩ := h1
        have hyt := hδ_tgt (ball_subset_closedBall hy)
        have hfd0 := (mvfderiv_eq_zero_iff_fderiv_comp_symm ζ_pos (ζ_pos.map_target hyt)).mp hq0
        have hr : ζ_pos (ζ_pos.symm y) = y := ζ_pos.right_inv hyt
        change fderiv ℝ (f ∘ ζ_pos.symm) (ζ_pos (ζ_pos.symm y)) = 0 at hfd0
        rw [hr] at hfd0
        have hev : (f ∘ ζ_pos.symm) =ᶠ[𝓝 y] fun w : E2 ↦ poleCap δ (‖w‖ ^ 2) := by
          filter_upwards [isOpen_ball.mem_nhds hy] with w hw; exact hf_on_pos w hw
        rw [hev.fderiv_eq] at hfd0
        have hy0 : y = 0 := by by_contra hne; exact fderiv_poleCap_norm_sq_ne_zero hδ_pos hne hfd0
        left; rw [hy0, ← hxp_c]; exact ζ_pos.left_inv hxp_src
      · by_cases h2 : q ∈ ζ_neg.symm '' ball (0 : E2) δ
        · obtain ⟨y, hy, rfl⟩ := h2
          have hyt := hδ_tgt_neg (ball_subset_closedBall hy)
          have hfd0 := (mvfderiv_eq_zero_iff_fderiv_comp_symm ζ_neg (ζ_neg.map_target hyt)).mp hq0
          have hr : ζ_neg (ζ_neg.symm y) = y := ζ_neg.right_inv hyt
          change fderiv ℝ (f ∘ ζ_neg.symm) (ζ_neg (ζ_neg.symm y)) = 0 at hfd0
          rw [hr] at hfd0
          have hev : (f ∘ ζ_neg.symm) =ᶠ[𝓝 y] fun w : E2 ↦ -poleCap δ (‖w‖ ^ 2) := by
            filter_upwards [isOpen_ball.mem_nhds hy] with w hw; exact hf_on_neg w hw
          rw [hev.fderiv_eq] at hfd0
          change fderiv ℝ (-(fun w : E2 ↦ poleCap δ (‖w‖ ^ 2))) y = 0 at hfd0
          rw [fderiv_neg, neg_eq_zero] at hfd0
          have hy0 : y = 0 := by by_contra hne; exact fderiv_poleCap_norm_sq_ne_zero hδ_pos hne hfd0
          right; left; rw [hy0, ← hxn_c]; exact ζ_neg.left_inv hxn_src
        · by_cases h3 : ∃ p : ↥critFin, q ∈ (ζ_c p).symm '' ball (0 : E2) (s_c p)
          · obtain ⟨p, y, hy, rfl⟩ := h3
            have hyt := (closedBall_subset_closedBall (hs_bd p).2).trans (hs₀_tgt_c p) (ball_subset_closedBall hy)
            have hfd0 := (mvfderiv_eq_zero_iff_fderiv_comp_symm (ζ_c p) ((ζ_c p).map_target hyt)).mp hq0
            have hr : ζ_c p ((ζ_c p).symm y) = y := (ζ_c p).right_inv hyt
            change fderiv ℝ (f ∘ (ζ_c p).symm) (ζ_c p ((ζ_c p).symm y)) = 0 at hfd0
            rw [hr] at hfd0
            have hev : (f ∘ (ζ_c p).symm) =ᶠ[𝓝 y] fun w : E2 ↦ greenFn S p.val +
                (((complexToE2.symm w) ^ k_c p).re + a_c p * saddleBump (‖w‖ / s_c p) * (complexToE2.symm w).re) := by
              filter_upwards [isOpen_ball.mem_nhds hy] with w hw; exact hf_on_c p w hw
            rw [hev.fderiv_eq, fderiv_const_add] at hfd0
            obtain ⟨j, rfl⟩ := (hcrit_loc p y (mem_ball_zero_iff.mp hy)).mp hfd0
            right; right; exact ⟨p, j, rfl⟩
          · exfalso
            have hq_not1 : q ∉ ζ_pos.symm '' closedBall (0 : E2) (δ / 2) := fun ⟨y, hy, heq⟩ ↦
              h1 ⟨y, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hy]), heq⟩
            have hq_not2 : q ∉ ζ_neg.symm '' closedBall (0 : E2) (δ / 2) := fun ⟨y, hy, heq⟩ ↦
              h2 ⟨y, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hy]), heq⟩
            have hq_not3 : ∀ p : ↥critFin, q ∉ (ζ_c p).symm '' closedBall (0 : E2) (3 * s_c p / 4) := fun p ⟨y, hy, heq⟩ ↦
              h3 ⟨p, y, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hy, (hs_bd p).1]), heq⟩
            have hcl_pos : IsClosed (ζ_pos.symm '' closedBall (0 : E2) (δ / 2)) :=
              ((isCompact_closedBall (0 : E2) (δ / 2)).image_of_continuousOn
                (ζ_pos.contMDiffOn_invFun.continuousOn.mono
                  ((closedBall_subset_closedBall (by linarith)).trans hδ_tgt))).isClosed
            have hcl_neg : IsClosed (ζ_neg.symm '' closedBall (0 : E2) (δ / 2)) :=
              ((isCompact_closedBall (0 : E2) (δ / 2)).image_of_continuousOn
                (ζ_neg.contMDiffOn_invFun.continuousOn.mono
                  ((closedBall_subset_closedBall (by linarith)).trans hδ_tgt_neg))).isClosed
            have hcl_c : IsClosed (⋃ p : ↥critFin, (ζ_c p).symm '' closedBall (0 : E2) (3 * s_c p / 4)) :=
              isClosed_iUnion_of_finite fun p ↦
                ((isCompact_closedBall (0 : E2) (3 * s_c p / 4)).image_of_continuousOn
                  ((ζ_c p).contMDiffOn_invFun.continuousOn.mono
                    ((closedBall_subset_closedBall (by linarith [(hs_bd p).1])).trans
                      ((closedBall_subset_closedBall (hs_bd p).2).trans (hs₀_tgt_c p))))).isClosed
            have hev : f =ᶠ[𝓝 q] greenFn S := by
              filter_upwards [(hcl_pos.isOpen_compl.inter (hcl_neg.isOpen_compl.inter hcl_c.isOpen_compl)).mem_nhds
                ⟨hq_not1, hq_not2, fun h ↦ by obtain ⟨p, hp⟩ := mem_iUnion.mp h; exact hq_not3 p hp⟩]
                with w ⟨hw1, hw2, hw3⟩
              exact hf_eq_green_out w hw1 hw2 (fun p hp ↦ hw3 (mem_iUnion.mpr ⟨p, hp⟩))
            have hq_nW : q ∈ W₀ := fun h ↦ by
              rcases h with rfl | rfl
              · exact hq_not1 ⟨0, mem_closedBall_self (by linarith), by rw [← hxp_c]; exact ζ_pos.left_inv hxp_src⟩
              · exact hq_not2 ⟨0, mem_closedBall_self (by linarith), by rw [← hxn_c]; exact ζ_neg.left_inv hxn_src⟩
            have hq_in : q ∈ critFin := (hmem_critFin q).mpr ⟨hq_nW, by rwa [← hev.mvfderiv_eq]⟩
            exact h3 ⟨⟨q, hq_in⟩, 0, mem_ball_self (hs_bd ⟨q, hq_in⟩).1, by
              rw [← hp_c_c ⟨q, hq_in⟩]; exact (ζ_c ⟨q, hq_in⟩).left_inv (hp_src_c ⟨q, hq_in⟩)⟩
    · rintro (rfl | rfl | ⟨p, j, rfl⟩)
      · have h0_tgt : (0 : E2) ∈ ζ_pos.target := hδ_tgt (mem_closedBall_self hδ_pos.le)
        have hev : (f ∘ ζ_pos.symm) =ᶠ[𝓝 (0 : E2)] fun w : E2 ↦ poleCap δ (‖w‖ ^ 2) := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ_pos)] with w hw; exact hf_on_pos w hw
        have hnd := (isNondegenerate_and_morseIndex_poleCap_zero hδ_pos).1.congr_of_eventuallyEq hev.symm
        have hxp_eq : ζ_pos.symm 0 = S.xPos := by rw [← hxp_c]; exact ζ_pos.left_inv hxp_src
        exact hxp_eq ▸ mem_criticalPoints.mp (isManifoldNondegenerateCriticalPoint_symm_of_pd ζ_pos h0_tgt hnd).mem_criticalPoints
      · have h0_tgt : (0 : E2) ∈ ζ_neg.target := hδ_tgt_neg (mem_closedBall_self hδ_pos.le)
        have hev : (f ∘ ζ_neg.symm) =ᶠ[𝓝 (0 : E2)] fun w : E2 ↦ -poleCap δ (‖w‖ ^ 2) := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ_pos)] with w hw; exact hf_on_neg w hw
        have hnd := (isNondegenerate_and_morseIndex_poleCap_zero hδ_pos).1.neg.congr_of_eventuallyEq hev.symm
        have hxn_eq : ζ_neg.symm 0 = S.xNeg := by rw [← hxn_c]; exact ζ_neg.left_inv hxn_src
        exact hxn_eq ▸ mem_criticalPoints.mp (isManifoldNondegenerateCriticalPoint_symm_of_pd ζ_neg h0_tgt hnd).mem_criticalPoints
      · have hj_b : pts_c p j ∈ ball (0 : E2) (s_c p) :=
          mem_ball_zero_iff.mpr (by have := hpts_norm p j; have := (hs_bd p).1; linarith)
        have hj_t := (closedBall_subset_closedBall (hs_bd p).2).trans (hs₀_tgt_c p) (ball_subset_closedBall hj_b)
        have hev : (f ∘ (ζ_c p).symm) =ᶠ[𝓝 (pts_c p j)] fun w : E2 ↦ greenFn S p.val +
            (((complexToE2.symm w) ^ k_c p).re + a_c p * saddleBump (‖w‖ / s_c p) * (complexToE2.symm w).re) := by
          filter_upwards [isOpen_ball.mem_nhds hj_b] with w hw; exact hf_on_c p w hw
        have hnd := (isNondegenerateCriticalPoint_const_add (greenFn S p.val) (hnd_loc p j).1).congr_of_eventuallyEq hev.symm
        exact mem_criticalPoints.mp (isManifoldNondegenerateCriticalPoint_symm_of_pd (ζ_c p) hj_t hnd).mem_criticalPoints
  have hsum_euler := hf_morse.sum_range_neg_one_pow_mul_toNat_criticalCount_eq_eulerChar
  rw [sum_range_neg_one_pow_mul_toNat_criticalCount_eq_sum (by rw [hcrit_eq]; exact critSet.finite_toSet)
    (by rw [finrank_euclideanSpace_fin])] at hsum_euler
  rw [DoubleE2.eulerChar_eq hSigma_euler] at hsum_euler
  have hsum_set : (∑ q ∈ (by rw [hcrit_eq]; exact critSet.finite_toSet : (criticalPoints I2 f).Finite).toFinset,
      (-1 : ℤ) ^ manifoldMorseIndex I2 f q) = 2 - ∑ p : ↥critFin, ((k_c p - 1 : ℕ) : ℤ) := by
    have hft : (by rw [hcrit_eq]; exact critSet.finite_toSet : (criticalPoints I2 f).Finite).toFinset = critSet := by
      ext q; simp [hcrit_eq]
    rw [hft]
    let saddles : Finset (DoubleE2 C) := Finset.univ.biUnion fun p : ↥critFin ↦
      Finset.univ.image fun j : Fin (k_c p - 1) ↦ (ζ_c p).symm (pts_c p j)
    have hxp_ne_xn : S.xPos ≠ S.xNeg := fun h ↦ by
      have h1 : S.xNeg ∈ DoubleE2.swap '' S.VPos := ⟨S.xPos, S.hxPos_mem, S.hx_swap⟩
      exact S.hV_disjoint.le_bot ⟨h ▸ S.hxPos_mem, h1⟩
    have hxp_ns : S.xPos ∉ saddles := by
      simp only [saddles, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, not_exists]
      intro p j heq
      have h1 : S.xPos ∈ Bpos := ⟨0, mem_closedBall_self hδ_pos.le, by rw [← hxp_c]; exact ζ_pos.left_inv hxp_src⟩
      have h2 : S.xPos ∈ B_c p := ⟨pts_c p j, mem_closedBall_zero_iff.mpr (by have := hpts_norm p j; have := (hs_bd p).1; linarith), heq⟩
      exact (hs_disj_poles p).le_bot ⟨h2, Or.inl h1⟩
    have hxn_ns : S.xNeg ∉ saddles := by
      simp only [saddles, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, not_exists]
      intro p j heq
      have h1 : S.xNeg ∈ Bneg := ⟨0, mem_closedBall_self hδ_pos.le, by rw [← hxn_c]; exact ζ_neg.left_inv hxn_src⟩
      have h2 : S.xNeg ∈ B_c p := ⟨pts_c p j, mem_closedBall_zero_iff.mpr (by have := hpts_norm p j; have := (hs_bd p).1; linarith), heq⟩
      exact (hs_disj_poles p).le_bot ⟨h2, Or.inr h1⟩
    have hpw : Set.PairwiseDisjoint (↑(Finset.univ : Finset ↥critFin) : Set ↥critFin) fun p : ↥critFin ↦
        Finset.univ.image fun j : Fin (k_c p - 1) ↦ (ζ_c p).symm (pts_c p j) := by
      intro p₁ _ p₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hq1
      obtain ⟨j₂, _, heq⟩ := Finset.mem_image.mp hq2
      have hb1 : (ζ_c p₁).symm (pts_c p₁ j₁) ∈ B_c p₁ :=
        ⟨pts_c p₁ j₁, mem_closedBall_zero_iff.mpr (by have := hpts_norm p₁ j₁; have := (hs_bd p₁).1; linarith), rfl⟩
      have hb2 : (ζ_c p₁).symm (pts_c p₁ j₁) ∈ B_c p₂ :=
        ⟨pts_c p₂ j₂, mem_closedBall_zero_iff.mpr (by have := hpts_norm p₂ j₂; have := (hs_bd p₂).1; linarith), heq⟩
      exact (hs_pair hne).le_bot ⟨hb1, hb2⟩
    change ∑ q ∈ insert S.xPos (insert S.xNeg saddles), (-1 : ℤ) ^ manifoldMorseIndex I2 f q = _
    rw [Finset.sum_insert (by simp [hxp_ne_xn, hxp_ns]), Finset.sum_insert hxn_ns,
      hxp_idx, hxn_idx, Finset.sum_biUnion hpw]
    have hinner : ∀ p : ↥critFin,
        ∑ q ∈ Finset.univ.image (fun j : Fin (k_c p - 1) ↦ (ζ_c p).symm (pts_c p j)),
          (-1 : ℤ) ^ manifoldMorseIndex I2 f q = -((k_c p - 1 : ℕ) : ℤ) := fun p ↦ by
      have hinj : Function.Injective fun j : Fin (k_c p - 1) ↦ (ζ_c p).symm (pts_c p j) := by
        intro j₁ j₂ heq
        have h1 : pts_c p j₁ ∈ (ζ_c p).target := (closedBall_subset_closedBall (hs_bd p).2).trans (hs₀_tgt_c p)
          (mem_closedBall_zero_iff.mpr (by have := hpts_norm p j₁; have := (hs_bd p).1; linarith))
        have h2 : pts_c p j₂ ∈ (ζ_c p).target := (closedBall_subset_closedBall (hs_bd p).2).trans (hs₀_tgt_c p)
          (mem_closedBall_zero_iff.mpr (by have := hpts_norm p j₂; have := (hs_bd p).1; linarith))
        have hr1 : ζ_c p ((ζ_c p).symm (pts_c p j₁)) = pts_c p j₁ := (ζ_c p).right_inv h1
        have hr2 : ζ_c p ((ζ_c p).symm (pts_c p j₂)) = pts_c p j₂ := (ζ_c p).right_inv h2
        have hceq : ζ_c p ((ζ_c p).symm (pts_c p j₁)) = ζ_c p ((ζ_c p).symm (pts_c p j₂)) :=
          congrArg (ζ_c p) heq
        rw [hr1, hr2] at hceq
        exact hpts_inj p hceq
      rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ hinj h)]
      have hterm : ∀ j : Fin (k_c p - 1), (-1 : ℤ) ^ manifoldMorseIndex I2 f ((ζ_c p).symm (pts_c p j)) = -1 :=
        fun j ↦ by rw [hsaddle_idx p j]; norm_num
      simp_rw [hterm]
      simp
    simp_rw [hinner]; norm_num; ring
  have hzero_sum : ∑ p : ↥critFin, ((k_c p - 1 : ℕ) : ℤ) = 0 := by linarith
  have hcrit_empty : critFin = ∅ := by
    by_contra hne
    obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hpos : (1 : ℤ) ≤ ((k_c ⟨p, hp⟩ - 1 : ℕ) : ℤ) := by exact_mod_cast (by have := hk_ge2 ⟨p, hp⟩; omega)
    have hle : ((k_c ⟨p, hp⟩ - 1 : ℕ) : ℤ) ≤ ∑ q : ↥critFin, ((k_c q - 1 : ℕ) : ℤ) :=
      Finset.single_le_sum (f := fun q : ↥critFin ↦ ((k_c q - 1 : ℕ) : ℤ))
        (fun q _ ↦ Nat.cast_nonneg _) (Finset.mem_univ (⟨p, hp⟩ : ↥critFin))
    linarith
  intro _ hgrad0
  have hmvf0 : mvfderiv I2 (greenFn S) x = 0 := (TauCeti.Manifold.mgradient_eq_zero_iff).mp hgrad0
  have hx_mem : x ∈ critFin := (hmem_critFin x).mpr ⟨hxW₀, hmvf0⟩
  rw [hcrit_empty] at hx_mem
  exact Finset.notMem_empty x hx_mem

end

end CriticalPointVanishing

/-! ## Section 4 (Step D1): Level-set signs and normalized gradient flow chart -/

section GradientFlowChart

open TauCeti

/-- Helper: every `CollaredRegion` has nonempty `↥C.U` (containing `C.ψ (3 / 2)`). -/
theorem nonempty_collaredRegion_U (C : CollaredRegion M) : Nonempty ↥C.U :=
  ⟨⟨C.ψ ((3 / 2 : ℝ) : ℂ), C.hψ_maps (by simp [collarAnnulus]; norm_num)⟩⟩

/-- Helper: `doubleSheetNeg` is an open embedding. -/
theorem isOpenEmbedding_doubleSheetNeg : IsOpenEmbedding (doubleSheetNeg (C := C)) := by
  have heq : (doubleSheetNeg (C := C)) = DoubleE2.swap ∘ doubleSheetPos :=
    funext fun x ↦ (swap_doubleSheetPos x).symm
  rw [heq]
  exact (DoubleE2.swap.toHomeomorph).isOpenEmbedding.comp (isOpenEmbedding_doubleSheetPos (C := C))

/-- Helper: `doubleSheetNeg` is smooth (`IP → I2`). -/
theorem contMDiff_doubleSheetNeg : ContMDiff IP I2 ∞ (doubleSheetNeg (C := C)) := by
  have heq : (doubleSheetNeg (C := C)) = DoubleE2.swap ∘ doubleSheetPos :=
    funext fun x ↦ (swap_doubleSheetPos x).symm
  rw [heq]
  exact DoubleE2.swap.contMDiff.comp contMDiff_doubleSheetPos

/-- The inverse of `doubleSheetPos` on its open range. -/
noncomputable def doubleSheetPos_inv (p : DoubleE2 C) : ↥C.U :=
  letI := nonempty_collaredRegion_U C
  (isOpenEmbedding_doubleSheetPos (C := C)).toOpenPartialHomeomorph.symm p

@[simp]
theorem doubleSheetPos_inv_apply (x : ↥C.U) :
    doubleSheetPos_inv (doubleSheetPos x) = x := by
  let _ : Nonempty ↥C.U := nonempty_collaredRegion_U C
  unfold doubleSheetPos_inv
  exact (isOpenEmbedding_doubleSheetPos (C := C)).toOpenPartialHomeomorph.left_inv (mem_univ x)

@[simp]
theorem doubleSheetPos_doubleSheetPos_inv {p : DoubleE2 C} (hp : p ∈ range (doubleSheetPos (C := C))) :
    doubleSheetPos (doubleSheetPos_inv p) = p := by
  let _ : Nonempty ↥C.U := nonempty_collaredRegion_U C
  unfold doubleSheetPos_inv
  exact (isOpenEmbedding_doubleSheetPos (C := C)).toOpenPartialHomeomorph.right_inv (by
    simpa [IsOpenEmbedding.toOpenPartialHomeomorph_target] using hp)

theorem contMDiffAt_doubleSheetPos_inv (x : ↥C.U) :
    ContMDiffAt I2 IP ∞ (doubleSheetPos_inv (C := C)) (doubleSheetPos x) := by
  let _ : Nonempty ↥C.U := nonempty_collaredRegion_U C
  let _ : ChartedSpace Plane ↥(C.doubleGlueData.U ⟨false⟩) :=
    show ChartedSpace Plane ↥C.U from inferInstance
  let _ : Nonempty ↥(C.doubleGlueData.U ⟨false⟩) := nonempty_collaredRegion_U C
  have hloc := C.isCompatible_doubleGlueData.isLocalDiffeomorph_ι ⟨false⟩ x
  let emb := isOpenEmbedding_doubleSheetPos (C := C)
  have hval_sm : ContMDiffAt I2 IP ∞ (fun p : DoubleE2 C ↦ p.val) (doubleSheetPos x) := by
    rw [contMDiffAt_iff]
    refine ⟨(DoubleE2.homeomorph (C := C)).continuous.continuousAt, ?_⟩
    let cP := chartAt Plane (C.doubleι false x)
    let y₀ : E2 := extChartAt I2 (doubleSheetPos x) (doubleSheetPos x)
    have hpy₀ : doublePlaneToE2.symm y₀ ∈ cP.target := by
      have h1 : doublePlaneToE2.symm y₀ = cP (C.doubleι false x) := by
        change doublePlaneToE2.symm (doublePlaneToE2 (cP (C.doubleι false x))) = _
        exact doublePlaneToE2.symm_apply_apply _
      rw [h1]; exact cP.map_source (mem_chart_source _ _)
    have heq : (extChartAt IP (C.doubleι false x) ∘ (fun p : DoubleE2 C ↦ p.val) ∘
        (extChartAt I2 (doubleSheetPos x)).symm) =ᶠ[𝓝 y₀] doublePlaneToE2.symm := by
      have hopen_pre : IsOpen (doublePlaneToE2.symm ⁻¹' cP.target) :=
        cP.open_target.preimage doublePlaneToE2.symm.continuous
      filter_upwards [hopen_pre.mem_nhds hpy₀] with p hp
      change cP (cP.symm (doublePlaneToE2.symm p)) = doublePlaneToE2.symm p
      exact cP.right_inv hp
    exact doublePlaneToE2.symm.contDiff.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq
      (nhdsWithin_le_nhds heq) (by
        change cP (cP.symm (doublePlaneToE2.symm y₀)) = doublePlaneToE2.symm y₀
        exact cP.right_inv hpy₀)
  have hcomp_id : ContMDiffAt IP IP ∞
      (fun p : C.doubleSpace ↦
        letI : Nonempty ↥(C.doubleGlueData.U ⟨false⟩) := nonempty_collaredRegion_U C
        (C.doubleGlueData.ι_isOpenEmbedding ⟨false⟩).toOpenPartialHomeomorph.symm p)
      (C.doubleι false x) := by
    let hι := C.doubleGlueData.ι_isOpenEmbedding ⟨false⟩
    have hcomp_iff := hloc.contMDiffAt_comp_iff (I' := IP) (N := ↥C.U)
      (g := (hι.toOpenPartialHomeomorph.symm : C.doubleSpace → ↥C.U)) le_rfl
    apply hcomp_iff.mp
    have hev : ((hι.toOpenPartialHomeomorph.symm : C.doubleSpace → ↥C.U) ∘ C.doubleι false) =ᶠ[𝓝 x] id :=
      Eventually.of_forall fun y ↦ hι.toOpenPartialHomeomorph.left_inv (mem_univ y)
    exact contMDiffAt_id.congr_of_eventuallyEq hev
  have hev : doubleSheetPos_inv (C := C) =ᶠ[𝓝 (doubleSheetPos x)]
      (fun p : C.doubleSpace ↦
        letI : Nonempty ↥(C.doubleGlueData.U ⟨false⟩) := nonempty_collaredRegion_U C
        (C.doubleGlueData.ι_isOpenEmbedding ⟨false⟩).toOpenPartialHomeomorph.symm p) ∘
        (fun p : DoubleE2 C ↦ p.val) := by
    let _ : Nonempty ↥(C.doubleGlueData.U ⟨false⟩) := nonempty_collaredRegion_U C
    filter_upwards [emb.isOpen_range.mem_nhds ⟨x, rfl⟩] with q hq
    obtain ⟨y, rfl⟩ := hq
    change doubleSheetPos_inv (doubleSheetPos y) =
      (C.doubleGlueData.ι_isOpenEmbedding ⟨false⟩).toOpenPartialHomeomorph.symm (C.doubleι false y)
    exact (doubleSheetPos_inv_apply y).trans
      ((C.doubleGlueData.ι_isOpenEmbedding ⟨false⟩).toOpenPartialHomeomorph.left_inv (mem_univ y)).symm
  exact (hcomp_id.comp (doubleSheetPos x) hval_sm).congr_of_eventuallyEq hev

/-- Helper: `doubleSheetPos` is a local diffeomorphism (`IP → I2`). -/
theorem isLocalDiffeomorph_doubleSheetPos (x : ↥C.U) :
    ContMDiffAt IP I2 ∞ (doubleSheetPos (C := C)) x ∧
      ContMDiffAt I2 IP ∞ (doubleSheetPos_inv (C := C)) (doubleSheetPos x) :=
  ⟨contMDiff_doubleSheetPos x, contMDiffAt_doubleSheetPos_inv x⟩

/-- Fixed set of `DoubleE2.swap`. -/
def doubleFixSet (C : CollaredRegion M) : Set (DoubleE2 C) :=
  {x | DoubleE2.swap x = x}

/-- First closed hemisphere `Hpos := doubleSheetPos '' {a | a.val ∈ C.SigmaBar}`. -/
noncomputable def doubleHpos (C : CollaredRegion M) : Set (DoubleE2 C) :=
  doubleSheetPos '' {a : ↥C.U | a.val ∈ C.SigmaBar}

/-- Second closed hemisphere `Hneg := DoubleE2.swap '' doubleHpos C`. -/
noncomputable def doubleHneg (C : CollaredRegion M) : Set (DoubleE2 C) :=
  DoubleE2.swap '' doubleHpos C

theorem mem_doubleFixSet_iff (x : DoubleE2 C) :
    x ∈ doubleFixSet C ↔
      ∃ (w : ℂ) (hw : w ∈ collarAnnulus), ‖w‖ = 3 / 2 ∧ x = doubleSheetPos ⟨C.ψ w, C.hψ_maps hw⟩ := by
  change DoubleE2.swap x = x ↔ _
  constructor
  · intro h
    obtain ⟨w, hw, hn, hval⟩ := (C.doubleSwap_eq_self_iff x.val).1 (congrArg DoubleE2.val h)
    exact ⟨w, hw, hn, DoubleE2.ext hval⟩
  · rintro ⟨w, hw, hn, rfl⟩
    exact DoubleE2.ext ((C.doubleSwap_eq_self_iff _).2 ⟨w, hw, hn, rfl⟩)

theorem isCompact_doubleHpos : IsCompact (doubleHpos C) := by
  have h1 : IsCompact {a : ↥C.U | a.val ∈ C.SigmaBar} := by
    have : (Subtype.val '' {a : ↥C.U | a.val ∈ C.SigmaBar}) = C.SigmaBar := by
      ext m; simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨C.hSigma_sub h, h⟩⟩
    exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr (by rw [this]; exact C.hSigma_compact)
  exact h1.image continuous_doubleSheetPos

theorem isCompact_doubleHneg : IsCompact (doubleHneg C) :=
  (isCompact_doubleHpos (C := C)).image DoubleE2.swap.continuous

theorem doubleFixSet_subset_doubleHpos : doubleFixSet C ⊆ doubleHpos C := by
  intro x hx
  obtain ⟨w, hw, hn, rfl⟩ := (mem_doubleFixSet_iff x).1 hx
  have hmem : C.ψ w ∈ C.SigmaBar := by
    have : C.ψ w ∈ C.SigmaBar ∩ C.ψ '' collarAnnulus := by
      rw [C.hψ_inter]; exact ⟨w, ⟨hw.1, hn.le⟩, rfl⟩
    exact this.1
  exact ⟨⟨C.ψ w, C.hψ_maps hw⟩, hmem, rfl⟩

theorem doubleFixSet_subset_doubleHneg : doubleFixSet C ⊆ doubleHneg C := by
  intro x hx
  refine ⟨x, doubleFixSet_subset_doubleHpos hx, hx⟩

theorem doubleHpos_union_doubleHneg : doubleHpos C ∪ doubleHneg C = univ := by
  ext x; simp only [mem_union, mem_univ, iff_true]
  obtain ⟨⟨i⟩, a, hval⟩ := C.doubleGlueData.ι_jointly_surjective x.val
  let a' : ↥C.U := a
  have hx : x = ⟨C.doubleι i a'⟩ := DoubleE2.ext hval.symm
  have hcov : a'.val ∈ C.SigmaBar ∨ a'.val ∈ C.ψ '' collarAnnulus := by
    exact (Set.ext_iff.mp C.hψ_cover a'.val).mp a'.2
  cases i
  · rcases hcov with hsig | ⟨w, hw, hwa⟩
    · exact Or.inl ⟨a', hsig, hx.symm⟩
    · by_cases hle : ‖w‖ ≤ 3 / 2
      · have hsig : a'.val ∈ C.SigmaBar := by
          have : a'.val ∈ C.SigmaBar ∩ C.ψ '' collarAnnulus := by
            rw [C.hψ_inter]; exact ⟨w, ⟨hw.1, hle⟩, hwa⟩
          exact this.1
        exact Or.inl ⟨a', hsig, hx.symm⟩
      · have hgt : 3 / 2 < ‖w‖ := not_le.mp hle
        have hwr : collarReflect w ∈ collarAnnulus := collarReflect_mapsTo hw
        have hnr : ‖collarReflect w‖ ≤ 3 / 2 := by
          rw [norm_collarReflect]; have hw0 : 0 < ‖w‖ := by linarith [hw.1]
          rw [div_le_iff₀ hw0]; linarith
        have hsig_r : C.ψ (collarReflect w) ∈ C.SigmaBar := by
          have : C.ψ (collarReflect w) ∈ C.SigmaBar ∩ C.ψ '' collarAnnulus := by
            rw [C.hψ_inter]; exact ⟨collarReflect w, ⟨hwr.1, hnr⟩, rfl⟩
          exact this.1
        refine Or.inr ⟨doubleSheetPos ⟨C.ψ (collarReflect w), C.hψ_maps hwr⟩,
          ⟨⟨C.ψ (collarReflect w), C.hψ_maps hwr⟩, hsig_r, rfl⟩, ?_⟩
        rw [swap_doubleSheetPos, hx]
        apply DoubleE2.ext
        have ha : a' = ⟨C.ψ w, C.hψ_maps hw⟩ := Subtype.ext hwa.symm
        rw [ha]
        exact (C.doubleι_collarReflect false hw).symm
  · rcases hcov with hsig | ⟨w, hw, hwa⟩
    · refine Or.inr ⟨doubleSheetPos a', ⟨a', hsig, rfl⟩, ?_⟩
      rw [swap_doubleSheetPos, hx]; rfl
    · by_cases hle : ‖w‖ ≤ 3 / 2
      · have hsig : a'.val ∈ C.SigmaBar := by
          have : a'.val ∈ C.SigmaBar ∩ C.ψ '' collarAnnulus := by
            rw [C.hψ_inter]; exact ⟨w, ⟨hw.1, hle⟩, hwa⟩
          exact this.1
        refine Or.inr ⟨doubleSheetPos a', ⟨a', hsig, rfl⟩, ?_⟩
        rw [swap_doubleSheetPos, hx]; rfl
      · have hgt : 3 / 2 < ‖w‖ := not_le.mp hle
        have hwr : collarReflect w ∈ collarAnnulus := collarReflect_mapsTo hw
        have hnr : ‖collarReflect w‖ ≤ 3 / 2 := by
          rw [norm_collarReflect]; have hw0 : 0 < ‖w‖ := by linarith [hw.1]
          rw [div_le_iff₀ hw0]; linarith
        have hsig_r : C.ψ (collarReflect w) ∈ C.SigmaBar := by
          have : C.ψ (collarReflect w) ∈ C.SigmaBar ∩ C.ψ '' collarAnnulus := by
            rw [C.hψ_inter]; exact ⟨collarReflect w, ⟨hwr.1, hnr⟩, rfl⟩
          exact this.1
        refine Or.inl ⟨⟨C.ψ (collarReflect w), C.hψ_maps hwr⟩, hsig_r, ?_⟩
        rw [hx]; apply DoubleE2.ext
        have ha : a' = ⟨C.ψ w, C.hψ_maps hw⟩ := Subtype.ext hwa.symm
        rw [ha]
        exact (C.doubleι_collarReflect true hw).symm

theorem doubleHpos_inter_doubleHneg : doubleHpos C ∩ doubleHneg C = doubleFixSet C := by
  ext x; constructor
  · rintro ⟨⟨a, ha, rfl⟩, ⟨y, ⟨b, hb, rfl⟩, hswap⟩⟩
    rw [swap_doubleSheetPos] at hswap
    have hrel : (b, a) ∈ C.doubleGlueData.chartRel ⟨true⟩ ⟨false⟩ :=
      (C.doubleGlueData.mem_chartRel_iff (p := (b, a))).2 (congrArg DoubleE2.val hswap)
    obtain ⟨z, hz1, hz2⟩ := C.doubleGlueData.mem_chartRel_iff_exists.1 hrel
    let z' : ↥(C.doubleVOpen ⟨true⟩ ⟨false⟩) := z
    have hne : (⟨true⟩ : ULift.{u} Bool) ≠ ⟨false⟩ := by decide
    obtain ⟨⟨w, hw⟩, hwx⟩ := z'.2.resolve_left hne
    have hzb : z'.1 = b := hz1
    have hinv_eq : C.ψ (collarReflect w) = a.val := by
      have h1 : (C.collarInvolution ⟨z'.1, z'.2.resolve_left hne⟩).1 = a :=
        (C.doubleGlueData_t_val_ne hne z').symm.trans hz2
      have hz_eq : (⟨z'.1, z'.2.resolve_left hne⟩ : ↥C.collarOpen) =
          ⟨⟨C.ψ w, C.hψ_maps hw⟩, ⟨⟨w, hw⟩, rfl⟩⟩ := Subtype.ext hwx.symm
      rw [hz_eq, C.collarInvolution_apply_ψ hw] at h1
      exact congrArg Subtype.val h1
    have hwb : C.ψ w = b.val := congrArg Subtype.val (hwx.trans hzb)
    have hw_le : ‖w‖ ≤ 3 / 2 := by
      have hmem : C.ψ w ∈ C.SigmaBar ∩ C.ψ '' collarAnnulus :=
        ⟨hwb.symm ▸ hb, w, hw, rfl⟩
      rw [C.hψ_inter] at hmem
      obtain ⟨w', hw', heq⟩ := hmem
      have : w' = w := congrArg Subtype.val (C.hψ_emb.injective
        (a₁ := ⟨w', ⟨hw'.1, by linarith [hw'.2]⟩⟩) (a₂ := ⟨w, hw⟩) (Subtype.ext heq))
      rw [← this]; exact hw'.2
    have hwr_le : ‖collarReflect w‖ ≤ 3 / 2 := by
      have hwr := collarReflect_mapsTo hw
      have hmem : C.ψ (collarReflect w) ∈ C.SigmaBar ∩ C.ψ '' collarAnnulus :=
        ⟨hinv_eq.symm ▸ ha, collarReflect w, hwr, rfl⟩
      rw [C.hψ_inter] at hmem
      obtain ⟨w', hw', heq⟩ := hmem
      have : w' = collarReflect w := congrArg Subtype.val (C.hψ_emb.injective
        (a₁ := ⟨w', ⟨hw'.1, by linarith [hw'.2]⟩⟩) (a₂ := ⟨collarReflect w, hwr⟩) (Subtype.ext heq))
      rw [← this]; exact hw'.2
    have hnorm : ‖w‖ = 3 / 2 := by
      rw [norm_collarReflect] at hwr_le
      have hw0 : 0 < ‖w‖ := by linarith [hw.1]
      have hge : 3 / 2 ≤ ‖w‖ := by rw [div_le_iff₀ hw0] at hwr_le; linarith
      linarith
    have hw_fix : collarReflect w = w := (collarReflect_eq_self_iff hw).2 hnorm
    rw [mem_doubleFixSet_iff]
    refine ⟨w, hw, hnorm, congrArg doubleSheetPos (Subtype.ext ?_)⟩
    rw [← hinv_eq, hw_fix]
  · intro hx; exact ⟨doubleFixSet_subset_doubleHpos hx, doubleFixSet_subset_doubleHneg hx⟩

theorem isOpen_doubleHpos_diff_fix : IsOpen (doubleHpos C \ doubleFixSet C) := by
  have heq : doubleHpos C \ doubleFixSet C = (doubleHneg C)ᶜ := by
    ext x; constructor
    · rintro ⟨hp, hnf⟩ hn; exact hnf ((doubleHpos_inter_doubleHneg (C := C)) ▸ ⟨hp, hn⟩)
    · intro hnn
      have hu : x ∈ doubleHpos C ∪ doubleHneg C := by rw [doubleHpos_union_doubleHneg (C := C)]; trivial
      refine ⟨hu.resolve_right hnn, fun hf ↦ hnn (doubleFixSet_subset_doubleHneg hf)⟩
  rw [heq]; exact (isCompact_doubleHneg (C := C)).isClosed.isOpen_compl

theorem isOpen_doubleHneg_diff_fix : IsOpen (doubleHneg C \ doubleFixSet C) := by
  have heq : doubleHneg C \ doubleFixSet C = (doubleHpos C)ᶜ := by
    ext x; constructor
    · rintro ⟨hn, hnf⟩ hp; exact hnf ((doubleHpos_inter_doubleHneg (C := C)) ▸ ⟨hp, hn⟩)
    · intro hnp
      have hu : x ∈ doubleHpos C ∪ doubleHneg C := by rw [doubleHpos_union_doubleHneg (C := C)]; trivial
      refine ⟨hu.resolve_left hnp, fun hf ↦ hnp (doubleFixSet_subset_doubleHpos hf)⟩
  rw [heq]; exact (isCompact_doubleHpos (C := C)).isClosed.isOpen_compl

theorem xPos_mem_doubleHpos_diff_fix (S : C.SymmetricFlatMetricData) :
    S.xPos ∈ doubleHpos C \ doubleFixSet C := by
  obtain ⟨x₀, hx₀, hx_val⟩ := S.hxPos_mem_sigma
  refine ⟨⟨⟨x₀, C.hSigma_sub hx₀⟩, hx₀, DoubleE2.ext hx_val.symm⟩, ?_⟩
  intro hf
  obtain ⟨w, hw, _, hxw⟩ := (mem_doubleFixSet_iff S.xPos).1 hf
  exact S.hxPos_not_collar w hw (congrArg DoubleE2.val hxw)

theorem xNeg_mem_doubleHneg_diff_fix (S : C.SymmetricFlatMetricData) :
    S.xNeg ∈ doubleHneg C \ doubleFixSet C := by
  have h1 := xPos_mem_doubleHpos_diff_fix S
  refine ⟨⟨S.xPos, h1.1, S.hx_swap⟩, fun hf ↦ h1.2 ?_⟩
  change DoubleE2.swap S.xPos = S.xPos
  have h2 : DoubleE2.swap S.xNeg = S.xNeg := hf
  rw [← S.hx_swap, DoubleE2.swap_involutive] at h2
  exact h2.symm

/-- **Exact sign of `greenFn S`**: negative on `Hpos \ {xPos, Fix}`, zero on `Fix`,
positive on `Hneg \ {xNeg, Fix}`. -/
theorem greenFn_sign_trichotomy [ConnectedSpace (DoubleE2 C)]
    [FiniteCWType ↥C.SigmaBar] (hSigma_euler : eulerChar ↥C.SigmaBar = 1)
    (S : C.SymmetricFlatMetricData) :
    (∀ x ∈ doubleHpos C, x ≠ S.xPos → x ∉ doubleFixSet C → greenFn S x < 0) ∧
    (∀ x ∈ doubleHneg C, x ≠ S.xNeg → x ∉ doubleFixSet C → 0 < greenFn S x) ∧
    (∀ x : DoubleE2 C, x ≠ S.xPos → x ≠ S.xNeg → (greenFn S x = 0 ↔ x ∈ doubleFixSet C)) := by
  obtain ⟨ζ_pos, δ₀, hδ₀_pos, hxp_src, hxp_c, hxp_sub, hδ₀_tgt, hxp_green, _⟩ :=
    exists_pole_normal_chart S
  have hζ_ri : ∀ {y : E2}, y ∈ ζ_pos.target →
      ζ_pos.toPartialEquiv (ζ_pos.symm.toPartialEquiv y) = y := fun hy ↦
    ζ_pos.toPartialEquiv.right_inv hy
  have hζ_li : ∀ {x : DoubleE2 C}, x ∈ ζ_pos.source →
      ζ_pos.symm.toPartialEquiv (ζ_pos.toPartialEquiv x) = x := fun hx ↦
    ζ_pos.toPartialEquiv.left_inv hx
  have hζ_0 : ζ_pos.symm.toPartialEquiv 0 = S.xPos := by
    have h1 := hζ_li hxp_src; rwa [hxp_c] at h1
  let r₀ : ℝ := min (δ₀ / 2) (Real.exp (-1))
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (Real.exp_pos _)
  have hr₀_lt_δ₀ : r₀ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hB₀_sub : ζ_pos.symm '' ball (0 : E2) r₀ ⊆ doubleHpos C \ doubleFixSet C := by
    have hball_sub_V : ζ_pos.symm '' ball (0 : E2) r₀ ⊆ S.VPos := by
      rintro _ ⟨y, hy, rfl⟩
      have hyt : y ∈ ζ_pos.target := hδ₀_tgt (ball_subset_closedBall (ball_subset_ball hr₀_lt_δ₀.le hy))
      have hxs : ζ_pos.symm y ∈ ζ_pos.source := ζ_pos.map_target hyt
      obtain ⟨z, hz, heqz⟩ := hxp_sub hxs
      rw [← heqz]
      have hzt : z ∈ S.zPos.target := S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hz
      exact S.hzPos_source ▸ S.zPos.map_target hzt
    have hdisj_fix : Disjoint (ζ_pos.symm '' ball (0 : E2) r₀) (doubleFixSet C) := by
      rw [Set.disjoint_left]
      intro x hx hf
      have hxV : x ∈ S.VPos := hball_sub_V hx
      have hfx : DoubleE2.swap x = x := hf
      exact S.hV_disjoint.le_bot ⟨hxV, x, hxV, hfx⟩
    have hconn : IsPreconnected (ζ_pos.symm '' ball (0 : E2) r₀) :=
      (convex_ball (0 : E2) r₀).isPreconnected.image _
        (ζ_pos.contMDiffOn_invFun.continuousOn.mono
          ((ball_subset_ball hr₀_lt_δ₀.le).trans (ball_subset_closedBall.trans hδ₀_tgt)))
    have hsub_u : ζ_pos.symm '' ball (0 : E2) r₀ ⊆
        (doubleHpos C \ doubleFixSet C) ∪ (doubleHneg C \ doubleFixSet C) := by
      intro x hx
      have hu : x ∈ doubleHpos C ∪ doubleHneg C := by rw [doubleHpos_union_doubleHneg (C := C)]; trivial
      rcases hu with hp | hn
      · exact Or.inl ⟨hp, hdisj_fix.notMem_of_mem_left hx⟩
      · exact Or.inr ⟨hn, hdisj_fix.notMem_of_mem_left hx⟩
    have hdisj_h : Disjoint (doubleHpos C \ doubleFixSet C) (doubleHneg C \ doubleFixSet C) := by
      rw [Set.disjoint_left]; intro x hp hn
      exact hp.2 ((doubleHpos_inter_doubleHneg (C := C)) ▸ ⟨hp.1, hn.1⟩)
    have hxp_in : S.xPos ∈ (ζ_pos.symm '' ball (0 : E2) r₀) ∩ (doubleHpos C \ doubleFixSet C) :=
      ⟨⟨0, mem_ball_self hr₀_pos, hζ_0⟩, xPos_mem_doubleHpos_diff_fix S⟩
    exact hconn.subset_left_of_subset_union
      (isOpen_doubleHpos_diff_fix (C := C)) (isOpen_doubleHneg_diff_fix (C := C))
      (fun _ h1 h2 a ha ↦ hdisj_h.le_bot ⟨h1 ha, h2 ha⟩)
      hsub_u ⟨S.xPos, hxp_in⟩
  have hB₀_open : IsOpen (ζ_pos.symm '' ball (0 : E2) r₀) := by
    have heq : ζ_pos.symm '' ball (0 : E2) r₀ = ζ_pos.source ∩ ζ_pos ⁻¹' ball (0 : E2) r₀ := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩
        have hyt : y ∈ ζ_pos.target := hδ₀_tgt (ball_subset_closedBall (ball_subset_ball hr₀_lt_δ₀.le hy))
        refine ⟨ζ_pos.map_target hyt, ?_⟩
        change ζ_pos.toPartialEquiv (ζ_pos.symm.toPartialEquiv y) ∈ ball 0 r₀
        rw [hζ_ri hyt]; exact hy
      · rintro ⟨hxs, hx⟩; exact ⟨ζ_pos x, hx, hζ_li hxs⟩
    rw [heq]
    exact ζ_pos.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage ζ_pos.open_source isOpen_ball
  let K : Set (DoubleE2 C) := doubleHpos C \ ζ_pos.symm '' ball (0 : E2) r₀
  have hK_comp : IsCompact K := (isCompact_doubleHpos (C := C)).diff hB₀_open
  have hK_ne : K.Nonempty := by
    -- `doubleFixSet` is nonempty because `C.hψ_maps` maps `(3/2 : ℂ) ∈ collarAnnulus` into it
    have h32 : ((3 / 2 : ℝ) : ℂ) ∈ collarAnnulus := by
      simp [collarAnnulus]; norm_num
    refine ⟨doubleSheetPos ⟨C.ψ ((3 / 2 : ℝ) : ℂ), C.hψ_maps h32⟩, ?_, ?_⟩
    · exact doubleFixSet_subset_doubleHpos ((mem_doubleFixSet_iff _).2
        ⟨((3 / 2 : ℝ) : ℂ), h32, by simp, rfl⟩)
    · intro hmem
      exact (hB₀_sub hmem).2 ((mem_doubleFixSet_iff _).2
        ⟨((3 / 2 : ℝ) : ℂ), h32, by simp, rfl⟩)
  have hK_cont : ContinuousOn (greenFn S) K := fun x hx ↦ by
    have hxp : x ≠ S.xPos := fun h ↦ hx.2 ⟨0, mem_ball_self hr₀_pos, hζ_0.trans h.symm⟩
    have hxn : x ≠ S.xNeg := fun h ↦ by
      have := xNeg_mem_doubleHneg_diff_fix S
      rw [← h] at this
      exact this.2 ((doubleHpos_inter_doubleHneg (C := C)) ▸ ⟨hx.1, this.1⟩)
    exact (contMDiffAt_greenFn S hxp hxn).continuousAt.continuousWithinAt
  have hmvf_zero_of_locMax : ∀ {x : DoubleE2 C}, x ≠ S.xPos → x ≠ S.xNeg →
      IsLocalMax (greenFn S) x → mvfderiv I2 (greenFn S) x = 0 := by
    intro x hxp hxn hlm
    let c := chartAt E2 x
    have hx_src : x ∈ c.source := mem_chart_source E2 x
    have hlm_c : IsLocalMax (greenFn S ∘ c.symm) (c x) := by
      have ht : Filter.Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
        have hcont : ContinuousAt c.symm (c x) := c.continuousAt_symm (c.map_source hx_src)
        rw [ContinuousAt, c.left_inv hx_src] at hcont
        exact hcont
      filter_upwards [ht.eventually hlm] with y hy
      simpa [c.left_inv hx_src] using hy
    have hfd0 : fderiv ℝ (greenFn S ∘ c.symm) (c x) = 0 := hlm_c.fderiv_eq_zero
    have hev : (greenFn S ∘ c.symm) ∘ c =ᶠ[𝓝 x] greenFn S := by
      filter_upwards [c.open_source.mem_nhds hx_src] with q hq
      simp [c.left_inv hq]
    have hd_cs : MDifferentiableAt I2 IR (greenFn S ∘ c.symm) (c x) := by
      have h1 : MDifferentiableAt I2 IR (greenFn S) (c.symm (c x)) := by
        rw [c.left_inv hx_src]; exact (contMDiffAt_greenFn S hxp hxn).mdifferentiableAt (by simp)
      have h2 : MDifferentiableAt I2 I2 c.symm (c x) :=
        ((contMDiffOn_chart_symm (I := I2) (n := ∞) (x := x)).contMDiffAt
          (c.open_target.mem_nhds (c.map_source hx_src))).mdifferentiableAt (by simp)
      exact h1.comp (c x) h2
    have hd_c : MDifferentiableAt I2 I2 c x :=
      ((contMDiffOn_chart (I := I2) (n := ∞) (x := x)).contMDiffAt
        (c.open_source.mem_nhds hx_src)).mdifferentiableAt (by simp)
    have hmf0 : mfderiv I2 IR (greenFn S ∘ c.symm) (c x) = 0 := by
      rw [mfderiv_eq_fderiv]; exact hfd0
    have hcomp := mfderiv_comp x hd_cs hd_c
    rw [Filter.EventuallyEq.mfderiv_eq hev, hmf0, ContinuousLinearMap.zero_comp] at hcomp
    exact hcomp
  obtain ⟨p₀, hp₀K, hp₀max⟩ := hK_comp.exists_isMaxOn hK_ne hK_cont
  have hmax_le : greenFn S p₀ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hp₀_nf : p₀ ∉ doubleFixSet C := fun hf ↦ by
      have := greenFn_eq_zero_of_swap_eq_self S hf; linarith
    have hp₀_out : p₀ ∉ ζ_pos.symm '' closedBall (0 : E2) r₀ := by
      rintro ⟨y, hy, rfl⟩
      have hne0 : y ≠ 0 := fun h0 ↦ hp₀K.2 ⟨0, mem_ball_self hr₀_pos, by rw [h0]⟩
      have hyt : y ∈ ζ_pos.target := hδ₀_tgt (closedBall_subset_closedBall hr₀_lt_δ₀.le hy)
      have hg := hxp_green y hyt hne0
      have hlog : Real.log ‖y‖ ≤ -1 := by
        calc Real.log ‖y‖ ≤ Real.log r₀ := Real.log_le_log (norm_pos_iff.mpr hne0) (mem_closedBall_zero_iff.mp hy)
          _ ≤ Real.log (Real.exp (-1)) := Real.log_le_log hr₀_pos (min_le_right _ _)
          _ = -1 := Real.log_exp _
      linarith
    have hU_open : IsOpen ((doubleHpos C \ doubleFixSet C) \ ζ_pos.symm '' closedBall (0 : E2) r₀) := by
      have hcl : IsClosed (ζ_pos.symm '' closedBall (0 : E2) r₀) :=
        ((isCompact_closedBall (0 : E2) r₀).image_of_continuousOn
          (ζ_pos.contMDiffOn_invFun.continuousOn.mono
            ((closedBall_subset_closedBall hr₀_lt_δ₀.le).trans hδ₀_tgt))).isClosed
      exact (isOpen_doubleHpos_diff_fix (C := C)).sdiff hcl
    have hp₀_in : p₀ ∈ (doubleHpos C \ doubleFixSet C) \ ζ_pos.symm '' closedBall (0 : E2) r₀ :=
      ⟨⟨hp₀K.1, hp₀_nf⟩, hp₀_out⟩
    have hloc_max : IsLocalMax (greenFn S) p₀ := by
      filter_upwards [hU_open.mem_nhds hp₀_in] with q hq
      exact hp₀max ⟨hq.1.1, fun hB ↦ hq.2 (image_mono ball_subset_closedBall hB)⟩
    have hxp : p₀ ≠ S.xPos := fun h ↦ hp₀K.2 ⟨0, mem_ball_self hr₀_pos, hζ_0.trans h.symm⟩
    have hxn : p₀ ≠ S.xNeg := fun h ↦ by
      have := xNeg_mem_doubleHneg_diff_fix S; rw [← h] at this
      exact this.2 ((doubleHpos_inter_doubleHneg (C := C)) ▸ ⟨hp₀K.1, this.1⟩)
    let := doubleRiemannianBundle S
    exact greenFn_mgradient_ne_zero S hSigma_euler hxp hxn
      (TauCeti.Manifold.mgradient_eq_zero_iff.mpr (hmvf_zero_of_locMax hxp hxn hloc_max))
  have hneg : ∀ x ∈ doubleHpos C, x ≠ S.xPos → x ∉ doubleFixSet C → greenFn S x < 0 := by
    intro x hx hxp hxf
    have hle : greenFn S x ≤ 0 := by
      by_cases hB : x ∈ ζ_pos.symm '' ball (0 : E2) r₀
      · obtain ⟨y, hy, rfl⟩ := hB
        have hne0 : y ≠ 0 := fun h0 ↦ hxp (by rw [h0]; exact hζ_0)
        have hyt : y ∈ ζ_pos.target := hδ₀_tgt (ball_subset_closedBall (ball_subset_ball hr₀_lt_δ₀.le hy))
        rw [hxp_green y hyt hne0]
        calc Real.log ‖y‖ ≤ Real.log r₀ := Real.log_le_log (norm_pos_iff.mpr hne0) (mem_ball_zero_iff.mp hy).le
          _ ≤ Real.log (Real.exp (-1)) := Real.log_le_log hr₀_pos (min_le_right _ _)
          _ = -1 := Real.log_exp _
          _ ≤ 0 := by norm_num
      · exact (hp₀max ⟨hx, hB⟩).trans hmax_le
    rcases hle.lt_or_eq with hlt | heq0
    · exact hlt
    · -- `x` would be an interior local max of `greenFn S` on `doubleHpos \ doubleFixSet`
      exfalso
      have hxn : x ≠ S.xNeg := fun h ↦ by
        have := xNeg_mem_doubleHneg_diff_fix S; rw [← h] at this
        exact this.2 ((doubleHpos_inter_doubleHneg (C := C)) ▸ ⟨hx, this.1⟩)
      have hloc_max : IsLocalMax (greenFn S) x := by
        filter_upwards [((isOpen_doubleHpos_diff_fix (C := C)).inter isClosed_singleton.isOpen_compl).mem_nhds
          ⟨⟨hx, hxf⟩, hxp⟩] with q ⟨hq, hqp⟩
        by_cases hB : q ∈ ζ_pos.symm '' ball (0 : E2) r₀
        · obtain ⟨y, hy, rfl⟩ := hB
          have hne0 : y ≠ 0 := fun h0 ↦ hqp (by rw [h0]; exact hζ_0)
          have hyt : y ∈ ζ_pos.target := hδ₀_tgt (ball_subset_closedBall (ball_subset_ball hr₀_lt_δ₀.le hy))
          rw [hxp_green y hyt hne0, heq0]
          calc Real.log ‖y‖ ≤ Real.log r₀ := Real.log_le_log (norm_pos_iff.mpr hne0) (mem_ball_zero_iff.mp hy).le
            _ ≤ Real.log (Real.exp (-1)) := Real.log_le_log hr₀_pos (min_le_right _ _)
            _ = -1 := Real.log_exp _
            _ ≤ 0 := by norm_num
        · rw [heq0]; exact (hp₀max ⟨hq.1, hB⟩).trans hmax_le
      let := doubleRiemannianBundle S
      exact greenFn_mgradient_ne_zero S hSigma_euler hxp hxn
        (TauCeti.Manifold.mgradient_eq_zero_iff.mpr (hmvf_zero_of_locMax hxp hxn hloc_max))
  have hpos : ∀ x ∈ doubleHneg C, x ≠ S.xNeg → x ∉ doubleFixSet C → 0 < greenFn S x := by
    intro x hx hxn hxf
    obtain ⟨y, hy, rfl⟩ := hx
    have hys : y ≠ S.xPos := fun h ↦ hxn (by rw [h, S.hx_swap])
    have hyf : y ∉ doubleFixSet C := fun h ↦ hxf (by
      change DoubleE2.swap (DoubleE2.swap y) = DoubleE2.swap y
      rw [h]; exact h)
    have hlt := hneg y hy hys hyf
    rw [greenFn_swap]; linarith
  refine ⟨hneg, hpos, fun x hxp hxn ↦ ⟨fun h0 ↦ ?_, fun hf ↦ greenFn_eq_zero_of_swap_eq_self S hf⟩⟩
  by_contra hnf
  have hu : x ∈ doubleHpos C ∪ doubleHneg C := by rw [doubleHpos_union_doubleHneg (C := C)]; trivial
  rcases hu with hp | hn
  · linarith [hneg x hp hxp hnf]
  · linarith [hpos x hn hxn hnf]

set_option maxHeartbeats 800000 in
/-- **Sublevel-to-ball diffeomorphism (Step D1)**: using the normalized descending gradient flow
of a smoothly pole-capped `greenFn S`, constructs an open neighborhood `Ω` of `doubleHpos C`
(avoiding `S.xNeg`) and a smooth diffeomorphism `Ψ : ball (0 : ℂ) (exp ε₀) ≃ₘ⟮IC, I2⟯ Ω` with
`‖Ψ.symm x‖ = exp (greenFn S x)` for all `x ∈ Ω \ {S.xPos}`, mapping `ball 0 1` onto
`doubleHpos C \ doubleFixSet C` and `sphere 0 1` onto `doubleFixSet C`. -/
theorem exists_greenFn_flow_diffeomorph [ConnectedSpace (DoubleE2 C)]
    [FiniteCWType ↥C.SigmaBar] (hSigma_euler : eulerChar ↥C.SigmaBar = 1)
    (S : C.SymmetricFlatMetricData) :
    ∃ (Ω : Set (DoubleE2 C)) (ε₀ : ℝ) (hΩ_open : IsOpen Ω),
      letI : ChartedSpace ℂ ↥(ball (0 : ℂ) (Real.exp ε₀)) :=
        TopologicalSpace.Opens.instChartedSpace (s := ⟨ball (0 : ℂ) (Real.exp ε₀), isOpen_ball⟩)
      letI : ChartedSpace E2 ↥Ω :=
        TopologicalSpace.Opens.instChartedSpace (s := ⟨Ω, hΩ_open⟩)
      ∃ (Ψ : Diffeomorph IC I2 ↥(ball (0 : ℂ) (Real.exp ε₀)) ↥Ω ∞),
      0 < ε₀ ∧
      doubleHpos C ⊆ Ω ∧
      S.xNeg ∉ Ω ∧
      S.xPos ∈ Ω ∧
      (Ψ ⟨0, mem_ball_self (Real.exp_pos ε₀)⟩).val = S.xPos ∧
      (∀ x : ↥Ω, x.val ≠ S.xPos → ‖(Ψ.symm x).val‖ = Real.exp (greenFn S x.val)) ∧
      (∀ x : ↥Ω, ‖(Ψ.symm x).val‖ = 1 ↔ x.val ∈ doubleFixSet C) ∧
      (∀ x : ↥Ω, ‖(Ψ.symm x).val‖ < 1 ↔ x.val ∈ doubleHpos C \ doubleFixSet C) := by
  classical
  have ⟨hneg, hpos, _⟩ := greenFn_sign_trichotomy hSigma_euler S
  obtain ⟨ζ_pos, δ₀, hδ₀_pos, hxp_src, hxp_c, hxp_sub, hδ₀_tgt, hxp_green, lam, hlam_pos, hconf⟩ :=
    exists_pole_normal_chart S
  have hζ_ri : ∀ {y : E2}, y ∈ ζ_pos.target →
      ζ_pos.toPartialEquiv (ζ_pos.symm.toPartialEquiv y) = y := fun hy ↦
    ζ_pos.toPartialEquiv.right_inv hy
  have hζ_li : ∀ {x : DoubleE2 C}, x ∈ ζ_pos.source →
      ζ_pos.symm.toPartialEquiv (ζ_pos.toPartialEquiv x) = x := fun hx ↦
    ζ_pos.toPartialEquiv.left_inv hx
  have hζ_0 : ζ_pos.symm.toPartialEquiv 0 = S.xPos := by
    have h1 := hζ_li hxp_src; rwa [hxp_c] at h1
  -- Construct `ζ_neg := ζ_pos ∘ DoubleE2.swap` around `S.xNeg`.
  let ζ_neg_pe : PartialEquiv (DoubleE2 C) E2 :=
    { toFun := fun q ↦ ζ_pos (DoubleE2.swap q)
      invFun := fun y ↦ DoubleE2.swap (ζ_pos.symm y)
      source := DoubleE2.swap ⁻¹' ζ_pos.source
      target := ζ_pos.target
      map_source' := fun _ hq ↦ ζ_pos.map_source hq
      map_target' := fun y hy ↦ by
        show DoubleE2.swap (DoubleE2.swap (ζ_pos.symm y)) ∈ ζ_pos.source
        rw [DoubleE2.swap_involutive]; exact ζ_pos.map_target hy
      left_inv' := fun q hq ↦ by
        rw [hζ_li hq, DoubleE2.swap_involutive]
      right_inv' := fun y hy ↦ by
        rw [DoubleE2.swap_involutive, hζ_ri hy] }
  let ζ_neg : PartialDiffeomorph I2 I2 (DoubleE2 C) E2 ∞ :=
    { toPartialEquiv := ζ_neg_pe
      open_source := ζ_pos.open_source.preimage DoubleE2.swap.continuous
      open_target := ζ_pos.open_target
      contMDiffOn_toFun := ζ_pos.contMDiffOn_toFun.comp DoubleE2.swap.contMDiff.contMDiffOn (fun _ h ↦ h)
      contMDiffOn_invFun := DoubleE2.swap.contMDiff.comp_contMDiffOn ζ_pos.contMDiffOn_invFun }
  have hζn_ri : ∀ {y : E2}, y ∈ ζ_pos.target →
      ζ_neg.toPartialEquiv (ζ_neg.symm.toPartialEquiv y) = y := fun hy ↦
    ζ_neg.toPartialEquiv.right_inv hy
  -- Step 1: Choose `δ₁ > 0` so `{x ≠ S.xPos | greenFn S x ≤ log δ₁} = ζ_pos.symm '' (closedBall 0 δ₁ \ {0})`.
  let r₀ : ℝ := min (δ₀ / 2) (Real.exp (-2))
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (Real.exp_pos _)
  have hr₀_lt_δ₀ : r₀ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hB_open : ∀ r : ℝ, 0 < r → r ≤ δ₀ → IsOpen (ζ_pos.symm '' ball (0 : E2) r) := fun r _ hr ↦ by
    have heq : ζ_pos.symm '' ball (0 : E2) r = ζ_pos.source ∩ ζ_pos ⁻¹' ball (0 : E2) r := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩
        have hyt : y ∈ ζ_pos.target := hδ₀_tgt (ball_subset_closedBall (ball_subset_ball hr hy))
        refine ⟨ζ_pos.map_target hyt, ?_⟩
        change ζ_pos.toPartialEquiv (ζ_pos.symm.toPartialEquiv y) ∈ ball 0 r
        rw [hζ_ri hyt]; exact hy
      · rintro ⟨hxs, hx⟩; exact ⟨ζ_pos x, hx, hζ_li hxs⟩
    rw [heq]; exact ζ_pos.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage ζ_pos.open_source isOpen_ball
  have hBn_open : ∀ r : ℝ, 0 < r → r ≤ δ₀ → IsOpen (ζ_neg.symm '' ball (0 : E2) r) := fun r hr hle ↦ by
    have heq : ζ_neg.symm '' ball (0 : E2) r = DoubleE2.swap '' (ζ_pos.symm '' ball (0 : E2) r) := by
      ext x; simp [ζ_neg, ζ_neg_pe]
    rw [heq]; exact (DoubleE2.swap.toHomeomorph).isOpenEmbedding.isOpen_iff_image_isOpen.mp (hB_open r hr hle)
  have hB_sub_V : ∀ r : ℝ, r ≤ δ₀ → ζ_pos.symm '' ball (0 : E2) r ⊆ S.VPos := fun r hr _ ⟨y, hy, heq⟩ ↦ by
    rw [← heq]
    have hyt : y ∈ ζ_pos.target := hδ₀_tgt (ball_subset_closedBall (ball_subset_ball hr hy))
    obtain ⟨z, hz, heq'⟩ := hxp_sub (ζ_pos.map_target hyt)
    change S.zPos.symm.toPartialEquiv z = ζ_pos.symm.toPartialEquiv y at heq'
    rw [← heq']
    exact S.hzPos_source ▸ S.zPos.map_target (S.hzPos_target.symm ▸ ball_subset_ball (by norm_num) hz)
  have hB_sub_Hpos : ∀ r : ℝ, 0 < r → r ≤ δ₀ → ζ_pos.symm '' ball (0 : E2) r ⊆ doubleHpos C \ doubleFixSet C :=
    fun r hr hle ↦ by
      have hdisj_fix : Disjoint (ζ_pos.symm '' ball (0 : E2) r) (doubleFixSet C) :=
        Set.disjoint_left.mpr fun x hx hf ↦ S.hV_disjoint.le_bot ⟨hB_sub_V r hle hx, x, hB_sub_V r hle hx, hf⟩
      have hconn : IsPreconnected (ζ_pos.symm '' ball (0 : E2) r) :=
        (convex_ball (0 : E2) r).isPreconnected.image _
          (ζ_pos.contMDiffOn_invFun.continuousOn.mono ((ball_subset_ball hle).trans (ball_subset_closedBall.trans hδ₀_tgt)))
      have hdisj_h : Disjoint (doubleHpos C \ doubleFixSet C) (doubleHneg C \ doubleFixSet C) :=
        Set.disjoint_left.mpr fun x hp hn ↦ hp.2 ((doubleHpos_inter_doubleHneg (C := C)) ▸ ⟨hp.1, hn.1⟩)
      refine hconn.subset_left_of_subset_union
        (isOpen_doubleHpos_diff_fix (C := C)) (isOpen_doubleHneg_diff_fix (C := C))
        (fun _ h1 h2 a ha ↦ hdisj_h.le_bot ⟨h1 ha, h2 ha⟩)
        (fun x hx ↦ by
          have hu : x ∈ doubleHpos C ∪ doubleHneg C := by rw [doubleHpos_union_doubleHneg (C := C)]; trivial
          rcases hu with hp | hn
          · exact Or.inl ⟨hp, hdisj_fix.notMem_of_mem_left hx⟩
          · exact Or.inr ⟨hn, hdisj_fix.notMem_of_mem_left hx⟩)
        ⟨S.xPos, ⟨0, mem_ball_self hr, hζ_0⟩, xPos_mem_doubleHpos_diff_fix S⟩
  have hBn_sub_Hneg : ∀ r : ℝ, 0 < r → r ≤ δ₀ → ζ_neg.symm '' ball (0 : E2) r ⊆ doubleHneg C \ doubleFixSet C :=
    fun r hr hle x hx ↦ by
      obtain ⟨y, hy, rfl⟩ := hx
      have hp := hB_sub_Hpos r hr hle ⟨y, hy, rfl⟩
      refine ⟨⟨ζ_pos.symm y, hp.1, rfl⟩, fun hf ↦ hp.2 ?_⟩
      have h1 : DoubleE2.swap (DoubleE2.swap (ζ_pos.symm y)) = DoubleE2.swap (ζ_pos.symm y) := hf
      rw [DoubleE2.swap_involutive] at h1; exact h1.symm
  have hdisj_BB : ∀ r : ℝ, r ≤ δ₀ → Disjoint (ζ_pos.symm '' ball (0 : E2) r) (ζ_neg.symm '' ball (0 : E2) r) :=
    fun r hle ↦ Set.disjoint_left.mpr fun x h1 h2 ↦ by
      obtain ⟨y, hy, rfl⟩ := h2
      exact S.hV_disjoint.le_bot ⟨hB_sub_V r hle h1, ζ_pos.symm y, hB_sub_V r hle ⟨y, hy, rfl⟩, rfl⟩
  let K₀ : Set (DoubleE2 C) := doubleHpos C \ ζ_pos.symm '' ball (0 : E2) r₀
  have hK₀_comp : IsCompact K₀ := (isCompact_doubleHpos (C := C)).diff (hB_open r₀ hr₀_pos hr₀_lt_δ₀.le)
  have hK₀_cont : ContinuousOn (greenFn S) K₀ := fun x hx ↦ by
    have hxp : x ≠ S.xPos := fun h ↦ hx.2 ⟨0, mem_ball_self hr₀_pos, hζ_0.trans h.symm⟩
    have hxn : x ≠ S.xNeg := fun h ↦ by
      have := xNeg_mem_doubleHneg_diff_fix S; rw [← h] at this
      exact this.2 ((doubleHpos_inter_doubleHneg (C := C)) ▸ ⟨hx.1, this.1⟩)
    exact (contMDiffAt_greenFn S hxp hxn).continuousAt.continuousWithinAt
  have hK₀_ne : K₀.Nonempty := by
    have h32 : ((3 / 2 : ℝ) : ℂ) ∈ collarAnnulus := by simp [collarAnnulus]; norm_num
    have hfix : doubleSheetPos ⟨C.ψ ((3 / 2 : ℝ) : ℂ), C.hψ_maps h32⟩ ∈ doubleFixSet C :=
      (mem_doubleFixSet_iff _).2 ⟨((3 / 2 : ℝ) : ℂ), h32, by simp, rfl⟩
    exact ⟨_, doubleFixSet_subset_doubleHpos hfix, fun hB ↦ (hB_sub_Hpos r₀ hr₀_pos hr₀_lt_δ₀.le hB).2 hfix⟩
  obtain ⟨q₀, _, hq₀_min⟩ := hK₀_comp.exists_isMinOn hK₀_ne hK₀_cont
  let δ₁ : ℝ := min r₀ (Real.exp (greenFn S q₀ - 1))
  have hδ₁_pos : 0 < δ₁ := lt_min hr₀_pos (Real.exp_pos _)
  have hδ₁_le_r₀ : δ₁ ≤ r₀ := min_le_left _ _
  have hδ₁_lt_δ₀ : δ₁ < δ₀ := lt_of_le_of_lt hδ₁_le_r₀ hr₀_lt_δ₀
  have hlog_δ₁_lt : Real.log δ₁ < -1 := by
    calc Real.log δ₁ ≤ Real.log r₀ := Real.log_le_log hδ₁_pos hδ₁_le_r₀
      _ ≤ Real.log (Real.exp (-2)) := Real.log_le_log hr₀_pos (min_le_right _ _)
      _ = -2 := Real.log_exp _
      _ < -1 := by norm_num
  have hlog_δ₁_neg : Real.log δ₁ < 0 := by linarith [hlog_δ₁_lt]
  have hsublevel_pos : ∀ {x : DoubleE2 C}, x ≠ S.xPos → x ≠ S.xNeg →
      greenFn S x ≤ Real.log δ₁ → ∃ y ∈ closedBall (0 : E2) δ₁, y ≠ 0 ∧ ζ_pos.symm y = x := by
    intro x hxp hxn hle
    have hx_hp : x ∈ doubleHpos C := by
      by_contra hnhp
      have hx_hn : x ∈ doubleHneg C := by
        have hu : x ∈ doubleHpos C ∪ doubleHneg C := by rw [doubleHpos_union_doubleHneg (C := C)]; trivial
        rcases hu with hp | hn
        · exact absurd hp hnhp
        · exact hn
      have hxf : x ∉ doubleFixSet C := fun hf ↦ hnhp (doubleFixSet_subset_doubleHpos hf)
      linarith [hpos x hx_hn hxn hxf]
    have hx_B₀ : x ∈ ζ_pos.symm '' ball (0 : E2) r₀ := by
      by_contra hnb
      have hm : greenFn S q₀ ≤ greenFn S x := hq₀_min ⟨hx_hp, hnb⟩
      have : Real.log δ₁ ≤ greenFn S q₀ - 1 := by
        calc Real.log δ₁ ≤ Real.log (Real.exp (greenFn S q₀ - 1)) := Real.log_le_log hδ₁_pos (min_le_right _ _)
          _ = greenFn S q₀ - 1 := Real.log_exp _
      linarith
    obtain ⟨y, hy, rfl⟩ := hx_B₀
    have hy0 : y ≠ 0 := fun h0 ↦ hxp (by rw [h0, ← hxp_c]; exact ζ_pos.left_inv hxp_src)
    have hyt : y ∈ ζ_pos.target := hδ₀_tgt (ball_subset_closedBall (ball_subset_ball hr₀_lt_δ₀.le hy))
    rw [hxp_green y hyt hy0] at hle
    have hy_le : ‖y‖ ≤ δ₁ := by
      have := Real.exp_le_exp.mpr hle
      rwa [Real.exp_log (norm_pos_iff.mpr hy0), Real.exp_log hδ₁_pos] at this
    exact ⟨y, mem_closedBall_zero_iff.mpr hy_le, hy0, rfl⟩
  have hsublevel_neg : ∀ {x : DoubleE2 C}, x ≠ S.xPos → x ≠ S.xNeg →
      -Real.log δ₁ ≤ greenFn S x → ∃ y ∈ closedBall (0 : E2) δ₁, y ≠ 0 ∧ ζ_neg.symm y = x := by
    intro x hxp hxn hge
    have hs := hsublevel_pos (x := DoubleE2.swap x)
      (fun h ↦ hxn (by rw [← S.hx_swap, ← h, DoubleE2.swap_involutive]))
      (fun h ↦ hxp (by
        have := congrArg DoubleE2.swap h
        rw [DoubleE2.swap_involutive, ← S.hx_swap, DoubleE2.swap_involutive] at this
        exact this))
      (by rw [greenFn_swap]; linarith)
    obtain ⟨y, hy, hy0, hyx⟩ := hs
    refine ⟨y, hy, hy0, ?_⟩
    change DoubleE2.swap (ζ_pos.symm y) = x
    rw [hyx, DoubleE2.swap_involutive]
  -- Step 2: Smooth pole-capped function `f_cap` equal to `greenFn S` outside `ball 0 (δ₁ / 4)`.
  let δ_cap : ℝ := δ₁ / 2
  have hδ_cap_pos : 0 < δ_cap := by positivity
  let f_cap : DoubleE2 C → ℝ := fun x ↦
    if x ∈ ζ_pos.symm '' ball (0 : E2) δ₁ then poleCap δ_cap (‖ζ_pos x‖ ^ 2)
    else if x ∈ ζ_neg.symm '' ball (0 : E2) δ₁ then -poleCap δ_cap (‖ζ_neg x‖ ^ 2)
    else greenFn S x
  have hpc_mono : StrictMono (poleCap δ_cap) :=
    strictMono_of_deriv_pos fun s ↦ by
      rw [(hasDerivAt_poleCap hδ_cap_pos s).deriv]; exact poleCapSlope_pos hδ_cap_pos s
  have hf_cap_eq_green : ∀ x : DoubleE2 C, x ∉ ζ_pos.symm '' closedBall (0 : E2) (δ₁ / 4) →
      x ∉ ζ_neg.symm '' closedBall (0 : E2) (δ₁ / 4) → f_cap x = greenFn S x := by
    intro x hnp hnn
    dsimp only [f_cap]
    split_ifs with hp hn
    · obtain ⟨y, hy, rfl⟩ := hp
      have hyt : y ∈ ζ_pos.target := hδ₀_tgt (ball_subset_closedBall (ball_subset_ball hδ₁_lt_δ₀.le hy))
      have hge : δ_cap / 2 ≤ ‖y‖ := by
        by_contra hlt; push Not at hlt
        exact hnp ⟨y, mem_closedBall_zero_iff.mpr (by dsimp [δ_cap] at hlt; linarith), rfl⟩
      change poleCap δ_cap (‖ζ_pos.toPartialEquiv (ζ_pos.symm.toPartialEquiv y)‖ ^ 2) = greenFn S (ζ_pos.symm.toPartialEquiv y)
      rw [hζ_ri hyt, poleCap_eq_log_of_ge hδ_cap_pos hge,
        hxp_green y hyt (fun h0 ↦ by rw [h0, norm_zero] at hge; linarith)]
    · obtain ⟨y, hy, rfl⟩ := hn
      have hyt : y ∈ ζ_pos.target := hδ₀_tgt (ball_subset_closedBall (ball_subset_ball hδ₁_lt_δ₀.le hy))
      have hge : δ_cap / 2 ≤ ‖y‖ := by
        by_contra hlt; push Not at hlt
        exact hnn ⟨y, mem_closedBall_zero_iff.mpr (by dsimp [δ_cap] at hlt; linarith), rfl⟩
      change -poleCap δ_cap (‖ζ_neg.toPartialEquiv (ζ_neg.symm.toPartialEquiv y)‖ ^ 2) = _
      rw [hζn_ri hyt, poleCap_eq_log_of_ge hδ_cap_pos hge]
      change -Real.log ‖y‖ = greenFn S (DoubleE2.swap (ζ_pos.symm y))
      rw [greenFn_swap, hxp_green y hyt (fun h0 ↦ by rw [h0, norm_zero] at hge; linarith)]
    · rfl
  have hf_cap_sm : ContMDiff I2 IR ∞ f_cap := fun x ↦ by
    by_cases hp : x ∈ ζ_pos.symm '' ball (0 : E2) δ₁
    · have hev : f_cap =ᶠ[𝓝 x] fun q ↦ poleCap δ_cap (‖ζ_pos q‖ ^ 2) := by
        filter_upwards [(hB_open δ₁ hδ₁_pos hδ₁_lt_δ₀.le).mem_nhds hp] with q hq
        dsimp only [f_cap]; exact ite_eq_left hq
      obtain ⟨y, hy, rfl⟩ := hp
      have hxs : ζ_pos.symm y ∈ ζ_pos.source := ζ_pos.map_target (hδ₀_tgt (ball_subset_closedBall (ball_subset_ball hδ₁_lt_δ₀.le hy)))
      have hsm_norm_sq : ContDiff ℝ ∞ (fun u : E2 ↦ ‖u‖ ^ 2) := contDiff_norm_sq ℝ
      have hsm_pc : ContDiff ℝ ∞ (fun u : E2 ↦ poleCap δ_cap (‖u‖ ^ 2)) :=
        (contDiff_poleCap hδ_cap_pos).comp hsm_norm_sq
      exact (hsm_pc.contMDiff.contMDiffAt.comp _ (ζ_pos.contMDiffOn_toFun.contMDiffAt (ζ_pos.open_source.mem_nhds hxs))).congr_of_eventuallyEq hev
    · by_cases hn : x ∈ ζ_neg.symm '' ball (0 : E2) δ₁
      · have hev : f_cap =ᶠ[𝓝 x] fun q ↦ -poleCap δ_cap (‖ζ_neg q‖ ^ 2) := by
          filter_upwards [(hBn_open δ₁ hδ₁_pos hδ₁_lt_δ₀.le).mem_nhds hn] with q hq
          dsimp only [f_cap]
          rw [ite_eq_right (hdisj_BB δ₁ hδ₁_lt_δ₀.le |>.notMem_of_mem_right hq), ite_eq_left hq]
        obtain ⟨y, hy, rfl⟩ := hn
        have hxs : ζ_neg.symm y ∈ ζ_neg.source := ζ_neg.map_target (hδ₀_tgt (ball_subset_closedBall (ball_subset_ball hδ₁_lt_δ₀.le hy)))
        have hsm_pc : ContDiff ℝ ∞ (fun u : E2 ↦ -poleCap δ_cap (‖u‖ ^ 2)) :=
          ((contDiff_poleCap hδ_cap_pos).comp (contDiff_norm_sq ℝ)).neg
        exact (hsm_pc.contMDiff.contMDiffAt.comp _ (ζ_neg.contMDiffOn_toFun.contMDiffAt (ζ_neg.open_source.mem_nhds hxs))).congr_of_eventuallyEq hev
      · have hxp : x ≠ S.xPos := fun h ↦ hp ⟨0, mem_ball_self hδ₁_pos, hζ_0.trans h.symm⟩
        have hxn : x ≠ S.xNeg := fun h ↦ hn ⟨0, mem_ball_self hδ₁_pos, by
          change DoubleE2.swap (ζ_pos.symm.toPartialEquiv 0) = x
          rw [hζ_0, S.hx_swap, h]⟩
        have hcl_p : IsClosed (ζ_pos.symm '' closedBall (0 : E2) (δ₁ / 4)) :=
          ((isCompact_closedBall (0 : E2) (δ₁ / 4)).image_of_continuousOn
            (ζ_pos.contMDiffOn_invFun.continuousOn.mono
              ((closedBall_subset_closedBall (by linarith)).trans hδ₀_tgt))).isClosed
        have hcl_n : IsClosed (ζ_neg.symm '' closedBall (0 : E2) (δ₁ / 4)) :=
          ((isCompact_closedBall (0 : E2) (δ₁ / 4)).image_of_continuousOn
            (ζ_neg.contMDiffOn_invFun.continuousOn.mono
              ((closedBall_subset_closedBall (by linarith)).trans hδ₀_tgt))).isClosed
        have hnp : x ∉ ζ_pos.symm '' closedBall (0 : E2) (δ₁ / 4) := fun ⟨y, hy, hyx⟩ ↦
          hp ⟨y, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hy]), hyx⟩
        have hnn : x ∉ ζ_neg.symm '' closedBall (0 : E2) (δ₁ / 4) := fun ⟨y, hy, hyx⟩ ↦
          hn ⟨y, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hy]), hyx⟩
        have hev : f_cap =ᶠ[𝓝 x] greenFn S := by
          filter_upwards [(hcl_p.isOpen_compl.inter hcl_n.isOpen_compl).mem_nhds ⟨hnp, hnn⟩] with q hq
          exact hf_cap_eq_green q hq.1 hq.2
        exact (contMDiffAt_greenFn S hxp hxn).congr_of_eventuallyEq hev
  -- Step 3: Normalized descending gradient flow on `[a, b] := [log (3 * δ₁ / 8), 1 / 2]`.
  let a : ℝ := Real.log (3 * δ₁ / 8)
  let b : ℝ := 1 / 2
  let ε₀ : ℝ := 1 / 4
  let r_ref : ℝ := δ₁ / 2
  let c_ref : ℝ := Real.log r_ref
  have ha_lt_cref : a < c_ref := Real.log_lt_log (by positivity) (by dsimp [r_ref]; linarith)
  have hcref_lt_log : c_ref < Real.log δ₁ := Real.log_lt_log (by positivity) (by dsimp [r_ref]; linarith)
  have hband_eq : ∀ x : DoubleE2 C, a ≤ f_cap x → f_cap x ≤ b →
      x ≠ S.xPos ∧ x ≠ S.xNeg ∧
      x ∉ ζ_pos.symm '' closedBall (0 : E2) (δ₁ / 4) ∧
      x ∉ ζ_neg.symm '' closedBall (0 : E2) (δ₁ / 4) ∧
      f_cap x = greenFn S x := by
    intro x hxa hxb
    have hnp : x ∉ ζ_pos.symm '' closedBall (0 : E2) (δ₁ / 4) := by
      rintro ⟨y, hy, rfl⟩
      have hmem : ζ_pos.symm y ∈ ζ_pos.symm '' ball (0 : E2) δ₁ :=
        ⟨y, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hy]), rfl⟩
      have hyt : y ∈ ζ_pos.target := hδ₀_tgt (closedBall_subset_closedBall (by linarith) hy)
      have hfx : f_cap (ζ_pos.symm y) = poleCap δ_cap (‖y‖ ^ 2) := by
        dsimp only [f_cap]; rw [ite_eq_left hmem]
        exact congrArg (fun u : E2 ↦ poleCap δ_cap (‖u‖ ^ 2)) (hζ_ri hyt)
      have hle_pc : poleCap δ_cap (‖y‖ ^ 2) ≤ poleCap δ_cap ((δ₁ / 4) ^ 2) :=
        hpc_mono.monotone (by nlinarith [norm_nonneg y, mem_closedBall_zero_iff.mp hy])
      have hval : poleCap δ_cap ((δ₁ / 4) ^ 2) = Real.log (δ₁ / 4) := by
        let v : E2 := EuclideanSpace.single 0 (δ₁ / 4)
        have hvn : ‖v‖ = δ₁ / 4 := by simp [v]; linarith
        simpa [hvn] using poleCap_eq_log_of_ge hδ_cap_pos (y := v) (by rw [hvn]; dsimp [δ_cap]; linarith)
      have hlt : Real.log (δ₁ / 4) < a := Real.log_lt_log (by positivity) (by linarith)
      linarith
    have hnn : x ∉ ζ_neg.symm '' closedBall (0 : E2) (δ₁ / 4) := by
      rintro ⟨y, hy, rfl⟩
      have hmem : ζ_neg.symm y ∈ ζ_neg.symm '' ball (0 : E2) δ₁ :=
        ⟨y, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hy]), rfl⟩
      have hyt : y ∈ ζ_pos.target := hδ₀_tgt (closedBall_subset_closedBall (by linarith) hy)
      have hfx : f_cap (ζ_neg.symm y) = -poleCap δ_cap (‖y‖ ^ 2) := by
        dsimp only [f_cap]
        rw [ite_eq_right (hdisj_BB δ₁ hδ₁_lt_δ₀.le |>.notMem_of_mem_right hmem), ite_eq_left hmem]
        exact congrArg (fun u : E2 ↦ -poleCap δ_cap (‖u‖ ^ 2)) (hζn_ri hyt)
      have hle_pc : poleCap δ_cap (‖y‖ ^ 2) ≤ Real.log (δ₁ / 4) := by
        calc poleCap δ_cap (‖y‖ ^ 2) ≤ poleCap δ_cap ((δ₁ / 4) ^ 2) :=
              hpc_mono.monotone (by nlinarith [norm_nonneg y, mem_closedBall_zero_iff.mp hy])
          _ = Real.log (δ₁ / 4) := by
              let v : E2 := EuclideanSpace.single 0 (δ₁ / 4)
              have hvn : ‖v‖ = δ₁ / 4 := by simp [v]; linarith
              simpa [hvn] using poleCap_eq_log_of_ge hδ_cap_pos (y := v) (by rw [hvn]; dsimp [δ_cap]; linarith)
      have hlog_lt : Real.log (δ₁ / 4) < -1 :=
        (Real.log_lt_log (by positivity) (by linarith)).trans hlog_δ₁_lt
      dsimp only [b] at hxb
      linarith
    have hxp : x ≠ S.xPos := fun h ↦ hnp ⟨0, mem_closedBall_self (by positivity), hζ_0.trans h.symm⟩
    have hxn : x ≠ S.xNeg := fun h ↦ hnn ⟨0, mem_closedBall_self (by positivity), by
      change DoubleE2.swap (ζ_pos.symm.toPartialEquiv 0) = x
      rw [hζ_0, S.hx_swap, h]⟩
    exact ⟨hxp, hxn, hnp, hnn, hf_cap_eq_green x hnp hnn⟩
  let := doubleRiemannianBundle S
  have := isContMDiffRiemannianBundle_double S
  have := isContinuousRiemannianBundle_double S
  have hinf_add : (∞ : ℕ∞ω) + 1 = (∞ : ℕ∞ω) := by
    change ((⊤ : ℕ∞) : ℕ∞ω) + ((1 : ℕ∞) : ℕ∞ω) = ((⊤ : ℕ∞) : ℕ∞ω)
    rw [← WithTop.coe_add]
    exact congrArg WithTop.some (WithTop.top_add 1)
  let _ : IsManifold I2 ((∞ : ℕ∞ω) + 1) (DoubleE2 C) := hinf_add.symm ▸ (inferInstance : IsManifold I2 ∞ (DoubleE2 C))
  let Y : (x : DoubleE2 C) → TangentSpace I2 x := fun x ↦ TauCeti.Manifold.mgradient I2 (fun q ↦ -f_cap q) x
  have hY_eq_neg : ∀ x, Y x = -TauCeti.Manifold.mgradient I2 f_cap x := fun x ↦ by
    apply ext_inner_right ℝ; intro v
    change inner ℝ (TauCeti.Manifold.mgradient I2 (fun q ↦ -f_cap q) x) v = inner ℝ (-TauCeti.Manifold.mgradient I2 f_cap x) v
    rw [inner_neg_left, TauCeti.Manifold.inner_mgradient, TauCeti.Manifold.inner_mgradient]
    change mfderiv I2 IR (fun q ↦ -f_cap q) x v = -(mfderiv I2 IR f_cap x v)
    rw [show (fun q ↦ -f_cap q) = -f_cap from rfl, mfderiv_neg]; rfl
  have hY_sm : ContMDiff I2 (ModelWithCorners.tangent I2) ∞ (fun x ↦ (⟨x, Y x⟩ : TangentBundle I2 (DoubleE2 C))) :=
    TauCeti.Manifold.contMDiff_mgradient (I := I2) (n := ∞) (by simpa [hinf_add] using hf_cap_sm.neg)
  have hband_lt : ∀ x, a ≤ f_cap x → f_cap x ≤ b → mvfderiv I2 f_cap x (Y x) < 0 := by
    intro x hxa hxb
    obtain ⟨hxp, hxn, hnp, hnn, _⟩ := hband_eq x hxa hxb
    have hcl_p : IsClosed (ζ_pos.symm '' closedBall (0 : E2) (δ₁ / 4)) :=
      ((isCompact_closedBall (0 : E2) (δ₁ / 4)).image_of_continuousOn
        (ζ_pos.contMDiffOn_invFun.continuousOn.mono
          ((closedBall_subset_closedBall (by linarith)).trans hδ₀_tgt))).isClosed
    have hcl_n : IsClosed (ζ_neg.symm '' closedBall (0 : E2) (δ₁ / 4)) :=
      ((isCompact_closedBall (0 : E2) (δ₁ / 4)).image_of_continuousOn
        (ζ_neg.contMDiffOn_invFun.continuousOn.mono
          ((closedBall_subset_closedBall (by linarith)).trans hδ₀_tgt))).isClosed
    have hev : f_cap =ᶠ[𝓝 x] greenFn S := by
      filter_upwards [(hcl_p.isOpen_compl.inter hcl_n.isOpen_compl).mem_nhds ⟨hnp, hnn⟩] with q hq
      exact hf_cap_eq_green q hq.1 hq.2
    have hgrad_eq : TauCeti.Manifold.mgradient I2 f_cap x = TauCeti.Manifold.mgradient I2 (greenFn S) x := by
      apply ext_inner_right ℝ
      intro v
      rw [TauCeti.Manifold.inner_mgradient, TauCeti.Manifold.inner_mgradient]
      exact congrFun (congrArg DFunLike.coe (Filter.EventuallyEq.mfderiv_eq hev)) v
    have hne : TauCeti.Manifold.mgradient I2 f_cap x ≠ 0 := by
      rw [hgrad_eq]; exact greenFn_mgradient_ne_zero S hSigma_euler hxp hxn
    rw [hY_eq_neg x, map_neg, ← TauCeti.Manifold.inner_mgradient, real_inner_self_eq_norm_sq]
    linarith [sq_pos_of_pos (norm_pos_iff.mpr hne)]
  have hKband_comp : IsCompact (f_cap ⁻¹' Icc a b) :=
    (isClosed_Icc.preimage hf_cap_sm.continuous).isCompact
  obtain ⟨X, hX_sm, _, ⟨U_band, hU_band_open, hKband_sub, hXU⟩, φ, hφ_sm, hφX, hφ_anti, hφ_sub⟩ :=
    exists_flow_apply_eq_sub_of_mvfderiv_lt_zero hf_cap_sm hY_sm hKband_comp hband_lt
  -- Backward flow identity: if `a ≤ f_cap p` and `f_cap p + s ≤ b` for `s ≥ 0`, then `f_cap (φ (-s) p) = f_cap p + s`.
  have hcont_dfY : Continuous (fun x ↦ mvfderiv I2 f_cap x (Y x)) := by
    have heq : (fun x ↦ mvfderiv I2 f_cap x (Y x)) =
        fun x ↦ -inner ℝ (TauCeti.Manifold.mgradient I2 f_cap x) (TauCeti.Manifold.mgradient I2 f_cap x) :=
      funext fun x ↦ by rw [hY_eq_neg x, map_neg, ← TauCeti.Manifold.inner_mgradient]
    rw [heq]
    exact (TauCeti.Manifold.continuous_inner_mgradient (I := I2)
      (hf_cap_sm.of_le (by simp)) (hf_cap_sm.of_le (by simp))).neg
  let U_band' : Set (DoubleE2 C) := U_band ∩ {x | mvfderiv I2 f_cap x (Y x) < 0}
  have hU_band'_open : IsOpen U_band' := hU_band_open.inter (isOpen_lt hcont_dfY continuous_const)
  have hKband_sub' : f_cap ⁻¹' Icc a b ⊆ U_band' := fun x hx ↦ ⟨hKband_sub hx, hband_lt x hx.1 hx.2⟩
  have hφ_sub_pos : ∀ p t, 0 ≤ t → a ≤ f_cap p - t → f_cap p ≤ b → f_cap (φ t p) = f_cap p - t :=
    hφ_sub
  have hφ_add_neg : ∀ p s, 0 ≤ s → a ≤ f_cap p → f_cap p + s ≤ b → f_cap (φ (-s) p) = f_cap p + s := by
    intro p s hs hpa hpb
    let γ : ℝ → DoubleE2 C := fun u ↦ φ (-u) p
    have hγ : Continuous γ := (φ.continuous continuous_neg continuous_const)
    let Sset := {u : ℝ | f_cap (γ u) = f_cap p + u}
    have hS : IsClosed Sset := isClosed_eq (hf_cap_sm.continuous.comp hγ) (continuous_const.add continuous_id)
    suffices Icc 0 s ⊆ Sset from this ⟨hs, le_rfl⟩
    refine (hS.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin ?_ ?_
    · simp [Sset, γ]
    rintro u ⟨hu, hu0, hus⟩
    have hu' : f_cap (γ u) = f_cap p + u := hu
    have hband_u : γ u ∈ f_cap ⁻¹' Icc a b := ⟨by linarith, by linarith⟩
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (hU_band'_open.preimage hγ) u (hKband_sub' hband_u)
    have hderiv : ∀ w ∈ Metric.ball u ρ, HasDerivAt (fun t ↦ f_cap (γ t) - t) 0 w := by
      intro w hw
      obtain ⟨hwU, hw_lt⟩ := hball hw
      have hw_lt' : mvfderiv I2 f_cap (γ w) (Y (γ w)) < 0 := hw_lt
      have hmd0 : MDifferentiableAt I2 IR f_cap (φ (-w) p) := hf_cap_sm.mdifferentiableAt (by simp)
      have h0 : HasDerivAt (fun r : ℝ ↦ f_cap (φ r p)) (mvfderiv I2 f_cap (φ (-w) p) (X (φ (-w) p))) (-w) :=
        TauCeti.Manifold.hasDerivAt_comp_curve (g := f_cap) hmd0 (hφX p (-w))
      have h1 : HasDerivAt (fun t : ℝ ↦ f_cap (φ (-t) p)) (mvfderiv I2 f_cap (γ w) (X (γ w)) * (-1)) w :=
        h0.comp w (hasDerivAt_id w).neg
      have hdX : mvfderiv I2 f_cap (γ w) (X (γ w)) = -1 := by
        rw [hXU _ hwU, map_smul, smul_eq_mul]
        rw [inv_neg, neg_mul, inv_mul_cancel₀ hw_lt'.ne]
      rw [hdX] at h1
      have hsub := h1.sub (hasDerivAt_id w)
      have hderiv_val : (-1 : ℝ) * -1 - 1 = 0 := by norm_num
      rw [hderiv_val] at hsub
      exact hsub
    have hconst : ∀ w ∈ Metric.ball u ρ, f_cap (γ w) - w = f_cap (γ u) - u := fun w hw ↦
      Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball u ρ).isPreconnected
        (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ (hderiv t ht).deriv) hw (Metric.mem_ball_self hρ)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds u hρ)] with w hw
    simp only [Sset, mem_ofPred_eq]; linarith [hconst w hw]
  -- Step 4: Exact radial flow formula in `ζ_pos` for `3 * δ₁ / 8 < ‖y‖ < δ₁`.
  have hflow_radial : ∀ (y : E2) (t : ℝ),
      3 * δ₁ / 8 < ‖y‖ → ‖y‖ < δ₁ →
      3 * δ₁ / 8 < Real.exp (-t) * ‖y‖ → Real.exp (-t) * ‖y‖ < δ₁ →
      φ t (ζ_pos.symm y) = ζ_pos.symm (Real.exp (-t) • y) := by
    intro y t hy_lo hy_hi hyt_lo hyt_hi
    have hy0 : y ≠ 0 := norm_pos_iff.mp (by linarith)
    let t_lo : ℝ := min 0 t - (Real.log (min ‖y‖ (Real.exp (-t) * ‖y‖) / (3 * δ₁ / 8)) / 2)
    -- Wait: explicit open interval containing both `0` and `t`!
    let A : ℝ := Real.log (‖y‖ / δ₁)
    let B : ℝ := Real.log (‖y‖ / (3 * δ₁ / 8))
    have h0_mem : (0 : ℝ) ∈ Ioo A B := by
      constructor
      · exact Real.log_neg (by positivity) ((div_lt_one hδ₁_pos).mpr hy_hi)
      · exact Real.log_pos ((one_lt_div (by positivity)).mpr hy_lo)
    have ht_mem : t ∈ Ioo A B := by
      constructor
      · have h1 : Real.exp (-t) * ‖y‖ < δ₁ := hyt_hi
        have h2 : ‖y‖ / δ₁ < Real.exp t := by
          rw [div_lt_iff₀ hδ₁_pos]
          have hmul := mul_lt_mul_of_pos_left h1 (Real.exp_pos t)
          have hcan : Real.exp t * (Real.exp (-t) * ‖y‖) = ‖y‖ := by
            rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
          linarith [mul_comm (Real.exp t) δ₁]
        have := Real.log_lt_log (by positivity) h2
        rwa [Real.log_exp] at this
      · have h1 : 3 * δ₁ / 8 < Real.exp (-t) * ‖y‖ := hyt_lo
        have h2 : Real.exp t < ‖y‖ / (3 * δ₁ / 8) := by
          rw [lt_div_iff₀ (by positivity)]
          have hmul := mul_lt_mul_of_pos_left h1 (Real.exp_pos t)
          have hcan : Real.exp t * (Real.exp (-t) * ‖y‖) = ‖y‖ := by
            rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
          linarith
        have := Real.log_lt_log (Real.exp_pos t) h2
        rwa [Real.log_exp] at this
    let γ : ℝ → DoubleE2 C := fun s ↦ ζ_pos.symm (Real.exp (-s) • y)
    have hγ_range : ∀ s ∈ Ioo A B, 3 * δ₁ / 8 < ‖Real.exp (-s) • y‖ ∧ ‖Real.exp (-s) • y‖ < δ₁ := by
      intro s hs
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      constructor
      · have h1 : Real.exp s < ‖y‖ / (3 * δ₁ / 8) := by
          have := Real.exp_lt_exp.mpr hs.2; rwa [Real.exp_log (by positivity)] at this
        rw [lt_div_iff₀ (by positivity)] at h1
        have hmul := mul_lt_mul_of_pos_left h1 (Real.exp_pos (-s))
        have hcan : Real.exp (-s) * (Real.exp s * (3 * δ₁ / 8)) = 3 * δ₁ / 8 := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        linarith
      · have h1 : ‖y‖ / δ₁ < Real.exp s := by
          have := Real.exp_lt_exp.mpr hs.1; rwa [Real.exp_log (by positivity)] at this
        rw [div_lt_iff₀ hδ₁_pos] at h1
        have hmul := mul_lt_mul_of_pos_left h1 (Real.exp_pos (-s))
        have hcan : Real.exp (-s) * (Real.exp s * δ₁) = δ₁ := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        linarith
    have hγ_int : IsMIntegralCurveOn γ X (Ioo A B) := by
      intro s hs
      obtain ⟨hlo, hhi⟩ := hγ_range s hs
      set z : E2 := Real.exp (-s) • y
      have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
      have hzt : z ∈ ζ_pos.target := hδ₀_tgt (ball_subset_closedBall (mem_ball_zero_iff.mpr (by linarith)))
      have hxs : ζ_pos.symm z ∈ ζ_pos.source := ζ_pos.map_target hzt
      have hnp : ζ_pos.symm z ∉ ζ_pos.symm '' closedBall (0 : E2) (δ₁ / 4) := by
        rintro ⟨w, hw, heq⟩
        have hwt : w ∈ ζ_pos.target := hδ₀_tgt (closedBall_subset_closedBall (by linarith) hw)
        have hzw : w = z := by
          have := congrArg ζ_pos.toPartialEquiv heq; rwa [hζ_ri hwt, hζ_ri hzt] at this
        rw [hzw] at hw; linarith [mem_closedBall_zero_iff.mp hw]
      have hnn : ζ_pos.symm z ∉ ζ_neg.symm '' closedBall (0 : E2) (δ₁ / 4) :=
        (hdisj_BB δ₁ hδ₁_lt_δ₀.le).notMem_of_mem_left
          ⟨z, mem_ball_zero_iff.mpr hhi, rfl⟩ ∘
          (fun ⟨w, hw, heq⟩ ↦ ⟨w, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw]), heq⟩)
      have hfc_eq : f_cap (ζ_pos.symm z) = Real.log ‖z‖ := by
        rw [hf_cap_eq_green _ hnp hnn, hxp_green z hzt hz0]
      have hband_z : ζ_pos.symm z ∈ f_cap ⁻¹' Icc a b := by
        refine ⟨?_, ?_⟩
        · rw [hfc_eq]; exact (Real.log_lt_log (by positivity) hlo).le
        · rw [hfc_eq]
          have : Real.log ‖z‖ < Real.log δ₁ := Real.log_lt_log (by linarith) hhi
          dsimp only [b]; linarith
      -- Compute `mfderiv ζ_pos (X (ζ_pos.symm z)) = -z` via conformality!
      have hXz : mfderiv I2 I2 ζ_pos (ζ_pos.symm z) (X (ζ_pos.symm z)) = -z := by
        have hev_f : (f_cap ∘ ζ_pos.symm) =ᶠ[𝓝 z] fun u : E2 ↦ Real.log ‖u‖ := by
          filter_upwards [(ζ_pos.open_target.inter
            ((isOpen_lt (continuous_const : Continuous fun _ : E2 ↦ 3 * δ₁ / 8) continuous_norm).inter
             (isOpen_lt continuous_norm (continuous_const : Continuous fun _ : E2 ↦ δ₁)))).mem_nhds ⟨hzt, hlo, hhi⟩] with u hu
          have hlo_u : 3 * δ₁ / 8 < ‖u‖ := hu.2.1
          have hhi_u : ‖u‖ < δ₁ := hu.2.2
          have hnp' : ζ_pos.symm u ∉ ζ_pos.symm '' closedBall (0 : E2) (δ₁ / 4) := by
            rintro ⟨w, hw, heq⟩
            have hwt : w ∈ ζ_pos.target := hδ₀_tgt (closedBall_subset_closedBall (by linarith) hw)
            have hwu : w = u := by
              have := congrArg ζ_pos.toPartialEquiv heq; rwa [hζ_ri hwt, hζ_ri hu.1] at this
            rw [hwu] at hw; linarith [hδ₁_pos, mem_closedBall_zero_iff.mp hw, hlo_u]
          have hnn' : ζ_pos.symm u ∉ ζ_neg.symm '' closedBall (0 : E2) (δ₁ / 4) :=
            fun ⟨w, hw, heq⟩ ↦ (hdisj_BB δ₁ hδ₁_lt_δ₀.le).le_bot
              ⟨⟨u, mem_ball_zero_iff.mpr hhi_u, rfl⟩,
                ⟨w, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw]), heq⟩⟩
          exact (hf_cap_eq_green _ hnp' hnn').trans
            (hxp_green u hu.1 (norm_pos_iff.mp (by linarith [hδ₁_pos, hlo_u])))
        have hfd_log : ∀ v : E2, fderiv ℝ (fun u : E2 ↦ Real.log ‖u‖) z v = (‖z‖ ^ 2)⁻¹ * inner ℝ z v := by
          intro v
          have h2 : HasFDerivAt (fun u : E2 ↦ (1 / 2 : ℝ) * Real.log (‖u‖ ^ 2))
              ((1 / 2 : ℝ) • ((‖z‖ ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ z))) z :=
            ((Real.hasDerivAt_log (sq_pos_of_pos (norm_pos_iff.mpr hz0)).ne').comp_hasFDerivAt z
              (hasFDerivAt_norm_sq_e2 z)).const_mul (1 / 2 : ℝ)
          have heq_l : (fun u : E2 ↦ (1 / 2 : ℝ) * Real.log (‖u‖ ^ 2)) = fun u : E2 ↦ Real.log ‖u‖ :=
            funext fun u ↦ by rw [Real.log_pow]; push_cast; ring
          rw [heq_l] at h2
          rw [h2.fderiv]
          simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
          ring
        have hgrad_push : (mfderiv I2 I2 ζ_pos (ζ_pos.symm z) (TauCeti.Manifold.mgradient I2 f_cap (ζ_pos.symm z)) : E2) =
            (lam z * ‖z‖ ^ 2)⁻¹ • z := by
          let gu : E2 := mfderiv I2 I2 ζ_pos (ζ_pos.symm z) (TauCeti.Manifold.mgradient I2 f_cap (ζ_pos.symm z))
          show gu = (lam z * ‖z‖ ^ 2)⁻¹ • z
          apply ext_inner_right ℝ
          intro w
          let v : TangentSpace I2 (ζ_pos.symm z) := mfderiv I2 I2 ζ_pos.symm z w
          have hζ_v : (mfderiv I2 I2 ζ_pos (ζ_pos.symm z) v : E2) = w := by
            have hd1 : MDifferentiableAt I2 I2 ζ_pos (ζ_pos.symm z) :=
              (ζ_pos.contMDiffOn_toFun.contMDiffAt (ζ_pos.open_source.mem_nhds hxs)).mdifferentiableAt (by simp)
            have hd2 : MDifferentiableAt I2 I2 ζ_pos.symm z :=
              (ζ_pos.contMDiffOn_invFun.contMDiffAt (ζ_pos.open_target.mem_nhds hzt)).mdifferentiableAt (by simp)
            have hc := congrFun (congrArg DFunLike.coe (mfderiv_comp z hd1 hd2)) w
            have hid : ζ_pos ∘ ζ_pos.symm =ᶠ[𝓝 z] id := by
              filter_upwards [ζ_pos.open_target.mem_nhds hzt] with u hu; exact hζ_ri hu
            have h1 : mfderiv I2 I2 (ζ_pos ∘ ζ_pos.symm) z w = w := by
              rw [Filter.EventuallyEq.mfderiv_eq hid, mfderiv_id]; rfl
            exact hc.symm.trans h1
          have hconf_v := hconf z hzt (TauCeti.Manifold.mgradient I2 f_cap (ζ_pos.symm z)) v
          change S.metric.inner (ζ_pos.symm z) (TauCeti.Manifold.mgradient I2 f_cap (ζ_pos.symm z)) v =
            lam z * inner ℝ gu (mfderiv I2 I2 ζ_pos (ζ_pos.symm z) v : E2) at hconf_v
          rw [hζ_v] at hconf_v
          have hinner_v : S.metric.inner (ζ_pos.symm z) (TauCeti.Manifold.mgradient I2 f_cap (ζ_pos.symm z)) v =
              mvfderiv I2 f_cap (ζ_pos.symm z) v :=
            TauCeti.Manifold.inner_mgradient (I := I2) v
          have hmvf_v : mvfderiv I2 f_cap (ζ_pos.symm z) v = (‖z‖ ^ 2)⁻¹ * inner ℝ z w := by
            have hd_f : MDifferentiableAt I2 IR f_cap (ζ_pos.symm z) := hf_cap_sm.mdifferentiableAt (by simp)
            have hd_s : MDifferentiableAt I2 I2 ζ_pos.symm z :=
              (ζ_pos.contMDiffOn_invFun.contMDiffAt (ζ_pos.open_target.mem_nhds hzt)).mdifferentiableAt (by simp)
            have hc := congrFun (congrArg DFunLike.coe (mfderiv_comp z hd_f hd_s)) w
            have hmf_eq : mfderiv I2 IR f_cap (ζ_pos.symm z) v = mfderiv I2 IR (f_cap ∘ ζ_pos.symm) z w :=
              hc.symm
            change mfderiv I2 IR f_cap (ζ_pos.symm z) v = _
            rw [hmf_eq, Filter.EventuallyEq.mfderiv_eq hev_f, mfderiv_eq_fderiv]
            exact hfd_log w
          have hlam_nz : lam z ≠ 0 := (hlam_pos z hzt).ne'
          rw [real_inner_smul_left]
          have : lam z * inner ℝ gu w = (‖z‖ ^ 2)⁻¹ * inner ℝ z w :=
            hconf_v.symm.trans (hinner_v.trans hmvf_v)
          have := congrArg ((lam z)⁻¹ * ·) this
          simp only [← mul_assoc, inv_mul_cancel₀ hlam_nz, one_mul] at this
          rw [this]; ring
        have hnorm_sq : mvfderiv I2 f_cap (ζ_pos.symm z) (Y (ζ_pos.symm z)) = -(lam z * ‖z‖ ^ 2)⁻¹ := by
          rw [hY_eq_neg, map_neg, ← TauCeti.Manifold.inner_mgradient]
          have hcv := hconf z hzt (TauCeti.Manifold.mgradient I2 f_cap (ζ_pos.symm z))
            (TauCeti.Manifold.mgradient I2 f_cap (ζ_pos.symm z))
          let gu : E2 := mfderiv I2 I2 ζ_pos (ζ_pos.symm z) (TauCeti.Manifold.mgradient I2 f_cap (ζ_pos.symm z))
          have hcv' : S.metric.inner (ζ_pos.symm z) (TauCeti.Manifold.mgradient I2 f_cap (ζ_pos.symm z))
              (TauCeti.Manifold.mgradient I2 f_cap (ζ_pos.symm z)) = lam z * inner ℝ gu gu := hcv
          have hgu : gu = (lam z * ‖z‖ ^ 2)⁻¹ • z := hgrad_push
          rw [hgu, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at hcv'
          have hlam_nz : lam z ≠ 0 := (hlam_pos z hzt).ne'
          have hzn_nz : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_pos_iff.mpr hz0).ne'
          change -(S.metric.inner (ζ_pos.symm z) _ _) = _
          rw [hcv']; field_simp [hlam_nz, hzn_nz]
        rw [hXU _ (hKband_sub hband_z), hnorm_sq, neg_neg, inv_inv, map_smul, hY_eq_neg, map_neg,
          hgrad_push]
        change (lam z * ‖z‖ ^ 2) • (-((lam z * ‖z‖ ^ 2)⁻¹ • z) : E2) = -z
        rw [smul_neg, smul_smul,
          mul_inv_cancel₀ (mul_ne_zero (hlam_pos z hzt).ne' (pow_ne_zero 2 (norm_pos_iff.mpr hz0).ne')), one_smul]
      -- Now push forward `HasDerivAt (fun r ↦ exp (-r) • y) (-z) s` through `ζ_pos.symm`!
      have hd_z : HasDerivAt (fun r : ℝ ↦ Real.exp (-r) • y) (-z) s := by
        simpa [z] using ((hasDerivAt_id s).neg.exp).smul_const y
      have hd_s : HasMFDerivAt I2 I2 ζ_pos.symm z (mfderiv I2 I2 ζ_pos.symm z) :=
        ((ζ_pos.contMDiffOn_invFun.contMDiffAt (ζ_pos.open_target.mem_nhds hzt)).mdifferentiableAt (by simp)).hasMFDerivAt
      have hvec : mfderiv I2 I2 ζ_pos.symm z (-z) = X (ζ_pos.symm z) := by
        rw [← hXz]
        have hd1 : MDifferentiableAt I2 I2 ζ_pos (ζ_pos.symm z) :=
          (ζ_pos.contMDiffOn_toFun.contMDiffAt (ζ_pos.open_source.mem_nhds hxs)).mdifferentiableAt (by simp)
        have hd2 : MDifferentiableAt I2 I2 ζ_pos.symm (ζ_pos (ζ_pos.symm z)) := by
          rw [hζ_ri hzt]
          exact (ζ_pos.contMDiffOn_invFun.contMDiffAt (ζ_pos.open_target.mem_nhds hzt)).mdifferentiableAt (by simp)
        have hc := congrFun (congrArg DFunLike.coe (mfderiv_comp (ζ_pos.symm z) hd2 hd1)) (X (ζ_pos.symm z))
        have hid : ζ_pos.symm ∘ ζ_pos =ᶠ[𝓝 (ζ_pos.symm z)] id := by
          filter_upwards [ζ_pos.open_source.mem_nhds hxs] with q hq; exact hζ_li hq
        have h1 : mfderiv I2 I2 (ζ_pos.symm ∘ ζ_pos) (ζ_pos.symm z) (X (ζ_pos.symm z)) = X (ζ_pos.symm z) := by
          rw [Filter.EventuallyEq.mfderiv_eq hid, mfderiv_id]; rfl
        have : mfderiv I2 I2 ζ_pos.symm (ζ_pos (ζ_pos.symm z))
            (mfderiv I2 I2 ζ_pos (ζ_pos.symm z) (X (ζ_pos.symm z))) = X (ζ_pos.symm z) := hc.symm.trans h1
        change mfderiv I2 I2 ζ_pos.symm (ζ_pos.toPartialEquiv (ζ_pos.symm.toPartialEquiv z)) _ = _ at this
        rwa [hζ_ri hzt] at this
      have hcomp_d : HasMFDerivAt IR I2 γ s ((1 : ℝ →L[ℝ] ℝ).smulRight (X (ζ_pos.symm z))) := by
        have hz_d : HasMFDerivAt IR I2 (fun r : ℝ ↦ Real.exp (-r) • y) s ((1 : ℝ →L[ℝ] ℝ).smulRight (-z)) :=
          hd_z.hasFDerivAt.hasMFDerivAt
        have h := hd_s.comp s hz_d
        have hclm : (mfderiv I2 I2 ζ_pos.symm z).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (-z)) =
            (1 : ℝ →L[ℝ] ℝ).smulRight (X (ζ_pos.symm z)) := by
          ext
          change (mfderiv I2 I2 ζ_pos.symm z) ((1 : ℝ) • (-z)) = (1 : ℝ) • (X (ζ_pos.symm z))
          rw [one_smul, one_smul]; exact hvec
        exact hclm ▸ h
      exact hcomp_d.hasMFDerivWithinAt
    exact (isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h0_mem
      (hX_sm.of_le (by simp))
      ((hφX (ζ_pos.symm y)).isMIntegralCurveOn _)
      hγ_int
      (by simp [γ]) ht_mem)
  -- Step 5: Build `Ω`, `Ψ_inv`, and `Ψ` explicitly!
  let Ω : Set (DoubleE2 C) := {S.xPos} ∪ {x ∈ ({S.xPos, S.xNeg}ᶜ : Set (DoubleE2 C)) | greenFn S x < ε₀}
  have hΩ_open : IsOpen Ω := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    rcases hx with rfl | ⟨hxW, hxlt⟩
    · filter_upwards [(hB_open δ₁ hδ₁_pos hδ₁_lt_δ₀.le).mem_nhds ⟨0, mem_ball_self hδ₁_pos, hζ_0⟩] with q hq
      obtain ⟨y, hy, rfl⟩ := hq
      by_cases hy0 : y = 0
      · left; rw [hy0]; exact hζ_0
      · right
        have hyt : y ∈ ζ_pos.target := hδ₀_tgt (ball_subset_closedBall (ball_subset_ball hδ₁_lt_δ₀.le hy))
        refine ⟨?_, ?_⟩
        · rintro (h1 | h2)
          · exact hy0 (by
              have := congrArg ζ_pos.toPartialEquiv h1; rw [hζ_ri hyt, hxp_c] at this; exact this)
          · exact S.hV_disjoint.le_bot
              ⟨hB_sub_V δ₁ hδ₁_lt_δ₀.le ⟨y, hy, rfl⟩, S.xPos,
                hB_sub_V δ₁ hδ₁_lt_δ₀.le ⟨0, mem_ball_self hδ₁_pos, hζ_0⟩,
                S.hx_swap.trans h2.symm⟩
        · rw [hxp_green y hyt hy0]
          have : Real.log ‖y‖ < Real.log δ₁ := Real.log_lt_log (norm_pos_iff.mpr hy0) (mem_ball_zero_iff.mp hy)
          dsimp only [ε₀]; linarith
    · have hxp : x ≠ S.xPos := fun h ↦ hxW (Or.inl h)
      have hxn : x ≠ S.xNeg := fun h ↦ hxW (Or.inr h)
      have hWopen : IsOpen ({S.xPos, S.xNeg}ᶜ : Set (DoubleE2 C)) := (isClosed_singleton.union isClosed_singleton).isOpen_compl
      have hcont := (contMDiffAt_greenFn S hxp hxn).continuousAt
      filter_upwards [hWopen.mem_nhds hxW, hcont.eventually (isOpen_Iio.mem_nhds hxlt)] with q hqW hqlt
      exact Or.inr ⟨hqW, hqlt⟩
  have hHpos_sub_Ω : doubleHpos C ⊆ Ω := by
    intro x hx
    by_cases hxp : x = S.xPos
    · exact Or.inl hxp
    · right
      have hxn : x ≠ S.xNeg := fun h ↦ by
        have := xNeg_mem_doubleHneg_diff_fix S; rw [← h] at this
        exact this.2 ((doubleHpos_inter_doubleHneg (C := C)) ▸ ⟨hx, this.1⟩)
      refine ⟨fun h ↦ h.elim hxp hxn, ?_⟩
      by_cases hf : x ∈ doubleFixSet C
      · rw [greenFn_eq_zero_of_swap_eq_self S hf]; positivity
      · dsimp only [ε₀]; linarith [hneg x hx hxp hf]
  have hxNeg_not_Ω : S.xNeg ∉ Ω := by
    rintro (h | ⟨hW, _⟩)
    · exact (xNeg_mem_doubleHneg_diff_fix S).2 ((doubleHpos_inter_doubleHneg (C := C)) ▸ ⟨h ▸ (xPos_mem_doubleHpos_diff_fix S).1, (xNeg_mem_doubleHneg_diff_fix S).1⟩)
    · exact hW (Or.inr rfl)
  -- `Ω ∩ {f_cap > c_ref} ⊆ {a ≤ f_cap ≤ b}` and `f_cap = greenFn S` on `Ω \ {S.xPos}` where `f_cap > log (δ₁ / 4)`.
  let Ψ_inv_fun : DoubleE2 C → E2 := fun x ↦
    if x ∈ ζ_pos.symm '' ball (0 : E2) δ₁ then ζ_pos x
    else Real.exp (greenFn S x - c_ref) • ζ_pos (φ (greenFn S x - c_ref) x)
  let Ψ_fun : E2 → DoubleE2 C := fun w ↦
    if ‖w‖ < δ₁ then ζ_pos.symm w
    else φ (c_ref - Real.log ‖w‖) (ζ_pos.symm ((r_ref / ‖w‖) • w))
  have hΨ_inv_overlap : ∀ x ∈ ζ_pos.symm '' ball (0 : E2) δ₁,
      Real.log (5 * δ₁ / 8) < greenFn S x → x ≠ S.xPos →
      Real.exp (greenFn S x - c_ref) • ζ_pos (φ (greenFn S x - c_ref) x) = ζ_pos x := by
    intro x hx hgt hxp
    obtain ⟨y, hy, rfl⟩ := hx
    have hyt : y ∈ ζ_pos.target := hδ₀_tgt (ball_subset_closedBall (ball_subset_ball hδ₁_lt_δ₀.le hy))
    have hy0 : y ≠ 0 := fun h0 ↦ hxp (by rw [h0]; exact hζ_0)
    rw [hxp_green y hyt hy0] at hgt ⊢
    have hlo : 5 * δ₁ / 8 < ‖y‖ := by
      have := Real.exp_lt_exp.mpr hgt
      rwa [Real.exp_log (by positivity), Real.exp_log (norm_pos_iff.mpr hy0)] at this
    have hhi : ‖y‖ < δ₁ := mem_ball_zero_iff.mp hy
    set t := Real.log ‖y‖ - c_ref
    have hexp_t : Real.exp (-t) * ‖y‖ = r_ref := by
      dsimp only [t, c_ref]
      rw [neg_sub, Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (norm_pos_iff.mpr hy0)]
      field_simp [(norm_pos_iff.mpr hy0).ne']
    rw [hflow_radial y t (by linarith) hhi (by rw [hexp_t]; dsimp [r_ref]; linarith) (by rw [hexp_t]; dsimp [r_ref]; linarith)]
    have hrt : Real.exp (-t) • y ∈ ζ_pos.target :=
      hδ₀_tgt (ball_subset_closedBall (mem_ball_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hexp_t]; dsimp [r_ref]; linarith)))
    rw [show ζ_pos (ζ_pos.symm (Real.exp (-t) • y)) = Real.exp (-t) • y from hζ_ri hrt,
      show ζ_pos (ζ_pos.symm y) = y from hζ_ri hyt,
      smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  have hΨ_overlap : ∀ w : E2, 5 * δ₁ / 8 < ‖w‖ → ‖w‖ < δ₁ →
      φ (c_ref - Real.log ‖w‖) (ζ_pos.symm ((r_ref / ‖w‖) • w)) = ζ_pos.symm w := by
    intro w hlo hhi
    have hwn : 0 < ‖w‖ := by linarith
    set y : E2 := (r_ref / ‖w‖) • w
    have hyn : ‖y‖ = r_ref := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hwn.ne']
    set t : ℝ := c_ref - Real.log ‖w‖
    have hexp_t : Real.exp (-t) * ‖y‖ = ‖w‖ := by
      dsimp only [t, c_ref]
      rw [hyn, neg_sub, Real.exp_sub, Real.exp_log hwn, Real.exp_log (by positivity)]
      field_simp [(by positivity : r_ref ≠ 0)]
    have hrad := hflow_radial y t (by rw [hyn]; dsimp [r_ref]; linarith) (by rw [hyn]; dsimp [r_ref]; linarith)
      (by rw [hexp_t]; linarith) (by rw [hexp_t]; exact hhi)
    rw [hrad]
    congr 1
    dsimp only [y]; rw [smul_smul]
    have : Real.exp (-t) * (r_ref / ‖w‖) = 1 := by
      have := hexp_t; rw [hyn] at this; field_simp [hwn.ne'] at this ⊢; linarith
    rw [this, one_smul]
  -- Core bijection & norm identities:
  have hΨ_inv_norm : ∀ x ∈ Ω, x ≠ S.xPos → ‖Ψ_inv_fun x‖ = Real.exp (greenFn S x) := by
    intro x hx hxp
    dsimp only [Ψ_inv_fun]
    split_ifs with hB
    · obtain ⟨y, hy, rfl⟩ := hB
      have hyt : y ∈ ζ_pos.target := hδ₀_tgt (ball_subset_closedBall (ball_subset_ball hδ₁_lt_δ₀.le hy))
      have hy0 : y ≠ 0 := fun h0 ↦ hxp (by rw [h0]; exact hζ_0)
      rw [show ζ_pos (ζ_pos.symm y) = y from hζ_ri hyt, hxp_green y hyt hy0, Real.exp_log (norm_pos_iff.mpr hy0)]
    · obtain ⟨hxW, hxlt⟩ := hx.resolve_left hxp
      have hxn : x ≠ S.xNeg := fun h ↦ hxW (Or.inr h)
      have hgt : Real.log (7 * δ₁ / 8) < greenFn S x := by
        by_contra hle; push Not at hle
        have hle_d : greenFn S x ≤ Real.log δ₁ := hle.trans (Real.log_le_log (by positivity) (by linarith))
        obtain ⟨y, hy, hy0, hyx⟩ := hsublevel_pos hxp hxn hle_d
        have hyt : y ∈ ζ_pos.target := hδ₀_tgt (closedBall_subset_closedBall hδ₁_lt_δ₀.le hy)
        have hge_y : Real.log ‖y‖ ≤ Real.log (7 * δ₁ / 8) := by
          rw [← hxp_green y hyt hy0, hyx]; exact hle
        have hyn : ‖y‖ ≤ 7 * δ₁ / 8 := by
          have h1 := Real.exp_le_exp.mpr hge_y
          have h2 : Real.exp (Real.log ‖y‖) = ‖y‖ := Real.exp_log (norm_pos_iff.mpr hy0)
          have h3 : Real.exp (Real.log (7 * δ₁ / 8)) = 7 * δ₁ / 8 := Real.exp_log (by positivity)
          linarith
        exact hB ⟨y, mem_ball_zero_iff.mpr (by linarith), hyx⟩
      have hlog78_lt : Real.log (7 * δ₁ / 8) < -1 :=
        (Real.log_lt_log (by positivity) (by linarith)).trans hlog_δ₁_lt
      have hfx : f_cap x = greenFn S x := by
        refine hf_cap_eq_green x (fun ⟨y, hy, hyx⟩ ↦ hB ⟨y, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hy]), hyx⟩) ?_
        rintro ⟨y, hy, hyx⟩
        have hyt : y ∈ ζ_pos.target := hδ₀_tgt (closedBall_subset_closedBall (by linarith) hy)
        have hyn : ‖y‖ ≤ δ₁ / 4 := mem_closedBall_zero_iff.mp hy
        have hpos_g : -Real.log δ₁ ≤ greenFn S x := by
          rw [← hyx]
          change -Real.log δ₁ ≤ greenFn S (DoubleE2.swap (ζ_pos.symm y))
          rw [greenFn_swap]
          by_cases hy0 : y = 0
          · exfalso; apply hxn
            rw [← hyx]
            change DoubleE2.swap (ζ_pos.symm.toPartialEquiv y) = S.xNeg
            rw [hy0, hζ_0, S.hx_swap]
          · rw [hxp_green y hyt hy0]
            have := Real.log_le_log (norm_pos_iff.mpr hy0) (by linarith : ‖y‖ ≤ δ₁); linarith
        dsimp only [ε₀] at hxlt; linarith
      have hc_lt78 : c_ref < Real.log (7 * δ₁ / 8) := Real.log_lt_log (by positivity) (by dsimp [r_ref]; linarith)
      set t := greenFn S x - c_ref
      have ht_pos : 0 ≤ t := by linarith
      have hfc_p : f_cap (φ t x) = c_ref := by
        rw [hφ_sub_pos x t ht_pos (by rw [hfx]; dsimp [t, a]; linarith) (by rw [hfx]; dsimp [b, ε₀] at hxlt ⊢; linarith), hfx]; ring
      obtain ⟨hpxp, hpxn, _, _, hg_eq⟩ := hband_eq (φ t x) (by linarith [ha_lt_cref]) (by dsimp [b]; linarith [hcref_lt_log, hlog_δ₁_neg])
      have hg_p : greenFn S (φ t x) = c_ref := hg_eq.symm.trans hfc_p
      obtain ⟨y, hy, hy0, hyx⟩ := hsublevel_pos hpxp hpxn (by rw [hg_p]; exact hcref_lt_log.le)
      have hyt : y ∈ ζ_pos.target := hδ₀_tgt (closedBall_subset_closedBall hδ₁_lt_δ₀.le hy)
      have hyn : ‖y‖ = r_ref := by
        have hlog_eq := hxp_green y hyt hy0
        rw [hyx, hg_p] at hlog_eq
        exact Real.log_injOn_pos (norm_pos_iff.mpr hy0) (by positivity : 0 < r_ref) hlog_eq.symm
      rw [← hyx, show ζ_pos (ζ_pos.symm y) = y from hζ_ri hyt, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hyn]
      dsimp only [t, c_ref]
      rw [Real.exp_sub, Real.exp_log (by positivity : 0 < r_ref), div_mul_cancel₀ _ (by positivity)]
  have hΨ_maps : ∀ w ∈ ball (0 : ℂ) (Real.exp ε₀), Ψ_fun (complexToE2 w) ∈ Ω := by
    intro w hw
    by_cases hlt : ‖complexToE2 w‖ < δ₁
    · dsimp only [Ψ_fun]; rw [ite_eq_left hlt]
      by_cases hw0 : complexToE2 w = 0
      · left; rw [hw0]; exact hζ_0
      · right
        have hyt : complexToE2 w ∈ ζ_pos.target := hδ₀_tgt (ball_subset_closedBall (mem_ball_zero_iff.mpr (by linarith)))
        refine ⟨?_, ?_⟩
        · rintro (h1 | h2)
          · exact hw0 (by have := congrArg ζ_pos.toPartialEquiv h1; rwa [hζ_ri hyt, hxp_c] at this)
          · exact S.hV_disjoint.le_bot
              ⟨hB_sub_V δ₁ hδ₁_lt_δ₀.le ⟨complexToE2 w, mem_ball_zero_iff.mpr hlt, rfl⟩,
                S.xPos, hB_sub_V δ₁ hδ₁_lt_δ₀.le ⟨0, mem_ball_self hδ₁_pos, hζ_0⟩,
                S.hx_swap.trans h2.symm⟩
        · rw [hxp_green _ hyt hw0]
          have : Real.log ‖complexToE2 w‖ < Real.log δ₁ := Real.log_lt_log (norm_pos_iff.mpr hw0) hlt
          dsimp only [ε₀]; linarith
    · dsimp only [Ψ_fun]; rw [ite_eq_right hlt]
      set u := complexToE2 w
      have hun : δ₁ ≤ ‖u‖ := not_lt.mp hlt
      have hu_lt : ‖u‖ < Real.exp ε₀ := by rw [complexToE2.norm_map]; exact mem_ball_zero_iff.mp hw
      set s := Real.log ‖u‖ - c_ref
      have hs_pos : 0 ≤ s := by
        have : Real.log δ₁ ≤ Real.log ‖u‖ := Real.log_le_log hδ₁_pos hun; linarith
      set y := (r_ref / ‖u‖) • u
      have hyn : ‖y‖ = r_ref := by rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (by linarith)]
      have hyt : y ∈ ζ_pos.target := hδ₀_tgt (ball_subset_closedBall (mem_ball_zero_iff.mpr (by rw [hyn]; dsimp [r_ref]; linarith)))
      have hfy : f_cap (ζ_pos.symm y) = c_ref := by
        refine (hf_cap_eq_green _ ?_ ?_).trans (by rw [hxp_green y hyt (norm_pos_iff.mp (by linarith))]; exact congrArg Real.log hyn)
        · rintro ⟨z, hz, heq⟩
          have hzt : z ∈ ζ_pos.target := hδ₀_tgt (closedBall_subset_closedBall (by linarith) hz)
          have hzy : z = y := by have := congrArg ζ_pos.toPartialEquiv heq; rwa [hζ_ri hzt, hζ_ri hyt] at this
          rw [hzy] at hz; dsimp only [r_ref] at hyn; linarith [mem_closedBall_zero_iff.mp hz, hyn]
        · exact fun ⟨z, hz, heq⟩ ↦ (hdisj_BB δ₁ hδ₁_lt_δ₀.le).le_bot
            ⟨⟨y, mem_ball_zero_iff.mpr (by rw [hyn]; dsimp [r_ref]; linarith), rfl⟩,
              ⟨z, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hz]), heq⟩⟩
      have hf_im : f_cap (φ (-s) (ζ_pos.symm y)) = Real.log ‖u‖ := by
        have hlog_u_lt : Real.log ‖u‖ < ε₀ := by
          have := Real.log_lt_log (by linarith) hu_lt; rwa [Real.log_exp] at this
        have := hφ_add_neg (ζ_pos.symm y) s hs_pos (by rw [hfy]; linarith [ha_lt_cref])
          (by rw [hfy]; dsimp only [s, b, ε₀] at hlog_u_lt ⊢; linarith)
        rw [hfy] at this; dsimp [s] at this; linarith
      have hneg_s : c_ref - Real.log ‖u‖ = -s := by dsimp [s]; ring
      rw [hneg_s]
      have hlog_u_lt : Real.log ‖u‖ < ε₀ := by
        have := Real.log_lt_log (by linarith) hu_lt; rwa [Real.log_exp] at this
      obtain ⟨hpxp, hpxn, _, _, hg_eq⟩ := hband_eq (φ (-s) (ζ_pos.symm y))
        (by rw [hf_im]; have := Real.log_le_log hδ₁_pos hun; linarith [ha_lt_cref, hcref_lt_log])
        (by rw [hf_im]; dsimp only [b, ε₀] at hlog_u_lt ⊢; linarith)
      right; refine ⟨fun h ↦ h.elim hpxp hpxn, ?_⟩
      rw [← hg_eq, hf_im]; exact hlog_u_lt
  have hΨ_left : ∀ w ∈ ball (0 : ℂ) (Real.exp ε₀), Ψ_inv_fun (Ψ_fun (complexToE2 w)) = complexToE2 w := by
    intro w hw
    set u := complexToE2 w
    by_cases hlt : ‖u‖ < δ₁
    · have h1 : Ψ_fun u = ζ_pos.symm u := ite_eq_left hlt
      have hmem : ζ_pos.symm u ∈ ζ_pos.symm '' ball (0 : E2) δ₁ := ⟨u, mem_ball_zero_iff.mpr hlt, rfl⟩
      rw [h1]; dsimp only [Ψ_inv_fun]; rw [ite_eq_left hmem]
      exact hζ_ri (hδ₀_tgt (ball_subset_closedBall (mem_ball_zero_iff.mpr (by linarith))))
    · have hun : δ₁ ≤ ‖u‖ := not_lt.mp hlt
      have hu_lt : ‖u‖ < Real.exp ε₀ := by rw [complexToE2.norm_map]; exact mem_ball_zero_iff.mp hw
      have hlog_u_lt : Real.log ‖u‖ < ε₀ := by
        have := Real.log_lt_log (by linarith) hu_lt; rwa [Real.log_exp] at this
      set s := Real.log ‖u‖ - c_ref
      have hs_pos : 0 ≤ s := by have := Real.log_le_log hδ₁_pos hun; linarith
      set y := (r_ref / ‖u‖) • u
      have hyn : ‖y‖ = r_ref := by rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (by linarith)]
      have hyt : y ∈ ζ_pos.target := hδ₀_tgt (ball_subset_closedBall (mem_ball_zero_iff.mpr (by rw [hyn]; dsimp [r_ref]; linarith)))
      have hfy : f_cap (ζ_pos.symm y) = c_ref := by
        refine (hf_cap_eq_green _ ?_ ?_).trans (by rw [hxp_green y hyt (norm_pos_iff.mp (by linarith))]; exact congrArg Real.log hyn)
        · rintro ⟨z, hz, heq⟩
          have hzt : z ∈ ζ_pos.target := hδ₀_tgt (closedBall_subset_closedBall (by linarith) hz)
          have hzy : z = y := by have := congrArg ζ_pos.toPartialEquiv heq; rwa [hζ_ri hzt, hζ_ri hyt] at this
          rw [hzy] at hz; dsimp only [r_ref] at hyn; linarith [mem_closedBall_zero_iff.mp hz, hyn]
        · exact fun ⟨z, hz, heq⟩ ↦ (hdisj_BB δ₁ hδ₁_lt_δ₀.le).le_bot
            ⟨⟨y, mem_ball_zero_iff.mpr (by rw [hyn]; dsimp [r_ref]; linarith), rfl⟩,
              ⟨z, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hz]), heq⟩⟩
      have hf_im : f_cap (φ (-s) (ζ_pos.symm y)) = Real.log ‖u‖ := by
        have := hφ_add_neg (ζ_pos.symm y) s hs_pos (by rw [hfy]; linarith [ha_lt_cref])
          (by rw [hfy]; dsimp only [s, b, ε₀] at hlog_u_lt ⊢; linarith)
        rw [hfy] at this; dsimp [s] at this; linarith
      have hneg_s : c_ref - Real.log ‖u‖ = -s := by dsimp [s]; ring
      have hΨu : Ψ_fun u = φ (-s) (ζ_pos.symm y) := by dsimp only [Ψ_fun]; rw [ite_eq_right hlt, hneg_s]
      rw [hΨu]
      obtain ⟨_, _, _, _, hg_eq⟩ := hband_eq (φ (-s) (ζ_pos.symm y))
        (by rw [hf_im]; have := Real.log_le_log hδ₁_pos hun; linarith [ha_lt_cref, hcref_lt_log])
        (by rw [hf_im]; dsimp only [b, ε₀] at hlog_u_lt ⊢; linarith)
      have hg_im : greenFn S (φ (-s) (ζ_pos.symm y)) = Real.log ‖u‖ := hg_eq.symm.trans hf_im
      have hnot_B : φ (-s) (ζ_pos.symm y) ∉ ζ_pos.symm '' ball (0 : E2) δ₁ := by
        rintro ⟨z, hz, heq⟩
        have hzt : z ∈ ζ_pos.target := hδ₀_tgt (ball_subset_closedBall (ball_subset_ball hδ₁_lt_δ₀.le hz))
        have hz0 : z ≠ 0 := fun h0 ↦ by
          have := heq; rw [h0] at this
          have hfx0 : f_cap (ζ_pos.symm 0) = poleCap δ_cap 0 := by
            dsimp only [f_cap]
            rw [ite_eq_left ⟨0, mem_ball_self hδ₁_pos, rfl⟩]
            have h0r : ζ_pos.toPartialEquiv (ζ_pos.symm.toPartialEquiv 0) = 0 :=
              hζ_ri (hδ₀_tgt (mem_closedBall_self hδ₀_pos.le))
            exact congrArg (fun q : E2 ↦ poleCap δ_cap (‖q‖ ^ 2)) h0r |>.trans (by simp)
          rw [← this, hfx0] at hf_im
          have hle_pc : poleCap δ_cap 0 < Real.log (δ₁ / 4) := by
            have := hpc_mono (show (0 : ℝ) < (δ₁ / 4) ^ 2 by positivity)
            let v : E2 := EuclideanSpace.single 0 (δ₁ / 4)
            have hvn : ‖v‖ = δ₁ / 4 := by
              rw [show v = EuclideanSpace.single 0 (δ₁ / 4) from rfl, PiLp.norm_single,
                Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ δ₁ / 4)]
            rwa [show poleCap δ_cap ((δ₁ / 4) ^ 2) = Real.log (δ₁ / 4) by
              simpa [hvn] using poleCap_eq_log_of_ge hδ_cap_pos (y := v) (by rw [hvn]; dsimp [δ_cap]; linarith)] at this
          have hlog_ge : Real.log δ₁ ≤ Real.log ‖u‖ := Real.log_le_log hδ₁_pos hun
          have hlog_lt' : Real.log (δ₁ / 4) < Real.log δ₁ := Real.log_lt_log (by positivity) (by linarith)
          linarith
        have hgz := hxp_green z hzt hz0
        rw [heq, hg_im] at hgz
        have : ‖z‖ = ‖u‖ := Real.exp_injective (by
          rw [← Real.exp_log (norm_pos_iff.mpr hz0), ← Real.exp_log (by linarith : 0 < ‖u‖), hgz])
        linarith [mem_ball_zero_iff.mp hz]
      dsimp only [Ψ_inv_fun]; rw [ite_eq_right hnot_B, hg_im]
      have hts : Real.log ‖u‖ - c_ref = s := rfl
      rw [hts, ← φ.map_add, add_neg_cancel, φ.map_zero_apply,
        show ζ_pos (ζ_pos.symm y) = y from hζ_ri hyt]
      dsimp only [y]; rw [smul_smul]
      have : Real.exp s * (r_ref / ‖u‖) = 1 := by
        dsimp only [s, c_ref]
        rw [Real.exp_sub, Real.exp_log (by linarith), Real.exp_log (by positivity : 0 < r_ref)]
        field_simp [(by linarith : ‖u‖ ≠ 0), (by positivity : r_ref ≠ 0)]
      rw [this, one_smul]
  have hΨ_right : ∀ x ∈ Ω, Ψ_fun (Ψ_inv_fun x) = x := by
    intro x hx
    by_cases hB : x ∈ ζ_pos.symm '' ball (0 : E2) δ₁
    · obtain ⟨y, hy, rfl⟩ := hB
      have hyt : y ∈ ζ_pos.target := hδ₀_tgt (ball_subset_closedBall (ball_subset_ball hδ₁_lt_δ₀.le hy))
      dsimp only [Ψ_inv_fun]; rw [ite_eq_left ⟨y, hy, rfl⟩,
        show ζ_pos (ζ_pos.symm y) = y from hζ_ri hyt]
      dsimp only [Ψ_fun]; rw [ite_eq_left (mem_ball_zero_iff.mp hy)]
    · have hxp : x ≠ S.xPos := fun h ↦ hB ⟨0, mem_ball_self hδ₁_pos, hζ_0.trans h.symm⟩
      have hn := hΨ_inv_norm x hx hxp
      have hgt : Real.log (7 * δ₁ / 8) < greenFn S x := by
        by_contra hle; push Not at hle
        have hxn : x ≠ S.xNeg := fun h ↦ hxNeg_not_Ω (h ▸ hx)
        have hle_d : greenFn S x ≤ Real.log δ₁ := hle.trans (Real.log_le_log (by positivity) (by linarith))
        obtain ⟨y, hy, hy0, rfl⟩ := hsublevel_pos hxp hxn hle_d
        have hyt : y ∈ ζ_pos.target := hδ₀_tgt (closedBall_subset_closedBall hδ₁_lt_δ₀.le hy)
        rw [hxp_green y hyt hy0] at hle
        have hyn : ‖y‖ ≤ 7 * δ₁ / 8 := by
          have := Real.exp_le_exp.mpr hle
          rwa [Real.exp_log (norm_pos_iff.mpr hy0), Real.exp_log (by positivity)] at this
        exact hB ⟨y, mem_ball_zero_iff.mpr (by linarith), rfl⟩
      have hgt_n : 5 * δ₁ / 8 < ‖Ψ_inv_fun x‖ := by
        rw [hn]
        have h1 : 7 * δ₁ / 8 < Real.exp (greenFn S x) := by
          have := Real.exp_lt_exp.mpr hgt; rwa [Real.exp_log (by positivity)] at this
        linarith
      have hΨ_eval : Ψ_fun (Ψ_inv_fun x) =
          φ (c_ref - Real.log ‖Ψ_inv_fun x‖) (ζ_pos.symm ((r_ref / ‖Ψ_inv_fun x‖) • Ψ_inv_fun x)) := by
        dsimp only [Ψ_fun]; split_ifs with hltz
        · exact (hΨ_overlap (Ψ_inv_fun x) hgt_n hltz).symm
        · rfl
      rw [hΨ_eval, hn, Real.log_exp]
      have hfx : f_cap x = greenFn S x := by
        refine hf_cap_eq_green x (fun ⟨y, hy, hyx⟩ ↦ hB ⟨y, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hy]), hyx⟩) ?_
        rintro ⟨y, hy, rfl⟩
        have hyt : y ∈ ζ_pos.target := hδ₀_tgt (closedBall_subset_closedBall (by linarith) hy)
        have hxn : ζ_neg.symm y ≠ S.xNeg := fun h ↦ hxNeg_not_Ω (h ▸ hx)
        have hy0 : y ≠ 0 := fun h0 ↦ hxn (by change DoubleE2.swap (ζ_pos.symm.toPartialEquiv y) = S.xNeg; rw [h0, hζ_0, S.hx_swap])
        have hgx : greenFn S (ζ_neg.symm y) = -Real.log ‖y‖ := by
          change greenFn S (DoubleE2.swap (ζ_pos.symm y)) = _; rw [greenFn_swap, hxp_green y hyt hy0]
        have hlog_le := Real.log_le_log (norm_pos_iff.mpr hy0) (by linarith [mem_closedBall_zero_iff.mp hy] : ‖y‖ ≤ δ₁)
        have hxlt := hx.resolve_left hxp |>.2
        dsimp only [ε₀] at hxlt; linarith [hlog_δ₁_lt]
      have hc_lt78 : c_ref < Real.log (7 * δ₁ / 8) := Real.log_lt_log (by positivity) (by dsimp [r_ref]; linarith)
      have hxlt := hx.resolve_left hxp |>.2
      set s := greenFn S x - c_ref
      have hs_pos : 0 ≤ s := by linarith
      have hfc_p : f_cap (φ s x) = c_ref := by
        rw [hφ_sub_pos x s hs_pos (by rw [hfx]; dsimp [s]; linarith [ha_lt_cref]) (by rw [hfx]; dsimp only [b, ε₀] at hxlt ⊢; linarith)]; dsimp [s]; rw [hfx]; ring
      obtain ⟨hpxp, hpxn, _, _, hg_eq⟩ := hband_eq (φ s x) (by linarith [ha_lt_cref]) (by dsimp only [b]; linarith [hcref_lt_log, hlog_δ₁_neg])
      obtain ⟨y, hy, hy0, hyx⟩ := hsublevel_pos hpxp hpxn (by rw [← hg_eq, hfc_p]; exact hcref_lt_log.le)
      have hyt : y ∈ ζ_pos.target := hδ₀_tgt (closedBall_subset_closedBall hδ₁_lt_δ₀.le hy)
      have hyn : ‖y‖ = r_ref := by
        have hlog_eq := hxp_green y hyt hy0
        rw [hyx, ← hg_eq, hfc_p] at hlog_eq
        rw [← Real.exp_log (norm_pos_iff.mpr hy0), ← hlog_eq, show c_ref = Real.log r_ref from rfl,
          Real.exp_log (by positivity : 0 < r_ref)]
      have hsm_eq : (r_ref / Real.exp (greenFn S x)) • Ψ_inv_fun x = y := by
        dsimp only [Ψ_inv_fun]; rw [ite_eq_right hB, ← hyx,
          show ζ_pos (ζ_pos.symm y) = y from hζ_ri hyt, smul_smul]
        have : r_ref / Real.exp (greenFn S x) * Real.exp (greenFn S x - c_ref) = 1 := by
          dsimp only [c_ref]; rw [Real.exp_sub, Real.exp_log (by positivity : 0 < r_ref)]
          field_simp [(Real.exp_pos _).ne', (by positivity : r_ref ≠ 0)]
        rw [this, one_smul]
      rw [hsm_eq, hyx, show c_ref - greenFn S x = -s by dsimp [s]; ring, ← φ.map_add, neg_add_cancel, φ.map_zero_apply]
  have hΨ_inv_sm : ContMDiffOn I2 IC ∞ (fun x ↦ complexToE2.symm (Ψ_inv_fun x)) Ω := by
    intro x hx
    by_cases hB : x ∈ ζ_pos.symm '' ball (0 : E2) δ₁
    · obtain ⟨y, hy, rfl⟩ := hB
      have hxs : ζ_pos.symm y ∈ ζ_pos.source := ζ_pos.map_target (hδ₀_tgt (ball_subset_closedBall (ball_subset_ball hδ₁_lt_δ₀.le hy)))
      have hev : (fun q ↦ complexToE2.symm (Ψ_inv_fun q)) =ᶠ[𝓝 (ζ_pos.symm y)] fun q ↦ complexToE2.symm (ζ_pos q) := by
        filter_upwards [(hB_open δ₁ hδ₁_pos hδ₁_lt_δ₀.le).mem_nhds ⟨y, hy, rfl⟩] with q hq
        dsimp only [Ψ_inv_fun]; rw [ite_eq_left hq]
      exact (complexToE2.symm.contDiff.contMDiff.contMDiffAt.comp _
        (ζ_pos.contMDiffOn_toFun.contMDiffAt (ζ_pos.open_source.mem_nhds hxs))).congr_of_eventuallyEq hev |>.contMDiffWithinAt
    · have hxp : x ≠ S.xPos := fun h ↦ hB ⟨0, mem_ball_self hδ₁_pos, hζ_0.trans h.symm⟩
      have hxn : x ≠ S.xNeg := fun h ↦ hxNeg_not_Ω (h ▸ hx)
      have hgt : Real.log (5 * δ₁ / 8) < greenFn S x := by
        have h1 : Real.log (7 * δ₁ / 8) < greenFn S x := by
          by_contra hle; push Not at hle
          have hle_d : greenFn S x ≤ Real.log δ₁ := hle.trans (Real.log_le_log (by positivity) (by linarith))
          obtain ⟨y, hy, hy0, rfl⟩ := hsublevel_pos hxp hxn hle_d
          have hyt : y ∈ ζ_pos.target := hδ₀_tgt (closedBall_subset_closedBall hδ₁_lt_δ₀.le hy)
          rw [hxp_green y hyt hy0] at hle
          have hyn : ‖y‖ ≤ 7 * δ₁ / 8 := by
            have := Real.exp_le_exp.mpr hle
            rwa [Real.exp_log (norm_pos_iff.mpr hy0), Real.exp_log (by positivity)] at this
          exact hB ⟨y, mem_ball_zero_iff.mpr (by linarith), rfl⟩
        exact lt_trans (Real.log_lt_log (by positivity) (by linarith)) h1
      let g_sm : DoubleE2 C → E2 := fun q ↦ Real.exp (greenFn S q - c_ref) • ζ_pos (φ (greenFn S q - c_ref) q)
      have hev : Ψ_inv_fun =ᶠ[𝓝 x] g_sm := by
        have hopen_gt : IsOpen ({q ∈ Ω | q ≠ S.xPos ∧ Real.log (5 * δ₁ / 8) < greenFn S q}) := by
          rw [isOpen_iff_mem_nhds]; rintro q ⟨hqΩ, hqp, hqgt⟩
          have hqn : q ≠ S.xNeg := fun h ↦ hxNeg_not_Ω (h ▸ hqΩ)
          filter_upwards [hΩ_open.mem_nhds hqΩ, isClosed_singleton.isOpen_compl.mem_nhds hqp,
            (contMDiffAt_greenFn S hqp hqn).continuousAt.eventually (isOpen_Ioi.mem_nhds hqgt)] with r hr1 hr2 hr3
          exact ⟨hr1, hr2, hr3⟩
        filter_upwards [hopen_gt.mem_nhds ⟨hx, hxp, hgt⟩] with q ⟨_, hqp, hqgt⟩
        dsimp only [Ψ_inv_fun, g_sm]; split_ifs with hqB
        · exact (hΨ_inv_overlap q hqB hqgt hqp).symm
        · rfl
      have hsm_t : ContMDiffAt I2 IR ∞ (fun q ↦ greenFn S q - c_ref) x :=
        (contMDiffAt_greenFn S hxp hxn).sub contMDiffAt_const
      have hsm_φ : ContMDiffAt I2 I2 ∞ (fun q ↦ φ (greenFn S q - c_ref) q) x :=
        hφ_sm.contMDiffAt.comp x (hsm_t.prodMk contMDiffAt_id)
      have hφ_src : φ (greenFn S x - c_ref) x ∈ ζ_pos.source := by
        have hs_pos : 0 ≤ greenFn S x - c_ref := by
          linarith [Real.log_lt_log (by positivity : 0 < r_ref) (show r_ref < 5 * δ₁ / 8 by dsimp [r_ref]; linarith)]
        have hnp : x ∉ ζ_pos.symm '' closedBall (0 : E2) (δ₁ / 4) :=
          fun ⟨y, hy, hyx⟩ ↦ hB ⟨y, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hy]), hyx⟩
        have hnn : x ∉ ζ_neg.symm '' closedBall (0 : E2) (δ₁ / 4) := by
          rintro ⟨y, hy, rfl⟩
          have hyt : y ∈ ζ_pos.target := hδ₀_tgt (closedBall_subset_closedBall (by linarith) hy)
          have hy0 : y ≠ 0 := fun h0 ↦ hxn (by change DoubleE2.swap (ζ_pos.symm.toPartialEquiv y) = S.xNeg; rw [h0, hζ_0, S.hx_swap])
          have hgx : greenFn S (ζ_neg.symm y) = -Real.log ‖y‖ := by
            change greenFn S (DoubleE2.swap (ζ_pos.symm y)) = _; rw [greenFn_swap, hxp_green y hyt hy0]
          have hlog_le := Real.log_le_log (norm_pos_iff.mpr hy0) (by linarith [mem_closedBall_zero_iff.mp hy] : ‖y‖ ≤ δ₁)
          have hxlt := hx.resolve_left hxp |>.2
          dsimp only [ε₀] at hxlt; linarith [hlog_δ₁_lt]
        have hfx := hf_cap_eq_green x hnp hnn
        have hxlt := hx.resolve_left hxp |>.2
        have hfc_p : f_cap (φ (greenFn S x - c_ref) x) = c_ref := by
          rw [hφ_sub_pos x (greenFn S x - c_ref) hs_pos (by rw [hfx]; linarith [ha_lt_cref]) (by rw [hfx]; dsimp only [b, ε₀] at hxlt ⊢; linarith), hfx]; ring
        obtain ⟨hpxp, hpxn, _, _, hg_eq⟩ := hband_eq _ (by linarith [ha_lt_cref]) (by dsimp only [b]; linarith [hcref_lt_log, hlog_δ₁_neg])
        obtain ⟨y, hy, _, hyx⟩ := hsublevel_pos hpxp hpxn (by rw [← hg_eq, hfc_p]; exact hcref_lt_log.le)
        rw [← hyx]; exact ζ_pos.map_target (hδ₀_tgt (closedBall_subset_closedBall hδ₁_lt_δ₀.le hy))
      have hsm_g : ContMDiffAt I2 I2 ∞ g_sm x := by
        have h1 : ContMDiffAt I2 IR ∞ (fun q ↦ Real.exp (greenFn S q - c_ref)) x :=
          (Real.contDiff_exp.contMDiff.contMDiffAt).comp x hsm_t
        have h2 : ContMDiffAt I2 I2 ∞ (fun q ↦ ζ_pos (φ (greenFn S q - c_ref) q)) x :=
          ContMDiffAt.comp (f := fun q ↦ φ (greenFn S q - c_ref) q) x
            (ζ_pos.contMDiffOn_toFun.contMDiffAt (ζ_pos.open_source.mem_nhds hφ_src)) hsm_φ
        exact h1.smul h2
      exact (complexToE2.symm.contDiff.contMDiff.contMDiffAt.comp x
        (hsm_g.congr_of_eventuallyEq hev)).contMDiffWithinAt
  have hΨ_sm : ContMDiffOn IC I2 ∞ (fun w : ℂ ↦ Ψ_fun (complexToE2 w)) (ball (0 : ℂ) (Real.exp ε₀)) := by
    intro w hw
    set u := complexToE2 w
    by_cases hlt : ‖u‖ < δ₁
    · have hev : (fun z : ℂ ↦ Ψ_fun (complexToE2 z)) =ᶠ[𝓝 w] fun z ↦ ζ_pos.symm (complexToE2 z) := by
        filter_upwards [(isOpen_lt (continuous_norm.comp complexToE2.continuous) continuous_const).mem_nhds hlt] with z hz
        dsimp only [Ψ_fun]; exact ite_eq_left hz
      have hyt : u ∈ ζ_pos.target := hδ₀_tgt (ball_subset_closedBall (mem_ball_zero_iff.mpr (by linarith)))
      exact ((ζ_pos.contMDiffOn_invFun.contMDiffAt (ζ_pos.open_target.mem_nhds hyt)).comp w
        complexToE2.contDiff.contMDiff.contMDiffAt).congr_of_eventuallyEq hev |>.contMDiffWithinAt
    · have hun : δ₁ ≤ ‖u‖ := not_lt.mp hlt
      have hev : (fun z : ℂ ↦ Ψ_fun (complexToE2 z)) =ᶠ[𝓝 w]
          fun z ↦ φ (c_ref - Real.log ‖complexToE2 z‖) (ζ_pos.symm ((r_ref / ‖complexToE2 z‖) • complexToE2 z)) := by
        filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp complexToE2.continuous)).mem_nhds
          (show 5 * δ₁ / 8 < ‖u‖ by linarith)] with z hz
        dsimp only [Ψ_fun]; split_ifs with hltz
        · exact (hΨ_overlap (complexToE2 z) hz hltz).symm
        · rfl
      have hnz : ‖u‖ ≠ 0 := by linarith
      have hsm_norm : ContDiffAt ℝ ∞ (fun z : ℂ ↦ ‖complexToE2 z‖) w :=
        (contDiffAt_norm ℝ (by rwa [ne_eq, norm_eq_zero] at hnz : complexToE2 w ≠ 0)).comp w complexToE2.contDiff.contDiffAt
      have hsm_t : ContMDiffAt IC IR ∞ (fun z : ℂ ↦ c_ref - Real.log ‖complexToE2 z‖) w :=
        (contDiffAt_const.sub (hsm_norm.log hnz)).contMDiffAt
      have hsm_arg : ContDiffAt ℝ ∞ (fun z : ℂ ↦ (r_ref / ‖complexToE2 z‖) • complexToE2 z) w :=
        ((contDiffAt_const.div hsm_norm hnz).smul complexToE2.contDiff.contDiffAt)
      have hyt : (r_ref / ‖u‖) • u ∈ ζ_pos.target :=
        hδ₀_tgt (ball_subset_closedBall (mem_ball_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hnz]; dsimp [r_ref]; linarith)))
      have hsm_p : ContMDiffAt IC I2 ∞ (fun z : ℂ ↦ ζ_pos.symm ((r_ref / ‖complexToE2 z‖) • complexToE2 z)) w :=
        (ζ_pos.contMDiffOn_invFun.contMDiffAt (ζ_pos.open_target.mem_nhds hyt)).comp w hsm_arg.contMDiffAt
      exact ((hφ_sm.contMDiffAt.comp w (hsm_t.prodMk hsm_p)).congr_of_eventuallyEq hev).contMDiffWithinAt
  -- Assemble the `Diffeomorph`!
  let ballE₀O : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) (Real.exp ε₀), isOpen_ball⟩
  let ωO : TopologicalSpace.Opens (DoubleE2 C) := ⟨Ω, hΩ_open⟩
  let _ : ChartedSpace ℂ ↥(ball (0 : ℂ) (Real.exp ε₀)) := ballE₀O.instChartedSpace
  let _ : ChartedSpace E2 ↥Ω := ωO.instChartedSpace
  let Ψ : Diffeomorph IC I2 ↥(ball (0 : ℂ) (Real.exp ε₀)) ↥Ω ∞ :=
    { toFun := fun w ↦ ⟨Ψ_fun (complexToE2 w.val), hΨ_maps w.val w.2⟩
      invFun := fun x ↦ ⟨complexToE2.symm (Ψ_inv_fun x.val), by
        rw [mem_ball_zero_iff, complexToE2.symm.norm_map]
        by_cases hxp : x.val = S.xPos
        · have hB : x.val ∈ ζ_pos.symm '' ball (0 : E2) δ₁ :=
            ⟨0, mem_ball_self hδ₁_pos, hζ_0.trans hxp.symm⟩
          dsimp only [Ψ_inv_fun]; rw [ite_eq_left hB, hxp, hxp_c, norm_zero]; exact Real.exp_pos _
        · rw [hΨ_inv_norm x.val x.2 hxp]; exact Real.exp_lt_exp.mpr (x.2.resolve_left hxp).2⟩
      left_inv := fun w ↦ Subtype.ext (by dsimp only; rw [hΨ_left w.val w.2, complexToE2.symm_apply_apply])
      right_inv := fun x ↦ Subtype.ext (by dsimp only; rw [complexToE2.apply_symm_apply, hΨ_right x.val x.2])
      contMDiff_toFun := fun w ↦
        (ContMDiffAt.subtypeVal_comp_iff ωO _ w).mp
          ((hΨ_sm.contMDiffAt (isOpen_ball.mem_nhds w.2)).comp w
            (contMDiff_subtype_val (U := ballE₀O)).contMDiffAt)
      contMDiff_invFun := fun x ↦
        (ContMDiffAt.subtypeVal_comp_iff ballE₀O _ x).mp
          ((hΨ_inv_sm.contMDiffAt (hΩ_open.mem_nhds x.2)).comp x
            (contMDiff_subtype_val (U := ωO)).contMDiffAt) }
  have hΨ_zero : (Ψ ⟨0, mem_ball_self (Real.exp_pos ε₀)⟩).val = S.xPos := by
    change Ψ_fun (complexToE2 0) = S.xPos
    simp only [map_zero, Ψ_fun, norm_zero, hδ₁_pos, ↓reduceIte]
    exact hζ_0
  have hΨ_norm : ∀ x : ↥Ω, x.val ≠ S.xPos → ‖(Ψ.symm x).val‖ = Real.exp (greenFn S x.val) := by
    intro x hx
    change ‖complexToE2.symm (Ψ_inv_fun x.val)‖ = _
    rw [complexToE2.symm.norm_map, hΨ_inv_norm x.val x.2 hx]
  refine ⟨Ω, ε₀, hΩ_open, Ψ, by positivity, hHpos_sub_Ω, hxNeg_not_Ω, Or.inl rfl, hΨ_zero, hΨ_norm,
    fun x ↦ ?_, fun x ↦ ?_⟩
  · by_cases hxp : x.val = S.xPos
    · have : (Ψ.symm x).val = 0 := by
        have h := congrArg (fun p : ↥Ω ↦ (Ψ.symm p).val) (Subtype.ext (hxp.trans hΨ_zero.symm))
        simpa [Ψ.symm_apply_apply] using h
      rw [this, norm_zero]
      exact ⟨fun h ↦ by norm_num at h, fun hf ↦ absurd (hxp ▸ hf) (xPos_mem_doubleHpos_diff_fix S).2⟩
    · rw [hΨ_norm x hxp, Real.exp_eq_one_iff]
      have hxn : x.val ≠ S.xNeg := fun h ↦ hxNeg_not_Ω (h ▸ x.2)
      exact (greenFn_sign_trichotomy hSigma_euler S).2.2 x.val hxp hxn
  · by_cases hxp : x.val = S.xPos
    · have : (Ψ.symm x).val = 0 := by
        have h := congrArg (fun p : ↥Ω ↦ (Ψ.symm p).val) (Subtype.ext (hxp.trans hΨ_zero.symm))
        simpa [Ψ.symm_apply_apply] using h
      rw [this, norm_zero]
      exact ⟨fun _ ↦ hxp ▸ xPos_mem_doubleHpos_diff_fix S, fun _ ↦ one_pos⟩
    · rw [hΨ_norm x hxp, Real.exp_lt_one_iff]
      constructor
      · intro hlt
        have hxn : x.val ≠ S.xNeg := fun h ↦ hxNeg_not_Ω (h ▸ x.2)
        have hnf : x.val ∉ doubleFixSet C := fun hf ↦ by
          linarith [greenFn_eq_zero_of_swap_eq_self S hf]
        refine ⟨?_, hnf⟩
        by_contra hnhp
        have hhn : x.val ∈ doubleHneg C :=
          (doubleHpos_union_doubleHneg (C := C) ▸ mem_univ x.val).resolve_left hnhp
        linarith [hpos x.val hhn hxn hnf]
      · rintro ⟨hp, hnf⟩; exact hneg x.val hp hxp hnf

end GradientFlowChart

end LeanGeometry.Ilmanen1995
