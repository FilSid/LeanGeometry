module

public import LeanGeometry.Analysis.PoincareLelongPlane
public import LeanGeometry.Geometry.Kahler.VolumeRicci
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Topology.Algebra.Support
import Mathlib.Tactic.Ring

/-! # Weak complex Hessians of functions of one complex coordinate

For the branch term in Sun–Zhang (3.4), use product Lebesgue measure
in the original coordinates. For a weight
depending on the first coordinate only, the tangential derivatives vanish
by integration by parts on the fibers. The remaining component is the
one-dimensional half-Laplacian tested on the normal slices.
-/

public section
namespace LeanGeometry.Kahler

open MeasureTheory KAWA Complex Set Topology
open scoped ContDiff

variable {m : ℕ}
local notation "V" => (Fin m → ℂ)
local notation "W" => (Fin (m + 1) → ℂ)
local notation "L" => (Fin.consEquivL ℝ (fun _ : Fin (m + 1) ↦ ℂ))

private theorem measurePreserving_cons (m : ℕ) :
    MeasurePreserving (Fin.consEquivL ℝ (fun _ : Fin (m + 1) ↦ ℂ))
      ((volume : Measure ℂ).prod volume) volume := by
  convert (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) 0).symm using 1
  ext p i
  cases i using Fin.cases <;> simp

private theorem measurableEmbedding_cons (m : ℕ) :
    MeasurableEmbedding (Fin.consEquivL ℝ (fun _ : Fin (m + 1) ↦ ℂ)) :=
  (Fin.consEquivL ℝ (fun _ : Fin (m + 1) ↦ ℂ)).toHomeomorph.toMeasurableEquiv.measurableEmbedding

variable {g : ℂ → ℝ} {φ : (Fin (m + 1) → ℂ) → ℝ}

variable (m) in
/-- A locally integrable normal weight remains locally integrable in the
ambient chart, including along the hyperplane. -/
theorem locallyIntegrable_firstCoord (hg : LocallyIntegrable g) :
    LocallyIntegrable (fun z : Fin (m + 1) → ℂ ↦ g (z 0)) := by
  rw [locallyIntegrable_iff]
  intro K hK
  rw [← (measurePreserving_cons m).map_eq, (measurableEmbedding_cons m).integrableOn_map_iff]
  let S := (Fin.consEquivL ℝ (fun _ : Fin (m + 1) ↦ ℂ)) ⁻¹' K
  have hs : IsCompact S := (L).toHomeomorph.isCompact_preimage.mpr hK
  have ha := hs.image continuous_fst
  have hb := hs.image continuous_snd
  let : IsFiniteMeasure (volume.restrict (Prod.snd '' S)) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have h : IntegrableOn (fun p : ℂ × V ↦ g p.1) ((Prod.fst '' S) ×ˢ (Prod.snd '' S))
      ((volume : Measure ℂ).prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact (hg.integrableOn_isCompact ha).comp_fst _
  simp only [Function.comp_def, Fin.consEquivL_apply, Fin.cons_zero]
  exact h.mono_set fun p hp ↦ ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩

private theorem integrable_hessian {f : W → ℝ} (hf : LocallyIntegrable f)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (u v : W) :
    Integrable (fun z ↦ f z * fderiv ℝ (fderiv ℝ φ) z u v) := by
  have hp : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have h := ((hp.continuous_fderiv one_ne_zero).clm_apply
    (continuous_const (y := u))).clm_apply (continuous_const (y := v))
  exact hf.integrable_smul_right_of_hasCompactSupport h
    (((hc.fderiv ℝ).fderiv_apply ℝ u).mono_of_eq_zero fun z hz ↦ by simp [hz])

private theorem deriv_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (z v w : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y w) z v = fderiv ℝ (fderiv ℝ f) z v w := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp z
    ((hd.differentiable one_ne_zero z).hasFDerivAt)
  exact DFunLike.congr_fun h.fderiv v

/-- Every second derivative involving a tangential direction integrates
to zero against a weight in the first coordinate alone. -/
theorem integral_firstCoord_mul_hessian_eq_zero (hg : LocallyIntegrable g)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (u v : W) (hu : u 0 = 0) :
    (∫ z : W, g (z 0) * fderiv ℝ (fderiv ℝ φ) z u v) = 0 := by
  let F := fun z : W ↦ g (z 0) * fderiv ℝ (fderiv ℝ φ) z u v
  have hF : Integrable F := integrable_hessian (locallyIntegrable_firstCoord m hg) hφ hc u v
  rw [← (measurePreserving_cons m).integral_comp (measurableEmbedding_cons m) F,
    integral_prod (fun p ↦ F (L p)) ((measurePreserving_cons m).integrable_comp_of_integrable hF)]
  have hz (b : ℂ) : (∫ y : V, F (L (b,y))) = 0 := by
    let s := fun y : V ↦ L (b,y)
    have hs : Isometry (fun y : V ↦ (b,y)) := by intro y y'; simp [Prod.edist_eq]
    have hs' : IsClosedEmbedding s := (L).toHomeomorph.isClosedEmbedding.comp hs.isClosedEmbedding
    let ψ := fun z : W ↦ fderiv ℝ φ z v
    have hd : ContDiff ℝ 1 ψ :=
      (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hds : ContDiff ℝ 1 s := (L).contDiff.comp (contDiff_const.prodMk contDiff_id)
    have h := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
      (μ := volume) (hd.comp hds) ((hc.fderiv_apply ℝ v).comp_isClosedEmbedding hs') (Fin.tail u)
    have he (y : V) : F (L (b,y)) = g b * fderiv ℝ (ψ ∘ s) y (Fin.tail u) := by
      have hd' := (L).hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) b y)
      have hy := ((hd.differentiable one_ne_zero (s y)).hasFDerivAt.comp y hd').fderiv
      have hval : L (0, Fin.tail u) = u := by
        change Fin.cons (0 : ℂ) (Fin.tail u) = u
        rw [← hu, Fin.cons_self_tail]
      have h0 : L (b,y) 0 = b := by simp
      have h1 : fderiv ℝ (ψ ∘ s) y (Fin.tail u) = fderiv ℝ ψ (s y) (L (0, Fin.tail u)) :=
        DFunLike.congr_fun hy _
      rw [h1, hval]
      unfold F ψ
      rw [h0, deriv_eval hφ]
    simp_rw [he]
    rw [integral_const_mul, h, mul_zero]
  simp_rw [hz, integral_zero]

private theorem integral_hessian_congr (hg : LocallyIntegrable g)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) {u v a b : W}
    (hu : u 0 = a 0) (hv : v 0 = b 0) :
    (∫ z : W, g (z 0) * fderiv ℝ (fderiv ℝ φ) z u v) =
      ∫ z : W, g (z 0) * fderiv ℝ (fderiv ℝ φ) z a b := by
  have h (x y w : W) (hxy : x 0 = y 0) :
      (∫ z : W, g (z 0) * fderiv ℝ (fderiv ℝ φ) z x w) =
        ∫ z : W, g (z 0) * fderiv ℝ (fderiv ℝ φ) z y w := by
    have ht := integral_firstCoord_mul_hessian_eq_zero hg hφ hc (x - y) w
      (by rw [Pi.sub_apply, hxy, sub_self])
    simp only [map_sub, sub_apply, mul_sub] at ht
    have hw := locallyIntegrable_firstCoord m hg
    rw [integral_sub (integrable_hessian hw hφ hc x w) (integrable_hessian hw hφ hc y w)] at ht
    exact sub_eq_zero.mp ht
  have hs (z x y : W) := (hφ.contDiffAt (x := z) |>.isSymmSndFDerivAt (by simp)).eq x y
  rw [h u a v hu]
  simp_rw [hs _ a v, hs _ a b]
  exact h v b a hv

private theorem ddc_eval (hφ : ContDiff ℝ 2 φ) (x u v : W) :
    localDDC φ x ![u,v] =
      (fderiv ℝ (fderiv ℝ φ) x (I • u) v - fderiv ℝ (fderiv ℝ φ) x u (I • v)) / 2 := by
  rw [localDDC, extDeriv_dC_eq hφ.contDiffAt]
  simp only [leviValue]
  ring

/-- Absolute integrability of every coefficient tested against an arbitrary
locally integrable weight. -/
theorem integrable_mul_localDDC {f : W → ℝ} (hf : LocallyIntegrable f)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (u v : W) :
    Integrable (fun z : W ↦ f z * localDDC φ z ![u,v]) := by
  simp only [ddc_eval hφ, ← mul_div_assoc, mul_sub]
  exact ((integrable_hessian hf hφ hc (I • u) v).sub
    (integrable_hessian hf hφ hc u (I • v))).div_const 2

theorem integrable_firstCoord_mul_localDDC (hg : LocallyIntegrable g)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (u v : W) :
    Integrable (fun z : W ↦ g (z 0) * localDDC φ z ![u,v]) :=
  integrable_mul_localDDC (locallyIntegrable_firstCoord m hg) hφ hc u v

private theorem integral_ddc_congr (hg : LocallyIntegrable g)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) {u v a b : W}
    (hu : u 0 = a 0) (hv : v 0 = b 0) :
    (∫ z : W, g (z 0) * localDDC φ z ![u,v]) =
      ∫ z : W, g (z 0) * localDDC φ z ![a,b] := by
  have hi : (I • u) 0 = (I • a) 0 := by rw [Pi.smul_apply, Pi.smul_apply, hu]
  have hj : (I • v) 0 = (I • b) 0 := by rw [Pi.smul_apply, Pi.smul_apply, hv]
  simp only [ddc_eval hφ, ← mul_div_assoc, mul_sub, integral_div]
  have hw := locallyIntegrable_firstCoord m hg
  rw [integral_sub (integrable_hessian hw hφ hc _ _) (integrable_hessian hw hφ hc _ _),
    integral_sub (integrable_hessian hw hφ hc _ _) (integrable_hessian hw hφ hc _ _),
    integral_hessian_congr hg hφ hc hi hv, integral_hessian_congr hg hφ hc hu hj]

private theorem hessian_slice (hφ : ContDiff ℝ 2 φ) (y : V) (b r s : ℂ) :
    fderiv ℝ (fderiv ℝ (fun z : ℂ ↦ φ (L (z,y)))) b r s =
      fderiv ℝ (fderiv ℝ φ) (L (b,y)) (L (r,0)) (L (s,0)) := by
  let p := fun z : ℂ ↦ L (z,y)
  have hp (z : ℂ) := (L).hasFDerivAt.comp z (hasFDerivAt_prodMk_left (𝕜 := ℝ) z y)
  have hψ : ContDiff ℝ 2 (φ ∘ p) := hφ.comp ((L).contDiff.comp (contDiff_id.prodMk contDiff_const))
  have he : (fun z ↦ fderiv ℝ (φ ∘ p) z s) =
      (fun x ↦ fderiv ℝ φ x (L (s,0))) ∘ p := by
    funext z
    exact DFunLike.congr_fun
      (((hφ.differentiable two_ne_zero (p z)).hasFDerivAt.comp z (hp z)).fderiv) s
  have hd : ContDiff ℝ 1 (fun x ↦ fderiv ℝ φ x (L (s,0))) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  change fderiv ℝ (fderiv ℝ (φ ∘ p)) b r s = _
  rw [← deriv_eval hψ, he]
  have h' := DFunLike.congr_fun
    (((hd.differentiable one_ne_zero (p b)).hasFDerivAt.comp b (hp b)).fderiv) r
  exact h'.trans (deriv_eval hφ _ _ _)

open InnerProductSpace Laplacian

private theorem real_bilin_plane (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
    (hs : B 1 I = B I 1) (c d : ℂ) :
    (B (I * c) d - B c (I * d)) / 2 =
      (star c * d).im * ((1 / 2 : ℝ) * (B 1 1 + B I I)) := by
  have he (x : ℂ) : x.re • (1 : ℂ) + x.im • I = x := by
    simp only [Complex.real_smul, mul_one, Complex.re_add_im]
  have hx (u v : ℂ) : B u v =
      u.re * (v.re * B 1 1 + v.im * B 1 I) +
      u.im * (v.re * B I 1 + v.im * B I I) := by
    calc
      _ = B (u.re • (1 : ℂ) + u.im • I) (v.re • (1 : ℂ) + v.im • I) := by rw [he, he]
      _ = _ := by
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
        ring
  rw [hx, hx c, hs, I_mul_re, I_mul_im, I_mul_re, I_mul_im,
    Complex.star_def, mul_im, conj_im, conj_re]
  ring

private theorem ddc_slice (hφ : ContDiff ℝ 2 φ) (y : V) (b c d : ℂ) :
    localDDC φ (L (b,y)) ![L (c,0), L (d,0)] =
      (star c * d).im * ((1 / 2 : ℝ) * Δ (fun z : ℂ ↦ φ (L (z,y))) b) := by
  let ψ := fun z : ℂ ↦ φ (L (z,y))
  have hψ : ContDiff ℝ 2 ψ := hφ.comp ((L).contDiff.comp (contDiff_id.prodMk contDiff_const))
  have he (a : ℂ) : I • L (a,0) = L (I * a,0) := by
    funext i
    cases i using Fin.cases <;> simp
  rw [ddc_eval hφ, he, he, ← hessian_slice hφ, ← hessian_slice hφ, laplacian_complex_plane_apply]
  exact real_bilin_plane _ (hψ.contDiffAt.isSymmSndFDerivAt (by simp) |>.eq 1 I) c d

/-- The coefficient of the weak complex Hessian in directions u,v reduces
to a family of normal half-Laplacians. The factor is the real oriented
area of the projections of u,v to the first complex coordinate. -/
theorem integral_firstCoord_mul_localDDC (hg : LocallyIntegrable g)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (u v : W) :
    (∫ z : W, g (z 0) * localDDC φ z ![u,v]) =
      (star (u 0) * v 0).im * ∫ y : V, ∫ b : ℂ,
        g b * ((1 / 2 : ℝ) * Δ (fun z : ℂ ↦ φ (Fin.cons z y)) b) := by
  let a := L (u 0,0)
  let d := L (v 0,0)
  have hu : u 0 = a 0 := by simp [a]
  have hv : v 0 = d 0 := by simp [d]
  let F := fun z : W ↦ g (z 0) * localDDC φ z ![a,d]
  have hF : Integrable F := integrable_firstCoord_mul_localDDC hg hφ hc a d
  rw [integral_ddc_congr hg hφ hc hu hv, ← (measurePreserving_cons m).integral_comp (measurableEmbedding_cons m) F,
    integral_prod_symm (fun p ↦ F (L p)) ((measurePreserving_cons m).integrable_comp_of_integrable hF),
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b ↦ ?_)
  dsimp only [F, a, d]
  rw [ddc_slice hφ, Fin.consEquivL_apply, Fin.cons_zero, mul_left_comm]
  rfl

variable (m) in
/-- Local integrability of the logarithm at a coordinate branch divisor. -/
theorem locallyIntegrable_log_normSq_firstCoord :
    LocallyIntegrable (fun z : W ↦ Real.log (normSq (z 0))) :=
  locallyIntegrable_firstCoord m locallyIntegrable_log_normSq

/-- The logarithmic factor times each coefficient of the test form is integrable. -/
theorem integrable_log_normSq_firstCoord_mul_localDDC
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (u v : W) :
    Integrable (fun z : W ↦ Real.log (normSq (z 0)) * localDDC φ z ![u,v]) :=
  integrable_firstCoord_mul_localDDC locallyIntegrable_log_normSq hφ hc u v

/-- The restriction of a continuous compactly supported test function
to any parallel hyperplane is integrable for its own Lebesgue measure. -/
theorem integrable_firstCoord_slice (hφ : Continuous φ) (hc : HasCompactSupport φ) (a : ℂ) :
    Integrable (fun y : V ↦ φ (Fin.cons a y)) := by
  have hs : Isometry (fun y : V ↦ (a,y)) := by intro y y'; simp [Prod.edist_eq]
  have he := (L).toHomeomorph.isClosedEmbedding.comp hs.isClosedEmbedding
  exact (hφ.comp he.continuous).integrable_of_hasCompactSupport (hc.comp_isClosedEmbedding he)

/-- Poincaré–Lelong for a coordinate hyperplane with KAWA's normalization
of i∂∂̄. The pair (e₀, i e₀) contributes 2π times hyperplane measure and
all components involving a tangential direction vanish. -/
theorem integral_log_normSq_firstCoord_mul_localDDC
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (u v : W) :
    (∫ z : W, Real.log (normSq (z 0)) * localDDC φ z ![u,v]) =
      (star (u 0) * v 0).im * (2 * Real.pi * ∫ y : V, φ (Fin.cons (0 : ℂ) y)) := by
  rw [integral_firstCoord_mul_localDDC locallyIntegrable_log_normSq hφ hc,
    ← integral_const_mul (2 * Real.pi)]
  apply congrArg (_ * ·)
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  have hs : Isometry (fun b : ℂ ↦ (b,y)) := by intro b b'; simp [Prod.edist_eq]
  have hψ : ContDiff ℝ 2 (fun b : ℂ ↦ φ (L (b,y))) :=
    hφ.comp ((L).contDiff.comp (contDiff_id.prodMk contDiff_const))
  exact integral_log_normSq_mul_laplacian hψ
    (hc.comp_isClosedEmbedding ((L).toHomeomorph.isClosedEmbedding.comp hs.isClosedEmbedding))

end LeanGeometry.Kahler
