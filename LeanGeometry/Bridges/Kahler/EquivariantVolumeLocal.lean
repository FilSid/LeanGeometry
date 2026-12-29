module

import LeanGeometry.Bridges.Kahler.WeightedCompact
import LeanGeometry.Geometry.Kahler.DriftContinuity
public import LeanGeometry.Bridges.Kahler.MixedVolume
import LeanGeometry.Geometry.Kahler.PrimitivePencil
import LeanGeometry.Geometry.Kahler.ConeLocalEnergy
import LeanGeometry.Analysis.Matrix.JacobiDet
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Ring

/-! # Compactly supported variation of a tilted Kähler volume

The variation of the determinant and the variation of the exponential
combine into a weighted Laplacian when the two potentials have the same
Hamiltonian vector field. The derivative of the compactly supported test
is the only term left after integration by parts.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix MeasureTheory Filter Set Real Function
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Topology ENNReal ComplexOrder Matrix.Norms.Elementwise

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
local notation "μ(" a "," h ")" =>
    riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive a h)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

omit [IsManifold 𝓘(ℂ, V) ω X] [T2Space X] [SigmaCompactSpace X] in
private theorem continuous_mixed_line (hw : IsPositiveForm w) (A B : Fin n → ↥(closedForms n X)) :
    Continuous (fun u : ℝ × X ↦ mixedDensity w (A + u.1 • B) u.2) := by
  classical
  have he (t : ℝ) (x : X) : mixedDensity w (A + t • B) x =
      ∑ S : Finset (Fin n), t ^ S.card * mixedDensity w (S.piecewise B A) x := by
    let M := (LinearMap.proj x : (X → ℝ) →ₗ[ℝ] ℝ).compMultilinearMap (mixedDensity w)
    change M (A + t • B) = _
    rw [add_comm, M.map_add_univ]
    exact Finset.sum_congr rfl fun S _ ↦ multilinear_piecewise_smul M S t A B
  simp_rw [he]
  exact continuous_finsetSum _ fun S _ ↦ (continuous_fst.pow S.card).mul
    ((hw.mixedDensity_continuous _).comp continuous_snd)

omit [IsManifold 𝓘(ℂ, V) ω X] [T2Space X] [SigmaCompactSpace X] in
private theorem continuous_mixed_line_deriv (hw : IsPositiveForm w) (A B : Fin n → ↥(closedForms n X)) :
    Continuous (fun u : ℝ × X ↦ ∑ i, mixedDensity w (update (A + u.1 • B) i (B i)) u.2) := by
  classical
  apply continuous_finsetSum
  intro i _
  have he (t : ℝ) : update (A + t • B) i (B i) = update A i (B i) + t • update B i 0 := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [update_of_ne h]
  simp_rw [he]
  exact hw.continuous_mixed_line _ _

omit [IsManifold 𝓘(ℂ, V) ω X] [T2Space X] [SigmaCompactSpace X] in
private theorem determinant_derivative (b a : ↥(closedForms n X)) (t : ℝ)
    (hp : IsPositiveForm (b + t • a)) (x : X) :
    let e := achart V x
    let z := e.val x
    HasDerivAt (fun s : ℝ ↦ mixedDensity w (fun _ ↦ b + s • a) x)
      (mixedDensity w (fun _ ↦ b + t • a) x *
        ((metricMatrix (b + t • a) e z)⁻¹ * metricMatrix a e z).trace.re) t := by
  intro e z
  let A := metricMatrix b e z
  let B := metricMatrix a e z
  have he (s : ℝ) : metricMatrix (b + s • a) e z = A + s • B := by
    rw [metricMatrix_add, metricMatrix_smul]
  have hz := e.val.map_source (mem_chart_source V x)
  have hi := (hp.posDef e hz).det_pos.ne'
  rw [he] at hi
  have hd : HasDerivAt (fun s : ℝ ↦ A + s • B) B t := by
    simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const B).const_add A
  have h := (hasDerivWithinAt_det (hd.hasDerivWithinAt (s := univ))
    (isUnit_iff_ne_zero.mpr hi)).hasDerivAt univ_mem
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  change HasDerivAt (fun s : ℝ ↦ (A + s • B).det.re)
    ((A + t • B).det * ((A + t • B)⁻¹ * B).trace).re t at hr
  have hreal : ((A + t • B).det).im = 0 := by
    rw [← he]
    exact (Complex.pos_iff.mp (hp.posDef e hz).det_pos).2.symm
  simp only [Complex.mul_re, hreal, zero_mul, sub_zero] at hr
  simp only [mixedDensity_apply, mixedDet_const]
  change HasDerivAt (fun s : ℝ ↦ (metricMatrix (b + s • a) e z).det.re /
    (metricMatrix w e z).det.re)
    ((metricMatrix (b + t • a) e z).det.re / (metricMatrix w e z).det.re *
      ((metricMatrix (b + t • a) e z)⁻¹ * metricMatrix a e z).trace.re) t
  simp only [he, B, div_mul_eq_mul_div] at hr ⊢
  exact hr.div_const _

omit [SigmaCompactSpace X] in
private theorem integral_derivative_on_support {u v : ℝ → X → ℝ}
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (hu : Continuous (uncurry u)) (hv : Continuous (uncurry v))
    (hd : ∀ t x, HasDerivAt (fun s ↦ u s x) (v t x) t)
    (K : Set X) (hK : IsCompact K) (hu₀ : ∀ t x, x ∉ K → u t x = 0)
    (hv₀ : ∀ t x, x ∉ K → v t x = 0) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ x, u s x ∂μ) (∫ x, v t x ∂μ) t := by
  have hslice {f : ℝ → X → ℝ} (hf : Continuous (uncurry f)) (s : ℝ) :
      Continuous (f s) := hf.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := t - 1) (b := t + 1) |>.prod hK).exists_bound_of_continuousOn
    hv.continuousOn
  have hI : Icc (t - 1) (t + 1) ∈ 𝓝 t := Icc_mem_nhds (sub_lt_self _ one_pos) (lt_add_one _)
  have hKi : Integrable (K.indicator (fun _ : X ↦ C)) μ :=
    IntegrableOn.integrable_indicator (integrableOn_const (hK.measure_lt_top (μ := μ)).ne) hK.measurableSet
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := u) (F' := v) hI
    (.of_forall fun s ↦ (hslice hu s).aestronglyMeasurable)
    ((hslice hu t).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ by by_contra hk; exact hx (hu₀ t x hk)))
    (hslice hv t).aestronglyMeasurable (.of_forall fun x s hs ↦ ?_) hKi
    (.of_forall fun x s _ ↦ hd s x)).2
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx]
    exact hC (s,x) ⟨hs,hx⟩
  rw [indicator_of_notMem hx, hv₀ s x hx, norm_zero]

/-- Variation of the tilted top power for one compactly supported test.
The directional relation specifies the normalization of the varying weight. -/
theorem hasDerivAt_tilted_volume_test (hw : IsPositiveForm w)
    (b : ↥(closedForms n X)) (H D p χ : FunR) (hχ : HasCompactSupport χ) (t : ℝ)
    (hp : IsPositiveForm (b + t • ddC n X p))
    (hh : ∀ x, hp.gradientPair (H + t • D) p x = 2 * D x) :
    let S (s : ℝ) (x : X) := Real.exp (-(H x + s * D x)) *
      mixedDensity w (fun _ ↦ b + s • ddC n X p) x
    HasDerivAt (fun s ↦ ∫ x, χ x * S s x ∂μ(w,hw))
      (-(∫ x, hp.gradientPair χ p x * S t x ∂μ(w,hw)) / 2) t := by
  classical
  intro S
  let A : Fin n → ↥(closedForms n X) := fun _ ↦ b
  let B : Fin n → ↥(closedForms n X) := fun _ ↦ ddC n X p
  let W (s : ℝ) (x : X) := Real.exp (-(H x + s * D x))
  let P (s : ℝ) (x : X) := mixedDensity w (A + s • B) x
  let Q (s : ℝ) (x : X) := ∑ i, mixedDensity w (update (A + s • B) i (B i)) x
  let L (s : ℝ) (x : X) := χ x * (W s x * Q s x - D x * S s x)
  have hdP (s : ℝ) (x : X) : HasDerivAt (fun r ↦ P r x) (Q s x) s := by
    let T := (LinearMap.proj x : (X → ℝ) →ₗ[ℝ] ℝ).compMultilinearMap (mixedDensity w)
    change HasDerivAt (fun r ↦ T (A + r • B)) (∑ i, T (update (A + s • B) i (B i))) s
    exact hasDerivAt_multilinear_line T A B s
  have hdW (s : ℝ) (x : X) : HasDerivAt (fun r ↦ W r x) (-D x * W s x) s := by
    simpa only [W, one_mul, Pi.neg_apply, mul_comm] using
      (((hasDerivAt_id' s).mul_const (D x)).const_add (H x)).neg.exp
  have hd (s : ℝ) (x : X) : HasDerivAt (fun r ↦ χ x * S r x) (L s x) s := by
    convert ((hdW s x).mul (hdP s x)).const_mul (χ x) using 1
    change χ x * (_ - D x * (W s x * P s x)) = _
    ring
  have hW : Continuous (uncurry W) :=
    ((H.contMDiff.continuous.comp continuous_snd).add
      (continuous_fst.mul (D.contMDiff.continuous.comp continuous_snd))).neg.rexp
  have hS : Continuous (uncurry S) := hW.mul (hw.continuous_mixed_line A B)
  have hχc := χ.contMDiff.continuous.comp (continuous_snd (X := ℝ) (Y := X))
  have hL : Continuous (uncurry L) := hχc.mul ((hW.mul (hw.continuous_mixed_line_deriv A B)).sub
    ((D.contMDiff.continuous.comp continuous_snd).mul hS))
  have hzero (x : X) (hx : x ∉ tsupport χ) : χ x = 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp hx).self_of_nhds
  let : IsFiniteMeasureOnCompacts μ(w,hw) := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have hI := integral_derivative_on_support (u := fun s x ↦ χ x * S s x)
    μ(w,hw) (hχc.mul hS) hL hd (tsupport χ)
    hχ.isCompact (fun _ x hx ↦ by rw [hzero x hx, zero_mul])
    (fun _ x hx ↦ by dsimp only [L]; rw [hzero x hx, zero_mul]) t
  convert hI using 1
  have hL' (x : X) : L t x =
      (χ x * hp.driftLaplacian (H + t • D) p x / 2) * S t x := by
    let e := achart V x
    let z := e.val x
    have hQ := (hdP t x).unique (determinant_derivative (w := w) b (ddC n X p) t hp x)
    change Q t x = P t x * ((metricMatrix (b + t • ddC n X p) e z)⁻¹ *
      metricMatrix (ddC n X p) e z).trace.re at hQ
    simp only [L, hQ, driftLaplacian, hh]
    change χ x * (W t x * (P t x * _) - D x * (W t x * P t x)) =
      (χ x * (2 * ((metricMatrix (b + t • ddC n X p) e z)⁻¹ *
        metricMatrix (ddC n X p) e z).trace.re - 2 * D x) / 2) * (W t x * P t x)
    ring
  let τ := H + t • D
  let q := b + t • ddC n X p
  let hb : IsPositiveForm q := hp
  let m := hb.weightedVolume τ
  have hconvert (g : X → ℝ) :
      (∫ x, g x * S t x ∂μ(w,hw)) = ∫ x, g x ∂m := by
    calc
      _ = ∫ x, (g x * W t x) * mixedDensity w (fun _ ↦ q) x ∂μ(w,hw) :=
        integral_congr_ae (.of_forall fun x ↦ (mul_assoc (g x) (W t x) (P t x)).symm)
      _ = ∫ x, (g x * W t x) * mixedDensity q (fun _ ↦ q) x ∂μ(q,hb) :=
        hw.integral_mixedDensity_independent hb (fun x ↦ g x * W t x) _
      _ = ∫ x, g x ∂m := by
        simp_rw [hb.mixedDensity_self, mul_one]
        have hm : Measurable (fun x ↦ ENNReal.ofReal (Real.exp (-τ x))) :=
          τ.contMDiff.continuous.neg.rexp.measurable.ennreal_ofReal
        rw [show m = hb.weightedVolume τ from rfl, weightedVolume,
          integral_withDensity_eq_integral_toReal_smul hm (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        apply integral_congr_ae
        filter_upwards with x
        rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]
        rfl
  have hst := hp.integral_driftLaplacian τ p χ hχ
  let : IsFiniteMeasureOnCompacts m := hp.weightedVolume_isFiniteMeasureOnCompacts τ
  have h₁ : Integrable (fun x ↦ χ x * hp.driftLaplacian τ p x) m :=
    (χ.contMDiff.continuous.mul (hp.driftLaplacian_continuous τ p)).integrable_of_hasCompactSupport
      hχ.mul_right
  have h₂ : Integrable (hp.gradientPair χ p) m :=
    (hp.gradientPair_continuous χ p).integrable_of_hasCompactSupport
      (hp.gradientPair_hasCompactSupport χ p hχ)
  rw [integral_add h₁ h₂] at hst
  simp_rw [hL']
  rw [hconvert (fun x ↦ χ x * hp.driftLaplacian τ p x / 2), hconvert (hp.gradientPair χ p),
    integral_div, neg_eq_of_add_eq_zero_left hst]

end LeanGeometry.Kahler.IsPositiveForm
