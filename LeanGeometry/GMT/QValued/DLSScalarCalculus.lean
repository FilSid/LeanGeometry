module

public import LeanGeometry.GMT.QValued.DLSProbeSobolev
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! # Scalar calculus for the intrinsic theory

The partial derivative bounds used by DLS (arXiv:0803.0060v4, Proposition
4.1) are stable under finite minima. On a bounded open set we may apply
the positive-part formula in W¹,¹ even for the endpoint p = ∞. The
derivative actually equals the active branch's derivative, so the
original Lᵖ integrability and the pointwise bound are retained.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter TauCeti Set Bornology
open scoped ENNReal ContDiff

variable {m : ℕ} {Ω : Opens (Source m)} {p : ℝ≥0∞}
  {u v g : Source m → ℝ} {j : Fin m}
  {b : Fin m → Source m → ℝ}

local notation "μ" => volume.restrict (Ω : Set (Source m))

/-- The distributional identity for a single partial derivative, in
TauCeti's directional notation. -/
theorem IsWeakPartial.line (h : IsWeakPartial Ω u g j) (hp : 1 ≤ p)
    (hu : MemLp u p μ) (hg : MemLp g p μ) :
    HasWeakLineDerivOn volume Ω u g (EuclideanSpace.single j 1) := by
  refine hasWeakLineDerivOn_iff_testFunction.mpr ⟨inferInstance,
    locallyIntegrableOn_of_locallyIntegrable_restrict (hu.locallyIntegrable hp),
    locallyIntegrableOn_of_locallyIntegrable_restrict (hg.locallyIntegrable hp), ?_⟩
  intro φ
  rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul,
    ← setIntegral_smul_eq_integral_smul]
  have he := congrArg Neg.neg (h φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset).symm
  simpa only [smul_eq_mul, neg_neg, mul_comm,
    (φ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv] using he

/-- A weak derivative in a coordinate direction tests against the
partial derivative used in Definition 0.5. -/
theorem dls_partial_of_line
    (h : HasWeakLineDerivOn volume Ω u g (EuclideanSpace.single j 1)) :
    IsWeakPartial Ω u g j := by
  intro φ hφ hs ht
  have he := h.integral_lineDeriv_smul_eq_neg_integral_smul ⟨φ,hφ,hs,ht⟩
  change (∫ x, lineDeriv ℝ φ x (EuclideanSpace.single j 1) • u x) =
    -(∫ x, φ x • g x) at he
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport (fun h => hx (ht h))]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun h => hx (ht h))])]
  simpa only [neg_neg,smul_eq_mul,mul_comm,
    (hφ.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv] using
      congrArg Neg.neg he.symm

/-- Real-valued W¹,ᵖ membership with prescribed coordinate majorants. -/
@[expose] def DLSScalarBound (Ω : Opens (Source m)) (p : ℝ≥0∞)
    (u : Source m → ℝ) (b : Fin m → Source m → ℝ) : Prop :=
  MemLp u p (volume.restrict (Ω : Set (Source m))) ∧ ∀ j, ∃ g : Source m → ℝ,
    MemLp g p (volume.restrict (Ω : Set (Source m))) ∧ IsWeakPartial Ω u g j ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (Source m)), |g x| ≤ b j x

/-- Adding a constant and scaling the function scale its derivative
bounds by the absolute value of the coefficient. -/
theorem DLSScalarBound.affine (hu : DLSScalarBound Ω p u b) (hp : 1 ≤ p)
    (hb : IsBounded (Ω : Set (Source m))) (c a : ℝ) :
    DLSScalarBound Ω p (fun x => c + a * u x) (fun j x => |a| * b j x) := by
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  refine ⟨(memLp_const c).add (hu.1.const_mul a),fun j => ?_⟩
  obtain ⟨g,hg,hd,hle⟩ := hu.2 j
  refine ⟨_,hg.const_mul a,dls_partial_of_line ?_,?_⟩
  · have h := (hasWeakLineDerivOn_const c).add ((hd.line hp hu.1 hg).const_smul a)
    simpa only [Pi.add_def,Pi.smul_def,smul_eq_mul,zero_add] using h
  · filter_upwards [hle] with x hx
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg a)

/-- Positive part formula on a bounded domain, obtained by assembling
the weak coordinate derivatives into an integrable jet. -/
theorem dls_posPart_partial (hb : IsBounded (Ω : Set (Source m))) (hp : 1 ≤ p)
    {G : Fin m → Source m → ℝ} (hu : MemLp u p μ)
    (hg : ∀ j, MemLp (G j) p μ) (hd : ∀ j, IsWeakPartial Ω u (G j) j)
    (j : Fin m) :
    HasWeakLineDerivOn volume Ω (fun x => max (u x) 0)
      ({x | 0 < u x}.indicator (G j)) (EuclideanSpace.single j 1) := by
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let V (x : Source m) : Source m := WithLp.toLp 2 (fun i => G i x)
  have hV : MemLp V 1 μ := MemLp.of_eval_piLp fun i => (hg i).mono_exponent hp
  have hD : HasWeakFDerivOn volume Ω u (fun x => innerSL ℝ (V x)) := by
    apply (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.hasWeakFDerivOn_of_forall
      (locallyIntegrableOn_of_locallyIntegrable_restrict (hu.locallyIntegrable hp))
    intro i
    simp only [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply,
      innerSL_apply_apply,EuclideanSpace.inner_single_right,RCLike.conj_to_real,one_mul]
    exact (hd i).line hp hu (hg i)
  have h₁ := hu.mono_exponent hp
  have hD' : HasWeakFDerivOn volume Ω (h₁.toLp u)
      (fun x => innerSL ℝ (hV.toLp V x)) := by
    apply (hD.congr_ae h₁.coeFn_toLp.symm).congr_ae_deriv
    filter_upwards [hV.coeFn_toLp] with x hx using congrArg (innerSL ℝ) hx.symm
  let w : W1p volume Ω 1 := W1p.mk (h₁.toLp u) (hV.toLp V) hD'
  have hw : (W1p.value w : Source m → ℝ) =ᵐ[μ] u := by
    rw [W1p.value_mk]
    exact h₁.coeFn_toLp
  have hv : (W1p.gradient w : Source m → Source m) =ᵐ[μ] V := by
    rw [W1p.gradient_mk]
    exact hV.coeFn_toLp
  have h := (W1p.hasWeakFDerivOn_posPart (by simp) w).hasWeakLineDerivOn
    (EuclideanSpace.single j 1)
  refine (h.congr_ae ?_).congr_ae_deriv ?_
  · filter_upwards [hw] with x hx using congrArg (fun t => max t 0) hx
  · filter_upwards [hw,hv] with x hx hy
    by_cases hpos : 0 < u x <;> simp [Set.indicator,hx,hy,hpos,V,EuclideanSpace.inner_single_right]


/-- The pointwise minimum retains the same bounds, including when the
two functions agree on a set of positive measure. -/
theorem DLSScalarBound.min (hu : DLSScalarBound Ω p u b) (hv : DLSScalarBound Ω p v b)
    (hp : 1 ≤ p) (hb : IsBounded (Ω : Set (Source m))) :
    DLSScalarBound Ω p (fun x => min (u x) (v x)) b := by
  choose G hG hD hle using hu.2
  choose F hF hE hle' using hv.2
  have hdiff (i : Fin m) : IsWeakPartial Ω (u-v) (G i - F i) i :=
    dls_partial_of_line (((hD i).line hp hu.1 (hG i)).sub ((hE i).line hp hv.1 (hF i)))
  refine ⟨hu.1.inf hv.1,fun i => ?_⟩
  have hplus := dls_posPart_partial hb hp (hu.1.sub hv.1)
    (fun j => (hG j).sub (hF j)) hdiff i
  let A := {x | 0 < (u-v) x}
  have hm : NullMeasurableSet A μ :=
    nullMeasurableSet_lt aemeasurable_const (hu.1.sub hv.1).aemeasurable
  have hmem : MemLp (A.indicator (G i - F i)) p μ := by
    have h := (hG i).sub (hF i)
    exact MemLp.of_le h (h.aestronglyMeasurable.indicator₀ hm) (Eventually.of_forall fun x =>
      norm_indicator_le_norm_self _ _)
  refine ⟨_,(hG i).sub hmem,dls_partial_of_line ?_,?_⟩
  · refine (((hD i).line hp hu.1 (hG i)).sub hplus).congr_ae
      (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]
    by_cases h : u x ≤ v x
    · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),sub_zero]
    · rw [min_eq_right (le_of_not_ge h),max_eq_left (sub_nonneg.mpr (le_of_not_ge h)),
        sub_sub_cancel]
  · filter_upwards [hle i,hle' i] with x hx hy
    by_cases hxA : x ∈ A
    · simpa only [Pi.sub_apply,indicator_of_mem hxA,sub_sub_cancel] using hy
    · simpa only [Pi.sub_apply,indicator_of_notMem hxA,sub_zero] using hx

end LeanGeometry.QValued
