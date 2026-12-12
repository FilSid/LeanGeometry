module

public import LeanGeometry.GMT.QValued.DLSFixedTrace
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! # Scalar Sobolev functions associated to Q-valued distance probes

De Lellis–Spadaro, *Q-valued functions revisited*, arXiv:0803.0060v4,
Definitions 0.5 and 0.7. Coordinate weak derivatives assemble in the
Euclidean basis into a TauCeti Sobolev gradient. Uniqueness of that
gradient identifies the variational trace relation with equality modulo
the closed subspace W¹,²₀.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TauCeti TopologicalSpace MeasureTheory Filter
open scoped ContDiff

variable {m Q : ℕ} {Ω : Opens (Source m)} {E : Type*} [NormedAddCommGroup E]

/-- The DLS distributional identity in one coordinate gives the TauCeti
weak line derivative in that basis direction. -/
theorem IsWeakPartial.hasWeakLineDerivOn_all {p : ENNReal} [Fact (1 ≤ p)]
    {u g : Source m → ℝ} {j : Fin m}
    (h : IsWeakPartial Ω u g j) (hu : MemLp u p (volume.restrict (Ω : Set (Source m))))
    (hg : MemLp g p (volume.restrict (Ω : Set (Source m)))) :
    HasWeakLineDerivOn volume Ω u g (EuclideanSpace.single j 1) := by
  refine hasWeakLineDerivOn_iff_testFunction.mpr ⟨inferInstance,
    locallyIntegrableOn_of_locallyIntegrable_restrict (hu.locallyIntegrable Fact.out),
    locallyIntegrableOn_of_locallyIntegrable_restrict (hg.locallyIntegrable Fact.out), ?_⟩
  intro φ
  rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul,
    ← setIntegral_smul_eq_integral_smul]
  have hφ := h φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset
  have he := congrArg Neg.neg hφ.symm
  simpa only [smul_eq_mul, neg_neg, mul_comm,
    (φ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv] using he

/-- The DLS distributional identity in one coordinate gives the TauCeti
weak line derivative in that basis direction. -/
theorem IsWeakPartial.hasWeakLineDerivOn {u g : Source m → ℝ} {j : Fin m}
    (h : IsWeakPartial Ω u g j) (hu : MemLp u 2 (volume.restrict (Ω : Set (Source m))))
    (hg : MemLp g 2 (volume.restrict (Ω : Set (Source m)))) :
    HasWeakLineDerivOn volume Ω u g (EuclideanSpace.single j 1) :=
  h.hasWeakLineDerivOn_all hu hg

/-- Bundle scalar Lᵖ weak partials into W¹,ᵖ for 1 ≤ p ≤ ∞, recording all
gradient coordinates and the original value up to almost-everywhere equality. -/
theorem dls_w1p_of_weak_partials_all {p : ENNReal} [Fact (1 ≤ p)]
    {u : Source m → ℝ} {g : Fin m → Source m → ℝ}
    (hu : MemLp u p (volume.restrict (Ω : Set (Source m))))
    (hg : ∀ j, MemLp (g j) p (volume.restrict (Ω : Set (Source m))))
    (hd : ∀ j, IsWeakPartial Ω u (g j) j) :
    ∃ w : W1p volume Ω p,
      (W1p.valueL w : Source m → ℝ) =ᵐ[volume.restrict (Ω : Set (Source m))] u ∧
      ∀ j, (fun x => W1p.gradient w x j) =ᵐ[volume.restrict (Ω : Set (Source m))] g j := by
  let G (x : Source m) : Source m := WithLp.toLp 2 (fun j => g j x)
  have hG : MemLp G p (volume.restrict (Ω : Set (Source m))) :=
    MemLp.of_eval_piLp (fun j => hg j)
  have hD : HasWeakFDerivOn volume Ω u (fun x => innerSL ℝ (G x)) := by
    apply (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.hasWeakFDerivOn_of_forall
      (locallyIntegrableOn_of_locallyIntegrable_restrict (hu.locallyIntegrable Fact.out))
    intro j
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      innerSL_apply_apply, EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul]
    exact (hd j).hasWeakLineDerivOn_all hu (hg j)
  have hD' : HasWeakFDerivOn volume Ω (hu.toLp u)
      (fun x => innerSL ℝ (hG.toLp G x)) := by
    apply (hD.congr_ae hu.coeFn_toLp.symm).congr_ae_deriv
    filter_upwards [hG.coeFn_toLp] with x hx using congrArg (innerSL ℝ) hx.symm
  refine ⟨W1p.mk (hu.toLp u) (hG.toLp G) hD', ?_, ?_⟩
  · rw [W1p.valueL_apply, W1p.value_mk]
    exact hu.coeFn_toLp
  · intro j
    rw [W1p.gradient_mk]
    filter_upwards [hG.coeFn_toLp] with x hx using congrArg (fun v : Source m => v j) hx

/-- Bundle scalar L² weak partials into a W¹,² element, recording all
gradient coordinates and the original value up to almost-everywhere equality. -/
theorem dls_w1p_of_weak_partials {u : Source m → ℝ} {g : Fin m → Source m → ℝ}
    (hu : MemLp u 2 (volume.restrict (Ω : Set (Source m))))
    (hg : ∀ j, MemLp (g j) 2 (volume.restrict (Ω : Set (Source m))))
    (hd : ∀ j, IsWeakPartial Ω u (g j) j) :
    ∃ w : W1p volume Ω 2,
      (W1p.valueL w : Source m → ℝ) =ᵐ[volume.restrict (Ω : Set (Source m))] u ∧
      ∀ j, (fun x => W1p.gradient w x j) =ᵐ[volume.restrict (Ω : Set (Source m))] g j :=
  dls_w1p_of_weak_partials_all hu hg hd

/-- Every scalar distance probe of a metric Sobolev map belongs to the
bundled scalar Sobolev space. No boundary regularity or boundedness is needed. -/
theorem dls_probe_w1p {f : Source m → Sym E Q} (hf : MemMetricSobolev Ω 2 f)
    (T : Sym E Q) :
    ∃ w : W1p volume Ω 2,
      (W1p.valueL w : Source m → ℝ) =ᵐ[volume.restrict (Ω : Set (Source m))]
        fun x => matchingDist (f x) T := by
  obtain ⟨_,_,b,hb⟩ := hf
  obtain ⟨hu,hpartial⟩ := hb.2 T
  choose g hg hd _ using hpartial
  obtain ⟨w,hw,_⟩ := dls_w1p_of_weak_partials (Ω := Ω) hu hg hd
  exact ⟨w,hw⟩

/-- The scalar trace condition identifies membership in W¹,²₀ by the
value component alone. Weak-gradient uniqueness supplies equality of jets. -/
theorem hasZeroProbeTrace_iff_mem {u : Source m → ℝ} {w : W1p volume Ω 2}
    (hw : (W1p.valueL w : Source m → ℝ) =ᵐ[volume.restrict (Ω : Set (Source m))] u) :
    HasZeroProbeTrace Ω u ↔ w ∈ w1p0Submodule volume Ω 2 := by
  constructor
  · rintro ⟨z,hz⟩
    rw [W1p0.valueL_apply] at hz
    rw [W1p.valueL_apply] at hw
    have he : w = (z : W1p volume Ω 2) := W1p.ext_value (Lp.ext (hw.trans hz.symm))
    rw [he]
    exact z.property
  · intro hm
    refine ⟨⟨w,hm⟩,?_⟩
    rw [W1p0.valueL_apply]
    rw [W1p.valueL_apply] at hw
    exact hw

/-- Equality of two scalar traces in terms of the bundled difference. -/
theorem hasZeroProbeTrace_sub_iff {u v : Source m → ℝ} {w w' : W1p volume Ω 2}
    (hw : (W1p.valueL w : Source m → ℝ) =ᵐ[volume.restrict (Ω : Set (Source m))] u)
    (hw' : (W1p.valueL w' : Source m → ℝ) =ᵐ[volume.restrict (Ω : Set (Source m))] v) :
    HasZeroProbeTrace Ω (fun x => u x - v x) ↔ w - w' ∈ w1p0Submodule volume Ω 2 := by
  apply hasZeroProbeTrace_iff_mem
  rw [map_sub]
  exact (Lp.coeFn_sub _ _).trans (hw.sub hw')

/-- Canonical scalar Sobolev element associated to a distance probe. -/
def dlsProbeW1p {f : Source m → Sym E Q} (hf : MemMetricSobolev Ω 2 f)
    (T : Sym E Q) : W1p volume Ω 2 :=
  (dls_probe_w1p hf T).choose

theorem dlsProbeW1p_value {f : Source m → Sym E Q} (hf : MemMetricSobolev Ω 2 f)
    (T : Sym E Q) :
    (W1p.valueL (dlsProbeW1p hf T) : Source m → ℝ) =ᵐ[volume.restrict (Ω : Set (Source m))]
      fun x => matchingDist (f x) T :=
  (dls_probe_w1p hf T).choose_spec

/-- Characterization of the fixed trace class using differences in W¹,²₀. -/
theorem sameSobolevTrace_iff_probe_sub_mem {f g : Source m → Sym E Q}
    (hf : MemMetricSobolev Ω 2 f) (hg : MemMetricSobolev Ω 2 g) :
    SameSobolevTrace Ω f g ↔
      ∀ T, dlsProbeW1p hf T - dlsProbeW1p hg T ∈ w1p0Submodule volume Ω 2 :=
  forall_congr' fun T => hasZeroProbeTrace_sub_iff
    (dlsProbeW1p_value hf T) (dlsProbeW1p_value hg T)

/-- Interface to a scalar trace theorem on the given domain. A trace
operator with kernel W¹,²₀ turns the variational relation into equality
of the traces of all distance probes. This lemma does not construct that
operator or assume that the boundary of an arbitrary open set is regular. -/
theorem sameSobolevTrace_iff_probe_trace_eq {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f g : Source m → Sym E Q} (hf : MemMetricSobolev Ω 2 f) (hg : MemMetricSobolev Ω 2 g)
    (tr : W1p volume Ω 2 →L[ℝ] Y)
    (hker : LinearMap.ker tr.toLinearMap = (w1p0Submodule volume Ω 2).toSubmodule) :
    SameSobolevTrace Ω f g ↔ ∀ T, tr (dlsProbeW1p hf T) = tr (dlsProbeW1p hg T) := by
  rw [sameSobolevTrace_iff_probe_sub_mem hf hg]
  apply forall_congr'
  intro T
  rw [← ClosedSubmodule.mem_toSubmodule_iff, ← hker, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero]

end LeanGeometry.QValued
