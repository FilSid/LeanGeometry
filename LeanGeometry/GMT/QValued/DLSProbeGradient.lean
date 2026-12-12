module

public import LeanGeometry.GMT.QValued.DLSFixedTrace
public import LeanGeometry.GMT.QValued.DLSL2Energy
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import Mathlib.Tactic.Linarith

/-! # From intrinsic probe bounds to the zero-trace graph norm

For De Lellis–Spadaro, *Q-valued functions revisited*, §2.3, Theorem 0.8.
The zero-trace representative of a difference of distance probes has
the difference of their weak partial derivatives as its gradient.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TauCeti TopologicalSpace MeasureTheory Filter Bornology Set
open scoped ENNReal ContDiff

variable {m Q : ℕ} {Ω : Opens (Source m)} {E : Type*} [NormedAddCommGroup E]

private theorem integrable_test_mul {u ψ : Source m → ℝ} {μ : Measure (Source m)}
    (hu : Integrable u μ) (hψ : Continuous ψ) (hs : HasCompactSupport ψ) :
    Integrable (fun x => u x * ψ x) μ := by
  simpa only [smul_eq_mul, mul_comm] using
    hu.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hψ hs

private theorem weak_sub {u v a b : Source m → ℝ} {j : Fin m}
    (hu : IsWeakPartial Ω u a j) (hv : IsWeakPartial Ω v b j)
    (hui : IntegrableOn u Ω) (hvi : IntegrableOn v Ω)
    (hai : IntegrableOn a Ω) (hbi : IntegrableOn b Ω) :
    IsWeakPartial Ω (u-v) (a-b) j := by
  intro φ hφ hs ht
  have hd : Continuous (fun x => fderiv ℝ φ x (EuclideanSpace.single j 1)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hds := hs.fderiv_apply ℝ (EuclideanSpace.single j 1)
  simp only [Pi.sub_apply, sub_mul]
  rw [integral_sub (integrable_test_mul hai hφ.continuous hs)
      (integrable_test_mul hbi hφ.continuous hs),
    integral_sub (integrable_test_mul hui hd hds) (integrable_test_mul hvi hd hds),
    hu φ hφ hs ht, hv φ hφ hs ht, neg_sub_neg, neg_sub]

/-- Identify the distributional partial derivatives of a scalar Sobolev
representative with the coordinates of its bundled weak gradient. -/
theorem dls_weakPartial_of_w1p (w : W1p volume Ω 2) {u : Source m → ℝ}
    (hw : (W1p.value w : Source m → ℝ) =ᵐ[volume.restrict (Ω : Set (Source m))] u)
    (j : Fin m) : IsWeakPartial Ω u (fun x => W1p.gradient w x j) j := by
  intro φ hφ hs ht
  let e : Source m := EuclideanSpace.single j 1
  have hwk := (W1p.hasWeakFDerivOn w).hasWeakLineDerivOn e
  have h := hwk.integral_lineDeriv_smul_eq_neg_integral_smul ⟨φ, hφ, hs, ht⟩
  change (∫ x, lineDeriv ℝ φ x e • W1p.value w x) =
    -(∫ x, φ x • innerSL ℝ (W1p.gradient w x) e) at h
  have htest : (∫ x in (Ω : Set (Source m)), u x * fderiv ℝ φ x e) =
      ∫ x in (Ω : Set (Source m)), W1p.value w x * fderiv ℝ φ x e := by
    apply integral_congr_ae
    filter_upwards [hw] with x hx using congrArg (· * fderiv ℝ φ x e) hx.symm
  rw [htest, setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport (fun h => hx (ht h))]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun h => hx (ht h))])]
  have h' := congrArg Neg.neg h.symm
  simpa only [neg_neg, smul_eq_mul, e, innerSL_apply_apply, EuclideanSpace.inner_single_right,
    RCLike.conj_to_real, one_mul, (hφ.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv,
    mul_comm] using h'

private theorem gradient_component_bound
    (hΩ : IsBounded (Ω : Set (Source m))) {f g : Source m → Sym E Q}
    {b c : Fin m → Source m → ℝ} (hf : IsSobolevBound Ω 2 f b)
    (hg : IsSobolevBound Ω 2 g c) (T : Sym E Q) (w : W1p volume Ω 2)
    (hw : (W1p.value w : Source m → ℝ) =ᵐ[volume.restrict (Ω : Set (Source m))]
      fun x => matchingDist (f x) T - matchingDist (g x) T) (j : Fin m) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Source m)),
      (W1p.gradient w x j)^2 ≤ 2 * (b j x)^2 + 2 * (c j x)^2 := by
  let : IsFiniteMeasure (volume.restrict (Ω : Set (Source m))) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  obtain ⟨a, ha, haw, hab⟩ := (hf.2 T).2 j
  obtain ⟨d, hd, hdw, hdc⟩ := (hg.2 T).2 j
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hsub := weak_sub (Ω := Ω) haw hdw ((hf.2 T).1.integrable hp)
    ((hg.2 T).1.integrable hp) (ha.integrable hp) (hd.integrable hp)
  have hgrad : MemLp (fun x => W1p.gradient w x j) 2 (volume.restrict (Ω : Set (Source m))) :=
    (Lp.memLp (W1p.gradient w)).mono
      ((PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) j).comp_aestronglyMeasurable
        (Lp.memLp (W1p.gradient w)).aestronglyMeasurable)
      (.of_forall fun _ => PiLp.norm_apply_le _ _)
  have he := IsWeakPartial.ae_eq Ω.isOpen (dls_weakPartial_of_w1p w hw j)
    hsub (hgrad.integrable hp) ((ha.sub hd).integrable hp)
  filter_upwards [he, hab, hdc] with x hx hb hc
  rw [hx, Pi.sub_apply]
  have hb' := sq_le_sq.mpr (hb.trans (le_abs_self _))
  have hc' := sq_le_sq.mpr (hc.trans (le_abs_self _))
  linarith only [hb', hc', sq_nonneg (a x + d x)]

/-- The energy of a difference of scalar probes is bounded independently
of the test configuration. -/
theorem dls_probe_gradient_sq_le (hΩ : IsBounded (Ω : Set (Source m)))
    {f g : Source m → Sym E Q} {d e : ℝ}
    (hf : HasDirichletEnergy Ω f d) (hg : HasDirichletEnergy Ω g e)
    (T : Sym E Q) (w : W1p volume Ω 2)
    (hw : (W1p.value w : Source m → ℝ) =ᵐ[volume.restrict (Ω : Set (Source m))]
      fun x => matchingDist (f x) T - matchingDist (g x) T) :
    ‖W1p.gradient w‖ ^ 2 ≤ 2 * d + 2 * e := by
  obtain ⟨b, hb, rfl⟩ := hf.lp_bounds
  obtain ⟨c, hc, rfl⟩ := hg.lp_bounds
  have hi (a : Fin m → Lp ℝ 2 (volume.restrict (Ω : Set (Source m)))) :
      IntegrableOn (fun x => 2 * ∑ j, (a j x)^2) Ω :=
    (integrable_finsetSum Finset.univ
      (fun j _ => (Lp.memLp (a j)).integrable_sq)).const_mul 2
  rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, ← dls_integral_sum_sq b,
    ← dls_integral_sum_sq c, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi b) (hi c)]
  apply integral_mono_ae (Lp.memLp (W1p.gradient w)).norm.integrable_sq ((hi b).add (hi c))
  filter_upwards [ae_all_iff.mpr (gradient_component_bound hΩ hb hc T w hw)] with x hx
  simp only [Pi.add_apply, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => hx j

attribute [local instance] W1p0.instNormedAddCommGroup

private theorem poincare_zero [NeZero m] {R : ℝ}
    (h : (Ω : Set (Source m)) ⊆ Metric.ball 0 R)
    (u : W1p volume Ω 2) (hu : u ∈ w1p0Submodule volume Ω 2) :
    ‖W1p.value u‖ ≤ 2 * R * ‖W1p.gradient u‖ := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact W1p.norm_value_le_mul_norm_gradient_of_subset_ball h hu

/-- Poincaré's inequality applied to a zero-trace difference of distance
probes. Both the metric energy bound and the resulting graph norm bound
are uniform over the test configuration. -/
theorem dls_probe_norm_bound [NeZero m] (hΩ : IsBounded (Ω : Set (Source m)))
    {g : Source m → Sym E Q} (hg : MemMetricSobolev Ω 2 g) (M : ℝ) :
    ∃ R : ℝ, ∀ (f : Source m → Sym E Q) (d : ℝ), HasDirichletEnergy Ω f d → d ≤ M →
      ∀ (T : Sym E Q) (w : W1p0 volume Ω 2),
        (W1p0.valueL w : Source m → ℝ) =ᵐ[volume.restrict (Ω : Set (Source m))]
          (fun x => matchingDist (f x) T - matchingDist (g x) T) → ‖w‖ ≤ R := by
  obtain ⟨r, hr, hball⟩ := hΩ.subset_ball_lt 0 0
  obtain ⟨e, he, _⟩ := hg.existsUnique_dirichletEnergy Ω.isOpen hΩ
  refine ⟨(2*r + 1) * Real.sqrt (2*M + 2*e), ?_⟩
  intro f d hf hd T w hw
  let u := (w : W1p volume Ω 2)
  rw [W1p0.valueL_apply] at hw
  have hgrad : ‖W1p.gradient u‖ ≤ Real.sqrt (2*M + 2*e) := by
    have h := dls_probe_gradient_sq_le hΩ hf he T u hw
    exact Real.le_sqrt_of_sq_le (by linarith only [h, hd])
  have hpo := poincare_zero hball u w.property
  calc
    ‖w‖ ≤ ‖W1p.value u‖ + ‖W1p.gradient u‖ := W1p.norm_le_norm_value_add_norm_gradient u
    _ ≤ (2*r + 1) * ‖W1p.gradient u‖ := by rw [add_mul, one_mul]; exact add_le_add hpo le_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left hgrad (by linarith)

end LeanGeometry.QValued
