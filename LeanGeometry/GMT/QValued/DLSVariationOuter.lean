module

public import LeanGeometry.GMT.QValued.DLSVariationOuterGrowth
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-! # Outer first variation in DLS Proposition 3.1 -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TauCeti TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

variable {ψ : Source m × Source n → Source n} {C : ℝ≥0} {t : ℝ}

private theorem expansion (ψ : Source m × Source n → Source n) (t : ℝ)
    (x : Source m) (b : Fin Q → Source n) (M : Fin Q → Source m →L[ℝ] Source n) :
    dlsSheetEnergy (fun i => M i + t • dlsOuterDifferential ψ x (b i) (M i)) =
      dlsSheetEnergy M + 2*t * (dlsOuterSpatial ψ x b M + dlsOuterVertical ψ x b M) +
        t^2 * dlsSheetEnergy (fun i => dlsOuterDifferential ψ x (b i) (M i)) := by
  unfold dlsSheetEnergy dlsOuterSpatial dlsOuterVertical
  rw [Finset.sum_comm (f := fun i j => ⟪M i (EuclideanSpace.single j 1),
    fderiv ℝ (fun y => ψ (y,b i)) x (EuclideanSpace.single j 1)⟫),
    Finset.sum_comm (f := fun i j => ⟪M i (EuclideanSpace.single j 1),
    fderiv ℝ (fun v => ψ (x,v)) (b i) (M i (EuclideanSpace.single j 1))⟫)]
  simp_rw [← Finset.sum_add_distrib,Finset.mul_sum]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [add_apply,smul_apply,norm_add_sq_real,
    real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  simp only [dlsOuterDifferential,add_apply,ContinuousLinearMap.comp_apply,
    inner_add_right]
  ring

private theorem variation_energy (h : DLSOuterField ψ C)
    (hb : IsBounded (Ω : Set (Source m))) (hf : MemMetricSobolev Ω 2 f)
    (hd : ∀ᵐ x ∂μΩ, HasApproxQFDerivAt f (a x) (L x) x) (t : ℝ) :
    (∫ x, dlsSheetEnergy (fun i => L x i + t • dlsOuterDifferential ψ x (a x i) (L x i)) ∂μΩ) =
      (∫ x, dlsSheetEnergy (L x) ∂μΩ) +
      2*t * ((∫ x, dlsOuterSpatial ψ x (a x) (L x) ∂μΩ) +
              ∫ x, dlsOuterVertical ψ x (a x) (L x) ∂μΩ) +
      t^2 * ∫ x, dlsSheetEnergy (fun i => dlsOuterDifferential ψ x (a x i) (L x i)) ∂μΩ := by
  have h₀ : Integrable (fun x => dlsSheetEnergy (L x)) μΩ :=
    (dls_dirichlet_of_approx hb hf hd).1
  have h₁ := h.integrable_spatial hb hf hd
  have h₂ := h.integrable_vertical hb hf hd
  have h₃ := h.integrable_quadratic hb hf hd
  simp_rw [expansion]
  rw [integral_add (h₀.fun_add ((h₁.fun_add h₂).const_mul _)) (h₃.const_mul _),
    integral_add h₀ ((h₁.fun_add h₂).const_mul _),integral_const_mul,integral_const_mul,
    integral_add h₁ h₂]

private theorem stationary_quadratic (E A B : ℝ)
    (h : ∀ᶠ t : ℝ in 𝓝 0, E ≤ E + 2*t * A + t^2 * B) : A = 0 := by
  let F (t : ℝ) := E + 2*t * A + t^2 * B
  have hmin : IsLocalMin F 0 := by
    change ∀ᶠ t in 𝓝 0, F 0 ≤ F t
    simpa only [F,mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),add_zero] using h
  have hd : HasDerivAt F (2*A) 0 := by
    have hi := hasDerivAt_id' (0 : ℝ)
    simpa [F] using! (((hi.const_mul 2).mul_const A).const_add E).add ((hi.pow 2).mul_const B)
  linarith [hmin.hasDerivAt_eq_zero hd]

/-- DLS Proposition 3.1, outer variation (3.5). A C¹ field is enough.
The two integrals are individually well defined under the two derivative
bounds in (3.4). No measurability of the original labeling is needed. -/
theorem dls_outer_variation (hb : IsBounded (Ω : Set (Source m)))
    (hmin : IsDirMinimizing Ω f)
    (hd : ∀ᵐ x ∂μΩ, HasApproxQFDerivAt f (a x) (L x) x)
    (h : DLSOuterField ψ C) {S : Set (Source m)} (hs : IsCompact S)
    (hsΩ : S ⊆ (Ω : Set (Source m))) (hvan : ∀ x ∉ S, ∀ u, ψ (x,u) = 0) :
    (∫ x, dlsOuterSpatial ψ x (a x) (L x) ∂μΩ) +
      (∫ x, dlsOuterVertical ψ x (a x) (L x) ∂μΩ) = 0 := by
  have hf := hmin.choose_spec.1.1
  apply stationary_quadratic (∫ x, dlsSheetEnergy (L x) ∂μΩ) _
    (∫ x, dlsSheetEnergy (fun i => dlsOuterDifferential ψ x (a x i) (L x i)) ∂μΩ)
  have ht : ∀ᶠ t : ℝ in 𝓝 0, |t| * C < 1 :=
    (continuous_abs.mul continuous_const).continuousAt.eventually_lt continuousAt_const (by simp)
  filter_upwards [ht] with t ht
  rw [← variation_energy h hb hf hd t]
  refine hmin.le_of_compact_variation hb hd (h.sobolev hb hf t)
    (hd.mono fun x hx => h.approx ht hx) hs hsΩ (Eventually.of_forall fun x hx => ?_)
  simp [dlsOuterVariation,hvan x hx]

end LeanGeometry.QValued
