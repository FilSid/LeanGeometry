module

public import LeanGeometry.GMT.QValued.DLSVariationShearEnergy
public import LeanGeometry.GMT.QValued.DLSVariationOuter

/-! # The general inner variation in DLS Proposition 3.1 -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TauCeti TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

/-- Divergence, the sum of diagonal derivatives. -/
@[expose] def dlsDivergence (B : Source m →L[ℝ] Source m) : ℝ :=
  ∑ j, B (EuclideanSpace.single j 1) j

/-- The integrand in the inner identity (3.3).
The first term is the sum of Hilbert–Schmidt products over all sheets. -/
@[expose] def dlsInnerIntegrand (B : Source m →L[ℝ] Source m)
    (M : Fin Q → Source m →L[ℝ] Source n) : ℝ :=
  2 * (∑ j, ∑ i, ⟪M i (EuclideanSpace.single j 1),M i (B (EuclideanSpace.single j 1))⟫) -
    dlsSheetEnergy M * dlsDivergence B

private theorem split_inner (B : Source m →L[ℝ] Source m)
    (M : Fin Q → Source m →L[ℝ] Source n) :
    dlsInnerIntegrand B M = ∑ k, dlsShearLinear
      ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin m => ℝ) k).comp B)
      (EuclideanSpace.single k 1) M := by
  let e := EuclideanSpace.basisFun (Fin m) ℝ
  let P (k : Fin m) := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin m => ℝ) k
  have hv (v : Source m) :
      ∑ k, (P k).comp B v • EuclideanSpace.single k 1 = B v := by
    simpa only [e,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr]
      using! e.sum_repr (B v)
  have h (v : Source m) (A : Source m →L[ℝ] Source n) :
      2 * ⟪A v,A (B v)⟫ - ‖A v‖^2 * dlsDivergence B =
        ∑ k, (2 * ⟪A v,A ((P k).comp B v • EuclideanSpace.single k 1)⟫ -
          ‖A v‖ ^ 2 * (P k).comp B (EuclideanSpace.single k 1)) := by
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,← inner_sum,← map_sum,hv,
      ← Finset.mul_sum]
    rfl
  unfold dlsInnerIntegrand dlsShearLinear dlsSheetEnergy
  conv_rhs => rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => h _ _

/-- DLS Proposition 3.1, inner variation (3.3). For each coordinate
component the energy comparison is made after an inverse shear. Adding
these first-order identities yields the identity for the entire field. -/
theorem dls_inner_variation (hb : IsBounded (Ω : Set (Source m)))
    (hmin : IsDirMinimizing Ω f)
    (hd : ∀ᵐ y ∂μΩ, HasApproxQFDerivAt f (a y) (L y) y)
    {φ : Source m → Source m} (hφ : ContDiff ℝ 1 φ)
    {S : Set (Source m)} (hs : IsCompact S) (hsΩ : S ⊆ (Ω : Set (Source m)))
    (hvan : ∀ x ∉ S, φ x = 0) :
    Integrable (fun y => dlsInnerIntegrand (fderiv ℝ φ y) (L y)) μΩ ∧
    (∫ y, dlsInnerIntegrand (fderiv ℝ φ y) (L y) ∂μΩ) = 0 := by
  let P (k : Fin m) := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin m => ℝ) k
  let H (k : Fin m) (y : Source m) := dlsShearLinear
    ((P k).comp (fderiv ℝ φ y)) (EuclideanSpace.single k 1) (L y)
  have hh (k : Fin m) : Integrable (H k) μΩ ∧ (∫ y, H k y ∂μΩ) = 0 := by
    have hw : ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by simp
    have he (y : Source m) : fderiv ℝ (P k ∘ φ) y = (P k).comp (fderiv ℝ φ y) :=
      ((P k).hasFDerivAt.comp y (hφ.differentiable one_ne_zero y).hasFDerivAt).fderiv
    have h := dls_shear_variation hb hmin hd ((P k).contDiff.comp hφ) hs hsΩ
      (fun y hy => by rw [Function.comp_apply,hvan y hy,map_zero]) hw
    simp_rw [he] at h
    exact h
  simp_rw [split_inner]
  refine ⟨integrable_finsetSum Finset.univ fun k _ => (hh k).1,?_⟩
  rw [integral_finsetSum _ (fun k _ => (hh k).1)]
  exact Finset.sum_eq_zero fun k _ => (hh k).2

end LeanGeometry.QValued
