module

public import LeanGeometry.Geometry.Kahler.VolumeRicci
public import TauCeti.Analysis.Distribution.TestFunction.ExtDeriv
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Const
import TauCeti.Analysis.Calculus.DifferentialForm.Wedge
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Uncurry

/-! # The complex Hessian on compactly supported test forms -/

public section
namespace LeanGeometry.Kahler

open KAWA TestFunction TopologicalSpace ContinuousAlternatingMap
open scoped Distributions

variable {n k : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "J" => (Complex.I • ContinuousLinearMap.id ℝ V)
local notation "μ" => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)

/-- On complex-valued real forms use the normalization
`ddᶜ = i ∂∂̄` of `KAWA.localDDC`. Each rotation acts on all argument slots. -/
@[expose] noncomputable def testDDC (Ω : Opens V) (k : ℕ) :
    𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ) →L[ℝ] 𝓓(Ω, V [⋀^Fin (k + 2)]→L[ℝ] ℂ) :=
  let D (l : ℕ) : 𝓓(Ω, V [⋀^Fin l]→L[ℝ] ℂ) →L[ℝ] 𝓓(Ω, V [⋀^Fin (l + 1)]→L[ℝ] ℂ) :=
    extDerivCLM
  let P (l : ℕ) (L : V →L[ℝ] V) :
      𝓓(Ω, V [⋀^Fin l]→L[ℝ] ℂ) →L[ℝ] 𝓓(Ω, V [⋀^Fin l]→L[ℝ] ℂ) :=
    postcompCLM (compContinuousLinearMapCLM L)
  (1 / 2 : ℝ) • (D (k + 1) ∘L P (k + 1) (-J) ∘L D k ∘L P k J)

private theorem extDeriv_cast_apply {r s : ℕ} (h : s = r)
    {α : V → V [⋀^Fin r]→L[ℝ] ℂ} {β : V → V [⋀^Fin s]→L[ℝ] ℂ}
    (he : ∀ z v, α z v = β z (v ∘ Fin.cast h)) (z : V) (v : Fin (r + 1) → V) :
    extDeriv α z v = extDeriv β z (v ∘ Fin.cast (congrArg Nat.succ h)) := by
  subst s
  have e : α = β := funext fun x ↦ ContinuousAlternatingMap.ext fun w ↦ he x w
  rw [e]
  rfl

private theorem dC_eq_rotated (a : V →L[ℝ] ℝ) :
    (1 / 2 : ℝ) • (ofSubsingleton ℝ V ℝ (0 : Fin 1) a).compContinuousLinearMap (-J) =
      dC (Fin n) a := by
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  change (1 / 2 : ℝ) * a (-(Complex.I • v 0)) = _
  rw [dC_apply, map_neg, mul_neg, neg_div, neg_mul]

private theorem rotate_twice (A : V [⋀^Fin k]→L[ℝ] ℂ) :
    (A.compContinuousLinearMap J).compContinuousLinearMap (-J) = A := by
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [compContinuousLinearMap_apply, compContinuousLinearMap_apply]
  apply congrArg A
  funext i
  change Complex.I • (-(Complex.I • v i)) = v i
  rw [smul_neg, smul_smul, Complex.I_mul_I, neg_smul, one_smul, neg_neg]

variable {Ω : Opens (Fin n → ℂ)}

private theorem rotated_extDeriv_smul_const {φ : V → ℝ} (hφ : Differentiable ℝ φ)
    (A : V [⋀^Fin k]→L[ℝ] ℂ)
    (z : V) (v : Fin (k + 1) → V) :
    ((1 / 2 : ℝ) • (extDeriv ((φ : V → ℝ) • fun _ : V ↦ A.compContinuousLinearMap J)
      z).compContinuousLinearMap (-J)) v =
      pairedWedge μ (μ).continuous₂ (dC (Fin n) (fderiv ℝ (φ : V → ℝ) z)) A
        (v ∘ Fin.cast (Nat.add_comm 1 k)) := by
  rw [TauCeti.extDeriv_function_smul (hφ z) (differentiableAt_const _), extDeriv_const,
    Pi.zero_apply, smul_zero, zero_add, ContinuousAlternatingMap.smul_apply,
    compContinuousLinearMap_apply, alternatizeUncurryFin_smulRight_apply]
  conv_rhs =>
    rw [← dC_eq_rotated, pairedWedge_smul_left, ContinuousAlternatingMap.smul_apply,
      ← rotate_twice A, ← pairedWedge_compContinuousLinearMap, compContinuousLinearMap_apply]
  rfl

/-- For a constant form the differential operator acts on the scalar coefficient
alone. The order of the vectors is unchanged by the degree identification. -/
theorem testDDC_smul_const (φ : 𝓓(Ω, ℝ)) (A : V [⋀^Fin k]→L[ℝ] ℂ)
    (z : V) (v : Fin (k + 2) → V) :
    testDDC Ω k (postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ A) φ) z v =
      pairedWedge μ (μ).continuous₂ (localDDC φ z) A (v ∘ Fin.cast (Nat.add_comm 2 k)) := by
  let α (y : V) := φ y • A.compContinuousLinearMap J
  let β := fun y : V ↦ dC (Fin n) (fderiv ℝ (φ : V → ℝ) y)
  have hβ : DifferentiableAt ℝ β z :=
    (dC (Fin n)).differentiableAt.comp z
      ((φ.contDiff.fderiv_right (m := 1) (by simp)).contDiffAt.differentiableAt_one)
  simp only [testDDC, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    coe_extDerivCLM, postcompCLM_apply]
  change ((1 / 2 : ℝ) • extDeriv (fun y ↦ (extDeriv α y).compContinuousLinearMap (-J)) z) v = _
  rw [← extDeriv_smul]
  refine (extDeriv_cast_apply (Nat.add_comm 1 k)
    (β := fun y ↦ pairedWedge μ (μ).continuous₂ (β y) A) (rotated_extDeriv_smul_const
      (φ.contDiff.differentiable (by simp)) A) z v).trans ?_
  rw [TauCeti.extDeriv_pairedWedge μ hβ (differentiableAt_const A),
    extDeriv_const, Pi.zero_apply, pairedWedge_zero_right, ContinuousAlternatingMap.coe_zero,
    Pi.zero_apply, smul_zero, add_zero]
  rfl

end LeanGeometry.Kahler
