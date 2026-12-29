module

public import Mathlib.Analysis.Calculus.VectorField
public import LeanGeometry.Geometry.Kahler.ShrinkerRealKoszul
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-! # Lie brackets of vector fields in the kernel of a two-form

The exterior derivative controls the Lie bracket of two local kernel fields.
The closed-form specialization in a real Kähler chart is used in Xu–Zhang's
proof of Theorem 1.2 for the form `ω - α`.
-/

public section

open Filter
open scoped ContDiff Topology

namespace ContinuousAlternatingMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

local notation "Alt₂" => E [⋀^Fin 2]→L[𝕜] F

private theorem swap_two (a : Alt₂) (u v : E) : a ![u,v] = -a ![v,u] := by
  have h := a.toAlternatingMap.map_swap ![v,u] (show (0 : Fin 2) ≠ 1 by decide)
  rw [show ![v,u] ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = ![u,v] by
    funext i
    fin_cases i <;> rfl] at h
  exact h

private theorem extDeriv_apply_three (β : E → Alt₂) (y u v t : E) :
    extDeriv β y ![u,v,t] =
      fderiv 𝕜 β y u ![v,t] - fderiv 𝕜 β y v ![u,t] + fderiv 𝕜 β y t ![u,v] := by
  have h₀ : (0 : Fin 3).removeNth ![u,v,t] = ![v,t] := by
    funext i
    fin_cases i <;> rfl
  have h₁ : (1 : Fin 3).removeNth ![u,v,t] = ![u,t] := by
    funext i
    fin_cases i <;> rfl
  have h₂ : (2 : Fin 3).removeNth ![u,v,t] = ![u,v] := by
    funext i
    fin_cases i <;> rfl
  rw [extDeriv, alternatizeUncurryFin_apply, Fin.sum_univ_three, h₀, h₁, h₂]
  simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 3).val = 2 by rfl, pow_zero, pow_one,
    neg_one_sq, one_smul, neg_one_smul, Matrix.cons_val_zero, Matrix.cons_val_one,
    show ![u,v,t] (2 : Fin 3) = t by rfl, sub_eq_add_neg]

/-- The bracket of two local kernel fields paired with a third vector is the
negative exterior derivative on those three vectors. In particular, the kernel
of a closed two-form is involutive wherever the fields are differentiable. -/
theorem apply_lieBracket_eq_neg_extDeriv {β : E → Alt₂} {y : E} {U V : E → E}
    (hβ : DifferentiableAt 𝕜 β y) (hu : DifferentiableAt 𝕜 U y) (hv : DifferentiableAt 𝕜 V y)
    (hU : ∀ᶠ x in 𝓝 y, ∀ t : E, β x ![U x,t] = 0)
    (hV : ∀ᶠ x in 𝓝 y, ∀ t : E, β x ![V x,t] = 0) (t : E) :
    β y ![VectorField.lieBracket 𝕜 U V y,t] = -extDeriv β y ![U y,V y,t] := by
  let L (p : E) : Alt₂ →L[𝕜] E →L[𝕜] F :=
    (ContinuousLinearMap.compL 𝕜 E (E [⋀^Fin 1]→L[𝕜] F) F (apply 𝕜 E F ![p])).comp
      (curryLeftLI (n := 1)).toContinuousLinearMap
  have hL (a : Alt₂) (u p : E) : L p a u = a ![u,p] := rfl
  have hdiff {W : E → E} (hw : DifferentiableAt 𝕜 W y)
      (hW : ∀ᶠ x in 𝓝 y, ∀ p : E, β x ![W x,p] = 0) (u p : E) :
      fderiv 𝕜 β y u ![W y,p] = -β y ![fderiv 𝕜 W y u,p] := by
    have hzero : (fun x ↦ L p (β x) (W x)) =ᶠ[𝓝 y] fun _ ↦ (0 : F) :=
      hW.mono fun x hx ↦ (hL _ _ _).trans (hx p)
    have hd := ((L p).hasFDerivAt.comp y hβ.hasFDerivAt).clm_apply hw.hasFDerivAt
    have he := hd.unique ((hasFDerivAt_const (0 : F) y).congr_of_eventuallyEq hzero)
    have heval := DFunLike.congr_fun he u
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, zero_apply, Function.comp_apply, hL] at heval
    exact eq_neg_of_add_eq_zero_right heval
  have hthird : fderiv 𝕜 β y t ![U y,V y] = 0 := by
    rw [hdiff hu hU, swap_two _ (fderiv 𝕜 U y t) (V y), hV.self_of_nhds _, neg_zero, neg_zero]
  rw [extDeriv_apply_three, hdiff hv hV, hdiff hu hU, hthird, add_zero, VectorField.lieBracket,
    ← hL, map_sub, hL, hL]
  abel

end ContinuousAlternatingMap

namespace LeanGeometry.Kahler

open KAWA Complex

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

/-- The Lie bracket of differentiable local kernel fields of a closed real
`(1,1)`-form belongs to the kernel of its real pairing in the Euclidean chart. -/
theorem closedForm_kernel_bracket (b : ↥(closedForms n X)) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) {U V : E → E}
    (hu : DifferentiableAt ℝ U y) (hv : DifferentiableAt ℝ V y)
    (hU : ∀ᶠ x in 𝓝 y, ∀ t : E, chartRealMetric b e x (U x) t = 0)
    (hV : ∀ᶠ x in 𝓝 y, ∀ t : E, chartRealMetric b e x (V x) t = 0) (t : E) :
    chartRealMetric b e y (fderiv ℝ V y (U y) - fderiv ℝ U y (V y)) t = 0 := by
  let β (x : E) : E [⋀^Fin 2]→L[ℝ] ℝ :=
    (b.val e (S x)).compContinuousLinearMap (S).toContinuousLinearMap
  have heval (x u v : E) : β x ![u,v] = b.val e (S x) ![S u,S v] := by
    apply congrArg (b.val e (S x))
    funext i
    fin_cases i <;> rfl
  have hb := (b.property.2.1 e (S y) hy).1.differentiableAt (by simp)
  have hβ : DifferentiableAt ℝ β y := by
    let P : ((Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ) :=
      ContinuousAlternatingMap.compContinuousLinearMapCLM (S).toContinuousLinearMap
    change DifferentiableAt ℝ (P ∘ b.val e ∘ S) y
    exact P.differentiableAt.comp y (hb.comp y (S).differentiableAt)
  have hclosed : extDeriv β y = 0 := by
    have hS : ContDiffAt ℝ 2 S y := (S).contDiff.contDiffAt
    have hz : (0 : (Fin n → ℂ) [⋀^Fin 3]→L[ℝ] ℝ).compContinuousLinearMap
        (S).toContinuousLinearMap = 0 :=
      map_zero (ContinuousAlternatingMap.compContinuousLinearMapCLM (S).toContinuousLinearMap)
    simpa only [ContinuousLinearEquiv.fderiv, (b.property.2.1 e (S y) hy).2.1,
      hz] using extDeriv_pullback hb hS (by simp)
  have hker {W : E → E} (hW : ∀ᶠ x in 𝓝 y, ∀ p : E, chartRealMetric b e x (W x) p = 0) :
      ∀ᶠ x in 𝓝 y, ∀ p : E, β x ![W x,p] = 0 := hW.mono fun x hx p ↦ by
    rw [heval]
    have h := hx (-(I • p))
    rw [chartRealMetric, realMetricPairing_apply, map_neg, show S (I • p) = I • S p by rfl,
      smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg] at h
    exact h
  have h := ContinuousAlternatingMap.apply_lieBracket_eq_neg_extDeriv hβ hu hv
    (hker hU) (hker hV) (I • t)
  have hzero : (0 : E [⋀^Fin 3]→L[ℝ] ℝ) ![U y,V y,I • t] = 0 := rfl
  simpa only [hclosed, hzero, neg_zero, heval,
    VectorField.lieBracket, show S (I • t) = I • S t by rfl, chartRealMetric,
    realMetricPairing_apply] using h

end LeanGeometry.Kahler
