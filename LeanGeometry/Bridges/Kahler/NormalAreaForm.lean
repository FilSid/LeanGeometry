module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Operator.Mul
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Basic
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Assoc

/-! # Evaluation of the normal area form on an adapted frame

Wedging with the two normal covectors and evaluating on an adapted frame
recovers the value of the complementary form on the tangent vectors.
-/

public section
namespace LeanGeometry.Kahler

open ContinuousAlternatingMap
open Matrix (vecCons)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

local notation "μ₀" => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)
local notation "μ₁" => (ContinuousLinearMap.mul ℝ ℝ)

/-- Two normalized covectors extract the two leading arguments. The second
covector may take any value on the first vector. -/
theorem pairedWedge_one_one_apply_vecCons_vecCons
    (α β : E [⋀^Fin 1]→L[ℝ] ℝ) (A : E [⋀^Fin k]→L[ℝ] ℂ)
    (u v : E) (w : Fin k → E) (hαu : α ![u] = 1) (hβv : β ![v] = 1)
    (hαv : α ![v] = 0) (hαw : ∀ i, α ![w i] = 0) (hβw : ∀ i, β ![w i] = 0) :
    pairedWedge μ₀ (μ₀).continuous₂ (pairedWedge μ₁ (μ₁).continuous₂ α β) A
      (vecCons u (vecCons v w) ∘ Fin.cast (Nat.add_comm 2 k)) = A w := by
  let t := vecCons v w ∘ Fin.cast (Nat.add_comm 1 k)
  have ht (i : Fin (1 + k)) : α ![t i] = 0 := by
    have h (j : Fin (k + 1)) : α ![vecCons v w j] = 0 := by
      cases j using Fin.cases with
      | zero => exact hαv
      | succ r => exact hαw r
    exact h (Fin.cast (Nat.add_comm 1 k) i)
  have hcast {a b : ℕ} (h : a = b) (x : Fin b → E) :
      vecCons u x ∘ Fin.cast (congrArg Nat.succ h) = vecCons u (x ∘ Fin.cast h) := by
    subst b
    rfl
  have hv :
      (vecCons u (vecCons v w) ∘ Fin.cast (Nat.add_comm 2 k)) ∘
        Fin.cast (Nat.add_assoc 1 1 k).symm =
      vecCons u t ∘ Fin.cast (Nat.add_comm 1 (1 + k)) := by
    unfold t
    rw [← hcast]
    rfl
  rw [pairedWedge_assoc μ₁ μ₀ μ₀ μ₀ (μ₁).continuous₂ (μ₀).continuous₂
      (μ₀).continuous₂ (μ₀).continuous₂ (fun a b c ↦ mul_smul a b c) α β A, hv,
    pairedWedge_apply_vecCons_of_forall _ _ α _ u t ht,
    pairedWedge_apply_vecCons_of_forall _ _ β A v w hβw, hαu, hβv,
    ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.lsmul_apply, one_smul, one_smul]

/-- The real area form pulled back by a complex-valued real linear functional. -/
@[expose] noncomputable def normalAreaForm (ℓ : E →L[ℝ] ℂ) : E [⋀^Fin 2]→L[ℝ] ℝ :=
  pairedWedge μ₁ (μ₁).continuous₂
    (ofSubsingleton ℝ E ℝ (0 : Fin 1) (Complex.reCLM.comp ℓ))
    (ofSubsingleton ℝ E ℝ (0 : Fin 1) (Complex.imCLM.comp ℓ))

theorem normalAreaForm_apply (ℓ : E →L[ℝ] ℂ) (a b : E) :
    normalAreaForm ℓ ![a,b] = (star (ℓ a) * ℓ b).im := by
  rw [normalAreaForm, pairedWedge_apply_one_one]
  change (ℓ a).re * (ℓ b).im - (ℓ b).re * (ℓ a).im = _
  rw [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    neg_mul, ← sub_eq_add_neg, mul_comm (ℓ a).im]

/-- The normal vectors mapping to the ordered pair `1, I` give the positive
orientation on the complex normal line. -/
theorem pairedWedge_normalAreaForm_apply_vecCons_vecCons
    (ℓ : E →L[ℝ] ℂ) (A : E [⋀^Fin k]→L[ℝ] ℂ) (u v : E) (w : Fin k → E)
    (hu : ℓ u = 1) (hv : ℓ v = Complex.I) (hw : ∀ i, ℓ (w i) = 0) :
    pairedWedge μ₀ (μ₀).continuous₂ (normalAreaForm ℓ) A
      (vecCons u (vecCons v w) ∘ Fin.cast (Nat.add_comm 2 k)) = A w := by
  unfold normalAreaForm
  exact pairedWedge_one_one_apply_vecCons_vecCons _ _ A u v w
    (congrArg Complex.re hu) (congrArg Complex.im hv) (congrArg Complex.re hv)
    (fun i ↦ congrArg Complex.re (hw i)) (fun i ↦ congrArg Complex.im (hw i))

end LeanGeometry.Kahler
