module

public import LeanGeometry.Bridges.Kahler.TestComplexHessian
import LeanGeometry.Analysis.TestFunctionPairing
import TauCeti.Topology.Algebra.Module.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FinCases

/-! # Pairing a directional weak Hessian identity with a constant complex form

The permutation sum for the wedge expresses each pairing as a finite sum
of directional pairings with constant complex coefficients.
-/

namespace LeanGeometry.Kahler

open KAWA MeasureTheory
open ContinuousAlternatingMap (pairedWedge pairedWedge_apply)

local notation "μ₀" => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)

public section

variable {n k : ℕ}
local notation "E" => (Fin n → ℂ)

-- The same finite combination of directional values computes both the
-- pointwise wedge and the integral of a weighted wedge.
private theorem exists_pairedWedge_integral (A : E [⋀^Fin k]→L[ℝ] ℂ) (v : Fin (2 + k) → E) :
    ∃ L : (E → E → ℝ) → ℂ,
      (∀ W : E [⋀^Fin 2]→L[ℝ] ℝ,
        pairedWedge μ₀ (μ₀).continuous₂ W A v = L (fun a b ↦ W ![a,b])) ∧
      ∀ (f : E → ℝ) (F : E → E [⋀^Fin 2]→L[ℝ] ℝ),
        (∀ a b : E, Integrable (fun z ↦ f z * F z ![a,b])) →
        Integrable (fun z ↦ f z • pairedWedge μ₀ (μ₀).continuous₂ (F z) A v) ∧
        (∫ z, f z • pairedWedge μ₀ (μ₀).continuous₂ (F z) A v) =
          L (fun a b ↦ ∫ z, f z * F z ![a,b]) := by
  let S := Equiv.Perm (Fin (2 + k))
  let p (σ : S) (i : Fin 2) := v (σ (Fin.castAdd k i))
  let c (σ : S) : ℂ := (((2 : ℕ).factorial : ℝ) * (k.factorial : ℝ))⁻¹ •
    Equiv.Perm.sign σ • A (fun j ↦ v (σ (Fin.natAdd 2 j)))
  let L (B : E → E → ℝ) := ∑ σ : S, B (p σ 0) (p σ 1) • c σ
  have he (W : E [⋀^Fin 2]→L[ℝ] ℝ) :
      pairedWedge μ₀ (μ₀).continuous₂ W A v = L (fun a b ↦ W ![a,b]) := by
    rw [pairedWedge_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hp : ![p σ 0, p σ 1] = p σ := by
      funext i
      fin_cases i <;> rfl
    dsimp only
    rw [hp]
    unfold c p
    rw [ContinuousLinearMap.lsmul_apply, smul_comm (W _)
      (((2 : ℕ).factorial : ℝ) * (k.factorial : ℝ))⁻¹, smul_comm (W _) (Equiv.Perm.sign σ)]
  refine ⟨L, he, ?_⟩
  intro f F h
  let T (σ : S) (z : E) := (f z * F z ![p σ 0, p σ 1]) • c σ
  have hi : ∀ σ ∈ Finset.univ, Integrable (T σ) :=
    fun σ _ ↦ (h _ _).smul_const (c σ)
  have hsum (z : E) :
      f z • pairedWedge μ₀ (μ₀).continuous₂ (F z) A v = ∑ σ : S, T σ z := by
    simp only [he, L, T, Finset.smul_sum, mul_smul]
  simp_rw [hsum]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun σ _ ↦ integral_smul_const _ (c σ)

/-- If the directional integrals give a real two-form, wedging with a
constant complex form commutes with this weak pairing. -/
theorem integral_smul_pairedWedge_localDDC {f φ : E → ℝ} {W : E [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∀ a b : E, Integrable (fun z ↦ f z * localDDC φ z ![a,b]) ∧
      (∫ z, f z * localDDC φ z ![a,b]) = W ![a,b])
    (A : E [⋀^Fin k]→L[ℝ] ℂ) (v : Fin (2 + k) → E) :
    Integrable (fun z ↦ f z • pairedWedge μ₀ (μ₀).continuous₂ (localDDC φ z) A v) ∧
    (∫ z, f z • pairedWedge μ₀ (μ₀).continuous₂ (localDDC φ z) A v) =
      pairedWedge μ₀ (μ₀).continuous₂ W A v := by
  obtain ⟨L, he, hi⟩ := exists_pairedWedge_integral A v
  obtain ⟨hf, hL⟩ := hi f (localDDC φ) fun a b ↦ (h a b).1
  refine ⟨hf, hL.trans ((congrArg L ?_).trans (he W).symm)⟩
  exact funext fun a ↦ funext fun b ↦ (h a b).2

/-- A weak identity in every pair of directions holds after wedging the
test Hessian with any constant complex form. -/
theorem integral_smul_pairedWedge_localDDC_eq {f g φ : E → ℝ}
    (h : ∀ a b : E, Integrable (fun z ↦ f z * localDDC φ z ![a,b]) ∧
      Integrable (fun z ↦ g z * localDDC φ z ![a,b]) ∧
      (∫ z, g z * localDDC φ z ![a,b]) = ∫ z, f z * localDDC φ z ![a,b])
    (A : E [⋀^Fin k]→L[ℝ] ℂ) (v : Fin (2 + k) → E) :
    Integrable (fun z ↦ f z • pairedWedge μ₀ (μ₀).continuous₂ (localDDC φ z) A v) ∧
    Integrable (fun z ↦ g z • pairedWedge μ₀ (μ₀).continuous₂ (localDDC φ z) A v) ∧
    (∫ z, g z • pairedWedge μ₀ (μ₀).continuous₂ (localDDC φ z) A v) =
      ∫ z, f z • pairedWedge μ₀ (μ₀).continuous₂ (localDDC φ z) A v := by
  obtain ⟨L, -, hi⟩ := exists_pairedWedge_integral A v
  obtain ⟨hf, ef⟩ := hi f (localDDC φ) fun a b ↦ (h a b).1
  obtain ⟨hg, eg⟩ := hi g (localDDC φ) fun a b ↦ (h a b).2.1
  refine ⟨hf, hg, eg.trans ((congrArg L ?_).trans ef.symm)⟩
  exact funext fun a ↦ funext fun b ↦ (h a b).2.2

/-- If a field of real two-forms represents the weak complex Hessian
in every pair of directions, it also represents the pairing with a
scalar test times any constant complex form. -/
theorem integral_smul_pairedWedge_localDDC_eq_integral {f φ : E → ℝ}
    {W : E → E [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∀ a b : E, Integrable (fun z ↦ f z * localDDC φ z ![a,b]) ∧
      Integrable (fun z ↦ φ z * W z ![a,b]) ∧
      (∫ z, f z * localDDC φ z ![a,b]) = ∫ z, φ z * W z ![a,b])
    (A : E [⋀^Fin k]→L[ℝ] ℂ) (v : Fin (2 + k) → E) :
    Integrable (fun z ↦ f z • pairedWedge μ₀ (μ₀).continuous₂ (localDDC φ z) A v) ∧
    Integrable (fun z ↦ φ z • pairedWedge μ₀ (μ₀).continuous₂ (W z) A v) ∧
    (∫ z, f z • pairedWedge μ₀ (μ₀).continuous₂ (localDDC φ z) A v) =
      ∫ z, φ z • pairedWedge μ₀ (μ₀).continuous₂ (W z) A v := by
  obtain ⟨L, -, hi⟩ := exists_pairedWedge_integral A v
  obtain ⟨hf, ef⟩ := hi f (localDDC φ) fun a b ↦ (h a b).1
  obtain ⟨hg, eg⟩ := hi φ W fun a b ↦ (h a b).2.1
  refine ⟨hf, hg, ef.trans ((congrArg L ?_).trans eg.symm)⟩
  exact funext fun a ↦ funext fun b ↦ (h a b).2.2

end

end LeanGeometry.Kahler

public section
namespace LeanGeometry.Kahler

open KAWA MeasureTheory TopologicalSpace
open scoped Distributions ContDiff

variable {n k : ℕ}
local notation "E" => (Fin n → ℂ)

/-- Directional weak complex Hessians determine the pairing with every
compactly supported complex-valued test form. Evaluation is on an arbitrary
tuple, so no choice of frame enters the statement. -/
theorem integral_smul_testDDC_eq {Ω : Opens E} {f g : E → ℝ}
    (h : ∀ (φ : 𝓓(Ω, ℝ)) (a b : E),
      Integrable (fun z ↦ f z * localDDC φ z ![a,b]) ∧
      Integrable (fun z ↦ g z * localDDC φ z ![a,b]) ∧
      (∫ z, g z * localDDC φ z ![a,b]) = ∫ z, f z * localDDC φ z ![a,b])
    (η : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℂ)) (v : Fin (k + 2) → E) :
    Integrable (fun z ↦ f z • testDDC Ω k η z v) ∧
    Integrable (fun z ↦ g z • testDDC Ω k η z v) ∧
    (∫ z, g z • testDDC Ω k η z v) = ∫ z, f z • testDDC Ω k η z v := by
  let L : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℝ] (E → ℂ) :=
    { toFun := fun ψ z ↦ testDDC Ω k ψ z v
      map_add' := by intro α β; rw [map_add]; rfl
      map_smul' := by intro c α; rw [map_smul]; rfl }
  have he : ∀ (φ : 𝓓(Ω, ℝ)) (A : E [⋀^Fin k]→L[ℝ] ℂ),
      let ψ := TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ A) φ
      Integrable (fun z ↦ f z • L ψ z) ∧ Integrable (fun z ↦ g z • L ψ z) ∧
        (∫ z, f z • L ψ z) = ∫ z, g z • L ψ z := by
    intro φ A ψ
    have hl : ∀ z, L ψ z = ContinuousAlternatingMap.pairedWedge
        (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ).continuous₂
        (localDDC φ z) A (v ∘ Fin.cast (Nat.add_comm 2 k)) :=
      fun z ↦ testDDC_smul_const φ A z v
    simp_rw [hl]
    obtain ⟨hf, hg, eq⟩ :=
      integral_smul_pairedWedge_localDDC_eq (h φ) A (v ∘ Fin.cast (Nat.add_comm 2 k))
    exact ⟨hf, hg, eq.symm⟩
  obtain ⟨hf, hg, eq⟩ := integral_smul_testFunction_eq_of_toSpanSingleton L he η
  exact ⟨hf, hg, eq.symm⟩

end LeanGeometry.Kahler

namespace LeanGeometry.Kahler

open KAWA MeasureTheory TopologicalSpace TestFunction ContinuousAlternatingMap
open scoped Distributions

variable {n k : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "μ" => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)

/-- A directional weak Hessian represented by a field of two-forms
pairs with an arbitrary test form by the exterior product. -/
theorem integral_smul_testDDC_eq_integral_pairedWedge {Ω : Opens V}
    {f : V → ℝ} {W : V → V [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∀ (φ : 𝓓(Ω, ℝ)) (u w : V),
      Integrable (fun z ↦ f z * localDDC φ z ![u,w]) ∧
      Integrable (fun z ↦ φ z * W z ![u,w]) ∧
      (∫ z, f z * localDDC φ z ![u,w]) = ∫ z, φ z * W z ![u,w])
    (η : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ)) (v : Fin (k + 2) → V) :
    let v' := v ∘ Fin.cast (Nat.add_comm 2 k)
    Integrable (fun z ↦ f z • testDDC Ω k η z v) ∧
    Integrable (fun z ↦ pairedWedge μ (μ).continuous₂ (W z) (η z) v') ∧
    (∫ z, f z • testDDC Ω k η z v) =
      ∫ z, pairedWedge μ (μ).continuous₂ (W z) (η z) v' := by
  intro v'
  let L : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℝ] (V → ℂ) :=
    { toFun := fun ψ z ↦ f z • testDDC Ω k ψ z v
      map_add' := by
        intro α β
        rw [map_add]
        funext z
        exact smul_add _ (testDDC Ω k α z v) (testDDC Ω k β z v)
      map_smul' := by
        intro c α
        rw [map_smul]
        funext z
        exact smul_comm _ c (testDDC Ω k α z v) }
  let M : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℝ] (V → ℂ) :=
    { toFun := fun ψ z ↦ pairedWedge μ (μ).continuous₂ (W z) (ψ z) v'
      map_add' := by
        intro α β
        funext z
        exact DFunLike.congr_fun (pairedWedge_add_right μ (μ).continuous₂ (W z) (α z) (β z)) v'
      map_smul' := by
        intro c α
        funext z
        exact DFunLike.congr_fun (pairedWedge_smul_right μ (μ).continuous₂ c (W z) (α z)) v' }
  suffices Integrable (L η) ∧ Integrable (M η) ∧
      (∫ z, L η z) = (1 : ℝ) • ∫ z, M η z by
    rw [one_smul] at this
    exact this
  refine integral_eq_smul_integral_of_toSpanSingleton L M 1 ?_ η
  intro φ A ψ
  have he : L ψ = fun z ↦ f z • pairedWedge μ (μ).continuous₂ (localDDC φ z) A v' :=
    funext fun z ↦ congrArg (f z • ·) (testDDC_smul_const φ A z v)
  have hm : M ψ = fun z ↦ φ z • pairedWedge μ (μ).continuous₂ (W z) A v' :=
    funext fun z ↦ DFunLike.congr_fun
      (pairedWedge_smul_right μ (μ).continuous₂ (φ z) (W z) A) v'
  rw [he, hm, one_smul]
  exact integral_smul_pairedWedge_localDDC_eq_integral (W := W) (h φ) A v'

end LeanGeometry.Kahler
