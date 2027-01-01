module

public import LeanGeometry.Bridges.Kahler.PoincareLelongReflection
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.FinCases

/-! # The ordered real frame of a complex coordinate space

Insert the real and imaginary directions of each coordinate together.
In reflection coordinates the first pair is normal to the hyperplane.
-/

public section
namespace LeanGeometry

open Complex Matrix

namespace Kahler

/-- The real coordinate frame in the order e₀, i e₀, e₁, i e₁, and so on. -/
@[expose] noncomputable def complexFrame : (n : ℕ) → Fin (n + n) → (Fin n → ℂ)
  | 0 => Fin.elim0
  | n + 1 => fun i ↦
      vecCons (vecCons (1 : ℂ) (0 : Fin n → ℂ))
        (vecCons (vecCons I (0 : Fin n → ℂ))
          (fun j ↦ vecCons (0 : ℂ) (complexFrame n j)))
        (Fin.cast (by omega) i)

theorem complexFrame_succ (n : ℕ) :
    complexFrame (n + 1) ∘ Fin.cast (show n + n + 2 = (n + 1) + (n + 1) by omega) =
      vecCons (vecCons (1 : ℂ) (0 : Fin n → ℂ))
        (vecCons (vecCons I (0 : Fin n → ℂ))
          (fun j ↦ vecCons (0 : ℂ) (complexFrame n j))) := by
  funext i
  rw [Function.comp_apply, complexFrame]
  rfl

private theorem mem_of_complexFrame_mem (n : ℕ) (S : Submodule ℝ (Fin n → ℂ))
    (hS : ∀ i, complexFrame n i ∈ S) (z : Fin n → ℂ) : z ∈ S := by
  induction n with
  | zero =>
    rw [Subsingleton.elim z 0]
    exact S.zero_mem
  | succ n ih =>
    have h (i : Fin (n + n + 2)) :
        (complexFrame (n + 1) ∘ Fin.cast (show n + n + 2 = (n + 1) + (n + 1) by omega)) i ∈ S :=
      hS _
    simp only [complexFrame_succ] at h
    have h₀ := h 0
    have h₁ := h (Fin.succ 0)
    simp only [cons_val_succ, cons_val_zero] at h₀ h₁
    let L : (Fin n → ℂ) →ₗ[ℝ] (Fin (n + 1) → ℂ) :=
      (Fin.consEquivL ℝ (fun _ : Fin (n + 1) ↦ ℂ)).toLinearEquiv.toLinearMap.comp
        (LinearMap.inr ℝ ℂ (Fin n → ℂ))
    have ht : vecCons (0 : ℂ) (fun i : Fin n ↦ z i.succ) ∈ S := by
      refine ih (S.comap L) ?_ (fun i ↦ z i.succ)
      intro i
      change vecCons (0 : ℂ) (complexFrame n i) ∈ S
      simpa only [cons_val_succ] using h i.succ.succ
    have hz := S.add_mem (S.add_mem (S.smul_mem (z 0).re h₀) (S.smul_mem (z 0).im h₁)) ht
    convert hz using 1
    funext i
    cases i using Fin.cases with
    | zero => simp [Complex.real_smul, Complex.re_add_im]
    | succ i => simp

/-- The ordered complex coordinate frame as a real basis. -/
noncomputable def complexFrameBasis (n : ℕ) :
    Module.Basis (Fin (n + n)) ℝ (Fin n → ℂ) := by
  refine basisOfTopLeSpanOfCardEqFinrank (complexFrame n) ?_ ?_
  · intro z _
    refine mem_of_complexFrame_mem n _ ?_ z
    exact fun i ↦ Submodule.subset_span ⟨i, rfl⟩
  · rw [← Module.finrank_mul_finrank ℝ ℂ (Fin n → ℂ), Complex.finrank_real_complex,
      Module.finrank_pi, Fintype.card_fin, Fintype.card_fin, two_mul]

@[simp] theorem coe_complexFrameBasis (n : ℕ) : ⇑(complexFrameBasis n) = complexFrame n := by
  simp only [complexFrameBasis, coe_basisOfTopLeSpanOfCardEqFinrank]

open Module MeasureTheory

private theorem complexFrameBasis_succ (n : ℕ) :
    let e : Fin 2 ⊕ Fin (n + n) ≃ Fin ((n + 1) + (n + 1)) :=
      finSumFinEquiv.trans (finCongr (by omega))
    let L := Fin.consEquivL ℝ (fun _ : Fin (n + 1) ↦ ℂ)
    (complexFrameBasis (n + 1)).reindex e.symm =
      (Complex.basisOneI.prod (complexFrameBasis n)).map L.toLinearEquiv := by
  intro e L
  apply DFunLike.ext
  intro i
  rw [Basis.reindex_apply, Equiv.symm_symm, Basis.map_apply, Basis.prod_apply,
    coe_complexFrameBasis, coe_complexFrameBasis, Complex.coe_basisOneI]
  cases i with
  | inl i =>
    fin_cases i <;> rw [complexFrame] <;> rfl
  | inr i =>
    have hi : e (Sum.inr i) = Fin.cast
        (show n + n + 2 = (n + 1) + (n + 1) by omega) i.succ.succ := by
      ext
      simp [e]
      omega
    rw [hi, ← Function.comp_apply (f := complexFrame (n + 1)), complexFrame_succ,
      cons_val_succ, cons_val_succ]
    rfl

/-- The ordered real frame gives exactly product Lebesgue measure in the complex chart. -/
theorem complexFrameBasis_addHaar (n : ℕ) :
    (complexFrameBasis n).addHaar = (volume : Measure (Fin n → ℂ)) := by
  induction n with
  | zero =>
    rw [Basis.addHaar_eq_iff, Measure.volume_pi_eq_dirac 0, Measure.dirac_apply_of_mem]
    rw [Basis.coe_parallelepiped, mem_parallelepiped_iff]
    exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    let L := Fin.consEquivL ℝ (fun _ : Fin (n + 1) ↦ ℂ)
    have hp : MeasurePreserving L ((volume : Measure ℂ).prod volume) volume := by
      convert (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) 0).symm using 1
      ext p i
      cases i using Fin.cases <;> simp [L]
    have hb : Complex.basisOneI.addHaar = (volume : Measure ℂ) := by
      rw [← Complex.toBasis_orthonormalBasisOneI, OrthonormalBasis.addHaar_eq_volume]
    have h := congrArg Basis.addHaar (complexFrameBasis_succ n)
    rw [Basis.addHaar_reindex, ← Basis.map_addHaar, Basis.prod_addHaar, hb, ih] at h
    exact h.trans hp.map_eq

end Kahler

namespace ReflectionCoordinates

open Kahler

variable {m : ℕ} {H : Type*} [Group H]
    {ρ : ContRepresentation ℂ H (Fin (m + 1) → ℂ)} {D : Submodule ℂ (Fin (m + 1) → ℂ)}
    (B : ReflectionCoordinates ρ D) (a : D ≃L[ℂ] (Fin m → ℂ))
local notation "E" => (Fin (m + 1) → ℂ)

/-- The inverse coordinate change carries the first pair to the normal line
and the remaining frame to the hyperplane in its given tangential coordinates. -/
theorem normalCoordEquiv_symm_complexFrame :
    let L := B.normalCoordEquiv a
    let u := B.e.symm (1, 0)
    let v := B.e.symm (I, 0)
    let t := fun i ↦ (a.symm (complexFrame m i) : E)
    (B.e u).1 = 1 ∧ (B.e v).1 = I ∧ (∀ i, (B.e (t i)).1 = 0) ∧
      L.symm ∘ complexFrame (m + 1) ∘
        Fin.cast (show m + m + 2 = (m + 1) + (m + 1) by omega) =
        vecCons u (vecCons v t) := by
  intro L u v t
  refine ⟨by simp [u], by simp [v], fun i ↦ by simp [t, B.map_subtype], ?_⟩
  rw [complexFrame_succ]
  funext j
  cases j using Fin.cases with
  | zero =>
    apply L.injective
    rw [Function.comp_apply, L.apply_symm_apply, cons_val_zero, cons_val_zero]
    simp [L, u, normalCoordEquiv_apply, vecCons]
  | succ j =>
    cases j using Fin.cases with
    | zero =>
      apply L.injective
      rw [Function.comp_apply, L.apply_symm_apply, cons_val_succ, cons_val_zero,
        cons_val_succ, cons_val_zero]
      simp [L, v, normalCoordEquiv_apply, vecCons]
    | succ i =>
      simp only [Function.comp_apply, cons_val_succ]
      exact B.normalCoordEquiv_symm_cons_zero a (complexFrame m i)

end ReflectionCoordinates

end LeanGeometry
