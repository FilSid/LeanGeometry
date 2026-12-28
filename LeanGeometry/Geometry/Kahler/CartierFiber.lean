module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.PicardGroup

/-! # Fibres of an invertible module at complex points

Evaluate a section against the entire algebraic dual. The image gives
a concrete fibre with closed zero sets of sections. Invertibility of
the module gives a section nonzero at any specified point. A linear
map transforming scalars by the point factors through this fibre,
and a nonzero such map induces an injection.
-/

@[expose] public section
namespace LeanGeometry.Kahler

noncomputable section

variable {R : Type*} [CommRing R] [Algebra ℂ R]
    (M : Type*) [AddCommGroup M] [Module ℂ M] [Module R M] [IsScalarTower ℂ R M]

/-- The dual coordinates of a section at a complex point. -/
def cartierCoordinates (χ : R →ₐ[ℂ] ℂ) : M →ₗ[ℂ] (Module.Dual R M → ℂ) where
  toFun s φ := χ (φ s)
  map_add' s u := funext fun φ ↦ by simp
  map_smul' c s := funext fun φ ↦ by
    change χ (φ (c • s)) = c * χ (φ s)
    rw [← IsScalarTower.algebraMap_smul R c s, map_smul, smul_eq_mul, map_mul, χ.commutes]
    rfl

/-- Fibre of an affine line bundle, realized in dual coordinates. -/
abbrev CartierFiber (χ : R →ₐ[ℂ] ℂ) := ↥(LinearMap.range (cartierCoordinates M χ))

namespace CartierFiber
open scoped TensorProduct

/-- Value of a section in the fibre. -/
def eval (χ : R →ₐ[ℂ] ℂ) : M →ₗ[ℂ] CartierFiber M χ :=
  (cartierCoordinates M χ).rangeRestrict

theorem eval_surjective (χ : R →ₐ[ℂ] ℂ) : Function.Surjective (eval M χ) :=
  fun ⟨_, s, hs⟩ ↦ ⟨s, Subtype.ext hs⟩

variable {M}

theorem eval_smul (χ : R →ₐ[ℂ] ℂ) (a : R) (s : M) :
    eval M χ (a • s) = χ a • eval M χ s := by
  apply Subtype.ext
  funext φ
  change χ (φ (a • s)) = χ a * χ (φ s)
  rw [map_smul, smul_eq_mul, map_mul]

private theorem eval_eq_zero_iff (χ : R →ₐ[ℂ] ℂ) (s : M) :
    eval M χ s = 0 ↔ ∀ φ : Module.Dual R M, χ (φ s) = 0 :=
  ⟨fun h φ ↦ congrFun (congrArg Subtype.val h) φ,
    fun h ↦ Subtype.ext (funext h)⟩

theorem isClosed_zero {Y : Type*} [TopologicalSpace Y] (χ : Y → R →ₐ[ℂ] ℂ)
    (hc : ∀ a, Continuous (fun y ↦ χ y a)) (s : M) :
    IsClosed {y | eval M (χ y) s = 0} := by
  rw [show {y | eval M (χ y) s = 0} =
      ⋂ φ : Module.Dual R M, {y | χ y (φ s) = 0} by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, eval_eq_zero_iff]]
  exact isClosed_iInter fun φ ↦ isClosed_eq (hc (φ s)) continuous_const

variable (M) [Module.Invertible R M]

omit [Module ℂ M] [IsScalarTower ℂ R M] in
private theorem exists_pair (χ : R →ₐ[ℂ] ℂ) :
    ∃ (s : M) (φ : Module.Dual R M), χ (φ s) ≠ 0 := by
  by_contra! h
  have hz (x : Module.Dual R M ⊗[R] M) : χ (contractLeft R M x) = 0 := by
    induction x using TensorProduct.inductionOn with
    | tmul φ s => exact h s φ
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  obtain ⟨x, hx⟩ := (Module.Invertible.bijective (R := R) (M := M)).surjective 1
  simpa [hx] using hz x

/-- A generating section at the specified point exists even when the
invertible module has no global basis. -/
theorem exists_ne_zero (χ : R →ₐ[ℂ] ℂ) : ∃ s : M, eval M χ s ≠ 0 := by
  obtain ⟨s, φ, h⟩ := exists_pair M χ
  exact ⟨s, fun hs ↦ h ((eval_eq_zero_iff χ s).mp hs φ)⟩

variable {M} {N : Type*} [AddCommGroup N] [Module ℂ N]

omit [IsScalarTower ℂ R M] in
private theorem proportional (χ : R →ₐ[ℂ] ℂ) (T : M →ₗ[ℂ] N)
    (hT : ∀ a : R, ∀ s, T (a • s) = χ a • T s)
    {s : M} {φ : Module.Dual R M} (h : χ (φ s) ≠ 0) (u : M) :
    χ (φ s) • T u = χ (φ u) • T s := by
  obtain ⟨a, ha⟩ := (Module.Invertible.toModuleEnd_bijective R M).surjective (φ.smulRight u)
  have e : a • s = φ s • u := DFunLike.congr_fun ha s
  have p := congrArg (fun v ↦ χ (φ v)) e
  simp only [map_smul, smul_eq_mul, map_mul] at p
  have q := mul_right_cancel₀ h (p.trans (mul_comm _ _))
  simpa only [hT, q] using congrArg T e.symm

/-- Factor a map transforming scalars by the character. Every nonzero
map of this kind gives an injective map on the fibre. -/
theorem exists_lift (χ : R →ₐ[ℂ] ℂ) (T : M →ₗ[ℂ] N)
    (hT : ∀ a : R, ∀ s, T (a • s) = χ a • T s) :
    ∃ L : CartierFiber M χ →ₗ[ℂ] N, (∀ s, L (eval M χ s) = T s) ∧
      (T ≠ 0 → Function.Injective L) := by
  obtain ⟨s, φ, h⟩ := exists_pair M χ
  let p : CartierFiber M χ →ₗ[ℂ] ℂ :=
    (LinearMap.proj φ).comp (LinearMap.range (cartierCoordinates M χ)).subtype
  let L := (χ (φ s))⁻¹ • p.smulRight (T s)
  have hL (u : M) : L (eval M χ u) = T u := by
    change (χ (φ s))⁻¹ • (χ (φ u) • T s) = T u
    rw [← proportional χ T hT h, inv_smul_smul₀ h]
  refine ⟨L, hL, fun hn ↦ ?_⟩
  have hx : T s ≠ 0 := by
    intro hs
    apply hn
    ext u
    rw [← hL]
    simp [L, hs]
  apply (injective_iff_map_eq_zero L).mpr
  intro v
  obtain ⟨u, rfl⟩ := eval_surjective M χ v
  rw [hL]
  intro hu
  have e := proportional χ T hT h u
  rw [hu, smul_zero] at e
  have he := proportional χ (eval M χ) (eval_smul χ) h u
  rw [(smul_eq_zero.mp e.symm).resolve_right hx, zero_smul] at he
  exact (smul_eq_zero.mp he).resolve_left h

end CartierFiber
end
end LeanGeometry.Kahler
