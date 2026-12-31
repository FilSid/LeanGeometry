module

public import LeanGeometry.Geometry.Complex.NormalPowerMap
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import TauCeti.Topology.Algebra.Polynomial.Basic

/-! # The normal power in the original vector space

Using the same linear coordinates on both sides cancels their constant
Jacobian. The resulting logarithmic factor uses the normal coordinate
of the image. It is the coefficient that enters the coarse Ricci form.
-/

public section
namespace LeanGeometry.ReflectionCoordinates

open Complex Set
open scoped ContDiff

variable {H E : Type*} [Group H] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ρ : ContRepresentation ℂ H E} {D : Submodule ℂ E} (B : ReflectionCoordinates ρ D)
local notation "K" => (linearFixingSubgroup ρ D)
local notation "r" => (Nat.card K)

/-- The orbit projection expressed in the original vector space on both sides. -/
@[expose] noncomputable def normalPower (z : E) : E := B.e.symm (B.powerMap z)

@[simp] theorem map_normalPower (z : E) :
    B.e (B.normalPower z) = ((B.e z).1 ^ r, (B.e z).2) :=
  B.e.apply_symm_apply _

theorem contDiff_normalPower : ContDiff ℂ ω B.normalPower :=
  B.e.symm.contDiff.comp ((contDiff_normalPowerMap r).comp B.e.contDiff)

variable [Finite H]

theorem isOpenMap_normalPower : IsOpenMap B.normalPower :=
  B.e.symm.isOpenMap.comp B.isOpenMap_powerMap

/-- Compactly supported tests pull back to compactly supported tests. -/
theorem isProperMap_normalPower : IsProperMap B.normalPower := by
  have h : IsProperMap (fun z : ℂ ↦ z ^ r) := TauCeti.isProperMap_pow Nat.card_pos.ne'
  exact B.e.symm.toHomeomorph.isProperMap.comp
    ((h.prodMap (isProperMap_id (X := D))).comp B.e.toHomeomorph.isProperMap)

theorem normalPower_eq_iff (z w : E) :
    B.normalPower z = B.normalPower w ↔ ∃ g : K, ρ g.val z = w := by
  rw [normalPower, normalPower, B.e.symm.injective.eq_iff, B.powerMap_eq_iff]

/-- An invariant domain contains every sheet above its image. -/
theorem preimage_image_normalPower {U : Set E}
    (h : ∀ (g : K) (z : E), z ∈ U → ρ g.val z ∈ U) :
    B.normalPower ⁻¹' (B.normalPower '' U) = U := by
  refine Subset.antisymm ?_ (subset_preimage_image _ _)
  rintro z ⟨w, hw, he⟩
  obtain ⟨g, rfl⟩ := (B.normalPower_eq_iff w z).mp he
  exact h g w hw

variable [FiniteDimensional ℂ E]

omit [Finite H] in
/-- The determinant is unchanged by the common linear coordinate change. -/
theorem det_fderiv_normalPower (z : E) :
    (fderiv ℂ B.normalPower z).toLinearMap.det = r * (B.e z).1 ^ (r - 1) := by
  have hd := B.e.symm.hasFDerivAt.comp z
    (((contDiff_normalPowerMap r).differentiable (by simp) (B.e z)).hasFDerivAt.comp z
      B.e.hasFDerivAt)
  change (fderiv ℂ (B.e.symm ∘ normalPowerMap r ∘ B.e) z).toLinearMap.det = _
  rw [hd.fderiv, ← det_fderiv_normalPowerMap r (B.e z)]
  exact LinearMap.det_conj _ B.e.symm.toLinearEquiv

/-- Away from the branch, the logarithmic Jacobian has coefficient
`1 - 1/r` when expressed in the normal coordinate downstairs. -/
theorem log_normSq_det_fderiv_normalPower {z : E} (hz : (B.e z).1 ≠ 0) :
    Real.log (normSq (fderiv ℂ B.normalPower z).toLinearMap.det) =
      Real.log ((r : ℝ) ^ 2) +
        (1 - 1 / (r : ℝ)) * Real.log (normSq (B.e (B.normalPower z)).1) := by
  have hr : 0 < r := Nat.card_pos
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have ha : normSq (r : ℂ) = (r : ℝ) ^ 2 := by
    rw [← ofReal_natCast, normSq_ofReal, sq]
  rw [B.det_fderiv_normalPower, B.map_normalPower]
  simp only [map_mul, map_pow, ha]
  rw [Real.log_mul (pow_ne_zero _ hr') (pow_ne_zero _ (normSq_eq_zero.not.mpr hz)),
    Real.log_pow (normSq (B.e z).1), Real.log_pow (normSq (B.e z).1),
    Nat.cast_sub hr, Nat.cast_one]
  field_simp

end LeanGeometry.ReflectionCoordinates
