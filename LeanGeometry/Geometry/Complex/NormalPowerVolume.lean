module

public import LeanGeometry.Geometry.Complex.NormalPowerMap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.WithDensity
import LeanGeometry.GMT.QValued.DLSComplexJacobian

/-! # Volume under a normal power map

On the punctured complex plane the measurable inverse branches partition the
source into sheets of degree one. Summing the real change of variables over
these sheets gives the degree on the whole plane and on products.
-/

public section
namespace LeanGeometry

open MeasureTheory Set QValued
open scoped ENNReal Function

variable {r : ℕ}

private def powerSheet (i : Fin r) : Set ℂ :=
  {0}ᶜ ∩ {z | dlsRootBranch i (z ^ r) = z}

private theorem measurableSet_powerSheet (i : Fin r) : MeasurableSet (powerSheet i) :=
  (measurableSet_singleton _).compl.inter
    (measurableSet_eq_fun ((dlsRootBranch_measurable i).comp (by fun_prop)) measurable_id)

private theorem iUnion_powerSheet (hr : 0 < r) :
    (⋃ i : Fin r, powerSheet i) = {0}ᶜ := by
  refine Subset.antisymm (iUnion_subset fun _ ↦ inter_subset_left) ?_
  intro z hz
  have hmem : z ∈ Polynomial.nthRoots r (z ^ r) := (Polynomial.mem_nthRoots hr).mpr rfl
  have he := dlsRootOrbit_nthRoots (Q := r) ((z ^ r) ^ (r⁻¹ : ℂ))
  rw [Complex.cpow_nat_inv_pow _ hr.ne'] at he
  rw [← he, Multiset.mem_coe, List.mem_ofFn] at hmem
  obtain ⟨i, hi⟩ := hmem
  exact mem_iUnion.mpr ⟨i, hz, hi⟩

private theorem lintegral_powerSheet (i : Fin r) (g : ℂ → ℝ≥0∞) :
    (∫⁻ z in powerSheet i, ENNReal.ofReal (‖(r : ℂ) * z ^ (r - 1)‖ ^ 2) * g (z ^ r)) =
      ∫⁻ z, g z := by
  have hinj : InjOn (fun z : ℂ ↦ z ^ r) (powerSheet i) := by
    intro z hz w hw h
    exact hz.2.symm.trans ((congrArg (dlsRootBranch i) h).trans hw.2)
  have him : (fun z : ℂ ↦ z ^ r) '' powerSheet i = {0}ᶜ := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact pow_ne_zero r (show z ≠ 0 from hz.1)
    · intro hw
      have he := dlsRootBranch_pow i w
      refine ⟨dlsRootBranch i w, ⟨?_, congrArg (dlsRootBranch i) he⟩, he⟩
      intro h
      rw [show dlsRootBranch i w = 0 from h, zero_pow (Nat.zero_lt_of_lt i.isLt).ne'] at he
      exact hw he.symm
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (measurableSet_powerSheet i) (fun z _ ↦ (dlsPower_hasFDerivAt r z).hasFDerivWithinAt) hinj g
  rw [him, restrict_compl_singleton] at h
  simpa only [dlsPowerDifferential_det, abs_pow, abs_norm] using h.symm

/-- The complex power pushes planar volume weighted by its real Jacobian to
the degree times volume, including across the branch value. -/
theorem map_complex_pow_withDensity (hr : 0 < r) :
    (volume.withDensity (fun z : ℂ ↦ ENNReal.ofReal (‖(r : ℂ) * z ^ (r - 1)‖ ^ 2))).map
      (fun z ↦ z ^ r) = (r : ℝ≥0∞) • volume := by
  have hd : Pairwise (Disjoint on (powerSheet (r := r))) := by
    intro i j hij
    refine disjoint_left.mpr fun z hi hj ↦ ?_
    exact hij (dlsRootBranch_injective (pow_ne_zero r (show z ≠ 0 from hi.1))
      (hi.2.trans hj.2.symm))
  refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
  rw [lintegral_map hg (by fun_prop), lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  have h := lintegral_iUnion measurableSet_powerSheet hd
    (fun z : ℂ ↦ ENNReal.ofReal (‖(r : ℂ) * z ^ (r - 1)‖ ^ 2) * g (z ^ r)) (μ := volume)
  rw [iUnion_powerSheet hr, restrict_compl_singleton, tsum_fintype] at h
  simpa only [lintegral_powerSheet, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, smul_eq_mul, Pi.mul_apply] using h

/-- Adding any fixed directions with an s-finite measure preserves the same
multiplicity. The density is the squared norm of the complex determinant. -/
theorem map_normalPowerMap_withDensity {F : Type*} [MeasurableSpace F]
    (ν : Measure F) [SFinite ν] (hr : 0 < r) :
    ((volume.prod ν).withDensity (fun p : ℂ × F ↦
      ENNReal.ofReal (‖(r : ℂ) * p.1 ^ (r - 1)‖ ^ 2))).map (normalPowerMap r) =
        (r : ℝ≥0∞) • (volume.prod ν) := by
  have h : Measurable (fun z : ℂ ↦ ENNReal.ofReal (‖(r : ℂ) * z ^ (r - 1)‖ ^ 2)) := by
    fun_prop
  rw [← prod_withDensity_left h]
  change Measure.map (Prod.map (fun z : ℂ ↦ z ^ r) (id : F → F)) _ = _
  rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id,
    map_complex_pow_withDensity hr, Measure.prod_smul_left]

end LeanGeometry
