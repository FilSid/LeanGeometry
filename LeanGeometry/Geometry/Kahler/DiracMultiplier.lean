module

public import LeanGeometry.Geometry.Kahler.DiracSection
import LeanGeometry.Geometry.Kahler.FiberVarianceEnergy

/-!
# Smooth multipliers on exterior sections

Scalar multiplication by a smooth function commutes with the exterior
transition matrices and preserves both parities. The local representatives
remain zero outside their chart targets.
-/

public section
noncomputable section
namespace LeanGeometry.Kahler.PolySection

open KAWA Matrix
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

variable (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)

/-- A smooth scalar function acts complex-linearly on the space of smooth sections. -/
@[expose] def multiplier (h : FunC) : PolySection hw f →ₗ[ℂ] PolySection hw f where
  toFun u := ofCoeff hw f (fun e z ↦ h (e.val.symm z) • u.coeff e z) (by
    refine ⟨fun e z hz ↦ ?_, fun e z hz ↦ ?_, fun e q z hz hx ↦ ?_⟩
    · simp only [u.coeff_mem.1 e z hz, smul_zero]
    · exact (smooth_complex_in_chart h e hz).smul (u.smooth e hz)
    · simp only [q.val.left_inv hx, u.change e q hz hx, Matrix.mulVec_smul])
  map_add' u v := by
    refine ext fun e z _ ↦ ?_
    simp only [coeff_ofCoeff, coeff_add, Pi.add_apply, smul_add]
  map_smul' c u := by
    refine ext fun e z _ ↦ ?_
    simp only [RingHom.id_apply, coeff_ofCoeff, coeff_smul, Pi.smul_apply]
    exact smul_comm _ _ _

variable {hw f}

theorem multiplier_coeff (h : FunC) (u : PolySection hw f) (e : Chart n X) (z : V) :
    (multiplier hw f h u).coeff e z = h (e.val.symm z) • u.coeff e z := rfl

theorem multiplier_mem_grade (h : FunC) {b : ℕ} {u : PolySection hw f}
    (hu : u ∈ grade hw f b) : multiplier hw f h u ∈ grade hw f b := by
  intro e z hz I hI
  rw [multiplier_coeff, Pi.smul_apply, hu e z hz I hI, smul_zero]

variable (hw f)

theorem multiplier_comm (h k : FunC) : Commute (multiplier hw f h) (multiplier hw f k) := by
  change multiplier hw f h * multiplier hw f k = multiplier hw f k * multiplier hw f h
  refine LinearMap.ext fun u ↦ ext fun e z _ ↦ ?_
  simp only [mul_apply_eq_comp, multiplier_coeff]
  exact smul_comm _ _ _

/-- A normalized family of pointwise products resolves the identity on sections. -/
theorem sum_multiplier_comp {ι : Type*} [Fintype ι] (h k : ι → FunC)
    (hsum : ∀ x, ∑ i, h i x * k i x = 1) :
    (∑ i, (multiplier hw f (h i)).comp (multiplier hw f (k i))) = 1 := by
  refine LinearMap.ext fun u ↦ ext fun e z _ ↦ ?_
  let ev : PolySection hw f →ₗ[ℂ] (Finset (Fin n) → ℂ) :=
    { toFun := fun v ↦ v.coeff e z
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  change ev ((∑ i, (multiplier hw f (h i)).comp (multiplier hw f (k i))) u) = ev u
  rw [LinearMap.sum_apply, map_sum]
  have he (v : PolySection hw f) : ev v = v.coeff e z := rfl
  simp only [he, LinearMap.comp_apply, multiplier_coeff, smul_smul, ← Finset.sum_smul, hsum,
    one_smul]

end LeanGeometry.Kahler.PolySection
end
end
