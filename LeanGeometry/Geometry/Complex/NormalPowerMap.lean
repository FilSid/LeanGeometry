module

public import LeanGeometry.Geometry.Complex.ReflectionCoordinates
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Holomorphic Jacobian of a normal power map

In linear normal coordinates the transverse projection has the form
`(z, w) ↦ (z ^ r, w)`. Along any analytic arc transverse to the hyperplane the
complex Jacobian determinant vanishes to order `r - 1`. Away from the hyperplane
the projection is a local biholomorphism.
-/

public section
namespace LeanGeometry

open Set
open scoped ContDiff Manifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The normal power map in the product of a complex line with the fixed directions. -/
@[expose] noncomputable def normalPowerMap (r : ℕ) (p : ℂ × F) : ℂ × F :=
  (p.1 ^ r, p.2)

theorem contDiff_normalPowerMap (r : ℕ) :
    ContDiff ℂ ω (normalPowerMap (F := F) r) :=
  (contDiff_fst.pow r).prodMk contDiff_snd

theorem hasFDerivAt_normalPowerMap (r : ℕ) (p : ℂ × F) :
    HasFDerivAt (normalPowerMap r)
      (((r * p.1 ^ (r - 1) : ℂ) • ContinuousLinearMap.id ℂ ℂ).prodMap
        (ContinuousLinearMap.id ℂ F)) p := by
  have he : (r * p.1 ^ (r - 1) : ℂ) • ContinuousLinearMap.id ℂ ℂ =
      ContinuousLinearMap.toSpanSingleton ℂ (r * p.1 ^ (r - 1)) := by
    ext
    simp
  rw [he]
  exact (hasDerivAt_pow r p.1).hasFDerivAt.prodMap p (hasFDerivAt_id p.2)

/-- The derivative multiplies normal velocities by the derivative of the
one-variable power and leaves tangential velocities unchanged. -/
theorem fderiv_normalPowerMap_apply (r : ℕ) (p v : ℂ × F) :
    fderiv ℂ (normalPowerMap r) p v = (r * p.1 ^ (r - 1) * v.1, v.2) := by
  rw [(hasFDerivAt_normalPowerMap r p).fderiv]
  rfl

theorem det_fderiv_normalPowerMap [FiniteDimensional ℂ F] (r : ℕ) (p : ℂ × F) :
    LinearMap.det (fderiv ℂ (normalPowerMap r) p).toLinearMap = r * p.1 ^ (r - 1) := by
  rw [(hasFDerivAt_normalPowerMap r p).fderiv, ContinuousLinearMap.coe_prodMap,
    LinearMap.det_prodMap]
  change LinearMap.det ((r * p.1 ^ (r - 1) : ℂ) • LinearMap.id) *
    LinearMap.det (LinearMap.id : F →ₗ[ℂ] F) = _
  rw [LinearMap.det_smul, Module.finrank_self, pow_one, LinearMap.det_id, LinearMap.det_id,
    mul_one, mul_one]

/-- Only the normal component of the transverse curve needs to be analytic. -/
theorem analyticOrderAt_det_fderiv_normalPowerMap [FiniteDimensional ℂ F]
    {r : ℕ} (hr : r ≠ 0) {a : ℂ} {γ : ℂ → ℂ} (w : ℂ → F)
    (hγ : AnalyticAt ℂ γ a) (ha : γ a = 0) (hd : deriv γ a ≠ 0) :
    analyticOrderAt (fun t ↦ LinearMap.det
      (fderiv ℂ (normalPowerMap r) (γ t, w t)).toLinearMap) a = ↑(r - 1) := by
  simp only [det_fderiv_normalPowerMap]
  change analyticOrderAt ((fun _ : ℂ ↦ (r : ℂ)) * γ ^ (r - 1)) a = _
  rw [analyticOrderAt_const_mul (hγ.pow _), ite_eq_right (Nat.cast_ne_zero.mpr hr),
    analyticOrderAt_pow hγ, hγ.analyticOrderAt_eq_one_of_zero_deriv_ne_zero ha hd,
    nsmul_one]

/-- The power map is locally biholomorphic outside the normal zero locus. -/
theorem isLocalDiffeomorphAt_normalPowerMap [CompleteSpace F] {r : ℕ} (hr : r ≠ 0)
    {p : ℂ × F} (hp : p.1 ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℂ, ℂ × F) 𝓘(ℂ, ℂ × F) ω (normalPowerMap r) p := by
  have hc : (r * p.1 ^ (r - 1) : ℂ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hr) (pow_ne_zero _ hp)
  let e := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hc)
  refine TauCeti.isLocalDiffeomorphAt_of_fderiv_eq
    (e := e.prodCongr (ContinuousLinearEquiv.refl ℂ F))
    (contDiff_normalPowerMap r).contDiffOn isOpen_univ (mem_univ _) (by simp) ?_
  rw [(hasFDerivAt_normalPowerMap r p).fderiv]
  ext v <;> simp [e, mul_comm]

end LeanGeometry
