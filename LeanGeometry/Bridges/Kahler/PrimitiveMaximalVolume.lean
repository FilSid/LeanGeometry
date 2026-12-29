module

public import LeanGeometry.Geometry.Kahler.PrimitiveAtlasVolume
public import LeanGeometry.Geometry.Kahler.ChartRepresentative
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-! # Real Jacobian of the positive volume in maximal charts -/

public section
namespace KAWA.PositiveVolume

open Set Filter Function IsManifold
open scoped ContDiff Manifold Topology
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X] {z u : OpenPartialHomeomorph X V(n)} {x : X}

/-- Change of density between maximal holomorphic charts, expressed using
the determinant of the real derivative. -/
theorem atlasDensity_change_real (Ω : PositiveVolume n X)
    (hz : z ∈ maximalAtlas I(n) ω X) (hu : u ∈ maximalAtlas I(n) ω X)
    (hx : x ∈ z.source) (hx' : x ∈ u.source) :
    Ω.atlasDensity z x =
      (fderiv ℝ (u ∘ z.symm) (z x)).det * Ω.atlasDensity u x := by
  have h := (analytic_maximal_transition hz hu hx hx').differentiableAt (by simp)
  rw [Ω.atlasDensity_change hz hu hx hx', h.fderiv_restrictScalars ℝ]
  change Complex.normSq (LinearMap.det (fderiv ℂ (u ∘ z.symm) (z x)).toLinearMap) * _ =
    LinearMap.det ((fderiv ℂ (u ∘ z.symm) (z x)).toLinearMap.restrictScalars ℝ) * _
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply]

/-- The same density law in the real Euclidean model used for integration. -/
theorem atlasDensity_change_euclidean (Ω : PositiveVolume n X)
    (hz : z ∈ maximalAtlas I(n) ω X) (hu : u ∈ maximalAtlas I(n) ω X)
    (hx : x ∈ z.source) (hx' : x ∈ u.source) :
    Ω.atlasDensity z x =
      (fderiv ℝ (fun q ↦ euclideanModelEquiv n
        (u (z.symm ((euclideanModelEquiv n).symm q)))) (euclideanModelEquiv n (z x))).det *
          Ω.atlasDensity u x := by
  let E := euclideanModelEquiv n
  let F := u ∘ z.symm
  have hF : DifferentiableAt ℝ F (z x) :=
    ((analytic_maximal_transition hz hu hx hx').differentiableAt (by simp)).restrictScalars ℝ
  have hcomp := E.hasFDerivAt.comp (z x) hF.hasFDerivAt
  have htotal := hcomp.comp (E (z x)) E.symm.hasFDerivAt
  have hd : (fderiv ℝ (fun q ↦ E (F (E.symm q))) (E (z x))).toLinearMap =
      E.toLinearEquiv.toLinearMap.comp ((fderiv ℝ F (z x)).toLinearMap.comp
        E.symm.toLinearEquiv.toLinearMap) := by
    exact congrArg ContinuousLinearMap.toLinearMap htotal.fderiv
  have hdet : (fderiv ℝ (fun q ↦ E (F (E.symm q))) (E (z x))).det =
      (fderiv ℝ F (z x)).det := by
    change LinearMap.det _ = _
    rw [hd]
    exact LinearMap.det_conj (fderiv ℝ F (z x)).toLinearMap E.toLinearEquiv
  change Ω.atlasDensity z x =
    (fderiv ℝ (fun q ↦ E (F (E.symm q))) (E (z x))).det * Ω.atlasDensity u x
  rw [hdet]
  exact Ω.atlasDensity_change_real hz hu hx hx'

end KAWA.PositiveVolume
