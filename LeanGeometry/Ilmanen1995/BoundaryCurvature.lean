module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Boundary curvature for Ilmanen's local Gauss–Bonnet estimate

The pointwise projection bound behind Ilmanen (1995), Lemma 5, and its
application to the curvature of a unit-speed spherical slice in (13). Both
computations take place in the ambient real inner product space.
-/

namespace LeanGeometry.Ilmanen1995

open Filter
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem norm_sq_sub_inner_smul_of_norm_eq_one (k n : E) (hn : ‖n‖ = 1) :
    ‖k - ⟪k, n⟫_ℝ • n‖ ^ 2 = ‖k‖ ^ 2 - ⟪k, n⟫_ℝ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs]
  ring

/-- Let `n` be the unit conormal of a slice in a surface and `e` the unit normal of the
cutting hypersurface. For a curve curvature vector `k` perpendicular to the curve tangent,
the vector on the right is the difference of its projections onto the two normal spaces.
The bound applies in arbitrary ambient codimension. -/
public theorem abs_inner_mul_norm_le_norm_sub_normal_components (k n e : E)
    (hn : ‖n‖ = 1) (he : ‖e‖ = 1) :
    |⟪e, n⟫_ℝ| * ‖k‖ ≤ ‖k - ⟪k, n⟫_ℝ • n - ⟪k, e⟫_ℝ • e‖ := by
  let a := ⟪k, n⟫_ℝ
  let b := ⟪k, e⟫_ℝ
  let c := ⟪e, n⟫_ℝ
  let u := k - a • n
  let v := e - c • n
  have hu : ‖u‖ ^ 2 = ‖k‖ ^ 2 - a ^ 2 :=
    norm_sq_sub_inner_smul_of_norm_eq_one k n hn
  have hv : ‖v‖ ^ 2 = 1 - c ^ 2 := by
    dsimp [v, c]
    rw [norm_sq_sub_inner_smul_of_norm_eq_one e n hn, he, one_pow]
  have hun : ⟪u, n⟫_ℝ = 0 := by
    dsimp [u, a]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one,
      sub_self]
  have hue : ⟪u, e⟫_ℝ = b - a * c := by
    dsimp [u, a, b, c]
    rw [inner_sub_left, real_inner_smul_left, real_inner_comm e n]
  have huv : ⟪u, v⟫_ℝ = b - a * c := by
    change ⟪u, e - c • n⟫_ℝ = b - a * c
    rw [inner_sub_right, real_inner_smul_right, hun, mul_zero, sub_zero, hue]
  have hCauchy : (b - a * c) ^ 2 ≤ (‖k‖ ^ 2 - a ^ 2) * (1 - c ^ 2) := by
    rw [← huv, ← hu, ← hv, ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u v) 2
  have hnorm : ‖u - b • e‖ ^ 2 = ‖k‖ ^ 2 - a ^ 2 - b ^ 2 + 2 * a * b * c := by
    rw [norm_sub_sq_real, hu, real_inner_smul_right, hue, norm_smul, he, mul_one, Real.norm_eq_abs,
      sq_abs]
    ring
  change |c| * ‖k‖ ≤ ‖u - b • e‖
  apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
  rw [mul_pow, sq_abs, hnorm]
  calc
    c ^ 2 * ‖k‖ ^ 2 =
        (‖k‖ ^ 2 - a ^ 2 - b ^ 2 + 2 * a * b * c) -
          ((‖k‖ ^ 2 - a ^ 2) * (1 - c ^ 2) - (b - a * c) ^ 2) := by ring
    _ ≤ ‖k‖ ^ 2 - a ^ 2 - b ^ 2 + 2 * a * b * c :=
      sub_le_self _ (sub_nonneg.mpr hCauchy)

/-- The acceleration of a unit-speed curve in a sphere centered at zero has radial
inner product `-1` with the position vector. The velocity need only have unit length
at the point under consideration. -/
public theorem inner_acceleration_eq_neg_one_of_sphere_curve (γ : ℝ → E) {s r : ℝ} {a : E}
    (hSphere : ∀ᶠ t in 𝓝 s, ‖γ t‖ = r)
    (hDiff : ∀ᶠ t in 𝓝 s, DifferentiableAt ℝ γ t)
    (hAccel : HasDerivAt (deriv γ) a s)
    (hSpeed : ‖deriv γ s‖ = 1) :
    ⟪γ s, a⟫_ℝ = -1 := by
  have hTang : ∀ᶠ t in 𝓝 s, ⟪γ t, deriv γ t⟫_ℝ = 0 := by
    filter_upwards [hSphere.eventually_nhds, hDiff] with t ht hdt
    have hConst : HasDerivAt (fun x ↦ ‖γ x‖ ^ 2) 0 t :=
      (hasDerivAt_const t (r ^ 2)).congr_of_eventuallyEq
        (ht.mono fun _ hx ↦ congrArg (fun y : ℝ ↦ y ^ 2) hx)
    exact (mul_eq_zero.mp (hdt.hasDerivAt.norm_sq.unique hConst)).resolve_left two_ne_zero
  have hConst : HasDerivAt (fun t ↦ ⟪γ t, deriv γ t⟫_ℝ) 0 s :=
    (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hTang
  have h := (hDiff.self_of_nhds.hasDerivAt.inner ℝ hAccel).unique hConst
  rw [real_inner_self_eq_norm_sq, hSpeed, one_pow] at h
  linarith only [h]

/-- Sphere-slice curvature bound used in Ilmanen (1995), equation (13). For a unit-speed
curve on the sphere, `n` is the unit conormal in the surface at the point of tangency.
The normal part `a - ⟪a,n⟫ n` is the directional second fundamental form of that surface
when `n` and the curve tangent span its tangent plane. -/
public theorem sphere_curve_boundary_curvature_le (γ : ℝ → E) {s r : ℝ} {a : E} (n : E)
    (hr : 0 < r) (hn : ‖n‖ = 1)
    (hSphere : ∀ᶠ t in 𝓝 s, ‖γ t‖ = r)
    (hDiff : ∀ᶠ t in 𝓝 s, DifferentiableAt ℝ γ t)
    (hAccel : HasDerivAt (deriv γ) a s)
    (hSpeed : ‖deriv γ s‖ = 1) :
    |⟪r⁻¹ • γ s, n⟫_ℝ| * ‖a‖ ≤ ‖a - ⟪a, n⟫_ℝ • n‖ + r⁻¹ := by
  let e := r⁻¹ • γ s
  have he : ‖e‖ = 1 := by
    dsimp [e]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), hSphere.self_of_nhds,
      inv_mul_cancel₀ hr.ne']
  have hRad : ⟪a, e⟫_ℝ = -r⁻¹ := by
    dsimp [e]
    rw [real_inner_smul_right, real_inner_comm (γ s) a,
      inner_acceleration_eq_neg_one_of_sphere_curve γ hSphere hDiff hAccel hSpeed, mul_neg_one]
  change |⟪e, n⟫_ℝ| * ‖a‖ ≤ _
  calc
    _ ≤ ‖a - ⟪a, n⟫_ℝ • n - ⟪a, e⟫_ℝ • e‖ :=
      abs_inner_mul_norm_le_norm_sub_normal_components a n e hn he
    _ ≤ ‖a - ⟪a, n⟫_ℝ • n‖ + ‖⟪a, e⟫_ℝ • e‖ := norm_sub_le _ _
    _ = ‖a - ⟪a, n⟫_ℝ • n‖ + r⁻¹ := by
      rw [norm_smul, he, mul_one, hRad, norm_neg, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]

end LeanGeometry.Ilmanen1995
