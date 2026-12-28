module

public import LeanGeometry.Geometry.Kahler.RicciInvariant
import LeanGeometry.Geometry.Kahler.RicciEndomorphism
import LeanGeometry.Geometry.Kahler.RicciMoments
import LeanGeometry.Geometry.Kahler.RicciTracePowers
import LeanGeometry.Geometry.Kahler.VolumeVariation
import LeanGeometry.Geometry.Kahler.GradientCartan

/-!
# Ricci nonnegativity at constant scalar curvature

An infinitesimal proof of the sign step in Xu–Zhang Corollary 1.4.
The trace of the Ricci endomorphism is constant. Successive directional
derivatives give the second, third and fourth trace moments. Positivity of
the Hermitian metric then forces P² = aP and nonnegative Ricci curvature.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open KAWA Matrix Complex Filter
open scoped Manifold ContDiff Topology ComplexOrder Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
  {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a s : ℝ}

local notation "V" => (Fin n → ℂ)

private theorem ricci_derivative (hs : IsKahlerRicciShrinker w f a)
    (hc : ∀ x, hs.positive.scalar x = s) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    let U := hs.positive.chartGradient f e
    let J := LinearMap.toMatrix' (fderiv ℂ U z).toLinearMap
    let P := fun y ↦ (metricMatrix w e y)⁻¹ * metricMatrix hs.positive.ricci e y
    DifferentiableAt ℝ P z ∧
      fderiv ℝ P z (U z) = J * P z - P z * J + (2 : ℝ) • (P z ^ 2 - a • P z) := by
  intro U J P
  let b := hs.positive.ricci
  have hU : DifferentiableAt ℂ U z := (hs.holomorphic e z hz).differentiableAt (by simp)
  apply hs.positive.ricciEndomorphism_variation b e hz (U z) J a
  · have he := congrArg (fun c : ↥(closedForms n X) ↦ metricMatrix c e z) hs.equation
    rw [metricMatrix_add, metricMatrix_smul] at he
    rw [← metricMatrix_variation w e hz hU _ (hs.positive.gradient_cartan f e hz),
      metricMatrix_smul, eq_sub_of_add_eq' he]
  · rw [← metricMatrix_variation b e hz hU 0 (hs.ricci_cartan hc e hz), ← zero_smul ℝ b,
      metricMatrix_smul, zero_smul]

/-- The complex Ricci endomorphism divided by the soliton scale is a
projection, including at critical points of the potential. -/
theorem ricci_projection_of_constant_scalar (hs : IsKahlerRicciShrinker w f a)
    (hc : ∀ x, hs.positive.scalar x = s) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    let R := metricMatrix hs.positive.ricci e z
    let P := (metricMatrix w e z)⁻¹ * R
    P ^ 2 = (a : ℂ) • P ∧ R.PosSemidef := by
  let P := fun y ↦ (metricMatrix w e y)⁻¹ * metricMatrix hs.positive.ricci e y
  have h1 (y : V) (hy : y ∈ e.val.target) : (P y ^ 1).trace = (s : ℂ) := by
    rw [pow_one, ← hc (e.val.symm y), hs.positive.scalar_apply e hy]
    refine Complex.ext (Complex.ofReal_re _).symm ?_
    rw [Complex.ofReal_im, ← Complex.conj_eq_iff_im, ← Complex.star_def,
      ← trace_conjTranspose, conjTranspose_mul, (metricMatrix_isHermitian _ e hy).eq,
      (hs.positive.posDef e hy).inv.isHermitian.eq, trace_mul_comm]
  have step (k : ℕ) (hk : 0 < k) (c : ℂ) (h : ∀ y ∈ e.val.target, (P y ^ k).trace = c)
      (y : V) (hy : y ∈ e.val.target) :
      (P y ^ (k + 1)).trace = (a : ℂ) * (P y ^ k).trace := by
    obtain ⟨hd,he⟩ := hs.ricci_derivative hc e hy
    exact trace_succ_of_constant_trace_power hd he hk
      ((e.val.open_target.eventually_mem hy).mono h)
  have h2 (y : V) (hy : y ∈ e.val.target) : (P y ^ 2).trace = (a : ℂ) * s :=
    (step 1 one_pos s h1 y hy).trans (congrArg ((a : ℂ) * ·) (h1 y hy))
  have h3 (y : V) (hy : y ∈ e.val.target) : (P y ^ 3).trace = (a : ℂ) * (a * s : ℂ) :=
    (step 2 (by decide) _ h2 y hy).trans (congrArg ((a : ℂ) * ·) (h2 y hy))
  exact posSemidef_of_trace_moments (hs.positive.posDef e hz)
    (metricMatrix_isHermitian _ e hz) hs.scale_pos
    (step 2 (by decide) _ h2 z hz) (step 3 (by decide) _ h3 z hz)

/-- The Ricci sign required to invoke Theorem 1.2 follows from constant
scalar curvature alone, with no supplied Hamilton identity or flow. -/
theorem ricci_nonneg_of_constant_scalar (hs : IsKahlerRicciShrinker w f a)
    (hc : ∀ x, hs.positive.scalar x = s) (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (v : V) : 0 ≤ hs.positive.ricci.val e z ![v,I • v] := by
  have h := (hs.ricci_projection_of_constant_scalar hc e hz).2
  rw [metricMatrix_eval _ e hz, mulVec_smul, dotProduct_smul, smul_eq_mul, I_mul_im]
  exact mul_nonneg zero_le_two (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg v)).1

end LeanGeometry.Kahler.IsKahlerRicciShrinker
