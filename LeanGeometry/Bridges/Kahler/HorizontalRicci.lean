module

public import LeanGeometry.Bridges.Kahler.GlobalMonotonicity
public import LeanGeometry.Geometry.Kahler.PrimitiveMatrix
import LeanGeometry.Geometry.Kahler.RescaledPotential
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Vanishing of Ricci in directions preserving the metric

A decreasing line pairing whose limit attains its initial value is
constant on the forward ray. Its time derivative on that ray, including
the right derivative at zero, forces the pulled back Ricci form to vanish.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open Filter KAWA Matrix Real Set
open scoped Manifold ContDiff ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
    (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hd : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let P := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (P t) z ∧ ContDiffAt ℝ 2 (Function.uncurry P) (t,z))
local notation "V" => (Fin n → ℂ)

include hR hγ hd

/-- Equality of the limiting and initial metric in one direction forces
constant rescaled length and vanishing Ricci on that entire forward ray. -/
theorem pullback_ricci_eq_zero_of_limit_eq (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (v : V) (heq : (star v ⬝ᵥ (limUnder atTop (rescaledMetricMatrix w Φ a e z) *ᵥ v)).re =
      (star v ⬝ᵥ (metricMatrix w e z *ᵥ v)).re) (t : ℝ) (ht : 0 ≤ t) :
    exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (Complex.I • v) =
      w.val e z ![v, Complex.I • v] ∧
    pullbackPairing hs.positive.ricci (Φ t) e z v (Complex.I • v) = 0 := by
  have hm := hs.antitone_rescaled_pullbackPairing hR Φ hγ hd e hz
  let H (s : ℝ) := exp (-2 * a * s) * pullbackPairing w (Φ s) e z v (Complex.I • v)
  have h0 : H 0 = w.val e z ![v, Complex.I • v] := by
    simp only [H, mul_zero, exp_zero, one_mul, pullbackPairing_zero w Φ e hz]
  have hinf : (⨅ s, H s) = H 0 := by
    have he := (tendsto_rescaledMetricMatrix w Φ a e hz
      (fun u ↦ ⟨(hm u).1, fun s ↦ ((hm u).2 s).1⟩)).2.2.2.2.2 v
    rw [h0, metricMatrix_eval w e hz, mulVec_smul, dotProduct_smul, smul_eq_mul,
      Complex.I_mul_im, ← heq]
    exact he
  have hb : BddBelow (range H) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact ((hm v).2 s).1
  have hc (s : ℝ) (hmem : s ∈ Ici (0 : ℝ)) : H s = H 0 :=
    le_antisymm ((hm v).1 hmem) (hinf.ge.trans (ciInf_le hb s))
  have hz' : HasDerivWithinAt H 0 (Ici 0) t :=
    (hasDerivWithinAt_const _ _ (H 0)).congr_of_mem hc ht
  have he := (uniqueDiffOn_Ici 0 t ht).eq_deriv _ ((hm v).2 t).2.hasDerivWithinAt hz'
  refine ⟨(hc t ht).trans h0, ?_⟩
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (neg_ne_zero.mpr two_ne_zero)
    (exp_pos _).ne')

/-- In a direction preserving the metric in the limit, the Ricci form
vanishes at the original point. -/
theorem ricci_eq_zero_of_limit_eq (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (v : V)
    (heq : (star v ⬝ᵥ (limUnder atTop (rescaledMetricMatrix w Φ a e z) *ᵥ v)).re =
      (star v ⬝ᵥ (metricMatrix w e z *ᵥ v)).re) :
    hs.positive.ricci.val e z ![v, Complex.I • v] = 0 := by
  rw [← pullbackPairing_zero hs.positive.ricci Φ e hz]
  exact (hs.pullback_ricci_eq_zero_of_limit_eq hR Φ hγ hd e hz v heq 0 le_rfl).2

/-- Nonnegativity upgrades vanishing of the line pairing to membership in
the kernel of the Hermitian Ricci matrix. -/
theorem ricci_mulVec_eq_zero_of_limit_eq (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (v : V) (heq : (star v ⬝ᵥ (limUnder atTop (rescaledMetricMatrix w Φ a e z) *ᵥ v)).re =
      (star v ⬝ᵥ (metricMatrix w e z *ᵥ v)).re) :
    metricMatrix hs.positive.ricci e z *ᵥ v = 0 := by
  have hH := metricMatrix_isHermitian hs.positive.ricci e hz
  have hB : (metricMatrix hs.positive.ricci e z).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun u ↦ ?_
    have h := hR e z hz u
    rw [metricMatrix_eval _ e hz, mulVec_smul, dotProduct_smul, smul_eq_mul, Complex.I_mul_im] at h
    exact Complex.nonneg_iff.mpr ⟨(mul_nonneg_iff_of_pos_left zero_lt_two).mp h,
      (Complex.conj_eq_iff_im.mp (star_hermitian_pairing hH u u)).symm⟩
  apply hB.dotProduct_mulVec_zero_iff.mp
  have h := hs.ricci_eq_zero_of_limit_eq hR Φ hγ hd e hz v heq
  rw [metricMatrix_eval _ e hz, mulVec_smul, dotProduct_smul, smul_eq_mul, Complex.I_mul_im] at h
  exact Complex.ext ((mul_eq_zero.mp h).resolve_left two_ne_zero)
    (Complex.conj_eq_iff_im.mp (star_hermitian_pairing hH v v))

/-- Ricci annihilates the preserved direction when paired with an
arbitrary tangent vector. -/
theorem ricci_mixed_eq_zero_of_limit_eq (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (v : V) (heq : (star v ⬝ᵥ (limUnder atTop (rescaledMetricMatrix w Φ a e z) *ᵥ v)).re =
      (star v ⬝ᵥ (metricMatrix w e z *ᵥ v)).re) (u : V) :
    hs.positive.ricci.val e z ![v, u] = 0 := by
  rw [metricMatrix_eval _ e hz,
    ← star_hermitian_pairing (metricMatrix_isHermitian _ e hz) u v,
    hs.ricci_mulVec_eq_zero_of_limit_eq hR Φ hγ hd e hz v heq,
    dotProduct_zero, star_zero, Complex.zero_im, mul_zero]

end LeanGeometry.Kahler.IsKahlerRicciShrinker
