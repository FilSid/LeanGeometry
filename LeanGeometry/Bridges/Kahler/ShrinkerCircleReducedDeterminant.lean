module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleRicci
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleReducedFormTransition
import TauCeti.Analysis.Normed.Module.Alternating.Bilinear

/-! # Change of reduced volume on circle quotient charts

The determinant picks up the squared modulus of the complex Jacobian.
For an element of the finite stabilizer this factor is one.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter Matrix MulAction
open scoped Manifold ContDiff Topology

/-- An identity of imaginary pairings determines the determinant change.
No nondegeneracy or positivity is required. -/
theorem det_eq_normSq_mul_of_im_pairing {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : Matrix ι ι ℂ} (L : (ι → ℂ) →L[ℂ] (ι → ℂ))
    (h : ∀ v r, (star v ⬝ᵥ (P *ᵥ r)).im = (star (L v) ⬝ᵥ (Q *ᵥ L r)).im) :
    P.det = (Complex.normSq L.toLinearMap.det : ℂ) * Q.det := by
  let J := LinearMap.toMatrix' L.toLinearMap
  have hJ (v) : J *ᵥ v = L v := LinearMap.toMatrix'_mulVec _ v
  have hp (v r) : star v ⬝ᵥ (P *ᵥ r) = star v ⬝ᵥ ((Jᴴ * Q * J) *ᵥ r) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (star v) Jᴴ, ← star_mulVec,
      hJ, hJ]
    refine Complex.ext ?_ (h v r)
    simpa only [map_smul, mulVec_smul, dotProduct_smul, smul_eq_mul, Complex.I_mul_im]
      using h v (Complex.I • r)
  have he : P = Jᴴ * Q * J := by
    refine Matrix.ext fun i j ↦ ?_
    have hij := hp (Pi.single i 1) (Pi.single j 1)
    rw [Pi.star_single, star_one, single_dotProduct, one_mul, mulVec_single_one,
      single_dotProduct, one_mul, mulVec_single_one] at hij
    exact hij
  rw [he, det_mul, det_mul, det_conjTranspose, Complex.star_def, mul_right_comm,
    ← Complex.normSq_eq_conj_mul_self, LinearMap.det_toMatrix']

namespace IsPositiveForm.CircleQuotientChart

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 1) → ℂ) ω X] {w : ↥(closedForms (m + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')

local notation "V" => (Fin m → ℂ)

private theorem det_reducedMatrix_of_pullback {z v : V} (hz : z ∈ C.U) (hv : v ∈ D.U)
    (L : V →L[ℂ] V)
    (he : C.reducedForm t z = (D.reducedForm t v).compContinuousLinearMap (L.restrictScalars ℝ)) :
    (C.reducedMatrix z).det =
      (Complex.normSq L.toLinearMap.det : ℂ) * (D.reducedMatrix v).det := by
  apply det_eq_normSq_mul_of_im_pairing L
  intro a b
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 from two_ne_zero)
  rw [← C.reducedForm_apply hz, ← D.reducedForm_apply hv, he,
    ContinuousAlternatingMap.compContinuousLinearMap_apply_vecCons_two]
  rfl

variable [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 1) → ℂ) 𝓘(ℂ, Fin (m + 1) → ℂ) ω
      fun b : X ↦ g • b)
    (hp : ∀ (g : Circle) (q : Chart (m + 1) X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])

include hh hp

/-- The reduced determinant transforms by the squared modulus of the
holomorphic Jacobian throughout a neighborhood of the overlap point. -/
theorem eventually_det_reducedMatrix_transition {z v : V} {g : Circle}
    (hz : z ∈ C.U) (hv : v ∈ D.U) (hg : g • C.σ z = D.σ v)
    {A : V → V} {B : V → ℂ} (ha : ContDiffAt ℂ ω A z) (hb : ContDiffAt ℂ ω B z)
    (htr : ∀ᶠ p in 𝓝 (C.y (t, z) • Complex.I, z),
      D.box.symm (g • C.F p) = (p.1 + B p.2, A p.2)) :
    ∀ᶠ a in 𝓝 z, (C.reducedMatrix a).det =
      (Complex.normSq (fderiv ℂ A a).toLinearMap.det : ℂ) * (D.reducedMatrix (A a)).det := by
  filter_upwards [C.level_of_transition D hz hv hg htr, ha.eventually (by simp),
    C.eventually_reducedForm_transition D hh hp hz hv hg ha hb htr] with a h ha' he
  rw [(ha'.differentiableAt (by simp)).fderiv_restrictScalars ℝ] at he
  exact C.det_reducedMatrix_of_pullback D h.1 h.2.1 _ he

/-- The reduced determinant is invariant under the full chart stabilizer. -/
theorem det_reducedMatrix_invariant {z : V} (hz : z ∈ C.U) (g : stabilizer Circle x.val) :
    (C.reducedMatrix (C.ρ g z)).det = (C.reducedMatrix z).det := by
  let : SMul (stabilizer Circle x.val) (Fin (m + 1 - 1) → ℂ) := (linearSliceAction C.ρ).toSMul
  have ha : C.ρ g z ∈ C.U := C.U.smul_mem' g hz
  have := C.finite
  let R := ContRepresentation.toRepresentation ℂ (stabilizer Circle x.val) V C.ρ
  have hpow : (R g).det ^ Nat.card (stabilizer Circle x.val) = 1 := by
    rw [← map_pow, ← map_pow, pow_card_eq_one', map_one, map_one]
  have hnorm : ‖(C.ρ g).toLinearMap.det‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one hpow Nat.card_pos.ne'
  rw [C.det_reducedMatrix_of_pullback C hz ha (C.ρ g) (C.reducedForm_invariant hh hp hz g),
    Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one, one_mul]

end IsPositiveForm.CircleQuotientChart
end LeanGeometry.Kahler
