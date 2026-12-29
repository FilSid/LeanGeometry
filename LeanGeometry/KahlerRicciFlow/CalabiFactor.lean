module

public import LeanGeometry.KahlerRicciFlow.CalabiKato
import all LeanGeometry.KahlerRicciFlow.KatoDirection
import Mathlib.Tactic.Ring

/-!
# Independence of the inverse-metric factor in Calabi dissipation

For the Kato estimate in Sherman–Weinkove §2, pair each column with
its rotation by the complex structure. The resulting real quadratic
contraction depends on the Gram matrix alone.
-/

public section
namespace KAWA
open Matrix Complex Set
open scoped Manifold ContDiff ComplexOrder Matrix.Norms.Elementwise

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "e[" i "]" => (Pi.single i 1 : V)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem rotated_pair (B : F →L[ℝ] F →L[ℝ] ℝ) (D : V →L[ℝ] F) (v : V) :
    B (D v) (D v) + B (D (I • v)) (D (I • v)) =
      ∑ i, ∑ j, ((v i * star (v j)).re * (B (D e[i]) (D e[j]) + B (D (I • e[i])) (D (I • e[j]))) +
        (v i * star (v j)).im * (B (D (I • e[i])) (D e[j]) - B (D e[i]) (D (I • e[j])))) := by
  have hv : ∑ i, v i • e[i] = v := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using (Pi.basisFun ℂ (Fin n)).sum_repr v
  have hs (c : ℂ) (u : V) : c • u = c.re • u + c.im • (I • u) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul c.im, smul_smul, ← add_smul, Complex.re_add_im]
  conv_lhs => rw [← hv]
  simp only [Finset.smul_sum, map_sum, _root_.sum_apply, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, smul_smul, hs (v i), hs (v j), hs (I * v i), hs (I * v j)]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    I_re, I_im, Complex.star_def, conj_re, conj_im, mul_re, mul_im]
  ring

private theorem rotated_sum (B : F →L[ℝ] F →L[ℝ] ℝ) (D : V →L[ℝ] F) (P : Mat) :
    (∑ a, (B (D (fun i ↦ P i a)) (D (fun i ↦ P i a)) +
      B (D (I • (fun i ↦ P i a))) (D (I • (fun i ↦ P i a))))) =
    ∑ i, ∑ j, (((P * Pᴴ) i j).re * (B (D e[i]) (D e[j]) + B (D (I • e[i])) (D (I • e[j]))) +
      ((P * Pᴴ) i j).im * (B (D (I • e[i])) (D e[j]) - B (D e[i]) (D (I • e[j])))) := by
  simp only [rotated_pair, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum, Complex.im_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b g : ↥(closedForms n X)}

/-- The Calabi dissipation uses only the inverse metric, independently
of the matrix factor used to represent it. -/
theorem calabiDissipation_eq_of_factor (hg : IsKahler g) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) {P Q : Mat}
    (hP : (metricMatrix g e z)⁻¹ = P * Pᴴ) (hQ : (metricMatrix g e z)⁻¹ = Q * Qᴴ) :
    calabiDissipation b g e z P = calabiDissipation b g e z Q := by
  let G := metricMatrix g e
  let D := fderiv ℝ (fun y ↦ pullThree (chernFrame G z y) (relativeMetricDerivative b g e y)) z
  let B := pairing (metricMatrix_posDef hg e hz)
  have he (v : V) : calabiDirectionSq b g e z v = B (D v) (D v) := rfl
  simp only [calabiDissipation, he, ← Finset.sum_div]
  apply congrArg (fun x : ℝ ↦ x / 2)
  refine (rotated_sum B D P).trans (Eq.trans ?_ (rotated_sum B D Q).symm)
  rw [← hP, ← hQ]

end KAWA
