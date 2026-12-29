module

public import LeanGeometry.Geometry.Kahler.ChernDerivative
public import LeanGeometry.Geometry.Kahler.ChernBianchi
public import LeanGeometry.Geometry.Kahler.TraceContraction
import all LeanGeometry.Geometry.Kahler.TraceDerivatives
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Contracting the Kähler second Bianchi identity

With antiholomorphic rows, differentiating the inverse weight Q gives
−Γ Q. This accounts for the covariant correction on the holomorphic
direction of the curvature. The endomorphism factors retain their order.
See Tosatti v5 p. 64 and Phong–Sesum–Sturm v2 between (2.43) and (2.44).
-/

public section
namespace KAWA
open Matrix Complex Filter Set
open scoped Topology ContDiff Manifold ComplexOrder Matrix.Norms.Elementwise
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 750000
variable {n : ℕ} {z : Fin n → ℂ}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Field" => (V → Fin n → Fin n → Mat)

private theorem sum_wirt {g : Fin n → V → Mat}
    (hg : ∀ i, DifferentiableAt ℝ (g i) z) (v : V) :
    wirtinger (fun y ↦ ∑ i, g i y) z v = ∑ i, wirtinger (g i) z v := by
  unfold wirtinger
  erw [fderiv_fun_sum (fun i _ ↦ hg i)]
  simp only [_root_.sum_apply, Finset.smul_sum, ← Finset.sum_sub_distrib]

private theorem smul_wirt {c : V → ℂ} {F : V → Mat}
    (hc : DifferentiableAt ℝ c z) (hf : DifferentiableAt ℝ F z) (v : V) :
    wirtinger (fun y ↦ c y • F y) z v =
      c z • wirtinger F z v + wirtinger c z v • F z := by
  unfold wirtinger
  erw [fderiv_fun_smul hc hf]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
  ring

private theorem trace_wirt (Q : V → Mat) (R : Field) (hQ : DifferentiableAt ℝ Q z)
    (hR : ∀ a l, DifferentiableAt ℝ (fun y ↦ R y a l) z) (v : V) :
    wirtinger (fun y ↦ ∑ a, ∑ l, Q y a l • R y a l) z v =
      (∑ a, ∑ l, Q z a l • wirtinger (fun y ↦ R y a l) z v) +
      ∑ a, ∑ l, wirtinger Q z v a l • R z a l := by
  let U := fun a l y ↦ Q y a l • R y a l
  have hU (a l : Fin n) : DifferentiableAt ℝ (U a l) z :=
    (differentiableAt_matrix_entry hQ a l).fun_smul (hR a l)
  have hS (a : Fin n) : DifferentiableAt ℝ (fun y ↦ ∑ l, U a l y) z :=
    DifferentiableAt.fun_sum fun l _ ↦ hU a l
  rw [sum_wirt hS, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [sum_wirt (hU a), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← wirtinger_apply hQ]
  exact smul_wirt (differentiableAt_matrix_entry hQ a l) (hR a l) v

private theorem weight_sum (Q Γ : Mat) (R : Fin n → Fin n → Mat) :
    (∑ a, ∑ l, (-(Γ * Q)) a l • R a l) =
      -(∑ a, ∑ l, Q a l • ∑ i, Γ i a • R i l) := by
  simp only [Matrix.neg_apply, neg_smul, Finset.sum_neg_distrib, Matrix.mul_apply,
    Finset.sum_smul, Finset.smul_sum, smul_smul, mul_comm (Q _ _)]
  congr 1
  rw [Finset.sum_comm, Finset.sum_comm (f := fun a l ↦ ∑ i, (Γ i a * Q a l) • R i l)]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] {g : ↥(closedForms n X)}

private theorem ricci_up (hg : IsKahler g) (e : Chart n X) (hz : z ∈ e.val.target) :
    (∑ a, ∑ l, (metricMatrix g e z)⁻¹ a l • chernCurvature g e z a l) =
      (metricMatrix g e z)⁻¹ * metricMatrix (ricciForm g hg) e z := by
  have hu := isUnit_iff_ne_zero.mpr (metricMatrix_posDef hg e hz).det_pos.ne'
  rw [← ricciForm_matrix_contracted hg e hz]
  simp only [loweredCurvature, Matrix.mul_sum, Matrix.mul_smul,
    Matrix.nonsing_inv_mul_cancel_left _ _ hu]

private theorem covariant_trace (hg : IsKahler g) (e : Chart n X)
    (hz : z ∈ e.val.target) (R : Field)
    (hR : ∀ a l, DifferentiableAt ℝ (fun y ↦ R y a l) z) (k : Fin n) :
    let Q := fun y ↦ (metricMatrix g e y)⁻¹
    let Γ := chernSymbol g e z
    let T := fun y ↦ ∑ a, ∑ l, Q y a l • R y a l
    (∑ a, ∑ l, Q z a l • chernCovDerivative Γ R z k a l) =
      wirtinger T z (Pi.single k 1) + Γ k * T z - T z * Γ k := by
  intro Q Γ T
  have hQ : DifferentiableAt ℝ Q z := metricMatrix_inv_differentiableAt hg e hz
  have hd : wirtinger Q z (Pi.single k 1) = -(Γ k * Q z) :=
    metricMatrix_inv_wirtinger hg e hz k
  unfold T
  rw [trace_wirt Q R hQ hR,hd,weight_sum]
  simp only [chernCovDerivative, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_sub, smul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

private theorem covariant_ricci (hg : IsKahler g) (e : Chart n X)
    (hz : z ∈ e.val.target) (k : Fin n) :
    let Q := fun y ↦ (metricMatrix g e y)⁻¹
    let Γ := chernSymbol g e z
    let T := fun y ↦ ∑ a, ∑ l, Q y a l • chernCurvature g e y a l
    let B := metricMatrix (ricciForm g hg) e
    wirtinger T z (Pi.single k 1) + Γ k * T z - T z * Γ k =
      Q z * (wirtinger B z (Pi.single k 1) - B z * Γ k) := by
  intro Q Γ T B
  have he : T =ᶠ[𝓝 z] fun y ↦ Q y * B y :=
    (e.val.open_target.eventually_mem hz).mono fun _ hy ↦ ricci_up hg e hy
  have hQ : DifferentiableAt ℝ Q z := metricMatrix_inv_differentiableAt hg e hz
  have hB : DifferentiableAt ℝ B z := (metricMatrix_smooth _ e hz).differentiableAt (by simp)
  have hd : wirtinger Q z (Pi.single k 1) = -(Γ k * Q z) :=
    metricMatrix_inv_wirtinger hg e hz k
  have hw : wirtinger T z (Pi.single k 1) =
      wirtinger (fun y ↦ Q y * B y) z (Pi.single k 1) := by
    unfold wirtinger
    erw [he.fderiv_eq (𝕜 := ℝ)]
    rfl
  rw [hw, wirtinger_matrix_mul hQ hB, hd, he.eq_of_nhds, Matrix.neg_mul, Matrix.mul_sub,
    Matrix.mul_assoc, Matrix.mul_assoc]
  abel

/-- Symmetry includes the connection correction on the curvature direction. -/
theorem chernCovDerivative_symm (hg : IsKahler g) (e : Chart n X)
    (hz : z ∈ e.val.target) (a k l : Fin n) :
    chernCovDerivative (chernSymbol g e z) (chernCurvature g e) z a k l =
    chernCovDerivative (chernSymbol g e z) (chernCurvature g e) z k a l := by
  unfold chernCovDerivative
  rw [chernCurvature_bianchi hg e hz a k l]
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [chernSymbol_symm hg e hz a k i]

/-- Contract the second Bianchi identity with the inverse Kähler metric.
The result is the covariant derivative of Ricci with its output raised. -/
theorem contracted_chern_bianchi (hg : IsKahler g) (e : Chart n X)
    (hz : z ∈ e.val.target) (k : Fin n) :
    let Q := (metricMatrix g e z)⁻¹
    let B := metricMatrix (ricciForm g hg) e
    (∑ a, ∑ l, Q a l • chernCovDerivative (chernSymbol g e z)
      (chernCurvature g e) z a k l) =
      Q * (wirtinger B z (Pi.single k 1) - B z * chernSymbol g e z k) := by
  intro Q B
  refine Eq.trans ?_ ((covariant_trace hg e hz (chernCurvature g e)
    (chernCurvature_differentiableAt hg e hz) k).trans (covariant_ricci hg e hz k))
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  exact congrArg (Q a l • ·) (chernCovDerivative_symm hg e hz a k l)

end
end KAWA
