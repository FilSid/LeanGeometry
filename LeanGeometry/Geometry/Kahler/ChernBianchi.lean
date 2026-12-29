module

public import LeanGeometry.Geometry.Kahler.ChernCurvature
import all LeanGeometry.Geometry.Kahler.TraceDerivatives
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The second Bianchi identity for the Chern connection

For the local estimate in Tosatti, Theorem 3.11, the contraction in
Phong–Sesum–Sturm (2.43)–(2.52) needs a derivative exchange before
taking the trace. We use the holomorphic connection matrix Γ = G⁻¹ ∂G
and the sign R = −∂̄Γ of the lecture. The two lower holomorphic Christoffel
terms cancel by symmetry, leaving the commutator with the endomorphism.
-/

public section
namespace KAWA
open Matrix Complex Filter
open scoped Matrix.Norms.Elementwise ContDiff Manifold Topology

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

private theorem second_holomorphic_comm {F : V → Mat} {z : V}
    (hF : ContDiffAt ℝ 2 F z) (u v : V) :
    wirtinger (fun y ↦ wirtinger F y v) z u =
      wirtinger (fun y ↦ wirtinger F y u) z v := by
  have hs := hF.isSymmSndFDerivAt (by simp)
  rw [wirtinger, fderiv_wirtinger_apply hF, fderiv_wirtinger_apply hF]
  conv_rhs =>
    rw [wirtinger, fderiv_wirtinger_apply hF, fderiv_wirtinger_apply hF,
      hs.eq v u, hs.eq v (I • u), hs.eq (I • v) u, hs.eq (I • v) (I • u)]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

private theorem mixed_holomorphic_comm {F : V → Mat} {z : V}
    (hF : ContDiffAt ℝ 2 F z) (u v : V) :
    wirtingerBar (fun y ↦ wirtinger F y v) z u =
      wirtinger (fun y ↦ wirtingerBar F y u) z v := by
  have hs := hF.isSymmSndFDerivAt (by simp)
  rw [wirtingerBar, fderiv_wirtinger_apply hF, fderiv_wirtinger_apply hF,
    wirtinger, fderiv_wirtingerBar_apply hF, fderiv_wirtingerBar_apply hF,
    hs.eq v u, hs.eq v (I • u), hs.eq (I • v) u, hs.eq (I • v) (I • u)]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  ring

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {g : ↥(closedForms n X)} {z : Fin n → ℂ}

/-- The Chern connection matrix is smooth throughout the chart target. -/
theorem chernSymbol_smooth (hg : IsKahler g) (e : Chart n X)
    (hz : z ∈ e.val.target) (k : Fin n) :
    ContDiffAt ℝ ∞ (fun y ↦ chernSymbol g e y k) z := by
  let v : V := Pi.single k 1
  have hd := (metricMatrix_smooth g e hz).fderiv_right (m := ∞) (by simp)
  have hw : ContDiffAt ℝ ∞ (fun y ↦ wirtinger (metricMatrix g e) y v) z :=
    ((hd.clm_apply (contDiffAt_const (c := v))).sub
      ((hd.clm_apply (contDiffAt_const (c := I • v))).const_smul I)).const_smul (2 : ℂ)⁻¹
  refine contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ ?_
  simp only [chernSymbol, Matrix.mul_apply]
  exact ContDiffAt.sum fun r _ ↦ (metricMatrix_inv_smooth hg e hz i r).mul
    (contDiffAt_pi.mp (contDiffAt_pi.mp hw r) j)

/-- Smoothness of the endomorphism curvature for a fixed pair of directions. -/
theorem chernCurvature_smooth (hg : IsKahler g) (e : Chart n X)
    (hz : z ∈ e.val.target) (k l : Fin n) :
    ContDiffAt ℝ ∞ (fun y ↦ chernCurvature g e y k l) z := by
  let v : V := Pi.single l 1
  have hd := (chernSymbol_smooth hg e hz k).fderiv_right (m := ∞) (by simp)
  exact (((hd.clm_apply (contDiffAt_const (c := v))).add
    ((hd.clm_apply (contDiffAt_const (c := I • v))).const_smul I)).const_smul (2 : ℂ)⁻¹).neg

/-- Differentiability used when differentiating the curvature contraction. -/
theorem chernCurvature_differentiableAt (hg : IsKahler g) (e : Chart n X)
    (hz : z ∈ e.val.target) (k l : Fin n) :
    DifferentiableAt ℝ (fun y ↦ chernCurvature g e y k l) z :=
  (chernCurvature_smooth hg e hz k l).differentiableAt (by simp)

private theorem chernSymbol_derivative (hg : IsKahler g) (e : Chart n X)
    (hz : z ∈ e.val.target) (a k : Fin n) :
    wirtinger (fun y ↦ chernSymbol g e y k) z (Pi.single a 1) +
      chernSymbol g e z a * chernSymbol g e z k =
    (metricMatrix g e z)⁻¹ *
      wirtinger (fun y ↦ wirtinger (metricMatrix g e) y (Pi.single k 1)) z (Pi.single a 1) := by
  have hd := differentiableAt_wirtinger ((metricMatrix_smooth g e hz).of_le (by simp))
    (Pi.single k 1)
  unfold chernSymbol
  rw [wirtinger_matrix_mul (metricMatrix_inv_differentiableAt hg e hz) hd,
    metricMatrix_inv_wirtinger hg e hz, Matrix.neg_mul, Matrix.mul_assoc]
  rw [chernSymbol]
  abel

private theorem chernSymbol_maurer_cartan (hg : IsKahler g) (e : Chart n X)
    (hz : z ∈ e.val.target) (a k : Fin n) :
    wirtinger (fun y ↦ chernSymbol g e y k) z (Pi.single a 1) -
      wirtinger (fun y ↦ chernSymbol g e y a) z (Pi.single k 1) =
    chernSymbol g e z k * chernSymbol g e z a - chernSymbol g e z a * chernSymbol g e z k := by
  have h := chernSymbol_derivative hg e hz a k
  rw [second_holomorphic_comm ((metricMatrix_smooth g e hz).of_le (by simp)),
    ← chernSymbol_derivative hg e hz k a] at h
  exact sub_eq_sub_iff_add_eq_add.mpr (h.trans (add_comm _ _))

private theorem chernCurvature_wirtinger (hg : IsKahler g) (e : Chart n X)
    (hz : z ∈ e.val.target) (a k l : Fin n) :
    wirtinger (fun y ↦ chernCurvature g e y k l) z (Pi.single a 1) =
      -wirtingerBar (fun y ↦
        wirtinger (fun x ↦ chernSymbol g e x k) y (Pi.single a 1)) z (Pi.single l 1) := by
  rw [mixed_holomorphic_comm ((chernSymbol_smooth hg e hz k).of_le (by simp))]
  unfold chernCurvature wirtinger
  erw [fderiv_fun_neg]
  simp only [_root_.neg_apply, smul_neg]
  rw [neg_sub_neg, ← neg_sub, smul_neg]

/-- Holomorphic second Bianchi identity in the coordinate frame. The
commutator terms act on the endomorphism indices of the curvature. -/
theorem chernCurvature_bianchi (hg : IsKahler g) (e : Chart n X)
    (hz : z ∈ e.val.target) (a k l : Fin n) :
    wirtinger (fun y ↦ chernCurvature g e y k l) z (Pi.single a 1) +
      chernSymbol g e z a * chernCurvature g e z k l -
      chernCurvature g e z k l * chernSymbol g e z a =
    wirtinger (fun y ↦ chernCurvature g e y a l) z (Pi.single k 1) +
      chernSymbol g e z k * chernCurvature g e z a l -
      chernCurvature g e z a l * chernSymbol g e z k := by
  have he : (fun y ↦ wirtinger (fun x ↦ chernSymbol g e x k) y (Pi.single a 1) -
      wirtinger (fun x ↦ chernSymbol g e x a) y (Pi.single k 1)) =ᶠ[𝓝 z]
      fun y ↦ chernSymbol g e y k * chernSymbol g e y a - chernSymbol g e y a * chernSymbol g e y k :=
    (e.val.open_target.eventually_mem hz).mono fun _ hy ↦ chernSymbol_maurer_cartan hg e hy a k
  have hd (i : Fin n) := chernSymbol_differentiableAt hg e hz i
  have hw (i j : Fin n) :=
    differentiableAt_wirtinger ((chernSymbol_smooth hg e hz i).of_le (by simp)) (Pi.single j 1)
  have h := wirtingerBar_congr he (Pi.single l 1)
  rw [wirtingerBar_matrix_sub (hw k a) (hw a k),
    wirtingerBar_matrix_sub (differentiableAt_matrix_mul (hd k) (hd a))
      (differentiableAt_matrix_mul (hd a) (hd k)),
    wirtingerBar_matrix_mul (hd k) (hd a), wirtingerBar_matrix_mul (hd a) (hd k)] at h
  rw [chernCurvature_wirtinger hg e hz a k l, chernCurvature_wirtinger hg e hz k a l]
  simp only [chernCurvature, Matrix.mul_neg, Matrix.neg_mul]
  rw [← sub_eq_zero] at h ⊢
  rw [← neg_zero, ← h]
  abel

end KAWA
