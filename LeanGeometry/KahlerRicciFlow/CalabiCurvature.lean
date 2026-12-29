module

public import LeanGeometry.KahlerRicciFlow.CalabiConnection
import all LeanGeometry.KahlerRicciFlow.CalabiConnection
import all LeanGeometry.Geometry.Kahler.CurvatureChange
import Mathlib.Tactic.Abel

/-!
# The antiholomorphic derivative of the connection difference

The moving frame is holomorphic. At its center the antiholomorphic
derivative in the dissipation is the background curvature minus the
evolving curvature, with the same output index for the two tensors.
-/

public section
namespace KAWA
open Matrix Complex Set Filter
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {g b : ↥(closedForms n X)} {z : Fin n → ℂ}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- Holomorphicity as a function of the moving point. -/
theorem differentiable_chernFrame (G : V → Mat) (z : V) :
    Differentiable ℂ (chernFrame G z) := by
  let L : V →L[ℂ] Mat := LinearMap.toContinuousLinearMap {
    toFun := fun v ↦ (G z)⁻¹ * wirtinger G z v
    map_add' := by
      intro x y
      simp only [wirtinger, smul_add, map_add, add_sub_add_comm, Matrix.mul_add]
    map_smul' := by
      intro c v
      rw [wirtinger_linear G z v c, Matrix.mul_smul]
      rfl }
  exact (differentiable_const (1 : Mat)).sub (L.differentiable.comp (differentiable_id.sub_const z))

private theorem bar_diff {f h : V → Mat} (hf : DifferentiableAt ℝ f z)
    (hh : DifferentiableAt ℝ h z) (v : V) :
    wirtingerBar (fun y ↦ f y - h y) z v = wirtingerBar f z v - wirtingerBar h z v := by
  unfold wirtingerBar
  erw [fderiv_fun_sub hf hh]
  simp only [_root_.sub_apply, smul_sub, smul_add]
  abel

private theorem bar_change (hb : IsKahler b) (hg : IsKahler g)
    (e : Chart n X) (hz : z ∈ e.val.target) (k : Fin n) (v : V) :
    wirtingerBar (fun y ↦ connectionDifferenceFrame b g e z y k) z v =
      wirtingerBar (fun y ↦ chernSymbol g e y k - chernSymbol b e y k) z v := by
  let J := chernFrame (metricMatrix g e) z
  have hj : J z = 1 := chernFrame_center _ _
  have hd : DifferentiableAt ℂ J z := differentiable_chernFrame _ _ _
  have he (i : Fin n) : DifferentiableAt ℂ (fun y ↦ J y i k) z :=
    (Matrix.entryLinearMap ℂ ℂ i k).toContinuousLinearMap.differentiableAt.comp z hd
  let D := fun (i : Fin n) (y : V) ↦ chernSymbol g e y i - chernSymbol b e y i
  let A := fun (i : Fin n) (y : V) ↦ J y i k • D i y
  have hD (i : Fin n) : DifferentiableAt ℝ (D i) z :=
    (chernSymbol_differentiableAt hg e hz i).sub (chernSymbol_differentiableAt hb e hz i)
  have hA (i : Fin n) : DifferentiableAt ℝ (A i) z :=
    ((he i).restrictScalars ℝ).fun_smul (hD i)
  have hs : DifferentiableAt ℝ (fun y ↦ ∑ i, A i y) z :=
    DifferentiableAt.fun_sum fun i _ ↦ hA i
  have heq : (fun y ↦ J y * connectionDifferenceFrame b g e z y k) =ᶠ[𝓝 z]
      fun y ↦ (∑ i, A i y) * J y := by
    have hdet : ContinuousAt (fun y ↦ (J y).det) z :=
      (continuous_id (X := Mat)).matrix_det.continuousAt.comp hd.continuousAt
    filter_upwards [hdet.eventually_ne (show (J z).det ≠ 0 by rw [hj,det_one]; exact one_ne_zero)]
      with y hy
    change J y * ((J y)⁻¹ * (∑ i, A i y) * J y) = _
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hy)]
  have h := wirtingerBar_congr heq v
  erw [wirtingerBar_matrix_mul (hd.restrictScalars ℝ) (diff_connection hb hg e hz k),
    wirtingerBar_matrix_mul hs (hd.restrictScalars ℝ), wirtingerBar_sum hA,
    wirtingerBar_hol hd, Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero, hj,
    Matrix.one_mul, Matrix.mul_one] at h
  rw [h]
  have he' (i : Fin n) : wirtingerBar (A i) z v = J z i k • wirtingerBar (D i) z v :=
    wirtingerBar_smul (he i) (hD i) v
  simp only [he',hj,Matrix.one_apply,ite_smul,zero_smul,one_smul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  rfl

/-- The sign agrees with the convention R = −∂̄Γ. -/
theorem wirtingerBar_connectionDifferenceFrame (hb : IsKahler b) (hg : IsKahler g)
    (e : Chart n X) (hz : z ∈ e.val.target) (k l : Fin n) :
    wirtingerBar (connectionDifferenceFrame b g e z) z (Pi.single l 1) k =
      chernCurvature b e z k l - chernCurvature g e z k l := by
  have hd : DifferentiableAt ℝ (connectionDifferenceFrame b g e z) z :=
    differentiableAt_pi.mpr (diff_connection hb hg e hz)
  have he : wirtingerBar (connectionDifferenceFrame b g e z) z (Pi.single l 1) k =
      wirtingerBar (fun y ↦ connectionDifferenceFrame b g e z y k) z (Pi.single l 1) := by
    unfold wirtingerBar
    erw [fderiv_apply hd k]
    rfl
  rw [he,bar_change hb hg e hz, bar_diff (chernSymbol_differentiableAt hg e hz k)
    (chernSymbol_differentiableAt hb e hz k), chernCurvature, chernCurvature]
  abel

end KAWA
