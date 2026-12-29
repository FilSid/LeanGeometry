module

public import LeanGeometry.KahlerRicciFlow.CalabiCancellation
public import LeanGeometry.Geometry.Kahler.ChernDerivative
import LeanGeometry.Geometry.Kahler.ChernBianchi
import all LeanGeometry.Geometry.Kahler.CurvatureChange
import all LeanGeometry.KahlerRicciFlow.CalabiCurvature
import all LeanGeometry.KahlerRicciFlow.CalabiMetric
import all LeanGeometry.KahlerRicciFlow.CalabiSpace
import all LeanGeometry.KahlerRicciFlow.CurvatureContinuity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Mixed derivatives of the connection difference

For the local estimate in KAWA Theorem 3.11, keep the center of the Chern
frame fixed while differentiating the transformed connection difference.
The antiholomorphic derivative transforms by the holomorphic change of
frame. Differentiation at the center then gives the covariant derivative
of the curvature difference with respect to the evolving metric.
-/

public section
namespace KAWA
open Matrix Complex Filter Set
open scoped ComplexOrder Topology Manifold ContDiff Matrix.Norms.Elementwise
noncomputable section

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 800000

variable {n : ℕ} {z : Fin n → ℂ}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Tns" => (Fin n → Mat)

private theorem wirt_sum {g : Fin n → V → Mat}
    (hg : ∀ i, DifferentiableAt ℝ (g i) z) (v : V) :
    wirtinger (fun y ↦ ∑ i, g i y) z v = ∑ i, wirtinger (g i) z v := by
  unfold wirtinger
  erw [fderiv_fun_sum (fun i _ ↦ hg i)]
  simp only [_root_.sum_apply, Finset.smul_sum, ← Finset.sum_sub_distrib]

private theorem wirt_smul {c : V → ℂ} {g : V → Mat}
    (hc : DifferentiableAt ℝ c z) (hg : DifferentiableAt ℝ g z) (v : V) :
    wirtinger (fun y ↦ c y • g y) z v =
      c z • wirtinger g z v + wirtinger c z v • g z := by
  unfold wirtinger
  erw [fderiv_fun_smul hc hg]
  apply Matrix.ext
  intro i j
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  ring

private theorem wirt_sub {g h : V → Mat}
    (hg : DifferentiableAt ℝ g z) (hh : DifferentiableAt ℝ h z) (v : V) :
    wirtinger (fun y ↦ g y - h y) z v = wirtinger g z v - wirtinger h z v := by
  unfold wirtinger
  erw [fderiv_fun_sub hg hh]
  simp only [_root_.sub_apply, smul_sub]
  abel

private theorem bar_diff_at {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {g : V → F} (hg : ContDiffAt ℝ 2 g z) (v : V) :
    DifferentiableAt ℝ (fun y ↦ wirtingerBar g y v) z := by
  have hd := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  exact ((hd.clm_apply (differentiableAt_const v)).add
    ((hd.clm_apply (differentiableAt_const (I • v))).const_smul I)).const_smul (2 : ℂ)⁻¹

private theorem mixed_component {D : V → Tns} (hd : ContDiffAt ℝ 2 D z)
    (u v : V) (k : Fin n) :
    wirtingerBar (fun y ↦ wirtinger D y v) z u k =
      wirtinger (fun y ↦ wirtingerBar (fun x ↦ D x k) y u) z v := by
  have hs := hd.isSymmSndFDerivAt (by simp)
  have h (w : V) : fderiv ℝ (fun y ↦ wirtingerBar D y u) z w k =
      fderiv ℝ (fun y ↦ wirtingerBar (fun x ↦ D x k) y u) z w := by
    have he : (fun y ↦ wirtingerBar D y u k) =ᶠ[𝓝 z]
        (fun y ↦ wirtingerBar (fun x ↦ D x k) y u) := by
      filter_upwards [hd.eventually (by simp)] with y hy
      unfold wirtingerBar
      erw [fderiv_apply (hy.differentiableAt (by simp)) k]
      rfl
    rw [← he.fderiv_eq (𝕜 := ℝ)]
    erw [fderiv_apply (bar_diff_at hd u) k]
    rfl
  erw [wirtingerBar, fderiv_wirtinger_apply hd, fderiv_wirtinger_apply hd, wirtinger,
    ← h v, ← h (I • v), fderiv_wirtingerBar_apply hd, fderiv_wirtingerBar_apply hd,
    hs.eq v u, hs.eq v (I • u), hs.eq (I • v) u, hs.eq (I • v) (I • u)]
  apply Matrix.ext
  intro i j
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.add_apply, smul_eq_mul]
  ring

private theorem bar_motion {J : V → Mat} {f : V → Mat} {d : Fin n → V → Mat}
    {y : V} (hj : DifferentiableAt ℂ J y) (hf : DifferentiableAt ℝ f y)
    (hd : ∀ i, DifferentiableAt ℝ (d i) y) (k : Fin n) (u : V)
    (he : (fun x ↦ J x * f x) =ᶠ[𝓝 y] fun x ↦ (∑ i, J x i k • d i x) * J x) :
    J y * wirtingerBar f y u = (∑ i, J y i k • wirtingerBar (d i) y u) * J y := by
  have hc (i : Fin n) : DifferentiableAt ℂ (fun x ↦ J x i k) y :=
    (Matrix.entryLinearMap ℂ ℂ i k).toContinuousLinearMap.differentiableAt.comp y hj
  have ha (i : Fin n) : DifferentiableAt ℝ (fun x ↦ J x i k • d i x) y :=
    ((hc i).restrictScalars ℝ).fun_smul (hd i)
  have hs : DifferentiableAt ℝ (fun x ↦ ∑ i, J x i k • d i x) y :=
    DifferentiableAt.fun_sum fun i _ ↦ ha i
  have h := wirtingerBar_congr he u
  erw [wirtingerBar_matrix_mul (hj.restrictScalars ℝ) hf, wirtingerBar_matrix_mul hs
    (hj.restrictScalars ℝ), wirtingerBar_sum ha, wirtingerBar_hol hj, Matrix.zero_mul,
    zero_add, Matrix.mul_zero, add_zero] at h
  refine h.trans (congrArg (· * J y) (Finset.sum_congr rfl fun i _ ↦ ?_))
  exact wirtingerBar_smul (hc i) (hd i) u

private theorem wirt_motion {J : V → Mat} {f : V → Mat} {R : Fin n → V → Mat}
    {A : Mat} (hj : DifferentiableAt ℝ J z) (hf : DifferentiableAt ℝ f z)
    (hR : ∀ i, DifferentiableAt ℝ (R i) z) (k : Fin n) (v : V) (hc : J z = 1)
    (hA : wirtinger J z v = -A)
    (he : (fun y ↦ J y * f y) =ᶠ[𝓝 z] fun y ↦ (∑ i, J y i k • R i y) * J y) :
    wirtinger f z v = wirtinger (R k) z v + A * R k z - R k z * A -
      ∑ i, A i k • R i z := by
  have hd (i : Fin n) := differentiableAt_matrix_entry hj i k
  have ha (i : Fin n) := (hd i).fun_smul (hR i)
  have hs : DifferentiableAt ℝ (fun y ↦ ∑ i, J y i k • R i y) z :=
    DifferentiableAt.fun_sum fun i _ ↦ ha i
  have H : wirtinger (fun y ↦ J y * f y) z v =
      wirtinger (fun y ↦ (∑ i, J y i k • R i y) * J y) z v := by
    unfold wirtinger
    erw [he.fderiv_eq (𝕜 := ℝ)]
    rfl
  have hw (i : Fin n) : wirtinger (fun y ↦ J y i k • R i y) z v =
      J z i k • wirtinger (R i) z v + (-A i k) • R i z := by
    erw [wirt_smul (hd i) (hR i), wirtinger_apply hj, hA]
    rfl
  have h0 := he.eq_of_nhds
  erw [wirtinger_mul hj hf, wirtinger_mul hs hj, wirt_sum ha, hA] at H
  simp only [hw, hc, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.one_mul, Matrix.mul_one] at H
  simp only [hc, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Matrix.one_mul, Matrix.mul_one] at h0
  rw [h0, Matrix.neg_mul, Matrix.mul_neg] at H
  simp only [neg_smul, Finset.sum_neg_distrib] at H
  rw [show wirtinger f z v = A * R k z + (- (A * R k z) + wirtinger f z v) by abel, H]
  abel

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {g b : ↥(closedForms n X)}

private theorem frame_regularity (hb : IsKahler b) (hg : IsKahler g)
    (e : Chart n X) (hz : z ∈ e.val.target) :
    ContDiffAt ℝ 2 (connectionDifferenceFrame b g e z) z := by
  let J := chernFrame (metricMatrix g e) z
  have hj : ContDiffAt ℝ ∞ J z := smooth_frame _ _
  have hu : IsUnit (J z).det := by
    rw [show J z = 1 from chernFrame_center _ _, det_one]
    exact isUnit_one
  have hi := (inverse_smooth hu).comp z hj
  refine (show ContDiffAt ℝ ∞ (connectionDifferenceFrame b g e z) z from ?_).of_le (by simp)
  refine contDiffAt_pi.mpr fun k ↦ smooth_product (smooth_product hi
    (ContDiffAt.sum fun i _ ↦ ?_)) hj
  exact (contDiffAt_pi.mp (contDiffAt_pi.mp hj i) k).smul
    ((chernSymbol_smooth hg e hz i).sub (chernSymbol_smooth hb e hz i))

private theorem bar_frame_germ (hb : IsKahler b) (hg : IsKahler g)
    (e : Chart n X) (hz : z ∈ e.val.target) (k l : Fin n) :
    let J := chernFrame (metricMatrix g e) z
    let D := connectionDifferenceFrame b g e z
    (fun y ↦ J y * wirtingerBar (fun x ↦ D x k) y (Pi.single l 1)) =ᶠ[𝓝 z]
      fun y ↦ (∑ i, J y i k • (chernCurvature b e y i l - chernCurvature g e y i l)) * J y := by
  intro J D
  let d := fun i y ↦ chernSymbol g e y i - chernSymbol b e y i
  have hj : J z = 1 := chernFrame_center _ _
  have hd : Differentiable ℂ J := differentiable_chernFrame _ _
  have hdet : ContinuousAt (fun y ↦ (J y).det) z :=
    (continuous_id (X := Mat)).matrix_det.continuousAt.comp (hd z).continuousAt
  have he : (fun x ↦ J x * D x k) =ᶠ[𝓝 z] fun x ↦ (∑ i, J x i k • d i x) * J x := by
    filter_upwards [hdet.eventually_ne (show (J z).det ≠ 0 by rw [hj,det_one]; exact one_ne_zero)]
      with x hx
    change J x * ((J x)⁻¹ * (∑ i, J x i k • d i x) * J x) = _
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hx)]
  have hD : ContDiffAt ℝ 2 (fun x ↦ D x k) z := contDiffAt_pi.mp (frame_regularity hb hg e hz) k
  filter_upwards [e.val.open_target.eventually_mem hz, hD.eventually (by simp),
    eventually_eventually_nhds.mpr he] with y hy hyD hyE
  have hds (i : Fin n) : DifferentiableAt ℝ (d i) y :=
    (chernSymbol_differentiableAt hg e hy i).sub (chernSymbol_differentiableAt hb e hy i)
  have h := bar_motion (hd y) (hyD.differentiableAt (by simp)) hds k (Pi.single l 1) hyE
  refine h.trans (congrArg (· * J y) (Finset.sum_congr rfl fun i _ ↦ congrArg (J y i k • ·) ?_))
  unfold d chernCurvature
  erw [bar_diff (chernSymbol_differentiableAt hg e hy i)
    (chernSymbol_differentiableAt hb e hy i)]
  abel

private theorem mixed_frame (hb : IsKahler b) (hg : IsKahler g)
    (e : Chart n X) (hz : z ∈ e.val.target) (a k l : Fin n) :
    let D := connectionDifferenceFrame b g e z
    wirtingerBar (fun y ↦ wirtinger D y (Pi.single a 1)) z (Pi.single l 1) k =
      chernCovDerivative (chernSymbol g e z) (chernCurvature b e) z a k l -
      chernCovDerivative (chernSymbol g e z) (chernCurvature g e) z a k l := by
  intro D
  let J := chernFrame (metricMatrix g e) z
  let R := fun i y ↦ chernCurvature b e y i l - chernCurvature g e y i l
  have hJ : DifferentiableAt ℝ J z := differentiableAt_chernFrame _ _
  have hc : J z = 1 := chernFrame_center _ _
  have hD : ContDiffAt ℝ 2 D z := frame_regularity hb hg e hz
  have hf := bar_diff_at (contDiffAt_pi.mp hD k) (Pi.single l 1)
  have hA : wirtinger J z (Pi.single a 1) = -chernSymbol g e z a :=
    frame_wirt _ _ _ _
  have hr (i : Fin n) : DifferentiableAt ℝ (R i) z :=
    (chernCurvature_differentiableAt hb e hz i l).sub (chernCurvature_differentiableAt hg e hz i l)
  refine (mixed_component hD (Pi.single l 1) (Pi.single a 1) k).trans ?_
  refine (wirt_motion hJ hf hr k (Pi.single a 1) hc hA
    (bar_frame_germ hb hg e hz k l)).trans ?_
  unfold R chernCovDerivative
  erw [wirt_sub (chernCurvature_differentiableAt hb e hz k l)
    (chernCurvature_differentiableAt hg e hz k l)]
  simp only [Matrix.mul_sub, Matrix.sub_mul, smul_sub, Finset.sum_sub_distrib]
  abel

/-- Contract the fixed-center Hessian against any factorization of the inverse
metric. Both curvature tensors are differentiated with the same connection. -/
theorem connectionFrameLaplacian_eq (hb : IsKahler b) (hg : IsKahler g)
    (e : Chart n X) (hz : z ∈ e.val.target)
    {P : Mat} (hP : (metricMatrix g e z)⁻¹ = P * Pᴴ) (k : Fin n) :
    connectionFrameLaplacian b g e z P k =
      ∑ a, ∑ l, (metricMatrix g e z)⁻¹ a l •
        (chernCovDerivative (chernSymbol g e z) (chernCurvature b e) z a k l -
         chernCovDerivative (chernSymbol g e z) (chernCurvature g e) z a k l) := by
  have h := sum_frame_hessian_eq_wirtingerBar (frame_regularity hb hg e hz) P
  refine (congrFun h k).trans ?_
  rw [← hP]
  simp only [Finset.sum_apply, Pi.smul_apply]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  exact congrArg (_ • ·) (mixed_frame hb hg e hz a k l)

end
end KAWA
