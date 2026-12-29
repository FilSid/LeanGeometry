module

public import LeanGeometry.KahlerRicciFlow.CalabiPair
public import LeanGeometry.KahlerRicciFlow.CalabiTime
public import LeanGeometry.KahlerRicciFlow.CalabiLaplacian
public import LeanGeometry.Analysis.PDE.FlatJetHessian
import all LeanGeometry.KahlerRicciFlow.ChernFrame
import all LeanGeometry.KahlerRicciFlow.CurvatureContinuity
import Mathlib.Tactic.Ring

/-!
# The dissipation term in the spatial Laplacian

Work in the same centered frame as for the first derivative. The second
derivative of the metric must be retained. The square of the first
tensor derivative gives exactly the dissipation in the cutoff proof.
-/

public section
namespace KAWA
open Matrix Complex Set Filter LeanGeometry
open scoped Topology Manifold ContDiff ComplexOrder Matrix.Norms.Elementwise
noncomputable section
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 900000
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {g b : ↥(closedForms n X)} {z : Fin n → ℂ}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Tns" => (Fin n → Fin n → Fin n → ℂ)

private theorem smooth_product {A B : V → Mat}
    (hA : ContDiffAt ℝ ∞ A z) (hB : ContDiffAt ℝ ∞ B z) :
    ContDiffAt ℝ ∞ (fun m ↦ A m * B m) z := by
  refine contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun k _ ↦ ((contDiffAt_pi.mp (contDiffAt_pi.mp hA i) k).mul
    (contDiffAt_pi.mp (contDiffAt_pi.mp hB k) j))

private theorem smooth_frame (G : V → Mat) (z : V) :
    ContDiffAt ℝ ∞ (chernFrame G z) z := by
  let L := connectionAt G z
  change ContDiffAt ℝ ∞ (fun y ↦ (1 : Mat) - L (y - z)) z
  exact contDiffAt_const.sub (L.contDiff.contDiffAt.comp z (contDiffAt_id.sub contDiffAt_const))

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] in
private theorem smooth_wirt (g : ↥(closedForms n X)) (e : Chart n X)
    (hz : z ∈ e.val.target) (v : V) :
    ContDiffAt ℝ ∞ (fun y ↦ wirtinger (metricMatrix g e) y v) z := by
  have hd := (metricMatrix_smooth g e hz).fderiv_right (m := ∞) (by simp)
  exact ((hd.clm_apply (contDiffAt_const (c := v))).sub
    ((hd.clm_apply (contDiffAt_const (c := I • v))).const_smul I)).const_smul (2 : ℂ)⁻¹

private theorem smooth_relative (hb : IsKahler b) (g : ↥(closedForms n X))
    (e : Chart n X) (hz : z ∈ e.val.target) (k : Fin n) :
    ContDiffAt ℝ ∞ (fun y ↦ relativeMetricDerivative b g e y k) z := by
  have hi := inverse_smooth (isUnit_iff_ne_zero.mpr (metricMatrix_posDef hb e hz).det_pos.ne')
  exact (smooth_wirt g e hz (Pi.single k 1)).sub (smooth_product (metricMatrix_smooth g e hz)
    (smooth_product (hi.comp z (metricMatrix_smooth b e hz))
      (smooth_wirt b e hz (Pi.single k 1))))

private theorem smooth_moving (hb : IsKahler b) (g : ↥(closedForms n X))
    (e : Chart n X) (hz : z ∈ e.val.target) :
    let G := metricMatrix g e
    let J := chernFrame G z
    ContDiffAt ℝ ∞ (fun y ↦ (J y)ᴴ * G y * J y) z ∧
      ContDiffAt ℝ ∞ (fun y ↦ pullThree (J y) (relativeMetricDerivative b g e y)) z := by
  intro G J
  let L : Mat →L[ℝ] Mat := (starL ℝ).toContinuousLinearMap
  have hj : ContDiffAt ℝ ∞ J z := smooth_frame G z
  have ht : ContDiffAt ℝ ∞ (fun y ↦ (J y)ᴴ) z := L.contDiff.contDiffAt.comp z hj
  refine ⟨smooth_product (smooth_product ht (metricMatrix_smooth g e hz)) hj,
    contDiffAt_pi.mpr fun k ↦ ?_⟩
  exact smooth_product (smooth_product ht (ContDiffAt.sum fun i _ ↦
    (contDiffAt_pi.mp (contDiffAt_pi.mp hj i) k).smul (smooth_relative hb g e hz i))) hj

/-- The second-order terms remaining after the square of the first
derivative is separated. H is the moving metric and A the moving tensor. -/
@[expose] def calabiSecond (b g : ↥(closedForms n X)) (e : Chart n X) (z v : V) : ℝ :=
  let G := metricMatrix g e
  let J := chernFrame G z
  let H := fun y ↦ (J y)ᴴ * G y * J y
  let A : V → Tns := fun y ↦ pullThree (J y) (relativeMetricDerivative b g e y)
  let h := fderiv ℝ (fderiv ℝ H) z v v
  let a := fderiv ℝ (fderiv ℝ A) z v v
  fderiv ℝ calabiPair (H z) h (A z) (A z) +
    calabiPair (H z) a (A z) + calabiPair (H z) (A z) a

/-- The product rule for the real Hessian in a single direction. -/
theorem sndFDeriv_calabiEnergy (hb : IsKahler b) (hg : IsKahler g)
    (e : Chart n X) (hz : z ∈ e.val.target) (v : V) :
    fderiv ℝ (fderiv ℝ (calabiEnergy b g e)) z v v =
      calabiSecond b g e z v + 2 * calabiDirectionSq b g e z v := by
  let G := metricMatrix g e
  let J := chernFrame G z
  let H := fun y ↦ (J y)ᴴ * G y * J y
  let A : V → Tns := fun y ↦ pullThree (J y) (relativeMetricDerivative b g e y)
  have hj : J z = 1 := chernFrame_center _ _
  have hJ : DifferentiableAt ℝ J z := differentiableAt_chernFrame _ _
  have hG := (metricMatrix_smooth g e hz).differentiableAt (by simp)
  have hh : fderiv ℝ H z = 0 :=
    fderiv_frame_eq_zero hG hJ hj (chernFrame_compatibility hg e hz)
  have h0 : H z = G z := by unfold H; rw [hj,conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  have hp : (H z).PosDef := h0.symm ▸ metricMatrix_posDef hg e hz
  have hH : ContDiffAt ℝ 2 H z := (smooth_moving hb g e hz).1.of_le (by simp)
  have hA : ContDiffAt ℝ 2 A z := (smooth_moving hb g e hz).2.of_le (by simp)
  have he : calabiEnergy b g e =ᶠ[𝓝 z] fun y ↦ calabiPair (H y) (A y) (A y) := by
    have hd : ContinuousAt (fun y ↦ (J y).det) z :=
      (continuous_id (X := Mat)).matrix_det.continuousAt.comp hJ.continuousAt
    filter_upwards [hd.eventually_ne (show (J z).det ≠ 0 by rw [hj,det_one]; exact one_ne_zero)]
      with y hy
    rw [calabiPair_self]
    exact congrArg Complex.re (traceTensorSquare_pullThree (isUnit_iff_ne_zero.mpr hy)
      (G y) (relativeMetricDerivative b g e y)).symm
  have hB : ContDiffAt ℝ 2 calabiPair (H z) := (contDiffAt_calabiPair hp).of_le (by simp)
  rw [(he.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
  have hd := sndFDeriv_flat_bilinear hB hH hA hh v
  rw [calabiPair_self] at hd
  refine hd.trans ?_
  apply congrArg (fun x : ℝ ↦ calabiSecond b g e z v + 2 * x)
  rw [h0]
  rfl

/-- Paired directional second derivatives include the same dissipation
as the gradient estimate, with coefficient one. -/
theorem complexLaplacian_calabiFunction (hb : IsKahler b) (hg : IsKahler g)
    (e : Chart n X) (hz : z ∈ e.val.target) {P : Mat} (hP : (metricMatrix g e z)⁻¹ = P * Pᴴ) :
    complexLaplacian hg (calabiFunction hb hg) (e.val.symm z) =
      (∑ a : Fin n, (calabiSecond b g e z (fun i ↦ P i a) +
        calabiSecond b g e z (I • (fun i ↦ P i a))) / 4) + calabiDissipation b g e z P := by
  have he : (calabiFunction hb hg ∘ e.val.symm) =ᶠ[𝓝 z] calabiEnergy b g e :=
    (e.val.open_target.eventually_mem hz).mono fun _ hy ↦ calabiFunction_apply hb hg e hy
  have hd := (he.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  rw [complexLaplacian_frame hg _ e hz hP, hd, calabiDissipation, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [sndFDeriv_calabiEnergy hb hg e hz, sndFDeriv_calabiEnergy hb hg e hz]
  ring

/-- Pointwise heat identity before exchanging the remaining covariant
derivatives. Only the geometric flow and a factorization of its inverse
metric are assumed. No heat estimate is used. -/
theorem IsKahlerRicciFlow.calabi_heat_identity
    {w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {t T : ℝ}
    (hw : IsKahlerRicciFlow w₀ w T) (ht : t ∈ Ioo 0 T)
    (hb : IsKahler b) (hg : IsKahler (w t)) (e : Chart n X)
    (hz : z ∈ e.val.target) {P : Mat} (hP : (metricMatrix (w t) e z)⁻¹ = P * Pᴴ) :
    let G := metricMatrix (w t) e z
    let Q := G⁻¹
    let R := metricMatrix (ricciForm (w t) hg) e
    let q := Q * R z * Q
    let D := fun k ↦ chernSymbol (w t) e z k - chernSymbol b e z k
    let d := fun k ↦ Q * (R z * chernSymbol (w t) e z k - wirtinger R z (Pi.single k 1))
    deriv (fun s ↦ calabiEnergy b (w s) e z) t -
        complexLaplacian hg (calabiFunction hb hg) (e.val.symm z) =
      (calabiContraction q Q G D D + calabiContraction Q q G D D +
        calabiContraction Q Q (-R z) D D + calabiContraction Q Q G d D +
        calabiContraction Q Q G D d).re -
      (∑ a : Fin n, (calabiSecond b (w t) e z (fun i ↦ P i a) +
        calabiSecond b (w t) e z (I • (fun i ↦ P i a))) / 4) -
      calabiDissipation b (w t) e z P := by
  intro G Q R q D d
  rw [(hw.hasDerivAt_calabiEnergy ht hg b e hz).deriv,
    complexLaplacian_calabiFunction hb hg e hz hP, ← sub_sub]

end
end KAWA
