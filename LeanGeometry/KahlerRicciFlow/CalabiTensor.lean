module

public import LeanGeometry.KahlerRicciFlow.CalabiConnection
import all LeanGeometry.KahlerRicciFlow.CalabiConnection
import all LeanGeometry.KahlerRicciFlow.CalabiSpace
import all LeanGeometry.KahlerRicciFlow.CurvatureContinuity
import all LeanGeometry.Analysis.PDE.FlatJetHessian

/-!
# Second derivatives of the lowered connection tensor

In a centered Chern frame the first metric derivative vanishes. The
Hessian of the lowered tensor therefore retains just the metric Hessian
acting on the tensor and the metric acting on its Hessian.
-/

public section
namespace KAWA
open Matrix Filter LeanGeometry
open scoped Topology Manifold ContDiff ComplexOrder Matrix.Norms.Elementwise

variable {n : ℕ} {z : Fin n → ℂ}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Tns" => (Fin n → Fin n → Fin n → ℂ)

private noncomputable def lowering : Mat →L[ℝ] Tns →L[ℝ] Tns :=
  (show Mat →L[ℝ] (Fin n → Mat) →L[ℝ] (Fin n → Mat) from LinearMap.toContinuousLinearMap {
    toFun := fun M ↦ LinearMap.toContinuousLinearMap {
      toFun := fun D k ↦ M * D k
      map_add' := by
        intro D E
        funext k
        exact Matrix.mul_add M (D k) (E k)
      map_smul' := by
        intro r D
        funext k
        exact Matrix.mul_smul M r (D k) }
    map_add' := by
      intro M N
      refine ContinuousLinearMap.ext fun D ↦ ?_
      funext k
      exact Matrix.add_mul M N (D k)
    map_smul' := by
      intro r M
      refine ContinuousLinearMap.ext fun D ↦ ?_
      funext k
      exact Matrix.smul_mul r M (D k) })

private theorem second_lower {H : V → Mat} {A D : V → Tns}
    (hH : ContDiffAt ℝ ∞ H z) (hA : ContDiffAt ℝ ∞ A z)
    (hp : (H z).PosDef) (hf : fderiv ℝ H z = 0)
    (he : A =ᶠ[𝓝 z] fun y ↦ lowering (H y) (D y)) (v : V) :
    fderiv ℝ (fderiv ℝ A) z v v = lowering (fderiv ℝ (fderiv ℝ H) z v v) (D z) +
      lowering (H z) (fderiv ℝ (fderiv ℝ D) z v v) := by
  have hi := inverse_smooth (isUnit_iff_ne_zero.mpr hp.det_pos.ne')
  have hD : ContDiffAt ℝ ∞ D z := by
    have hdet : ContinuousAt (fun y ↦ (H y).det) z :=
      (continuous_id (X := Mat)).matrix_det.continuousAt.comp hH.continuousAt
    have hL : ContDiffAt ℝ ∞ (fun y ↦ lowering ((H y)⁻¹)) z :=
      lowering.contDiff.contDiffAt.comp z (hi.comp z hH)
    refine (hL.clm_apply hA).congr_of_eventuallyEq ?_
    filter_upwards [he, hdet.eventually_ne hp.det_pos.ne'] with y hy hdet'
    rw [hy]
    funext k
    exact (Matrix.nonsing_inv_mul_cancel_left (H y) (D y k)
      (isUnit_iff_ne_zero.mpr hdet')).symm
  have hH₂ : ContDiffAt ℝ 2 H z := hH.of_le (by simp)
  have hD₂ : ContDiffAt ℝ 2 D z := hD.of_le (by simp)
  have hL : ContDiffAt ℝ 2 lowering (H z) := lowering.contDiff.contDiffAt
  have hLH : ContDiffAt ℝ 2 (fun y ↦ lowering (H y)) z := hL.comp z hH₂
  rw [(he.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ), sndFDeriv_apply hLH hD₂,
    sndFDeriv_comp_flat hL hH₂ hf, fderiv_fun_comp z (hL.differentiableAt (by simp))
      (hH₂.differentiableAt (by simp))]
  erw [ContinuousLinearMap.fderiv, hf]
  change lowering (H z) _ + lowering 0 (fderiv ℝ D z v) +
    (lowering 0 (fderiv ℝ D z v) + lowering _ _) = _
  simp only [map_zero, _root_.zero_apply, add_zero, zero_add]
  rw [add_comm]
  rfl

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {g b : ↥(closedForms n X)}

/-- The two surviving terms in the directional Hessian of the lowered
connection difference at the center of the Chern frame. -/
theorem calabi_tensor_second (hb : IsKahler b) (hg : IsKahler g) (e : Chart n X)
    (hz : z ∈ e.val.target) (v : V) :
    let G := metricMatrix g e
    let J := chernFrame G z
    let H := fun y ↦ (J y)ᴴ * G y * J y
    let A : V → Tns := fun y ↦ pullThree (J y) (relativeMetricDerivative b g e y)
    let D : V → Fin n → Mat := connectionDifferenceFrame b g e z
    fderiv ℝ (fderiv ℝ A) z v v = fun k ↦
      fderiv ℝ (fderiv ℝ H) z v v * D z k + G z * fderiv ℝ (fderiv ℝ D) z v v k := by
  intro G J H A D
  have hj : J z = 1 := chernFrame_center _ _
  have hJ : DifferentiableAt ℝ J z := differentiableAt_chernFrame _ _
  have hG := (metricMatrix_smooth g e hz).differentiableAt (by simp)
  have hf : fderiv ℝ H z = 0 :=
    fderiv_frame_eq_zero hG hJ hj (chernFrame_compatibility hg e hz)
  have h0 : H z = G z := by unfold H; rw [hj, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  have hp : (H z).PosDef := h0.symm ▸ metricMatrix_posDef hg e hz
  have he : A =ᶠ[𝓝 z] fun y ↦ lowering (H y) (D y) := by
    have h : ∀ᶠ y in 𝓝 z, ∀ k, A y k = H y * D y k :=
      eventually_all.mpr fun k ↦ lower_frame hg e hz k
    exact h.mono fun _ hy ↦ funext hy
  obtain ⟨hH, hA⟩ := smooth_moving hb g e hz
  rw [← h0]
  exact second_lower (D := D) hH hA hp hf he v

end KAWA
