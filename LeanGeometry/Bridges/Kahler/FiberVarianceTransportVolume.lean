module

public import LeanGeometry.Bridges.Kahler.FiberVarianceTransportDeterminant
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-! # Ricci curvature of the transported volume

The determinant of the holomorphic time map gives a pluriharmonic
logarithmic correction to the volume in local coordinates. After taking
curvature, the time normalization and the Jacobian correction disappear.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix Complex Set Filter
open scoped ContDiff Manifold Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "I" => 𝓘(ℂ, V)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- The log scalar transport is smooth and its multiplication of the
ambient density pulls back the ambient Ricci form by the time map. -/
theorem exists_scalarTransport_volume (hw : IsPositiveForm w)
    {φ : FunR} {a : ℝ} (he : hw.ricci + ddC n X φ = a • w)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn φ (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (r : ℕ) (t : ℝ) :
    ContMDiff I I ω (Φ t) ∧
      ∃ p : FunR, (∀ x, Real.exp (p x) = hw.scalarTransport Φ (a * r) t x) ∧
        ∀ (e q : Chart n X) z, z ∈ e.val.target → Φ t (e.val.symm z) ∈ q.val.source →
          let F := q.val ∘ Φ t ∘ e.val.symm
          ∀ u v : V, (ricciVolume (scaleVolume hw.volume p)).val e z ![u,v] =
            hw.ricci.val q (F z) ![fderiv ℂ F z u,fderiv ℂ F z v] := by
  let ρ := hw.scalarTransport Φ (a * r) t
  let s := Real.exp (-2 * a * t)
  let c := (s ^ r)⁻¹ * s ^ n
  have hs : 0 < s := Real.exp_pos _
  have hc : 0 < c := mul_pos (inv_pos.mpr (pow_pos hs _)) (pow_pos hs _)
  have hρ (x : X) : 0 < ρ x := Real.exp_pos _
  have hΦ : Continuous (Φ t) := Φ.continuous continuous_const continuous_id
  have hf (e q : Chart n X) {z : V} (hz : z ∈ e.val.target)
      (hq : Φ t (e.val.symm z) ∈ q.val.source) :
      ContDiffAt ℂ ω (q.val ∘ Φ t ∘ e.val.symm) z := by
    let U := e.val.target ∩ e.val.symm ⁻¹' (Φ t ⁻¹' q.val.source)
    have hU : IsOpen U := e.val.isOpen_inter_preimage_symm (q.val.open_source.preimage hΦ)
    have hd : DifferentiableOn ℂ (q.val ∘ Φ t ∘ e.val.symm) U :=
      fun v hv ↦ ((hreg t e q v hv.1 hv.2).1.differentiableAt (by simp)).differentiableWithinAt
    exact (hd.analyticAt_of_finiteDimensional (hU.mem_nhds ⟨hz,hq⟩)).contDiffAt
  have hlog (e q : Chart n X) {z : V} (hz : z ∈ e.val.target)
      (hq : Φ t (e.val.symm z) ∈ q.val.source) :
      let F := q.val ∘ Φ t ∘ e.val.symm
      let J (v : V) := (LinearMap.toMatrix' (fderiv ℂ F v).toLinearMap).det
      ContDiffAt ℂ ω (J : V → ℂ) z ∧ J z ≠ 0 ∧
        (fun v ↦ Real.log (ρ (e.val.symm v)) + Real.log (hw.volume.density e v)) =ᶠ[𝓝 z]
          fun v ↦ Real.log c + (Real.log (Complex.normSq (J v)) +
            Real.log (hw.volume.density q (F v))) := by
    intro F J
    have hd := (hf e q hz hq).fderiv_right (m := ω) (by simp)
    have hJ : ContDiffAt ℂ ω J z := by
      simp only [J, Matrix.det_apply']
      refine ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_prod fun i _ ↦ ?_)
      exact contDiffAt_pi.mp (hd.clm_apply (contDiffAt_const (c := Pi.single i 1))) (σ i)
    have hdet (v : V) (hv : v ∈ e.val.target) (hvq : Φ t (e.val.symm v) ∈ q.val.source) :
        ρ (e.val.symm v) * hw.volume.density e v =
          c * (Complex.normSq (J v) * hw.volume.density q (F v)) :=
      hw.scalarTransport_volume_chart he Φ hγ hreg r t e q hv hvq
    have hn : J z ≠ 0 := by
      intro hn
      have h := hdet z hz hq
      rw [hn, Complex.normSq_zero, zero_mul, mul_zero] at h
      exact (mul_pos (hρ _) (hw.volume.positive e z hz)).ne' h
    refine ⟨hJ, hn, ?_⟩
    filter_upwards [e.val.open_target.eventually_mem hz,
      (hΦ.continuousAt.comp (e.val.continuousAt_symm hz)).eventually
        (q.val.open_source.eventually_mem hq), hJ.continuousAt.eventually_ne hn] with v hv hvq hnv
    have h₁ := hw.volume.positive e v hv
    have h₂ := hw.volume.positive q (F v) (q.val.map_source hvq)
    have hj := Complex.normSq_pos.mpr hnv
    rw [← Real.log_mul (hρ (e.val.symm v)).ne' h₁.ne', hdet v hv hvq,
      Real.log_mul hc.ne' (mul_pos hj h₂).ne', Real.log_mul hj.ne' h₂.ne']
  constructor
  · intro x
    let e := achart V x
    let q := achart V (Φ t x)
    have hx : x ∈ e.val.source := mem_chart_source _ _
    have hq : Φ t x ∈ q.val.source := mem_chart_source _ _
    have hq' : Φ t (e.val.symm (e.val x)) ∈ q.val.source := by
      rwa [e.val.left_inv hx]
    rw [contMDiffAt_iff_of_mem_source hx hq, ModelWithCorners.range_eq_univ,
      contDiffWithinAt_univ]
    exact ⟨hΦ.continuousAt, hf e q (e.val.map_source hx) hq'⟩
  have hsm : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (Real.log ∘ ρ) := by
    intro x
    rw [contMDiffAt_iff_source, ModelWithCorners.range_eq_univ, contMDiffWithinAt_univ,
      contMDiffAt_iff_contDiffAt]
    let e := achart V x
    let q := achart V (Φ t x)
    let z := e.val x
    have hx : x ∈ e.val.source := mem_chart_source _ _
    have hz : z ∈ e.val.target := e.val.map_source hx
    have hq : Φ t (e.val.symm z) ∈ q.val.source := by
      change Φ t (e.val.symm (e.val x)) ∈ q.val.source
      rw [e.val.left_inv hx]
      exact mem_chart_source _ _
    obtain ⟨hJ, hn, hg⟩ := hlog e q hz hq
    have hL := (volume_log_smooth hw.volume q (q.val.map_source hq)).comp z
      (((hf e q hz hq).of_le (m := ∞) (by simp)).restrict_scalars ℝ)
    have hs' := (contDiffAt_const.add ((contDiffAt_log_normSq hJ hn).add hL)).congr_of_eventuallyEq hg
    change ContDiffAt ℝ ∞ (fun v ↦ Real.log (ρ (e.val.symm v))) z
    simpa only [Function.comp_apply, add_sub_cancel_right] using
      hs'.sub (volume_log_smooth hw.volume e hz)
  let p : FunR := ⟨Real.log ∘ ρ, hsm⟩
  refine ⟨p, fun x ↦ Real.exp_log (hρ x), ?_⟩
  intro e q z hz hq F u v
  obtain ⟨hJ, hn, hg⟩ := hlog e q hz hq
  let J (y : V) := (LinearMap.toMatrix' (fderiv ℂ F y).toLinearMap).det
  let H := (Real.log ∘ hw.volume.density q) ∘ F
  change ContDiffAt ℂ ω J z at hJ
  change J z ≠ 0 at hn
  have hFz : F z ∈ q.val.target := q.val.map_source hq
  have hF₂ : ContDiffAt ℂ 2 F z := (hf e q hz hq).of_le (by simp)
  have hg' : (Real.log ∘ (scaleVolume hw.volume p).density e) =ᶠ[𝓝 z]
      fun y ↦ Real.log c + (Real.log (Complex.normSq (J y)) + H y) := by
    refine EventuallyEq.trans ?_ hg
    filter_upwards [e.val.open_target.eventually_mem hz] with y hy
    change Real.log (Real.exp (p (e.val.symm y)) * hw.volume.density e y) =
      Real.log (ρ (e.val.symm y)) + Real.log (hw.volume.density e y)
    rw [Real.log_mul (Real.exp_pos _).ne' (hw.volume.positive e y hy).ne', Real.log_exp]
    rfl
  have hL := (volume_log_smooth hw.volume q hFz).of_le (m := 2) (by simp)
  have hH : ContDiffAt ℝ 2 H z := hL.comp z (hF₂.restrict_scalars ℝ)
  change (ricciVolume (scaleVolume hw.volume p)).val e z ![u,v] =
    (ricciVolume hw.volume).val q (F z) ![fderiv ℂ F z u,fderiv ℂ F z v]
  rw [ricciVolume_apply (scaleVolume hw.volume p) e hz, ricciVolume_apply hw.volume q hFz]
  simp only [ContinuousAlternatingMap.neg_apply]
  congr 1
  rw [localDDC_congr hg']
  unfold localDDC
  simp only [fderiv_const_add]
  change extDeriv (fun y ↦ dC (Fin n)
    (fderiv ℝ ((fun v ↦ Real.log (Complex.normSq (J v))) + H) y)) z ![u,v] = _
  rw [extDeriv_dC_add ((contDiffAt_log_normSq hJ hn).of_le (by simp)) hH,
    extDeriv_dC_log_normSq_zero hJ hn, zero_add]
  exact extDeriv_dC_comp_complex hL hF₂ u v

end LeanGeometry.Kahler.IsPositiveForm
