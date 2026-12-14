module

import LeanGeometry
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! # A noncompact stationary plane, without a flow outside the window -/

namespace LeanGeometry.Ilmanen1995.StaticPlane

open Filter Function MeasureTheory Set Huisken1990
open scoped ContDiff ENNReal Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

private noncomputable def L : Plane ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm
local notation "e₂" => (![(1,0), (0,1)] : Fin 2 → Plane)

-- Set the map to zero off the time domain. At nonzero material points
-- this representative is discontinuous at both endpoints.
private noncomputable def X (q : ℝ × Plane) : ℂ :=
  if q.1 ∈ Ico (0:ℝ) 1 then L q.2 else 0

private theorem slice (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) :
    (fun x ↦ X (s,x)) = L := funext fun _ ↦ ite_eq_left hs

private theorem smooth : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, ℂ) ∞ X (Ico 0 1 ×ˢ univ) := by
  have h : ContMDiff ((IR).prod IP) 𝓘(ℝ, ℂ) ∞ (L ∘ Prod.snd) :=
    L.contDiff.contMDiff.comp (contMDiff_snd (M := ℝ) (N := Plane) (I := IR) (J := IP))
  exact h.contMDiffOn.congr fun _ hq ↦ ite_eq_left hq.1

private theorem immersed (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) (x : Plane) :
    Injective (mfderiv IP 𝓘(ℝ, ℂ) (fun w ↦ X (s,w)) x) := by
  rw [slice s hs, mfderiv_eq_fderiv, L.hasFDerivAt.fderiv]
  exact L.injective

private theorem proper (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) :
    IsProperMap (fun x ↦ X (s,x)) := by
  rw [slice s hs]
  exact L.toHomeomorph.isProperMap

private theorem flow (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) (x : Plane) :
    HasDerivAt (fun u ↦ X (u,x)) (materialImmersionMeanCurvature (fun w ↦ X (s,w)) x) s := by
  rw [slice s (Ioo_subset_Ico_self hs)]
  have hH : materialImmersionMeanCurvature L x = 0 := by
    change chartMeanCurvatureVector L e₂ x = 0
    have hD : fderiv ℝ L = fun _ ↦ L.toContinuousLinearMap :=
      funext fun _ ↦ L.hasFDerivAt.fderiv
    simp [chartMeanCurvatureVector,hD]
  rw [hH]
  exact (hasDerivAt_const s (L x)).congr_of_eventuallyEq
    ((isOpen_Ioo.eventually_mem hs).mono fun _ hu ↦ ite_eq_left (Ioo_subset_Ico_self hu))

private theorem area (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) : smoothFlowArea X smooth s = volume := by
  have h := smoothFlowArea_spec X smooth hs (0 : Plane)
  rw [slice s hs] at h
  have he : (fun i ↦ L (e₂ i)) = ⇑Complex.orthonormalBasisOneI := by
    rw [Complex.coe_orthonormalBasisOneI]
    apply funext
    rw [Fin.forall_fin_two]
    simp [L,Complex.equivRealProdCLM_symm_apply]
  have hd (z : Plane) : surfaceDensity L e₂ z = 1 := by
    simp only [surfaceDensity,L.hasFDerivAt.fderiv,ContinuousLinearEquiv.coe_coe,he,
      Matrix.gram_eq_one_iff_orthonormal.mpr Complex.orthonormalBasisOneI.orthonormal,
      Matrix.det_one,Real.sqrt_one]
  change (smoothFlowArea X smooth s).restrict univ =
    ((volume.restrict univ).withDensity (fun z ↦ ENNReal.ofReal (surfaceDensity L e₂ z))).map id at h
  simpa only [Measure.restrict_univ,hd,ENNReal.ofReal_one,← Pi.one_def,withDensity_one,
    Measure.map_id] using h

private theorem ratio (q : ℝ) (hq : 0 < q) :
    smoothFlowArea X smooth 0 ((fun x ↦ X (0,x)) ⁻¹' Metric.ball 0 q) =
      ENNReal.ofReal (1 * Real.pi * q ^ 2) := by
  have h : (0 : ℝ) ∈ Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
  rw [area 0 h,slice 0 h,one_mul]
  have hV : volume (L ⁻¹' Metric.ball 0 q) = volume (Metric.ball (0:ℂ) q) :=
    (Complex.volume_preserving_equiv_real_prod.symm).measure_preimage
      Metric.isOpen_ball.measurableSet.nullMeasurableSet
  rw [hV,Complex.volume_ball, ENNReal.ofReal_mul Real.pi_nonneg, ENNReal.ofReal_pow hq.le,
    ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal, mul_comm]

example (b : ℝ) (hb : 0 ≤ b) (hb' : b < 1) :
    (∫⁻ x : Plane, ENNReal.ofReal (backwardGaussian 2 1 (L x) b)) ≤ 1 := by
  have h := (gaussian_mass_and_dissipation_of_slicewise_proper_flow X smooth immersed
    le_rfl hb hb' hb' proper flow 0 zero_le_one (fun q hq ↦ (ratio q hq).le)).1
  have hs : b ∈ Ico (0:ℝ) 1 := ⟨hb,hb'⟩
  simpa only [area b hs,congrFun (slice b hs) _,sub_zero,ENNReal.ofReal_one] using h

end LeanGeometry.Ilmanen1995.StaticPlane
