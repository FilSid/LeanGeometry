module

public import LeanGeometry.Ilmanen1995.NormalizedFlowEnergy
public import LeanGeometry.Ilmanen1995.NormalizedGaussianFirstVariation
import LeanGeometry.Ilmanen1995.NormalizedTrackProper
public import LeanGeometry.Ilmanen1995.ChartShrinker
import Mathlib.Tactic.FieldSimp

/-! # Fixed-Gaussian variation of a negative-time physical mean-curvature flow -/

namespace LeanGeometry.Ilmanen1995

open Function Huisken1990 MeasureTheory ProbabilityTheory Set
open scoped ContDiff InnerProductSpace Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "Model" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)
local notation "rho" => fun x ↦ backwardGaussian 2 0 x (-1)

variable {M E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The normalized normal velocity from the physical curvature and normal
position fields. Inverse dilation scales the physical residual. -/
@[expose] public noncomputable def normalizedFlowResidual (H N : ℝ × M → E) (z : ℝ × M) : E :=
  (normalizedFlowFactor z.1)⁻¹ •
    (H (normalizedFlowTime z.1,z.2) + (2 * (-normalizedFlowTime z.1))⁻¹ • N (normalizedFlowTime z.1,z.2))

/-- Its squared norm is the physical squared residual times the remaining
physical time used by the actual cylinder defect integral. -/
public theorem norm_sq_normalizedFlowResidual_eq_normalizedFlowDefectSq
    (H N : ℝ × M → E) (z : ℝ × M) :
    ‖normalizedFlowResidual H N z‖ ^ 2 =
      normalizedFlowDefectSq (fun q ↦ ‖H q + (2 * (-q.1))⁻¹ • N q‖ ^ 2) z := by
  rw [normalizedFlowResidual, normalizedFlowDefectSq, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, inv_pow, normalizedFlowFactor_sq, inv_inv]

private theorem normalizedFlowResidual_eq_scaled_fields (H N : ℝ × M → E) (z : ℝ × M) :
    normalizedFlowResidual H N z =
      (normalizedFlowFactor z.1)⁻¹ • H (normalizedFlowTime z.1,z.2) +
        (1/2 : ℝ) • (normalizedFlowFactor z.1 • N (normalizedFlowTime z.1,z.2)) := by
  let a := normalizedFlowFactor z.1
  let s := -normalizedFlowTime z.1
  have ha : a ≠ 0 := (normalizedFlowFactor_pos z.1).ne'
  have hSq : a ^ 2 = s⁻¹ := normalizedFlowFactor_sq z.1
  have hc : a⁻¹ * (2 * s)⁻¹ = (1/2 : ℝ) * a := by
    rw [mul_inv, ← hSq]
    field_simp
  simp only [normalizedFlowResidual, smul_add, smul_smul]
  rw [show (normalizedFlowFactor z.1)⁻¹ * (2 * (-normalizedFlowTime z.1))⁻¹ = _ from hc]

variable [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [LocallyCompactSpace M]
    [ChartedSpace Plane M] [IsManifold Model ∞ M] [MeasurableSpace M] [BorelSpace M]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 800000 in
/-- The actual normalized Gram kernel of a negative-time physical
mean-curvature flow satisfies the fixed-Gaussian compact test variation.
The physical curvature residual in this identity is the same squared
field used in the parabolic defect cylinder. -/
public theorem time_regular_normalizedFlow_fixedGaussian_gramArea_of_mcf
    {I : Set ℝ} (hI : IsOpen I) {u v : ℝ} (huv : u ≤ v)
    (hWin : Icc (normalizedFlowTime u) (normalizedFlowTime v) ⊆ I)
    (a : ℕ → OpenPartialHomeomorph M Plane) (hCover : (⋃ j, (a j).source) = univ)
    (hChart : ∀ j, ContMDiffOn Model Model ∞ (a j).symm (a j).target)
    (p : ℕ → Plane → M) (hp : ∀ j, Measurable (p j))
    (hInv : ∀ j, EqOn (p j) (a j).symm (a j).target)
    (ha : ∀ j l, ContDiffOn ℝ 2 ((a j).symm.trans (a l)) ((a j).symm.trans (a l)).source)
    (F H N : ℝ × M → E)
    (hTrack : IsProperMap (fun q : Icc (normalizedFlowTime u) (normalizedFlowTime v) × M ↦
      (q.1, F (q.1, q.2))))
    (hF : ∀ j, ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ F (z.1, p j z.2)) (I ×ˢ (a j).target))
    (hFrame : ∀ j z, z ∈ I ×ˢ (a j).target →
      LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun w : ℝ × Plane ↦ F (w.1,p j w.2)) z (0,frame i)))
    (hFlow : ∀ j z, z ∈ Icc (normalizedFlowTime u) (normalizedFlowTime v) ×ˢ (a j).target →
      fderiv ℝ (fun w : ℝ × Plane ↦ F (w.1,p j w.2)) z (1,0) =
        chartMeanCurvatureVector (fun w ↦ F (z.1,p j w)) frame z.2)
    (hH : ContinuousOn H (I ×ˢ (univ : Set M)))
    (hHChart : ∀ j s, s ∈ Icc (normalizedFlowTime u) (normalizedFlowTime v) → ∀ z ∈ (a j).target,
      H (s,p j z) = chartMeanCurvatureVector (fun w ↦ F (s,p j w)) frame z)
    (hN : ContinuousOn N (I ×ˢ (univ : Set M)))
    (hNChart : ∀ j s, s ∈ Icc (normalizedFlowTime u) (normalizedFlowTime v) → ∀ z ∈ (a j).target,
      N (s,p j z) = chartNormalPosition (fun w ↦ F (s,p j w)) frame 0 z)
    (μ : Kernel ℝ M) [IsSFiniteKernel μ]
    (hμ : ∀ s ∈ I, ∀ j, (μ s).restrict (a j).source =
      (volume.withDensity (coareaAreaDensity (fun z ↦ F (s,p j z)) (a j).target)).map (p j))
    {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψComp : HasCompactSupport ψ) :
    let X := normalizedFlowPosition F
    let Z := normalizedFlowResidual H N
    let w (s : ℝ) (x : M) := rho (X (s,x)) * ψ (X (s,x))
    let δ (q : ℝ × M) := ‖H q + (2 * (-q.1))⁻¹ • N q‖ ^ 2
    let d (s : ℝ) (x : M) := rho (X (s,x)) *
      (⟪gradient ψ (X (s,x)), Z (s,x)⟫_ℝ - ψ (X (s,x)) * normalizedFlowDefectSq δ (s,x))
    let ν := normalizedFlowKernel μ
    ContinuousOn (fun s ↦ ∫ x, w s x ∂(ν s)) (Icc u v) ∧
      AbsolutelyContinuousOnInterval (fun s ↦ ∫ x, w s x ∂(ν s)) u v ∧
      (∀ s ∈ Icc u v, Integrable (d s) (ν s)) ∧
      ContinuousOn (fun s ↦ ∫ x, d s x ∂(ν s)) (Icc u v) ∧
      ∀ s ∈ Ioo u v, HasDerivAt (fun t ↦ ∫ x, w t x ∂(ν t))
        (∫ x, d s x ∂(ν s)) s := by
  intro X Z w δ d ν
  let J := normalizedFlowTime ⁻¹' I
  let q (z : ℝ × M) := (normalizedFlowTime z.1,z.2)
  let Hn (z : ℝ × M) := (normalizedFlowFactor z.1)⁻¹ • H (q z)
  let Nn (z : ℝ × M) := normalizedFlowFactor z.1 • N (q z)
  have hTc : Continuous normalizedFlowTime := by unfold normalizedFlowTime; fun_prop
  have hAc : Continuous normalizedFlowFactor := by unfold normalizedFlowFactor; fun_prop
  have hJ : IsOpen J := hI.preimage hTc
  have hWin' {s : ℝ} (hs : s ∈ Icc u v) :
      normalizedFlowTime s ∈ Icc (normalizedFlowTime u) (normalizedFlowTime v) :=
    ⟨normalizedFlowTime_strictMono.monotone hs.1, normalizedFlowTime_strictMono.monotone hs.2⟩
  have hJWin : Icc u v ⊆ J := fun _ hs ↦ hWin (hWin' hs)
  have hChartN (j : ℕ) := material_chart_normalizedFlowPosition hI (a j).open_target frame
    (hF j) (hFrame j) (A := Icc (normalizedFlowTime u) (normalizedFlowTime v))
    (fun z hz ↦ hFlow j z ⟨hz.1.1,hz.2⟩)
  have hFlowN (j : ℕ) (z : ℝ × Plane) (hz : z ∈ Icc u v ×ˢ (a j).target) :
      fderiv ℝ (fun w : ℝ × Plane ↦ X (w.1,p j w.2)) z (1,0) =
        chartMeanCurvatureVector (fun w ↦ X (z.1,p j w)) frame z.2 + (1/2 : ℝ) • X (z.1,p j z.2) :=
    (hChartN j).2.2 z ⟨⟨hWin' hz.1,hJWin hz.1⟩,hz.2⟩
  have hMap : MapsTo q (J ×ˢ (univ : Set M)) (I ×ˢ (univ : Set M)) := fun _ h ↦ ⟨h.1,h.2⟩
  have hQc : Continuous q := (hTc.comp continuous_fst).prodMk continuous_snd
  have hAinv : Continuous (fun z : ℝ × M ↦ (normalizedFlowFactor z.1)⁻¹) :=
    (hAc.comp continuous_fst).inv₀ fun z ↦ (normalizedFlowFactor_pos z.1).ne'
  have hHn : ContinuousOn Hn (J ×ˢ (univ : Set M)) :=
    hAinv.continuousOn.smul (hH.comp hQc.continuousOn hMap)
  have hNn : ContinuousOn Nn (J ×ˢ (univ : Set M)) :=
    (hAc.comp continuous_fst).continuousOn.smul (hN.comp hQc.continuousOn hMap)
  have hHnChart (j : ℕ) (s : ℝ) (hs : s ∈ Icc u v) (z : Plane) (hz : z ∈ (a j).target) :
      Hn (s,p j z) = chartMeanCurvatureVector (fun w ↦ X (s,p j w)) frame z := by
    let t := normalizedFlowTime s
    let f (w : ℝ × Plane) := F (w.1,p j w.2)
    have ht : t ∈ I := hWin (hWin' hs)
    have hAt : DifferentiableAt ℝ f (t,z) :=
      ((hF j).differentiableOn (by norm_num)).differentiableAt ((hI.prod (a j).open_target).mem_nhds
        (show (t,z) ∈ I ×ˢ (a j).target from ⟨ht,hz⟩))
    have hf (e : Plane) : fderiv ℝ (fun w ↦ f (t,w)) z e = fderiv ℝ f (t,z) (0,e) :=
      DFunLike.congr_fun (hAt.hasFDerivAt.comp z (hasFDerivAt_prodMk_right t z)).fderiv e
    have hi : LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun w ↦ f (t,w)) z (frame i)) := by
      simp only [hf]
      exact hFrame j (t,z) ⟨ht,hz⟩
    change (normalizedFlowFactor s)⁻¹ • H (t,p j z) =
      chartMeanCurvatureVector (normalizedFlowFactor s • (fun w ↦ f (t,w))) frame z
    rw [chartMeanCurvatureVector_ambient_smul _ _ _ hi (normalizedFlowFactor_pos s).ne']
    exact congrArg (fun y : E ↦ (normalizedFlowFactor s)⁻¹ • y) (hHChart j t (hWin' hs) z hz)
  have hNnChart (j : ℕ) (s : ℝ) (hs : s ∈ Icc u v) (z : Plane) (hz : z ∈ (a j).target) :
      Nn (s,p j z) =
        (Submodule.span ℝ (range (fun i ↦ fderiv ℝ (fun w ↦ X (s,p j w)) z (frame i))))ᗮ.starProjection
          (X (s,p j z)) := by
    change normalizedFlowFactor s • N (normalizedFlowTime s,p j z) =
      (Submodule.span ℝ (range (fun i ↦ fderiv ℝ (fun w ↦ X (s,p j w)) z (frame i))))ᗮ.starProjection
        (X (s,p j z))
    rw [hNChart j (normalizedFlowTime s) (hWin' hs) z hz]
    have h := (chartNormalPosition_ambient_smul (fun w ↦ F (normalizedFlowTime s,p j w)) frame
      (0 : E) z (normalizedFlowFactor_pos s).ne').symm
    have hFun : normalizedFlowFactor s • (fun w : Plane ↦ F (normalizedFlowTime s,p j w)) =
        (fun w ↦ X (s,p j w)) := rfl
    simpa only [smul_zero, hFun, chartNormalPosition, sub_zero] using h
  have hν (s : ℝ) (hs : s ∈ J) (j : ℕ) : (ν s).restrict (a j).source =
      (volume.withDensity (coareaAreaDensity (fun z ↦ X (s,p j z)) (a j).target)).map (p j) :=
    normalizedFlowKernel_restrict_gramArea μ s F (a j).source (a j).target (p j) (hp j)
      (hμ (normalizedFlowTime s) hs j)
  have hFin (s : ℝ) (hs : s ∈ Icc u v) : IsFiniteMeasureOnCompacts (ν s) := by
    refine { lt_top_of_isCompact := fun B hB ↦ ?_ }
    obtain ⟨C,hC,hle⟩ := exists_uniform_material_mass_le_of_chart_restrict hJ
      (isCompact_singleton (x := s)) (singleton_subset_iff.mpr (hJWin hs)) a hCover p hp hInv X
      (fun l ↦ (hChartN l).1.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)) hν hB
    exact (hle s (mem_singleton s)).trans_lt hC
  have h := time_regular_fixedGaussian_gramArea_of_normalized_mcf hJ huv hJWin
    a hCover hChart p hp hInv ha X Hn Nn (isProperMap_normalizedFlowPosition_track F u v hTrack)
    (fun j ↦ (hChartN j).1) (fun j ↦ (hChartN j).2.1) hFlowN hHn hHnChart hNn hNnChart
    ν hFin hν hψ hψComp
  have hZ (s : ℝ) (x : M) : Hn (s,x) + (1/2 : ℝ) • Nn (s,x) = Z (s,x) :=
    (normalizedFlowResidual_eq_scaled_fields H N (s,x)).symm
  simpa only [hZ, Z, norm_sq_normalizedFlowResidual_eq_normalizedFlowDefectSq] using h

end LeanGeometry.Ilmanen1995
