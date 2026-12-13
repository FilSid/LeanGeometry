module

public import LeanGeometry.Ilmanen1995.GaussianCutoffTime
public import LeanGeometry.Ilmanen1995.GramAreaTime
public import LeanGeometry.Ilmanen1995.ProperGaussianPartition
public import LeanGeometry.Ilmanen1995.ProperGaussianDifferential
public import LeanGeometry.Ilmanen1995.MaterialNormalField
public import LeanGeometry.Ilmanen1995.MaterialTranslation
import Mathlib.Tactic.Positivity

/-! # Gaussian bounds of a spacetime-proper smooth material surface flow -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Huisken1990 MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal Manifold MeasureTheory Topology

local notation "Plane" => ℝ × ℝ
local notation "mod" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold mod ∞ M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 1000000 in
/-- The exact normalized compact-cutoff Gaussian inequality on the closed
proper time window. The cutoff mass is absolutely continuous on the same
window. The mean curvature and the normal projection in the defect are
identified with the actual fields in the material charts. -/
public theorem gaussian_normalized_cutoff_of_spacetime_proper_mcf
    {I : Set ℝ} (hI : IsOpen I) {t T : ℝ} (ht : 0 ≤ t) (hT : t < T) (hJ : Icc 0 t ⊆ I)
    (μ : Kernel ℝ M) [IsSFiniteKernel μ] (F : ℝ × M → E)
    (hTrack : IsProperMap (fun q : Icc (0 : ℝ) t × M ↦ (q.1, F (q.1, q.2))))
    (a : ℕ → OpenPartialHomeomorph M Plane) (hCover : (⋃ j, (a j).source) = univ)
    (hchart : ∀ j, ContMDiffOn mod mod ∞ (a j).symm (a j).target)
    (ha : ∀ j l, ContDiffOn ℝ 1 ((a j).symm.trans (a l)) ((a j).symm.trans (a l)).source)
    (p : ℕ → Plane → M) (hp : ∀ j, Measurable (p j)) (hInv : ∀ j, EqOn (p j) (a j).symm (a j).target)
    (hF : ∀ l, ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ F (z.1, p l z.2)) (I ×ˢ (a l).target))
    (hImm : ∀ l z, z ∈ I ×ˢ (a l).target →
      LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun z : ℝ × Plane ↦ F (z.1, p l z.2)) z (0, frame i)))
    (hFlow : ∀ l z, z ∈ Icc 0 t ×ˢ (a l).target →
      fderiv ℝ (fun z : ℝ × Plane ↦ F (z.1, p l z.2)) z (1,0) =
        chartMeanCurvatureVector (fun w ↦ F (z.1,p l w)) frame z.2)
    (hμ : ∀ s ∈ I, ∀ l, (μ s).restrict (a l).source =
      (volume.withDensity (coareaAreaDensity (fun z ↦ F (s,p l z)) (a l).target)).map (p l))
    (hFC : ContinuousOn F (I ×ˢ (univ : Set M)))
    (N H : ℝ × M → E)
    (hNC : ContinuousOn N (I ×ˢ (univ : Set M))) (hHC : ContinuousOn H (I ×ˢ (univ : Set M)))
    (hN : ∀ l s, s ∈ I → ∀ z ∈ (a l).target, N (s,p l z) =
      (Submodule.span ℝ (Set.range (fun i ↦ fderiv ℝ (fun w ↦ F (s,p l w)) z (frame i))))ᗮ.starProjection
        (F (s,p l z)))
    (hH : ∀ l s, s ∈ I → ∀ z ∈ (a l).target, H (s,p l z) =
      fderiv ℝ (fun w : ℝ × Plane ↦ F (w.1,p l w.2)) (s,z) (1,0))
    (j : ℕ) :
    let R := (j : ℝ) + 1
    let Φ (s : ℝ) (x : M) := backwardGaussian 2 T (F (s,x)) s
    let δ (z : ℝ × M) := ‖H z + (2 * (T - z.1))⁻¹ • N z‖ ^ 2
    let d (s : ℝ) (x : M) := ‖F (s,x)‖ ^ 2 + 4 * s
    AbsolutelyContinuousOnInterval (fun s ↦ ∫ x, eckerCutoff 2 R 0 (F (s,x)) s * Φ s x ∂(μ s)) 0 t ∧
    ((∫⁻ x, ENNReal.ofReal (Φ t x) * expandingParabolicCutoff j (d t x) ∂(μ t)) +
      (∫⁻ s in Ioc 0 t, ∫⁻ x, ENNReal.ofReal (Φ s x * δ (s,x)) *
        expandingParabolicCutoff j (d s x) ∂(μ s)) ≤
      ∫⁻ x, ENNReal.ofReal (Φ 0 x) * expandingParabolicCutoff j (d 0 x) ∂(μ 0)) := by
  intro R Φ δ d
  let J := I ∩ Iio T
  let m (z : ℝ × M) := eckerCutoff 2 R 0 (F z) z.1 * Φ z.1 z.2
  let w (z : ℝ × M) := m z * δ z
  have hJO : IsOpen J := hI.inter isOpen_Iio
  have hJJ : Icc 0 t ⊆ J := fun s hs ↦ ⟨hJ hs, hs.2.trans_lt hT⟩
  have hR : 0 ≤ R := by dsimp [R]; positivity
  obtain ⟨n,k,χ,hχ,hχ₀,hχComp,hχSupp,hχD,hOne,hOneY⟩ :=
    exists_material_ecker_partition_of_spacetime_proper F hTrack a hCover hchart p hInv 2 hR T
  let C (i : Fin n) := materialChartCutoff (a (k i)) (χ i)
  have hCl (i : Fin n) : ContDiff ℝ 1 (C i) :=
    contDiff_materialChartCutoff (a (k i)) (χ i) (hχComp i) (hχSupp i)
      ((hχD i (k i)).congr (fun z hz ↦ congrArg (χ i) (hInv (k i) hz).symm))
  have hCp (i : Fin n) : HasCompactSupport (C i) :=
    hasCompactSupport_materialChartCutoff (a (k i)) (χ i) (hχComp i) (hχSupp i)
  have hCU (i : Fin n) : tsupport (C i) ⊆ (a (k i)).target := by
    obtain ⟨_,hC₁,hC₂⟩ := materialChartCutoff_support (a (k i)) (χ i) (hχComp i) (hχSupp i)
    exact hC₁.trans hC₂
  have hCEq (i : Fin n) : EqOn (C i) (χ i ∘ p (k i)) (a (k i)).target := by
    intro z hz
    rw [show C i z = χ i ((a (k i)).symm z) from materialChartCutoff_apply_of_mem_target _ _ hz]
    exact congrArg (χ i) (hInv (k i) hz).symm
  have hδ : ContinuousOn δ (J ×ˢ (univ : Set M)) := by
    have hc : ContinuousOn (fun z : ℝ × M ↦ (2 * (T - z.1))⁻¹) (J ×ˢ (univ : Set M)) :=
      (continuous_const.mul (continuous_const.sub continuous_fst)).continuousOn.inv₀
        (fun z hz ↦ mul_ne_zero (by norm_num) (sub_ne_zero.mpr hz.1.2.ne'))
    exact ((hHC.mono (prod_mono_left inter_subset_left)).add
      (hc.smul (hNC.mono (prod_mono_left inter_subset_left)))).norm.pow 2
  have hM : ContinuousOn m (J ×ˢ (univ : Set M)) := by
    intro z hz
    have hAt := (contDiffAt_eckerGaussianWeight (E := E) 2 R 0 T (z := (F z,z.1)) hz.1.2).continuousAt
    have hInner : ContinuousWithinAt (fun q : ℝ × M ↦ (F q,q.1)) (J ×ˢ univ) z :=
      (hFC.mono (prod_mono_left inter_subset_left) z hz).prodMk continuous_fst.continuousWithinAt
    change ContinuousWithinAt ((fun q : E × ℝ ↦ eckerCutoff 2 R 0 q.1 q.2 *
      backwardGaussian 2 T q.1 q.2) ∘ (fun q : ℝ × M ↦ (F q,q.1))) (J ×ˢ univ) z
    exact hAt.comp_continuousWithinAt (f := fun q : ℝ × M ↦ (F q,q.1)) hInner
  have hMchart (l : ℕ) : ContDiffOn ℝ 1 (fun z : ℝ × Plane ↦ m (z.1, p l z.2)) (J ×ˢ (a l).target) := by
    intro z hz
    have hAt : ContDiffAt ℝ 1 (fun z : ℝ × Plane ↦ (F (z.1, p l z.2), z.1)) z :=
      (((hF l).contDiffAt ((hI.prod (a l).open_target).mem_nhds ⟨hz.1.1, hz.2⟩)).of_le
        (by norm_num : (1 : ℕ∞ω) ≤ 2)).prodMk contDiffAt_fst
    exact ((contDiffAt_eckerGaussianWeight (E := E) 2 R 0 T
      (z := (F (z.1,p l z.2),z.1)) hz.1.2).comp z hAt).contDiffWithinAt
  have hReg (W : ℝ × M → ℝ) (hW : ContinuousOn W (J ×ˢ univ))
      (hS : ∀ s ∈ Icc 0 t, ∀ x ∈ support (fun y ↦ W (s,y)), ∑ i, χ i x = 1) :=
    time_regular_integral_gramArea_of_compact_partition hJO ht hJJ μ F a p hp hInv
      (fun l ↦ (hF l).mono (prod_mono_left inter_subset_left))
      (fun l z hz ↦ hImm l z ⟨hz.1.1,hz.2⟩) (fun s hs ↦ hμ s hs.1)
      k χ C (fun i ↦ (hχ i).measurable) (fun i ↦ (subset_tsupport _).trans (hχSupp i))
      (fun i ↦ (hCl i).continuous) hCp hCU hCEq W hW hS
  obtain ⟨hMInt,hMC,hAC⟩ := hReg m hM hOne
  obtain ⟨hWInt,hWC,_⟩ := hReg w (hM.mul hδ) (fun s hs x hx ↦
    hOne s hs x (fun h ↦ hx (by
      change m (s,x) = 0 at h
      show m (s,x) * δ (s,x) = 0
      rw [h,zero_mul])))
  refine ⟨hAC hMchart, gaussian_integrated_normalized_cutoff_of_mass_deriv
    μ F δ ht hT j (fun _ _ _ ↦ sq_nonneg _) hMInt hWInt hMC hWC ?_⟩
  intro s hs
  have hS : Ioo 0 t ⊆ I := Ioo_subset_Icc_self.trans hJ
  have hδs : Continuous (fun x ↦ δ (s,x)) := continuousOn_univ.mp <|
    hδ.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ ↦ ⟨hJJ (Ioo_subset_Icc_self hs), mem_univ _⟩)
  apply hasDerivAt_localGaussian_gramArea_nonpos_of_compact_partition
    μ F a p hp hInv ha k χ hχ hχ₀ hχComp hχSupp hχD (I := Ioo 0 t) isOpen_Ioo hs
    (fun u hu ↦ hu.2.trans hT) (hFC.mono (prod_mono_left hS)) _ hδs
    (fun l ↦ (hF l).mono (prod_mono_left hS))
    (fun l z hz ↦ hImm l z ⟨hS hz.1, hz.2⟩)
    (fun l z hz ↦ hFlow l z ⟨Ioo_subset_Icc_self hz.1, hz.2⟩)
    (fun u hu ↦ hμ u (hS hu)) (fun u hu ↦ hOne u (Ioo_subset_Icc_self hu))
    (by rw [hCover]; exact subset_univ _)
    (hOneY s (Ioo_subset_Icc_self hs))
  intro l z hz
  dsimp only [δ]
  rw [hH l s (hS hs) z hz, hN l s (hS hs) z hz, hFlow l (s,z) ⟨Ioo_subset_Icc_self hs,hz⟩]

end LeanGeometry.Ilmanen1995
