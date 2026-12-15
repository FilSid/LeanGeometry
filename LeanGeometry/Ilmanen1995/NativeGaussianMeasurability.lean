module

public import LeanGeometry.Ilmanen1995.SlicewiseGaussianDefect
import LeanGeometry.Ilmanen1995.NativeTangentProjection
import all LeanGeometry.Ilmanen1995.NativeFlowCharts
import all LeanGeometry.Ilmanen1995.MaterialNormalField
import LeanGeometry.Ilmanen1995.MaterialMeasureKernel
import LeanGeometry.Ilmanen1995.MaterialKernelCompactMass
import LeanGeometry.Ilmanen1995.SmoothMaterialImmersionCharts
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! # Measurability of the Gaussian defect across unrelated slice charts -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Huisken1990
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "frame" => (![(1,0), (0,1)] : Fin 2 → Plane)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open ProbabilityTheory

set_option maxHeartbeats 800000 in
/-- The time integrand of the Gaussian defect is measurable after
extension by zero. No measurability of the choice of slice charts
or of the material map outside the flow interval is needed. -/
public theorem measurable_gaussianDefectLIntegral_of_native_slices [Nonempty M]
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s)
    (y : E)
    (S : ℝ → ProperImmersedSurfaceSlice M E)
    (hS : ∀ s ∈ Ico 0 T, (S s).position = (fun x ↦ F (s,x)) ∧
      (S s).meanCurvature = materialImmersionMeanCurvature (fun w ↦ F (s,w)) ∧
      (S s).area = smoothFlowArea F hF s) :
    Measurable ((Ioo 0 T).indicator (fun s ↦ (S s).gaussianDefectLIntegral y T s)) := by
  classical
  let I := Ioo 0 T
  have hI : IsOpen I := isOpen_Ioo
  have hInt := hF.mono (prod_mono Ioo_subset_Ico_self (Subset.refl univ))
  obtain ⟨hSpace,center,p,hCover,_,ha,hp,hInv,hC,hFrame,_⟩ :=
    exists_nativeFlowCharts_on F I hI hInt
      (fun s hs ↦ hImm _ (Ioo_subset_Ico_self hs)) Subset.rfl hFlow
  let a (i : ℕ) := chartAt Plane (center i)
  have hCov (x : M) : ∃ i, x ∈ (a i).source :=
    mem_iUnion.mp (show x ∈ ⋃ i, (a i).source from hCover.symm ▸ mem_univ _)
  obtain ⟨N₀,H₀,hN₀,hH₀,hNChart,hHChart,_⟩ := exists_materialNormalPosition_velocity
    hI a p hInv (fun i j ↦ (ha i j).of_le (by norm_num)) hCov F y hC hFrame
  obtain ⟨μ,hm,hμ⟩ := exists_material_gramArea_kernel_restrict hI a
    (fun i j ↦ (ha i j).of_le (by norm_num)) p hp hInv F (fun i ↦ (hC i).of_le (by norm_num))
  let : IsSFiniteKernel μ := hm
  let J := I ×ˢ (univ : Set M)
  let G := J.piecewise F (fun _ ↦ 0)
  let N := J.piecewise N₀ (fun _ ↦ 0)
  let H := J.piecewise H₀ (fun _ ↦ 0)
  have hJ : MeasurableSet J := hI.measurableSet.prod MeasurableSet.univ
  have hG : Measurable G := hInt.continuousOn.measurable_piecewise continuousOn_const hJ
  have hN : Measurable N := hN₀.measurable_piecewise continuousOn_const hJ
  have hH : Measurable H := hH₀.measurable_piecewise continuousOn_const hJ
  have hW : Measurable (fun z : ℝ × M ↦ ENNReal.ofReal
      (gaussianDefectIntegrand T z.1 (G z - y) (H z) (N z))) := by
    unfold gaussianDefectIntegrand
    exact ((measurable_backwardGaussian_two T (hG.sub_const y)).mul (by fun_prop)).ennreal_ofReal
  convert (hW.lintegral_kernel_prod_right' (κ := μ)).indicator hI.measurableSet using 1
  funext s
  by_cases hs : s ∈ I
  · rw [indicator_of_mem hs,indicator_of_mem hs]
    obtain ⟨hX,hV,hA⟩ := hS s (Ioo_subset_Ico_self hs)
    have hSame : μ s = smoothFlowArea F hF s := by
      apply measure_eq_of_restrict_countable_cover_eq (fun l ↦ (a l).source)
        (fun l ↦ (a l).open_source.measurableSet)
      · rw [hCover,Measure.restrict_univ]
      · rw [hCover,Measure.restrict_univ]
      · intro i
        exact (hμ s hs i).trans (((smoothFlowArea_spec F hF (Ioo_subset_Ico_self hs))
          (center i)).trans (chartImmersionArea_eq_of_inverse (a i) _ _ (hInv i))).symm
    unfold ProperImmersedSurfaceSlice.gaussianDefectLIntegral
    rw [hA,hSame]
    apply lintegral_congr
    intro x
    have hx : (s,x) ∈ J := ⟨hs,mem_univ _⟩
    obtain ⟨i,hi⟩ := hCov x
    have hz := (a i).map_source hi
    have hxi := (hInv i hz).trans ((a i).left_inv hi)
    have hNormal := hNChart i s hs (a i x) hz
    have hMean := hHChart i s hs (a i x) hz
    have hd := (((hC i).differentiableOn (by decide)).differentiableAt
      ((hI.prod (a i).open_target).mem_nhds (show (s,a i x) ∈ I ×ˢ (a i).target from ⟨hs,hz⟩)))
    rw [← deriv_materialTime_eq hd] at hMean
    simp only [hxi,(hFlow s hs x).deriv] at hMean
    have he : (fun w ↦ F (s,p i w)) =ᶠ[𝓝 (a i x)] (S s).position ∘ (a i).symm := by
      rw [hX]
      exact ((a i).open_target.eventually_mem hz).mono fun w hw ↦
        congrArg (fun z ↦ F (s,z)) (hInv i hw)
    have hTan := (S s).tangentPlane_val_eq_native
      (by rw [hX]; exact (hSpace s hs).of_le (by simp))
      (by rw [hX]; exact hImm _ (Ioo_subset_Ico_self hs)) (center i) hi
    rw [hxi,tangentSpan_eq_range,he.fderiv_eq (𝕜 := ℝ),Submodule.starProjection_orthogonal_val,
      ← hTan] at hNormal
    simp only [G,H,N,piecewise_eq_of_mem _ _ _ hx,hNormal,hMean,hX,hV]
  · rw [indicator_of_notMem hs,indicator_of_notMem hs]

end LeanGeometry.Ilmanen1995
