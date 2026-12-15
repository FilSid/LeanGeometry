module

public import LeanGeometry.Ilmanen1995.GaussianDefectZoom
public import LeanGeometry.Ilmanen1995.NativeGaussianMeasurability
import LeanGeometry.Ilmanen1995.TerminalGaussianDissipation
import LeanGeometry.Ilmanen1995.LowDefectTimeSelection
import LeanGeometry.Ilmanen1995.PrescribedZoomFlowGeometry
import all LeanGeometry.Ilmanen1995.ParabolicDefectEnergy
import Mathlib.Tactic.Positivity

/-! # Good times for the full Gaussian defect on prescribed zooms -/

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

private theorem select_gaussian_times
    {T s : ℝ} (hs : s < 0) {w : ℝ → ℝ≥0∞} (hw : Measurable w)
    (hfin : (∫⁻ u in Ioo 0 T, w u) ≠ ⊤)
    (hT : 0 < T) (k : ℕ → ℝ) (hp : ∀ j, 0 < k j) (hz : Tendsto k atTop (𝓝 0)) :
    ∃ (σ : ℕ → ℕ) (t : ℕ → ℝ), StrictMono σ ∧
      (∀ j : ℕ, t j ∈ Ioc (s - 1 / ((j : ℝ)+1)) s) ∧ Tendsto t atTop (𝓝 s) ∧
      (∀ j, T + k (σ j)^2 * t j ∈ Ioo 0 T) ∧
      Tendsto (fun j ↦ ENNReal.ofReal (k (σ j) ^ 2) * w (T + k (σ j)^2 * t j))
        atTop (𝓝 0) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (eventually_parabolicPreterminalTimeSet_contains_Icc (a := s-1) hT hs k hp hz)
  let ι (j : ℕ) := j + N
  have hι : StrictMono ι := fun _ _ h ↦ Nat.add_lt_add_right h N
  let D (j : ℕ) (u _ : ℝ) := ENNReal.ofReal (k (ι j)^2) * w (T + k (ι j)^2 * u)
  have hD (a : ℝ) (_ : a < s) (R : ℝ) (_ : 0 < R) :
      Tendsto (fun j ↦ ∫⁻ u in Ioc a s, D j u R) atTop (𝓝 0) := by
    refine ((tendsto_setLIntegral_parabolic_preterminal_window
      (a := a) hT hs hw hfin k hp hz).comp hι.tendsto_atTop).congr' ?_
    exact .of_forall fun j ↦ (lintegral_affine_time (s := T) (a := a) (b := s) (hp (ι j)) w).symm
  obtain ⟨φ,t,hφ,hwin,ht,hlim⟩ := exists_lowDefectTime_subsequence D
    (fun _ _ _ _ _ ↦ le_rfl) hD
  refine ⟨ι ∘ φ,t,hι.comp hφ,hwin,ht,fun j ↦ ?_,hlim 1⟩
  apply hN (ι (φ j)) (Nat.le_add_left N (φ j))
  exact ⟨(sub_le_sub_left ((div_le_one (by positivity)).mpr
    (by simp : (1:ℝ) ≤ (j:ℝ)+1)) s).trans (hwin j).1.le,(hwin j).2⟩

/-- The all-space weighted selection of (21) for any prescribed
positive scales tending to zero and any negative reference time.
The selected slices have the raw position and material Gram area of
(3), with no extra time normalization. -/
public theorem exists_gaussian_low_defect_slices_of_slicewise_proper_flow [Nonempty M]
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s,x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0,x)) ⁻¹' Metric.ball y q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    (hT : 0 < T) (k : ℕ → ℝ) (hp : ∀ j, 0 < k j) (hz : Tendsto k atTop (𝓝 0))
    {s : ℝ} (hs : s < 0) :
    ∃ (σ : ℕ → ℕ) (t : ℕ → ℝ) (S : ℕ → ProperImmersedSurfaceSlice M E), StrictMono σ ∧
      (∀ j : ℕ, t j ∈ Ioc (s - 1 / ((j : ℝ)+1)) s) ∧ Tendsto t atTop (𝓝 s) ∧
      (∀ j, (t j < 0 ∧ T + k (σ j)^2 * t j ∈ Ioo 0 T ∧
        (S j).position = (fun x ↦ parabolicMaterialPosition y T (k (σ j)) F (t j,x)) ∧
        (S j).area = parabolicMaterialMeasure T (k (σ j)) (smoothFlowArea F hF) (t j))) ∧
      Tendsto (fun j ↦ (S j).gaussianDefectLIntegral 0 0 (t j)) atTop (𝓝 0) ∧
      ∀ R : ℝ, Tendsto (fun j ↦ (S j).defectLIntegral (-t j) R) atTop (𝓝 0) := by
  obtain ⟨U,hU,_,hb,hi⟩ :=
    gaussian_defect_of_slicewise_proper_flow F hF hImm hProper hFlow y hD hInitial hT
  let w := (Ioo 0 T).indicator (fun u ↦ (U u).gaussianDefectLIntegral y T u)
  have hw : Measurable w :=
    measurable_gaussianDefectLIntegral_of_native_slices F hF hImm hFlow y U hU
  have hfin : (∫⁻ u in Ioo 0 T, w u) ≠ ⊤ := by
    unfold w
    rw [lintegral_indicator measurableSet_Ioo,Measure.restrict_restrict_of_subset Subset.rfl]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hb.trans hi)
  obtain ⟨σ,t,hσ,hwin,ht,hI,hlim⟩ := select_gaussian_times hs hw hfin hT k hp hz
  let u (j : ℕ) := T + k (σ j)^2 * t j
  let S (j : ℕ) := (U (u j)).parabolicZoom y (hp (σ j))
  have hneg (j : ℕ) := (hwin j).2.trans_lt hs
  have hG : Tendsto (fun j ↦ (S j).gaussianDefectLIntegral 0 0 (t j)) atTop (𝓝 0) := by
    refine hlim.congr' (.of_forall fun j ↦ ?_)
    rw [show w (u j) = _ from indicator_of_mem (hI j) _]
    exact ((U (u j)).gaussianDefectLIntegral_parabolicZoom y T (hp (σ j)) (hneg j)).symm
  refine ⟨σ,t,S,hσ,hwin,ht,fun j ↦ ⟨hneg j,hI j,?_⟩,hG,tendsto_defectLIntegral_of_gaussian
    S hs ht hG⟩
  obtain ⟨hX,_,hA⟩ := hU (u j) (Ioo_subset_Ico_self (hI j))
  simp only [S,ProperImmersedSurfaceSlice.parabolicZoom,hX,hA,u,parabolicMaterialPosition,
    parabolicMaterialMeasure,and_self]

end LeanGeometry.Ilmanen1995
