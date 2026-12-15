module

public import LeanGeometry.Ilmanen1995.PerturbedGaussianWindow
public import LeanGeometry.Ilmanen1995.NativeIntegralCurvature
import all LeanGeometry.Ilmanen1995.NativeGaussianWindow
import all LeanGeometry.Ilmanen1995.SlicewiseFlowDissipation
import all LeanGeometry.Ilmanen1995.SlicewiseGaussianMass
import all LeanGeometry.Ilmanen1995.OneSidedParticleMass
import all LeanGeometry.Ilmanen1995.TerminalGaussianDissipation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Full Gaussian dissipation from properness on individual slices -/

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

private theorem native_dissipation_at_zero [Nonempty M]
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s,x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0,x)) ⁻¹' Metric.ball y q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    (S : ℝ → ProperImmersedSurfaceSlice M E)
    (hS : ∀ s ∈ Ico 0 T, (S s).position = (fun x ↦ F (s,x)) ∧
      (S s).meanCurvature = materialImmersionMeanCurvature (fun w ↦ F (s,w)) ∧
      (S s).area = smoothFlowArea F hF s)
    {b τ : ℝ} (hb : 0 < b) (hbT : b < T) (hbτ : b < τ) :
    let Z (s : ℝ) := ∫⁻ x, ENNReal.ofReal (backwardGaussian 2 τ (F (s,x)-y) s)
        ∂smoothFlowArea F hF s
    Z b + (∫⁻ s in Ioc 0 b, (S s).gaussianDefectLIntegral y τ s) ≤ Z 0 := by
  intro Z
  have ht := hb.trans hbτ
  have hf : Z 0 ≠ ⊤ := ((gaussian_mass_and_dissipation_of_slicewise_proper_flow F hF hImm
    le_rfl le_rfl ht (hb.trans hbT) hProper hFlow y hD hInitial).1.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨u,hu,hwin,hlim⟩ := exists_seq_strictAnti_tendsto' hb
  let P (s : ℝ) := (S s).gaussianDefectLIntegral y τ s
  have hUnion : Ioc 0 b = ⋃ n, Ioc (u n) b := by
    ext s
    constructor
    · intro hs
      obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds hs.1)).exists
      exact mem_iUnion.mpr ⟨n,hn,hs.2⟩
    · intro hs
      obtain ⟨n,hn⟩ := mem_iUnion.mp hs
      exact ⟨(hwin n).1.trans hn.1,hn.2⟩
  have hmono : Monotone (fun n ↦ Ioc (u n) b) :=
    fun _ _ h ↦ Ioc_subset_Ioc_left (hu.antitone h)
  rw [hUnion,setLIntegral_iUnion_of_directed _ hmono.directed_le,ENNReal.add_iSup]
  refine iSup_le fun n ↦ ?_
  rw [← ENNReal.ofReal_toReal hf]
  refine le_of_initial_normalizations (hwin n).1 ((hwin n).2.trans hbτ) _ fun v hv ↦ ?_
  have hvτ := (hv.2.trans (hwin n).2).trans hbτ
  have hcut : (∫⁻ s in Ioc (u n) b, P s) ≤ ∫⁻ s in Ioc v b, P s :=
    lintegral_mono' (Measure.restrict_mono (Ioc_subset_Ioc_left hv.2.le) le_rfl) le_rfl
  refine (add_le_add le_rfl hcut).trans ((native_dissipation F hF hImm hProper hFlow y
    hD hInitial S hS hv.1 (hv.2.trans (hwin n).2).le hbT hbτ).trans ?_)
  have hstart := lintegral_backwardGaussian_zero_le_of_two
    (smoothFlowArea F hF 0) (fun x ↦ F (0,x)-y) ht (le_of_eq (ENNReal.ofReal_toReal hf).symm)
  dsimp only
  rw [lintegral_backwardGaussian_two_eq_normalized (smoothFlowArea F hF v)
    (fun x ↦ F (v,x)-y) τ v]
  refine ((mul_le_mul_right ((initial_particle_mass_le F hv.1 ((hv.2.trans (hwin n).2).trans hbT) hvτ hF
    (fun s hs ↦ hImm _ (Ioo_subset_Ico_self hs)) hFlow y).trans hstart) _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by have h := sub_pos.mpr hvτ; positivity)]
  congr 1
  have h := sub_pos.mpr hvτ
  field_simp
  ring

/-- Integrated monotonicity before an arbitrary pole, which may lie
beyond the domain of the flow. It holds for every choice of native
slices with the stated position, mean curvature and area. -/
public theorem gaussian_window_of_slicewise_proper_flow [Nonempty M]
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s,x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0,x)) ⁻¹' Metric.ball y q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    (S : ℝ → ProperImmersedSurfaceSlice M E)
    (hS : ∀ s ∈ Ico 0 T, (S s).position = (fun x ↦ F (s,x)) ∧
      (S s).meanCurvature = materialImmersionMeanCurvature (fun w ↦ F (s,w)) ∧
      (S s).area = smoothFlowArea F hF s)
    {a b τ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b < T) (hb : b < τ) :
    let Z (s : ℝ) := ∫⁻ x, ENNReal.ofReal (backwardGaussian 2 τ (F (s,x)-y) s)
        ∂smoothFlowArea F hF s
    Z b + (∫⁻ s in Ioc a b, (S s).gaussianDefectLIntegral y τ s) ≤ Z a := by
  intro Z
  rcases hab.eq_or_lt with e|hab'
  · subst b
    simp
  rcases ha.eq_or_lt with e|ha'
  · subst a
    exact native_dissipation_at_zero F hF hImm hProper hFlow y hD hInitial S hS hab' hbT hb
  exact native_dissipation F hF hImm hProper hFlow y hD hInitial S hS ha' hab hbT hb

/-- Integrated version of the monotonicity estimate with the full
shrinker defect and the actual initial mass. Each slice is proper. The
equation is only used on the interior in time. The last bound includes
the entire preterminal interval, without a terminal slice. -/
public theorem gaussian_defect_of_slicewise_proper_flow [Nonempty M]
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s,x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0,x)) ⁻¹' Metric.ball y q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    (hT : 0 < T) :
    let μ := smoothFlowArea F hF
    let Z (s : ℝ) := ∫⁻ x, ENNReal.ofReal (backwardGaussian 2 T (F (s,x)-y) s) ∂μ s
    ∃ S : ℝ → ProperImmersedSurfaceSlice M E,
      (∀ s ∈ Ico 0 T, (S s).position = (fun x ↦ F (s,x)) ∧
        (S s).meanCurvature = materialImmersionMeanCurvature (fun w ↦ F (s,w)) ∧
        (S s).area = μ s) ∧
      (∀ a b : ℝ, 0 ≤ a → a ≤ b → b < T →
        Z b + (∫⁻ s in Ioc a b, (S s).gaussianDefectLIntegral y T s) ≤ Z a) ∧
      (∫⁻ s in Ioo 0 T, (S s).gaussianDefectLIntegral y T s) ≤ Z 0 ∧
      Z 0 ≤ ENNReal.ofReal D := by
  intro μ Z
  obtain ⟨S,hS⟩ := exists_smooth_slices F hF hImm hProper hT
  have hd (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) :
      Z b + (∫⁻ s in Ioc a b, (S s).gaussianDefectLIntegral y T s) ≤ Z a := by
    exact gaussian_window_of_slicewise_proper_flow F hF hImm hProper hFlow y hD hInitial
      S hS ha hab hb hb
  refine ⟨S,hS,hd,lintegral_preterminal_le (fun b hb ↦ ?_),
    (gaussian_mass_and_dissipation_of_slicewise_proper_flow F hF hImm
      le_rfl le_rfl hT hT hProper hFlow y hD hInitial).1⟩
  exact (le_add_left le_rfl).trans (hd _ _ le_rfl hb.1 hb.2)

end LeanGeometry.Ilmanen1995
