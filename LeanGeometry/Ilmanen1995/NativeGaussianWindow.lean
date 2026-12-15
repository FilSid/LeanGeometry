module

public import LeanGeometry.Ilmanen1995.SlicewiseFlowDissipation
public import LeanGeometry.Ilmanen1995.PerturbedGaussianWindow
import all LeanGeometry.Ilmanen1995.PerturbedGaussianWindow
import all LeanGeometry.Ilmanen1995.GaussianTestCorrection
import all LeanGeometry.Ilmanen1995.NativeParticleDissipation
import all LeanGeometry.Ilmanen1995.SlicewiseNativeGeometry
import Mathlib.Tactic.Positivity

/-! # Slicewise estimates in the native material flow -/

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

omit [MeasurableSpace E] [BorelSpace E] in
private theorem exists_smooth_slices [Nonempty M]
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s,x)))
    (hT : 0 < T) :
    ∃ S : ℝ → ProperImmersedSurfaceSlice M E, ∀ s ∈ Ico 0 T,
      (S s).position = (fun x ↦ F (s,x)) ∧
      (S s).meanCurvature = materialImmersionMeanCurvature (fun w ↦ F (s,w)) ∧
      (S s).area = smoothFlowArea F hF s := by
  have h (s : ℝ) (hs : s ∈ Ico 0 T) := exists_native_proper_slice (fun x ↦ F (s,x))
    ((contMDiff_nativeFlowSlice hF s hs).of_le (by simp)) (hImm s hs)
    (hProper s hs) _ (smoothFlowArea_spec F hF hs)
  let S (s : ℝ) := if hs : s ∈ Ico 0 T then (h s hs).choose else (h 0 ⟨le_rfl,hT⟩).choose
  refine ⟨S,fun s hs ↦ ?_⟩
  rw [show S s = (h s hs).choose from dite_eq_left hs]
  exact ⟨(h s hs).choose_spec.1,(h s hs).choose_spec.2.1,(h s hs).choose_spec.2.2.1⟩

private theorem GaussianAdmissible.native_estimate [Nonempty M]
    {f : E → ℝ} {c₀ K ε : ℝ} (h : GaussianAdmissible f c₀ K ε)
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
    {a b τ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbT : b < T) (hb : b < τ) :
    let A (s : ℝ) := ∫⁻ x, ENNReal.ofReal (backwardGaussian 2 τ (F (s,x)-y) s *
      (c₀ + f ((Real.sqrt (τ-s))⁻¹ • (F (s,x)-y)))) ∂smoothFlowArea F hF s
    A b + (∫⁻ s in Ioc a b, (S s).gaussianDefectLIntegral y τ s) ≤
      A a + ENNReal.ofReal (ε * (D/(τ-b)) * (b-a)) := by
  have hInt := hF.mono (prod_mono Ioo_subset_Ico_self (Subset.refl univ))
  have hRank := fun s (hs : s ∈ Ioo 0 T) ↦ hImm s (Ioo_subset_Ico_self hs)
  obtain ⟨c,p,G,V,hCover,hp,hGM,hVM,hG,hV,hC,hFrame,hVel,hMCF,hA⟩ :=
    exists_native_particle_representatives F isOpen_Ioo hInt hRank Subset.rfl hFlow
  let μ := smoothFlowArea F hF
  have hsub : Icc a b ⊆ Ioo 0 T := fun _ h ↦ ⟨ha.trans_le h.1,h.2.trans_lt hbT⟩
  have hArea (s : ℝ) (hs : s ∈ Icc a b) (i : ℕ) :
      (μ s).restrict (c i).source = (volume.withDensity
        (coareaAreaDensity (fun z ↦ G (s,p i z)) (c i).target)).map (p i) := by
    have he : μ s = smoothFlowArea F hInt s :=
      (smoothFlowArea_spec F hF (Ioo_subset_Ico_self (hsub hs))).measure_eq
        (smoothFlowArea_spec F hInt (hsub hs))
    rw [he]
    exact hA s (hsub hs) i
  have hslices (s : ℝ) (hs : s ∈ Icc a b) : (S s).position = (fun x ↦ G (s,x)) ∧
      (S s).meanCurvature = (fun x ↦ V (s,x)) ∧ (S s).area = μ s := by
    obtain ⟨hx,hv,hm⟩ := hS _ (Ioo_subset_Ico_self (hsub hs))
    exact ⟨hx.trans (funext (hG s (hsub hs))).symm,hv.trans (funext (hV s (hsub hs))).symm,hm⟩
  have hw (s : ℝ) (hs : s ∈ Icc a b) :
      (∫⁻ x, ENNReal.ofReal (backwardGaussian 2 τ (G (s,x)-y) s) ∂μ s) ≤ ENNReal.ofReal D := by
    simp only [hG _ (hsub hs)]
    have ht := (hsub hs).2
    exact (gaussian_mass_and_dissipation_of_slicewise_proper_flow F hF hImm
      (hsub hs).1.le le_rfl (hs.2.trans_lt hb) ht hProper hFlow y hD hInitial).1
  have h₁ := h.estimate isOpen_Ioo hab hb hsub c hCover p hp G V hGM hVM hC hFrame
    (fun i z hz ↦ hVel i z ⟨hsub hz.1,hz.2⟩) (fun i z hz ↦ hMCF i z ⟨hsub hz.1,hz.2⟩)
    μ hArea S hslices y hD hw
  simpa only [hG _ (hsub (left_mem_Icc.mpr hab)),hG _ (hsub (right_mem_Icc.mpr hab))] using h₁

private theorem gaussianAdmissible_zero (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    GaussianAdmissible (0 : E → ℝ) 1 1 0 := by
  refine ⟨contDiff_const,HasCompactSupport.zero,le_rfl,fun x ↦ ?_⟩
  simp

private theorem native_dissipation [Nonempty M]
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
    {a b τ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbT : b < T) (hb : b < τ) :
    let Z (s : ℝ) := ∫⁻ x, ENNReal.ofReal (backwardGaussian 2 τ (F (s,x)-y) s)
        ∂smoothFlowArea F hF s
    Z b + (∫⁻ s in Ioc a b, (S s).gaussianDefectLIntegral y τ s) ≤ Z a := by
  simpa using (gaussianAdmissible_zero E).native_estimate F hF hImm hProper hFlow
    y hD hInitial S hS ha hab hbT hb

end LeanGeometry.Ilmanen1995
