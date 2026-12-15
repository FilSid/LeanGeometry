module

public import LeanGeometry.Ilmanen1995.GaussianExhaustion
public import LeanGeometry.Ilmanen1995.LowDefectSurfaceSlice
import all LeanGeometry.Ilmanen1995.PerturbedParticleBalance
import all LeanGeometry.Ilmanen1995.PerturbedGaussianSlice
import all LeanGeometry.Ilmanen1995.GaussianTestCorrection
import all LeanGeometry.Ilmanen1995.SlicewiseGaussianFlux
import all LeanGeometry.Ilmanen1995.WeakShrinkerRadialMonotonicity
import all LeanGeometry.Ilmanen1995.SlicewiseGaussianVariation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Gaussian defect and test control on compact subintervals -/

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

/-- The full Gaussian integral of the squared shrinker defect with
pole (y,T), evaluated on the physical slice at s < T. -/
@[expose] public noncomputable def ProperImmersedSurfaceSlice.gaussianDefectLIntegral
    (S : ProperImmersedSurfaceSlice M E) (y : E) (T s : ℝ) :=
  ∫⁻ x, ENNReal.ofReal (gaussianDefectIntegrand T s (S.position x-y) (S.meanCurvature x)
    ((S.position x-y) - (S.tangentPlane x).val (S.position x-y))) ∂S.area

set_option maxHeartbeats 800000 in
private theorem GaussianAdmissible.estimate
    {f : E → ℝ} {c₀ K ε : ℝ} (h : GaussianAdmissible f c₀ K ε)
    {a b T : ℝ} {I : Set ℝ} (hI : IsOpen I) (hab : a ≤ b) (hb : b < T) (hSub : Icc a b ⊆ I)
    (c : ℕ → OpenPartialHomeomorph M Plane) (hc : ⋃ i, (c i).source = univ)
    (p : ℕ → Plane → M) (hp : ∀ i, Measurable (p i))
    (F V : ℝ × M → E) (hFM : Measurable F) (hVM : Measurable V)
    (hF : ∀ i, ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ F (z.1,p i z.2)) (I ×ˢ (c i).target))
    (hImm : ∀ i z, z ∈ I ×ˢ (c i).target →
      LinearIndependent ℝ (fun j ↦ fderiv ℝ (fun q : ℝ × Plane ↦ F (q.1,p i q.2)) z (0,frame j)))
    (hV : ∀ i z, z ∈ Icc a b ×ˢ (c i).target →
      V (z.1,p i z.2) = fderiv ℝ (fun q : ℝ × Plane ↦ F (q.1,p i q.2)) z (1,0))
    (hFlow : ∀ i z, z ∈ Icc a b ×ˢ (c i).target →
      V (z.1,p i z.2) = chartMeanCurvatureVector (fun v ↦ F (z.1,p i v)) frame z.2)
    (μ : ℝ → Measure M) (hμ : ∀ s ∈ Icc a b, ∀ i, (μ s).restrict (c i).source =
      (volume.withDensity (coareaAreaDensity (fun z ↦ F (s,p i z)) (c i).target)).map (p i))
    (S : ℝ → ProperImmersedSurfaceSlice M E)
    (hS : ∀ s ∈ Icc a b, (S s).position = (fun x ↦ F (s,x)) ∧
      (S s).meanCurvature = (fun x ↦ V (s,x)) ∧ (S s).area = μ s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hMass : ∀ s ∈ Icc a b,
      (∫⁻ x, ENNReal.ofReal (backwardGaussian 2 T (F (s,x)-y) s) ∂μ s) ≤ ENNReal.ofReal D) :
    let A (s : ℝ) := ∫⁻ x, ENNReal.ofReal (backwardGaussian 2 T (F (s,x)-y) s *
      (c₀ + f ((Real.sqrt (T-s))⁻¹ • (F (s,x)-y)))) ∂μ s
    A b + (∫⁻ s in Ioc a b, (S s).gaussianDefectLIntegral y T s) ≤
      A a + ENNReal.ofReal (ε * (D/(T-b)) * (b-a)) := by
  intro A
  let B (s : ℝ) := ∫⁻ x, ENNReal.ofReal (backwardGaussian 2 T (F (s,x)-y) s / (T-s)) ∂μ s
  let G (s : ℝ) := ∫⁻ x, ENNReal.ofReal (backwardGaussian 2 T (F (s,x)-y) s *
    perturbedLoss f c₀ K (T-s) (F (s,x)-y) (V (s,x))) ∂μ s
  let L (s : ℝ) := (S s).gaussianDefectLIntegral y T s
  have ht := sub_pos.mpr hb
  have hB (s : ℝ) (hs : s ∈ Icc a b) : B s ≤ ENNReal.ofReal (D/(T-b)) := by
    have ht' := sub_pos.mpr (hs.2.trans_lt hb)
    simp only [B,div_eq_inv_mul,ENNReal.ofReal_mul (inv_nonneg.mpr ht'.le),
      ENNReal.ofReal_mul (inv_nonneg.mpr ht.le)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul (ENNReal.ofReal_le_ofReal
      (by simpa only [one_div] using one_div_le_one_div_of_le ht (sub_le_sub_left hs.2 T)))
      (hMass s hs) zero_le zero_le
  have hi : (∫⁻ s in Ioc a b, B s) ≤ ENNReal.ofReal (D/(T-b)) * ENNReal.ofReal (b-a) := by
    rw [← Real.volume_Ioc,← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_Ioc fun s hs ↦ hB s (Ioc_subset_Icc_self hs)
  have hpt (s : ℝ) (hs : s ∈ Ioc a b) : ENNReal.ofReal (K-ε)*B s + L s ≤ G s := by
    have hm := Ioc_subset_Icc_self hs
    obtain ⟨hx,hv,ha⟩ := hS s hm
    have hr := h.slice_estimate (S s) y (hs.2.trans_lt hb)
    simp only [L,ProperImmersedSurfaceSlice.gaussianDefectLIntegral,gaussianDefectIntegrand,
      hx,hv,ha] at hr ⊢
    exact hr ((hB s hm).trans_lt ENNReal.ofReal_lt_top)
  let Z := ∫⁻ s in Ioc a b, B s
  have hL : ENNReal.ofReal (K-ε)*Z + (∫⁻ s in Ioc a b, L s) ≤ ∫⁻ s in Ioc a b, G s := by
    unfold Z
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (le_lintegral_add _ _).trans (setLIntegral_mono' measurableSet_Ioc hpt)
  have hbal := h.material_balance hI hab hb hSub c hc p hp F V hFM hVM hF hImm hV hFlow μ hμ y
  simp only [ENNReal.ofReal_mul h.constants.2,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hbal
  change A b + (∫⁻ s in Ioc a b, G s) ≤ A a + ENNReal.ofReal K * Z at hbal
  have hk : ENNReal.ofReal K = ENNReal.ofReal (K-ε) + ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add h.constants.1 h.2.2.1,sub_add_cancel]
  have hfin : Z ≠ ⊤ := (hi.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ENNReal.ofReal_lt_top)).ne
  have hle : A b + (∫⁻ s in Ioc a b, L s) ≤ A a + ENNReal.ofReal ε * Z := by
    refine ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
      (a := ENNReal.ofReal (K-ε))) ?_
    rw [hk,add_mul] at hbal
    rw [add_assoc,add_comm _ (ENNReal.ofReal (K-ε)*Z),add_assoc (A a),
      add_comm (ENNReal.ofReal ε * Z)]
    exact (add_le_add le_rfl hL).trans hbal
  refine hle.trans (add_le_add le_rfl ((mul_le_mul_right hi _).trans_eq ?_))
  rw [← mul_assoc,← ENNReal.ofReal_mul h.2.2.1,
    ← ENNReal.ofReal_mul (mul_nonneg h.2.2.1 (div_nonneg hD ht.le))]

end LeanGeometry.Ilmanen1995
