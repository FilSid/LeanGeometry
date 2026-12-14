module

public import LeanGeometry.Ilmanen1995.NativeIntegralCurvature
import all LeanGeometry.Ilmanen1995.NativeParticleDissipation
import all LeanGeometry.Ilmanen1995.OneSidedParticleMass
import all LeanGeometry.Ilmanen1995.SlicewiseNativeGeometry
import all LeanGeometry.Ilmanen1995.SlicewiseGaussianMass
import LeanGeometry.Ilmanen1995.MaterialParticleDissipation
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scale-independent Gaussian control for slicewise proper flows -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Huisken1990
open scoped ContDiff ENNReal Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

private theorem le_of_initial_normalizations {T b D : ℝ} (hb : 0 < b) (hT : b < T)
    (m : ℝ≥0∞) (h : ∀ u ∈ Ioo 0 b, m ≤ ENNReal.ofReal (T / (T-u) * D)) :
    m ≤ ENNReal.ofReal D := by
  have ht := hb.trans hT
  have hc : ContinuousAt (fun u ↦ T / (T-u) * D) 0 :=
    (continuousAt_const.div (continuousAt_const.sub continuousAt_id)
      (by simp [ht.ne'])).mul continuousAt_const
  have he : T / (T-0) * D = D := by rw [sub_zero,div_self ht.ne',one_mul]
  have hlim := ENNReal.tendsto_ofReal (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  exact (ge_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsGT hb) h)).trans_eq
    (congrArg ENNReal.ofReal he)

private theorem dissipation_from_positive_times {a b T D : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : 0 < b) (hD : 0 ≤ D) (A : ℝ≥0∞) (P : ℝ → ℝ≥0∞)
    (h : ∀ u ∈ Ioc 0 b, A + (∫⁻ s in Ioc u b, P s) ≤ ENNReal.ofReal (4 * Real.pi * (T-u) * D)) :
    A + (∫⁻ s in Ioc a b, P s) ≤ ENNReal.ofReal (4 * Real.pi * (T-a) * D) := by
  rcases ha.eq_or_lt with e|ha
  · subst a
    obtain ⟨u,hu,hwin,ht⟩ := exists_seq_strictAnti_tendsto' hb
    have hUnion : Ioc 0 b = ⋃ n, Ioc (u n) b := by
      ext s
      constructor
      · intro hs
        obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hs.1)).exists
        exact mem_iUnion.mpr ⟨n,hn,hs.2⟩
      · intro hs
        obtain ⟨n,hn⟩ := mem_iUnion.mp hs
        exact ⟨(hwin n).1.trans hn.1,hn.2⟩
    have hmono : Monotone (fun n ↦ Ioc (u n) b) :=
      fun _ _ h ↦ Ioc_subset_Ioc_left (hu.antitone h)
    rw [hUnion,setLIntegral_iUnion_of_directed _ hmono.directed_le,ENNReal.add_iSup]
    exact iSup_le fun n ↦ (h _ (Ioo_subset_Ioc_self (hwin n))).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_left (hwin n).1.le T) (by positivity)) hD))
  · exact h a ⟨ha,hab⟩

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E]

/-- The normalized mass at time `b` is bounded by the initial centered
area ratio. Starting the unnormalized particle estimate at any `a ≤ b`
therefore costs only the remaining pole time `τ-a`. The pole need not
belong to the flow domain. Neither a genus bound nor properness of the
spacetime map is required. The immersion is smooth on `[0,T)` and the
velocity equation is used only on `(0,T)`. -/
public theorem gaussian_mass_and_dissipation_of_slicewise_proper_flow
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    {a b τ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hτ : b < τ) (hbT : b < T)
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s,x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0,x)) ⁻¹' Metric.ball y q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2)) :
    let H (s : ℝ) (x : M) := materialImmersionMeanCurvature (fun w ↦ F (s,w)) x
    let μ := smoothFlowArea F hF
    let w (s : ℝ) (x : M) := backwardGaussian 0 τ (F (s,x)-y) s
    (∫⁻ x, ENNReal.ofReal (backwardGaussian 2 τ (F (b,x)-y) b) ∂μ b) ≤ ENNReal.ofReal D ∧
    (∫⁻ x, ENNReal.ofReal (w b x) ∂μ b) +
      (∫⁻ s in Ioc a b, ∫⁻ x, ENNReal.ofReal (w s x * ‖H s x‖ ^ 2 / 2) ∂μ s) ≤
        ENNReal.ofReal (4 * Real.pi * (τ-a) * D) := by
  intro H μ w
  have hb := ha.trans hab
  have h₀ : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl,hb.trans_lt hbT⟩
  have hZ := lintegral_backwardGaussian_zero_le_of_area_ratio (μ 0) (fun x ↦ F (0,x))
    (contMDiff_nativeFlowSlice hF 0 h₀).continuous.measurable y (hb.trans_lt hτ) hD
    (by simpa only [μ,Set.preimage,Metric.mem_ball,dist_eq_norm] using hInitial)
  rcases hb.eq_or_lt with e|hb
  · subst b
    have ha₀ := le_antisymm hab ha
    subst a
    constructor
    · rw [lintegral_backwardGaussian_two_eq_normalized]
      refine (mul_le_mul_right hZ _).trans_eq ?_
      have hc : 0 < 4 * Real.pi * (τ-0) := mul_pos (by positivity) (sub_pos.mpr hτ)
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),inv_mul_cancel_left₀ hc.ne']
    · simpa [w] using hZ
  cases isEmpty_or_nonempty M with
  | inl h => simp [Measure.eq_zero_of_isEmpty]
  | inr h =>
    have hInt := hF.mono (prod_mono Ioo_subset_Ico_self (Subset.refl univ))
    have hRank := fun s (hs : s ∈ Ioo 0 T) ↦ hImm s (Ioo_subset_Ico_self hs)
    obtain ⟨c,p,G,V,hCover,hp,hGM,hVM,hG,hV,hC,hFrame,hVel,hMCF,hA⟩ :=
      exists_native_particle_representatives F isOpen_Ioo hInt hRank Subset.rfl hFlow
    have he (s : ℝ) (hs : s ∈ Ioo 0 T) : μ s = smoothFlowArea F hInt s :=
      (smoothFlowArea_spec F hF (Ioo_subset_Ico_self hs)).measure_eq (smoothFlowArea_spec F hInt hs)
    have hArea (s : ℝ) (hs : s ∈ Ioo 0 T) (i : ℕ) :
        (μ s).restrict (c i).source = (volume.withDensity
          (coareaAreaDensity (fun z ↦ G (s,p i z)) (c i).target)).map (p i) := by
      rw [he s hs]
      exact hA s hs i
    have hSlices (s : ℝ) (hs : s ∈ Ioo 0 T) : ∃ S : ProperImmersedSurfaceSlice M E,
        S.position = (fun x ↦ G (s,x)) ∧ S.meanCurvature = (fun x ↦ V (s,x)) ∧ S.area = μ s := by
      have h := Ioo_subset_Ico_self hs
      obtain ⟨S,hP,hH,hμ,_⟩ := exists_native_proper_slice (fun x ↦ F (s,x))
        ((contMDiff_nativeFlowSlice hF s h).of_le (by simp)) (hImm s h)
        (hProper s h) (μ s) (smoothFlowArea_spec F hF h)
      exact ⟨S,hP.trans (funext (hG s hs)).symm,hH.trans (funext (hV s hs)).symm,hμ⟩
    have hMass (s : ℝ) (hs : s ∈ Ioc 0 b) :
        (∫⁻ x, ENNReal.ofReal (backwardGaussian 2 τ (G (s,x)-y) s) ∂μ s) ≤ ENNReal.ofReal D := by
      apply le_of_initial_normalizations hs.1 (hs.2.trans_lt hτ)
      intro u hu
      have hsub : Icc u s ⊆ Ioo 0 T :=
        fun v hv ↦ ⟨hu.1.trans_le hv.1,(hv.2.trans hs.2).trans_lt hbT⟩
      refine gaussian_mass_le_of_proper_slices isOpen_Ioo hu.2.le (hs.2.trans_lt hτ) hsub
        c hCover p hp G V hGM hVM hC hFrame
        (fun i z hz ↦ hVel i z ⟨hsub hz.1,hz.2⟩) (fun i z hz ↦ hMCF i z ⟨hsub hz.1,hz.2⟩)
        μ (fun v hv ↦ hArea v (hsub hv)) (fun v hv ↦ hSlices v (hsub hv)) y ?_
      have huτ := (hu.2.trans_le hs.2).trans hτ
      have hu' := hsub (left_mem_Icc.mpr hu.2.le)
      simp only [hG u hu']
      refine ((initial_particle_mass_le F hu.1 hu'.2 huτ hF hRank hFlow y).trans hZ).trans_eq ?_
      have hden := (sub_pos.mpr huτ).ne'
      congr 1
      field_simp
      ring
    have hbb : b ∈ Ioo 0 T := ⟨hb,hbT⟩
    constructor
    · simpa only [hG b hbb] using hMass b ⟨hb,le_rfl⟩
    apply dissipation_from_positive_times ha hab hb hD
    intro u hu
    have hSub : Icc u b ⊆ Ioo 0 T :=
      fun v hv ↦ ⟨hu.1.trans_le hv.1,hv.2.trans_lt hbT⟩
    have hStart := lintegral_backwardGaussian_zero_le_of_two (μ u) (fun x ↦ G (u,x)-y)
      (hu.2.trans_lt hτ) (hMass u hu)
    have hBudget := (material_particle_gaussian_dissipation isOpen_Ioo hu.2 hτ hSub
      c hCover p hp G V hGM hVM hC hFrame
      (fun i z hz ↦ hVel i z ⟨hSub hz.1,hz.2⟩) (fun i z hz ↦ hMCF i z ⟨hSub hz.1,hz.2⟩)
      μ (fun v hv ↦ hArea v (hSub hv)) y).trans hStart
    refine le_trans (le_of_eq ?_) hBudget
    refine congrArg₂ (· + ·) ?_ (setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_)
    · simp only [w,hG b hbb]
    · have hs' := hSub (Ioc_subset_Icc_self hs)
      simp only [w,H,hG s hs',hV s hs']

end LeanGeometry.Ilmanen1995
