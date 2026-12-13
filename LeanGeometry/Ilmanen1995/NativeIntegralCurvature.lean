module

public import LeanGeometry.Ilmanen1995.NativeFlowCharts
public import LeanGeometry.Ilmanen1995.SpacetimeIntegralCurvature
import Mathlib.Tactic.Positivity

/-! # The cylinder estimate in terms of the original material flow -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology Interval

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
  [MeasurableSpace M] [BorelSpace M] {I : Set ℝ}

/-- Area at a time in the smoothness domain. Extension by zero outside
that domain makes the function total without using a flow there. -/
@[expose] public noncomputable def smoothFlowArea (F : ℝ × M → E)
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (I ×ˢ univ)) (s : ℝ) : Measure M := by
  classical
  exact if hs : s ∈ I then materialImmersionArea (fun x ↦ F (s,x))
    ((contMDiff_nativeFlowSlice hF s hs).of_le (by simp)) else 0

omit [FiniteDimensional ℝ E] in
public theorem smoothFlowArea_spec (F : ℝ × M → E)
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (I ×ˢ univ)) {s : ℝ} (hs : s ∈ I) :
    IsMaterialImmersionArea (fun x ↦ F (s,x)) (smoothFlowArea F hF s) := by
  rw [smoothFlowArea,dite_eq_left hs]
  exact materialImmersionArea_spec _ _

/-- Actual spatial curvature energy inside the open ball. -/
@[expose] public noncomputable def smoothFlowBallEnergy (F : ℝ × M → E)
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (I ×ˢ univ)) (y : E) (r s : ℝ) : ℝ :=
  ∫ x in (fun x ↦ F (s,x)) ⁻¹' Metric.ball y r,
    materialImmersionSecondFundamentalSq (fun w ↦ F (s,w)) x ∂(smoothFlowArea F hF s)

variable [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 2200000 in
/-- Equation (11) for a smooth immersion with proper track on the
closed window. The entire assertion uses the prescribed map and its
native material area. The material can be empty or disconnected. -/
public theorem integral_curvature_of_smooth_proper_flow
    (F : ℝ × M → E) (hI : IsOpen I)
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (I ×ˢ univ))
    (hImm : ∀ s ∈ I, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    {t r : ℝ} (hr : 0 < r) (hTime : 0 ≤ t - r ^ 2) (hWin : Icc 0 t ⊆ I)
    (hProper : IsProperMap (fun q : Icc (0 : ℝ) t × M ↦ F (q.1,q.2)))
    (hFlow : ∀ s ∈ Icc 0 t, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0,x)) ⁻¹' Metric.ball y q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    (hGenus : materialTwiceCappedGenus ∞ (univ : Set M) ≠ ⊤) :
    let g : ℝ := ((materialTwiceCappedGenus ∞ (univ : Set M)).toNat : ℝ) / 2
    let A := smoothFlowBallEnergy F hF y r
    let energy := (r^2)⁻¹ * (∫ s in (t-r^2)..t, A s)
    IntervalIntegrable A volume (t-r^2) t ∧
      energy ≤ 8 * Real.pi * g + integralCurvatureConstant * D ∧
      ∀ ε > 0, (1-ε) * energy ≤ 8 * Real.pi * g + integralCurvatureConstant * D / ε := by
  classical
  intro g A energy
  have h₀ : (0:ℝ) ∈ Icc 0 t := ⟨le_rfl,hTime.trans (sub_le_self _ (sq_nonneg _))⟩
  cases isEmpty_or_nonempty M with
  | inl h =>
    have hZero : A = fun _ ↦ (0:ℝ) := by
      funext s
      simp [A, smoothFlowBallEnergy, Measure.eq_zero_of_isEmpty (smoothFlowArea F hF s)]
    have he : energy = 0 := by simp [energy,hZero]
    have hg : 0 ≤ g := by dsimp [g]; positivity
    have hc := integralCurvatureConstant_pos
    rw [he,hZero]
    refine ⟨intervalIntegrable_const,by positivity,fun ε hε ↦ ?_⟩
    rw [mul_zero]
    positivity
  | inr h =>
    let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Plane M
    let G := (I ×ˢ (univ : Set M)).piecewise F (fun _ ↦ 0)
    have heq (s : ℝ) (hs : s ∈ I) (x : M) : G (s,x) = F (s,x) :=
      piecewise_eq_of_mem _ _ _ (show (s,x) ∈ I ×ˢ (univ : Set M) from ⟨hs,mem_univ _⟩)
    have hSlice (s : ℝ) (hs : s ∈ I) : (fun x ↦ G (s,x)) = fun x ↦ F (s,x) :=
      funext (heq s hs)
    have hGM : Measurable G :=
      hF.continuousOn.measurable_piecewise continuousOn_const (hI.measurableSet.prod MeasurableSet.univ)
    have hG : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ G (I ×ˢ univ) :=
      hF.congr (fun z hz ↦ heq _ hz.1 _)
    have hImmG (s : ℝ) (hs : s ∈ I) (x : M) :
        Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ G (s,w)) x) := by
      rw [hSlice s hs]
      exact hImm s hs x
    have hFlowG (s : ℝ) (hs : s ∈ Icc 0 t) (x : M) :
        HasDerivAt (fun u ↦ G (u,x)) (materialImmersionMeanCurvature (fun w ↦ G (s,w)) x) s := by
      rw [hSlice s (hWin hs)]
      exact (hFlow s hs x).congr_of_eventuallyEq
        ((hI.eventually_mem (hWin hs)).mono fun u hu ↦ heq u hu x)
    obtain ⟨hSpace,center,p,hCover,hChart,ha,hp,hInv,hC,hFrame,hVel⟩ :=
      exists_nativeFlowCharts G I hI hG hImmG hWin hFlowG
    let a (i : ℕ) := chartAt Plane (center i)
    have hTrack (b : ℝ) (hb : b ∈ Icc 0 t) :
        IsProperMap (fun q : Icc (0 : ℝ) b × M ↦ (q.1,G (q.1,q.2))) := by
      let φ : Icc (0 : ℝ) b → Icc (0 : ℝ) t :=
        fun x ↦ ⟨x, x.property.1, x.property.2.trans hb.2⟩
      have hi : Continuous φ := continuous_subtype_val.subtype_mk _
      have hP : IsProperMap (fun q : Icc (0 : ℝ) b × M ↦ G (q.1,q.2)) := by
        have he : (fun q : Icc (0 : ℝ) b × M ↦ G (q.1,q.2)) =
            (fun q : Icc (0 : ℝ) t × M ↦ F (q.1,q.2)) ∘ Prod.map φ id :=
          funext fun q ↦ heq _ (hWin (φ q.1).property) _
        rw [he]
        exact hProper.comp (hi.isProperMap.prodMap isProperMap_id)
      exact isProperMap_of_comp_of_t2 (continuous_fst.prodMk hP.continuous) continuous_snd hP
    have hRestricted (s : ℝ) (hs : s ∈ I) (i : ℕ) :
        (smoothFlowArea F hF s).restrict (a i).source =
          (volume.withDensity (coareaAreaDensity (fun z ↦ G (s,p i z)) (a i).target)).map (p i) := by
      have he : (fun z ↦ G (s,p i z)) = (fun x ↦ F (s,x)) ∘ p i :=
        funext fun z ↦ heq _ hs _
      rw [he]
      exact ((smoothFlowArea_spec F hF hs) (center i)).trans
        (chartImmersionArea_eq_of_inverse (a i) _ _ (hInv i))
    have hArea (q : ℝ) (hq : 0 < q) :
        smoothFlowArea F hF 0 {x | ‖G (0,x)-y‖ < q} ≤ ENNReal.ofReal (D*Real.pi*q^2) := by
      simpa only [heq 0 (hWin h₀), Set.preimage, Metric.mem_ball,dist_eq_norm] using hInitial q hq
    obtain ⟨μ,A₂,_,_,hμ,hA,hInt,hEnergy,hBound,hAll⟩ :=
      exists_integral_curvature_cylinder_of_spacetime_proper_mcf hI hr hTime hWin
        a hCover hChart ha p hp hInv G hGM hTrack hC (fun s hs ↦ hSpace _ (hWin hs))
        hFrame hVel (smoothFlowArea F hF 0) (hRestricted 0 (hWin h₀)) y hD hArea hGenus
    let B (s : ℝ) := ∫ x in {x | ‖G (s,x)-y‖ < r}, A₂ (s,x) ∂(μ s)
    have hBA : EqOn B A (Icc (t-r^2) t) := by
      intro s hs
      have hsI := hWin (show s ∈ Icc 0 t from ⟨hTime.trans hs.1,hs.2⟩)
      have hSame : μ s = smoothFlowArea F hF s := by
        apply measure_eq_of_restrict_countable_cover_eq (fun l ↦ (a l).source)
          (fun l ↦ (a l).open_source.measurableSet)
        · rw [hCover,Measure.restrict_univ]
        · rw [hCover,Measure.restrict_univ]
        · exact fun l ↦ (hμ _ hsI l).trans (hRestricted s hsI l).symm
      have hField (x : M) :
          A₂ (s,x) = materialImmersionSecondFundamentalSq (fun w ↦ F (s,w)) x := by
        obtain ⟨i,hi⟩ := mem_iUnion.mp (show x ∈ ⋃ i, (a i).source from hCover.symm ▸ mem_univ _)
        have hz := (a i).map_source hi
        have hx := hA i s (a i x) hsI hz
        rw [hInv i hz,(a i).left_inv hi] at hx
        let c := chartAt Plane x
        have hcx := c.map_source (mem_chart_source Plane x)
        have h3 := (hSpace s hsI).of_le (by simp : (3 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
        rw [← hSlice s hsI]
        exact hx.trans (chartSecondFundamentalSq_eq_of_material_chart_overlap (a i) c
          (hInv i) (fun _ _ ↦ rfl) (contDiffOn_nativeChartTransition (center i) x)
          (contDiffOn_nativeChartTransition x (center i)) (F := fun w ↦ G (s,w))
          ⟨hi, mem_chart_source Plane x⟩
          (((contDiffOn_comp_nativeChartInverse _ h3 x).contDiffAt (c.open_target.mem_nhds hcx)).of_le
            (by decide)) (injective_fderiv_comp_nativeChartInverse _ h3 (hImmG s hsI) x hcx))
      simp only [B,A,smoothFlowBallEnergy,hField,hSame,heq s hsI,Set.preimage,
        Metric.mem_ball,dist_eq_norm]
    have hle := sub_le_self t (sq_nonneg r)
    have hi : IntervalIntegrable A volume (t-r^2) t :=
      hInt.congr (by rw [uIoc_of_le hle]; exact hBA.mono Ioc_subset_Icc_self)
    have hEq : (∫ s in (t-r^2)..t, B s) = ∫ s in (t-r^2)..t, A s :=
      intervalIntegral.integral_congr (by rw [uIcc_of_le hle]; exact hBA)
    refine ⟨hi,?_,?_⟩
    · rw [← hEnergy,hEq] at hBound
      exact hBound
    · rw [← hEnergy,hEq] at hAll
      exact hAll

/-- On compact material the smooth flow itself implies compact control
on the whole cylinder. No separate properness or speed input is needed. -/
public theorem integral_curvature_of_compact_flow [CompactSpace M]
    (F : ℝ × M → E) (hI : IsOpen I)
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (I ×ˢ univ))
    (hImm : ∀ s ∈ I, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    {t r : ℝ} (hr : 0 < r) (hTime : 0 ≤ t - r ^ 2) (hWin : Icc 0 t ⊆ I)
    (hFlow : ∀ s ∈ Icc 0 t, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0,x)) ⁻¹' Metric.ball y q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    (hGenus : materialTwiceCappedGenus ∞ (univ : Set M) ≠ ⊤) :
    let g : ℝ := ((materialTwiceCappedGenus ∞ (univ : Set M)).toNat : ℝ) / 2
    let A := smoothFlowBallEnergy F hF y r
    let energy := (r^2)⁻¹ * (∫ s in (t-r^2)..t, A s)
    IntervalIntegrable A volume (t-r^2) t ∧
      energy ≤ 8 * Real.pi * g + integralCurvatureConstant * D ∧
      ∀ ε > 0, (1-ε) * energy ≤ 8 * Real.pi * g + integralCurvatureConstant * D / ε := by
  have hc : Continuous (fun q : Icc (0 : ℝ) t × M ↦ F (q.1,q.2)) :=
    hF.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun q ↦ ⟨hWin q.1.property,mem_univ _⟩)
  exact integral_curvature_of_smooth_proper_flow F hI hF hImm hr hTime hWin
    hc.isProperMap hFlow y hD hInitial hGenus

end LeanGeometry.Ilmanen1995
