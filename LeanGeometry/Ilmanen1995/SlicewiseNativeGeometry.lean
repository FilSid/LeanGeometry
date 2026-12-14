module

import all LeanGeometry.Ilmanen1995.SmoothMaterialLocalCurvatureEstimate
import LeanGeometry.Ilmanen1995.NativeIntegralCurvature
import all LeanGeometry.Ilmanen1995.NativeFlowCharts
import LeanGeometry.Ilmanen1995.MaterialCurvatureBallLIntegral
import LeanGeometry.Ilmanen1995.MaterialKernelCompactMass
import LeanGeometry.Ilmanen1995.MaterialCurvatureField
import Mathlib.Tactic.FinCases

/-! # Native geometry at one time and measurability across time

The proper slice can use its own countable family of charts. Identify
the two curvature fields and the area with the native ones before using
any estimate. No compact material set must work for neighbouring times.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "frame" => (![(1,0), (0,1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [T2Space M] [SecondCountableTopology M] [Nonempty M] [IsManifold IP ∞ M]
  [MeasurableSpace M] [BorelSpace M]

private theorem exists_native_proper_slice
    (X : M → E) (hF : ContMDiff IP 𝓘(ℝ, E) 3 X)
    (hImm : ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) X x)) (hProper : IsProperMap X)
    (ν : Measure M) (hν : IsMaterialImmersionArea X ν) :
    ∃ S : ProperImmersedSurfaceSlice M E, S.position = X ∧
      S.meanCurvature = materialImmersionMeanCurvature X ∧ S.area = ν ∧
      S.secondFundamentalSq = materialImmersionSecondFundamentalSq X := by
  obtain ⟨center, p, hCover, hInv, hMeas, hEq, hTrans, hSmooth, hRank⟩ :=
    exists_countable_nativeMaterialImmersionCharts X hF hImm
  obtain ⟨μ, hμFin, hμ, hμChart⟩ := exists_nativeArea_of_cover X hF center p hCover hMeas hEq
  let a := fun i ↦ chartAt Plane (center i)
  have hFrame : frame = ⇑(Module.Basis.finTwoProd ℝ) := by
    funext j
    fin_cases j <;> simp
  have hLI (i : ℕ) (z : Plane) (hz : z ∈ (a i).target) :
      LinearIndependent ℝ (fun j ↦ fderiv ℝ (X ∘ p i) z (frame j)) := by
    rw [hFrame]
    exact (Module.Basis.finTwoProd ℝ).linearIndependent.map'
      (fderiv ℝ (X ∘ p i) z).toLinearMap (LinearMap.ker_eq_bot.mpr (hRank i z hz))
  let S : ProperImmersedSurfaceSlice M E :=
    { charts := a
      inverse := p
      cover := hCover
      position := X
      proper := hProper
      chartSmooth := hInv
      inverseMeasurable := hMeas
      inverse_eq := hEq
      transitions := hTrans
      smooth := fun i ↦ (hSmooth i).of_le (by decide)
      frameIndependent := hLI
      area := μ
      area_compact_finite := hμFin
      area_chart := hμChart }
  have hArea : S.area = ν := hμ.measure_eq hν
  have hCoords (x : M) :
      let c := chartAt Plane x
      ContDiffAt ℝ 2 (X ∘ c.symm) (c x) ∧ Injective (fderiv ℝ (X ∘ c.symm) (c x)) := by
    let c := chartAt Plane x
    have hx := c.map_source (mem_chart_source Plane x)
    exact ⟨((contDiffOn_comp_nativeChartInverse X hF x).contDiffAt
      (c.open_target.mem_nhds hx)).of_le (by decide),
      injective_fderiv_comp_nativeChartInverse X hF hImm x hx⟩
  have hH : S.meanCurvature = materialImmersionMeanCurvature X := by
    funext x
    let i := (hCover x).choose
    exact chartMeanCurvatureVector_eq_of_material_chart_overlap (a i) (chartAt Plane x)
      (hEq i) (fun _ _ ↦ rfl) (contDiffOn_nativeChartTransition (center i) x)
      (contDiffOn_nativeChartTransition x (center i)) (F := X)
      ⟨(hCover x).choose_spec, mem_chart_source Plane x⟩ (hCoords x).1 (hCoords x).2
  have hA : S.secondFundamentalSq = materialImmersionSecondFundamentalSq X := by
    funext x
    let i := (hCover x).choose
    exact chartSecondFundamentalSq_eq_of_material_chart_overlap (a i) (chartAt Plane x)
      (hEq i) (fun _ _ ↦ rfl) (contDiffOn_nativeChartTransition (center i) x)
      (contDiffOn_nativeChartTransition x (center i)) (F := X)
      ⟨(hCover x).choose_spec, mem_chart_source Plane x⟩ (hCoords x).1 (hCoords x).2
  exact ⟨S,rfl,hH,hArea,hA⟩

variable [MeasurableSpace E] [BorelSpace E] {I : Set ℝ}

/-- A time-measurable representative of the nonnegative ball integral.
No integrability of curvature in time is needed for this step. -/
private theorem measurable_smoothFlowBallLIntegral
    (F : ℝ × M → E) (hI : IsOpen I)
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (I ×ˢ univ))
    (hImm : ∀ s ∈ I, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    (hFlow : ∀ s ∈ I, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s)
    (y : E) (r : ℝ) :
    Measurable (fun s ↦ ∫⁻ x in (fun w ↦ F (s,w)) ⁻¹' Metric.ball y r,
      ENNReal.ofReal (materialImmersionSecondFundamentalSq (fun w ↦ F (s,w)) x)
        ∂smoothFlowArea F hF s) := by
  classical
  obtain ⟨hSpace,center,p,hCover,_,ha,hp,hInv,hC,_,_⟩ :=
    exists_nativeFlowCharts_on F I hI hF hImm Subset.rfl hFlow
  let a (i : ℕ) := chartAt Plane (center i)
  have hSlice (s : ℝ) (hs : s ∈ I) : ContMDiff IP 𝓘(ℝ, E) 3 (fun x ↦ F (s,x)) :=
    (hSpace s hs).of_le (by simp)
  have hRank (i : ℕ) (s : ℝ) (z : Plane) (hs : s ∈ I) (hz : z ∈ (a i).target) :
      Injective (fderiv ℝ (fun w ↦ F (s,p i w)) z) := by
    let X := fun x ↦ F (s,x)
    have he : X ∘ p i =ᶠ[𝓝 z] X ∘ (a i).symm :=
      ((a i).open_target.eventually_mem hz).mono fun _ hw ↦ congrArg X (hInv i hw)
    change Injective (fderiv ℝ (X ∘ p i) z)
    rw [he.fderiv_eq]
    exact injective_fderiv_comp_nativeChartInverse X (hSlice s hs) (hImm s hs) (center i) hz
  obtain ⟨A₂,hA₂,_,hChart⟩ := exists_continuousOn_material_secondFundamentalSq
    hI a hCover ha p hInv F hC hRank
  obtain ⟨μ,hm,hμ⟩ := exists_material_gramArea_kernel_restrict hI a
    (fun i j ↦ (ha i j).of_le (by norm_num)) p hp hInv F (fun i ↦ (hC i).of_le (by norm_num))
  let : IsSFiniteKernel μ := hm
  let J := I ×ˢ (univ : Set M)
  let G := J.piecewise F (fun _ ↦ 0)
  let A := J.piecewise A₂ (fun _ ↦ 0)
  have hJ : MeasurableSet J := hI.measurableSet.prod MeasurableSet.univ
  have hG : Measurable G := hF.continuousOn.measurable_piecewise continuousOn_const hJ
  have hA : Measurable A := hA₂.measurable_piecewise continuousOn_const hJ
  convert (measurable_materialCurvatureBallLIntegral G μ A y r hG hA).indicator hI.measurableSet using 1
  funext s
  by_cases hs : s ∈ I
  · rw [indicator_of_mem hs]
    have hSame : μ s = smoothFlowArea F hF s := by
      apply measure_eq_of_restrict_countable_cover_eq (fun l ↦ (a l).source)
        (fun l ↦ (a l).open_source.measurableSet)
      · rw [hCover,Measure.restrict_univ]
      · rw [hCover,Measure.restrict_univ]
      · intro i
        exact (hμ s hs i).trans (((smoothFlowArea_spec F hF hs) (center i)).trans
          (chartImmersionArea_eq_of_inverse (a i) _ _ (hInv i))).symm
    have hField (x : M) : A (s,x) = materialImmersionSecondFundamentalSq (fun w ↦ F (s,w)) x := by
      rw [show A (s,x) = A₂ (s,x) from piecewise_eq_of_mem _ _ _ (show (s,x) ∈ J from
        ⟨hs,mem_univ _⟩)]
      obtain ⟨i,hi⟩ := mem_iUnion.mp (show x ∈ ⋃ i, (a i).source from hCover.symm ▸ mem_univ _)
      have hz := (a i).map_source hi
      have hx := hChart i s (a i x) hs hz
      rw [hInv i hz,(a i).left_inv hi] at hx
      let c := chartAt Plane x
      have hcx := c.map_source (mem_chart_source Plane x)
      exact hx.trans (chartSecondFundamentalSq_eq_of_material_chart_overlap (a i) c
        (hInv i) (fun _ _ ↦ rfl) (contDiffOn_nativeChartTransition (center i) x)
        (contDiffOn_nativeChartTransition x (center i)) (F := fun w ↦ F (s,w))
        ⟨hi, mem_chart_source Plane x⟩
        (((contDiffOn_comp_nativeChartInverse _ (hSlice s hs) x).contDiffAt
          (c.open_target.mem_nhds hcx)).of_le (by decide))
        (injective_fderiv_comp_nativeChartInverse _ (hSlice s hs) (hImm s hs) x hcx))
    have he (x : M) : G (s,x) = F (s,x) :=
      piecewise_eq_of_mem _ _ _ (show (s,x) ∈ J from ⟨hs,mem_univ _⟩)
    simp only [materialCurvatureBallLIntegral,hField,he,hSame]
  · simp [hs,smoothFlowArea]

/-- Passing from the open interior to the half-open domain changes
the measure kernel only at a single time. -/
private theorem measurable_smoothFlowBallLIntegral_Ico
    (F : ℝ × M → E) {t : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 t ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 t, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    (hFlow : ∀ s ∈ Ioo 0 t, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s)
    (y : E) (r : ℝ) :
    Measurable (fun s ↦ ∫⁻ x in (fun w ↦ F (s,w)) ⁻¹' Metric.ball y r,
      ENNReal.ofReal (materialImmersionSecondFundamentalSq (fun w ↦ F (s,w)) x)
        ∂smoothFlowArea F hF s) := by
  have hInt := hF.mono (prod_mono Ioo_subset_Ico_self (Subset.refl univ))
  have hRank := fun s (hs : s ∈ Ioo 0 t) ↦ hImm s (Ioo_subset_Ico_self hs)
  have hMeas := measurable_smoothFlowBallLIntegral F isOpen_Ioo hInt hRank hFlow y r
  apply measurable_of_measurable_on_compl_singleton 0
  convert hMeas.comp (measurable_subtype_coe (p := fun s : ℝ ↦ s ≠ 0)) using 1
  funext s
  have he : smoothFlowArea F hF s = smoothFlowArea F hInt s := by
    by_cases h : (s : ℝ) ∈ Ioo 0 t
    · exact (smoothFlowArea_spec F hF (Ioo_subset_Ico_self h)).measure_eq
        (smoothFlowArea_spec F hInt h)
    · have hn : (s : ℝ) ∉ Ico 0 t := fun hs ↦ h ⟨lt_of_le_of_ne hs.1 (Ne.symm s.property),hs.2⟩
      simp [smoothFlowArea,hn,h]
  simp only [domRestrict,comp_apply,he]

end LeanGeometry.Ilmanen1995
