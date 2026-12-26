module

public import LeanGeometry.Ilmanen1995.RelativeLocalCurvatureEstimate
public import LeanGeometry.Ilmanen1995.SmoothMaterialImmersionArea
public import LeanGeometry.Ilmanen1995.SmoothMaterialImmersionCharts
import LeanGeometry.Ilmanen1995.EmptyMaterialSurface
import LeanGeometry.Ilmanen1995.MaterialCurvatureField
import LeanGeometry.Ilmanen1995.MaterialKernelCompactMass

/-! # Ilmanen's corrected local curvature estimate for smooth material immersions -/

namespace LeanGeometry.Ilmanen1995

open Function MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section CurvatureFields

variable [FiniteDimensional ℝ E]

/-- The material mean curvature vector in a native chart through the point. -/
@[expose] public noncomputable def materialImmersionMeanCurvature (F : M → E) (x : M) : E :=
  chartMeanCurvatureVector (F ∘ (chartAt Plane x).symm) frame (chartAt Plane x x)

/-- The squared norm of the material second fundamental form in a native chart. -/
@[expose] public noncomputable def materialImmersionSecondFundamentalSq
    (F : M → E) (x : M) : ℝ :=
  chartSecondFundamentalSq (F ∘ (chartAt Plane x).symm) (Module.Basis.finTwoProd ℝ)
    (chartAt Plane x x)

end CurvatureFields

variable [MeasurableSpace M]

/-- The supremum of the normalized material areas of the concentric open balls. -/
@[expose] public noncomputable def materialImmersionAreaRatio
    (F : M → E) (μ : Measure M) (y : E) (R : ℝ) : ℝ≥0∞ :=
  ⨆ s : {s : ℝ // 0 < s ∧ s ≤ R},
    μ (F ⁻¹' Metric.ball y s.val) / ENNReal.ofReal (Real.pi * s.val ^ 2)

variable [T2Space M] [BorelSpace M] [SecondCountableTopology M] [IsManifold IP ∞ M]

omit [SecondCountableTopology M] in
private theorem exists_nativeArea_of_cover
    (F : M → E) (hF : ContMDiff IP 𝓘(ℝ, E) 3 F)
    (center : ℕ → M) (p : ℕ → Plane → M)
    (hCover : ∀ x, ∃ i, x ∈ (chartAt Plane (center i)).source)
    (hMeas : ∀ i, Measurable (p i))
    (hEq : ∀ i, EqOn (p i) (chartAt Plane (center i)).symm (chartAt Plane (center i)).target) :
    ∃ μ : Measure M, IsFiniteMeasureOnCompacts μ ∧ IsMaterialImmersionArea F μ ∧
      ∀ i, μ.restrict (chartAt Plane (center i)).source =
        (volume.withDensity (coareaAreaDensity (F ∘ p i) (chartAt Plane (center i)).target)).map
          (p i) := by
  let a := fun i ↦ chartAt Plane (center i)
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Plane M
  have ha : (⋃ i, (a i).source) = univ :=
    eq_univ_of_forall fun x ↦ mem_iUnion.mpr (hCover x)
  have hX (i : ℕ) :
      ContDiffOn ℝ 1 (fun z : ℝ × Plane ↦ F (p i z.2)) (univ ×ˢ (a i).target) := by
    have hP : ContDiffOn ℝ 1 (F ∘ p i) (a i).target :=
      ((contDiffOn_comp_nativeChartInverse F hF (center i)).congr
        (fun _ hz ↦ congrArg F (hEq i hz))).of_le (by decide)
    exact hP.comp contDiff_snd.contDiffOn (fun _ hz ↦ hz.2)
  obtain ⟨μ, _, hChart, hMass⟩ := exists_material_gramArea_kernel_restrict_compactMass
    isOpen_univ a ha (fun i j ↦ (contDiffOn_nativeChartTransition (center i) (center j)).of_le (by decide))
    p hMeas hEq (fun z : ℝ × M ↦ F z.2) hX
  have hRestrict (i : ℕ) := hChart 0 (mem_univ (0 : ℝ)) i
  refine ⟨μ 0, isFiniteMeasureOnCompacts_of_uniform_material_mass hMass (mem_univ _), ?_, hRestrict⟩
  exact isMaterialImmersionArea_of_chart_cover a ha F
    (fun i ↦ (hRestrict i).trans (chartImmersionArea_eq_of_inverse (a i) F (p i) (hEq i)).symm)
    (fun i x ↦ (contDiffOn_nativeChartTransition (center i) x).of_le (by decide))
    (fun x ↦ (contDiffOn_comp_nativeChartInverse F hF x).of_le (by decide))

/-- The actual Gram area of a smooth map from the material surface is
uniquely determined, including on empty material. -/
public theorem existsUnique_materialImmersionArea (F : M → E)
    (hF : ContMDiff IP 𝓘(ℝ, E) 3 F) :
    ∃! μ : Measure M, IsMaterialImmersionArea F μ := by
  cases isEmpty_or_nonempty M with
  | inl h =>
    exact ⟨0, (fun x ↦ isEmptyElim x), fun ν _ ↦ Measure.eq_zero_of_isEmpty ν⟩
  | inr h =>
    obtain ⟨center, p, hCover, _, hMeas, hEq, _⟩ := exists_countable_nativeMaterialCharts M
    obtain ⟨μ, _, hμ, _⟩ := exists_nativeArea_of_cover F hF center p hCover hMeas hEq
    exact ⟨μ, hμ, fun _ hν ↦ hν.measure_eq hμ⟩

/-- The material Gram area, counting all local sheets of the immersion. -/
public noncomputable def materialImmersionArea (F : M → E)
    (hF : ContMDiff IP 𝓘(ℝ, E) 3 F) : Measure M :=
  (existsUnique_materialImmersionArea F hF).exists.choose

/-- Restricting the material area to any native chart gives its actual
induced Gram area. -/
public theorem materialImmersionArea_spec (F : M → E)
    (hF : ContMDiff IP 𝓘(ℝ, E) 3 F) :
    IsMaterialImmersionArea F (materialImmersionArea F hF) :=
  (existsUnique_materialImmersionArea F hF).exists.choose_spec

variable [FiniteDimensional ℝ E]

/-- Ilmanen (1995), (10) with `0 < ε ≤ 1` and area ratios on `(0,R]` instead of `[1,R]`,
for a proper smooth immersion into the original open outer ball.
The measure and curvatures are induced by the given map on the material
surface, which may be empty. The component correction is on the left so
the inequality also has its unambiguous extended-nonnegative meaning. -/
public theorem correctedLocalCurvatureEstimate_of_smoothImmersion
    {y : E} {R ε : ℝ} (F : M → Metric.ball y R) (hProper : IsProperMap F)
    (hF : ContMDiff IP 𝓘(ℝ, E) 3 (fun x ↦ (F x : E)))
    (hImm : ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun z ↦ (F z : E)) x))
    (hR : 1 < R) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    let X : M → E := fun x ↦ (F x : E)
    let μ := materialImmersionArea X hF
    let B := X ⁻¹' Metric.ball y 1
    let B' := X ⁻¹' Metric.ball y R
    ENNReal.ofReal (1 - ε) *
        (∫⁻ x in B, ENNReal.ofReal (materialImmersionSecondFundamentalSq X x) ∂μ) +
      ENNReal.ofReal (8 * Real.pi * (ConnectedComponents.mk '' B).ncard) ≤
      (∫⁻ x in B', ENNReal.ofReal (‖materialImmersionMeanCurvature X x‖ ^ 2) ∂μ) +
      ENNReal.ofReal (4 * Real.pi) * ENat.toENNReal (materialTwiceCappedGenus 2 (univ : Set M)) +
      ENNReal.ofReal (24 * Real.pi * R ^ 2 / (ε * (R - 1) ^ 2)) *
        materialImmersionAreaRatio X μ y R := by
  dsimp only
  let X : M → E := fun x ↦ (F x : E)
  change ContMDiff IP 𝓘(ℝ, E) 3 X at hF
  change ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) X x) at hImm
  cases isEmpty_or_nonempty M with
  | inl h =>
    have hμ : materialImmersionArea X hF = 0 := Measure.eq_zero_of_isEmpty _
    change _ ≤ _ + _ + _ * materialImmersionAreaRatio X (materialImmersionArea X hF) y R
    simp [hμ, X, materialImmersionAreaRatio, componentImage_ncard_of_isEmpty,
      materialTwiceCappedGenus_of_isEmpty]
  | inr h =>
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
    let S : RelativeImmersedSurfaceSlice M E y R :=
      { charts := a
        inverse := p
        cover := hCover
        immersion := F
        proper := hProper
        chartSmooth := hInv
        inverseMeasurable := hMeas
        inverse_eq := hEq
        transitions := hTrans
        smooth := hSmooth
        frameIndependent := hLI
        area := μ
        area_compact_finite := hμFin
        area_chart := hμChart }
    have hArea : S.area = materialImmersionArea X hF :=
      hμ.measure_eq (materialImmersionArea_spec X hF)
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
    let : IsManifold IP 2 M := IsManifold.of_le (n := ∞) (by simp)
    have hEstimate := S.correctedLocalCurvatureEstimate_extended hR hε hε₁
      (hF.of_le (by decide))
    have hRatio : S.radialAreaRatio = materialImmersionAreaRatio X (materialImmersionArea X hF) y R := by
      change materialImmersionAreaRatio X S.area y R = _
      rw [hArea]
    rw [hH, hA, hRatio, hArea] at hEstimate
    exact hEstimate

end LeanGeometry.Ilmanen1995
