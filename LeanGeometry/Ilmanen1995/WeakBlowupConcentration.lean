module

public import LeanGeometry.Ilmanen1995.EveryWeakAreaBlowup
public import LeanGeometry.Ilmanen1995.SmoothSliceCurvatureConcentration
public import LeanGeometry.Ilmanen1995.SelectedGaussProjectionCovers
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Tactic.Positivity

/-! # Curvature concentration and projected coverings for each weak area blowup -/

namespace LeanGeometry.Ilmanen1995

open Filter Huisken1990 MeasureTheory Set
open scoped ContDiff ENNReal Manifold MeasureTheory Topology

local notation "Plane" => ℝ × ℝ
local notation "mod" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold mod ∞ M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 2200000 in
/-- For any given convergent zoom sequence a subsequence of its physical slices
realizes the static joint limit and both curvature limits after time
normalization. The selected material patches admit finite projection
coverings away from seam disks and the clipping sphere image. Neither
integrality of the limit nor single-valued graphicality is assumed. -/
public theorem exists_concentrating_slices_with_projection_covers_of_convergent_zoom
    [LocallyCompactSpace M] [SecondCountableTopology E]
    {I : Set ℝ} (hI : IsOpen I) {T : ℝ} (hT : 0 < T) (hWin : Ico 0 T ⊆ I)
    (a : ℕ → OpenPartialHomeomorph M Plane) (hCover : (⋃ j, (a j).source) = univ)
    (hChart : ∀ j, ContMDiffOn mod mod ∞ (a j).symm (a j).target)
    (ha : ∀ j l, ContDiffOn ℝ 2 ((a j).symm.trans (a l)) ((a j).symm.trans (a l)).source)
    (p : ℕ → Plane → M) (hp : ∀ j, Measurable (p j))
    (hInv : ∀ j, EqOn (p j) (a j).symm (a j).target)
    (F : ℝ × M → E) (hFM : Measurable F)
    (hTrack : ∀ b ∈ Ico 0 T, IsProperMap (fun q : Icc (0 : ℝ) b × M ↦ (q.1, F (q.1, q.2))))
    (hF : ∀ l, ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) (I ×ˢ (a l).target))
    (hSmooth : ∀ s ∈ Ico 0 T, ContMDiff mod 𝓘(ℝ, E) ∞ (fun x ↦ F (s,x)))
    (hFrame : ∀ l z, z ∈ I ×ˢ (a l).target →
      LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) z (0,frame i)))
    (hFlow : ∀ l z, z ∈ Ico 0 T ×ˢ (a l).target →
      fderiv ℝ (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) z (1,0) =
        chartMeanCurvatureVector (fun w ↦ F (z.1,p l w)) frame z.2)
    (μ : ℝ → Measure M) (hμ : ∀ s ∈ Ico 0 T, ∀ l, (μ s).restrict (a l).source =
      (volume.withDensity (coareaAreaDensity (fun z ↦ F (s,p l z)) (a l).target)).map (p l))
    {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ x : E, ∀ q > 0,
      μ 0 {m | ‖F (0,m) - x‖ < q} ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    {G : ℕ} (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    (y : E) {ν : ℝ → Measure E}
    (scales : ℕ → ℝ) (hpos : ∀ j, 0 < scales j) (hzero : Tendsto scales atTop (𝓝 0))
    (hν : ∀ t < 0, (ν t).Regular ∧ IsFiniteMeasureOnCompacts (ν t) ∧
      (∀ᶠ j in atTop, T + scales j ^ 2 * t ∈ Ico 0 T) ∧
      VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y T (scales j)
        (fun s ↦ (μ s).map (fun x ↦ F (s,x))) t) atTop (ν t)) :
    let C := gaussianBallGrowthConstant * D
    ∃ (W : Measure (SurfaceVarifoldPoint E)) (ΛH ΛA : Measure E)
      (σ : ℕ → ℕ) (τ : ℕ → ℝ) (U : ℕ → ProperImmersedSurfaceSlice M E),
      StrictMono σ ∧
      let k := scales ∘ σ
      W.Regular ∧ IsWeakStaticSurfaceShrinker W ∧ surfaceVarifoldMass W = ν (-1) ∧
      (∀ t < 0, ν t = dilateAreaMeasure (Real.sqrt (-t)) (ν (-1)) ∧
        surfaceVarifoldMass (weakShrinkerDilatedVarifold W t) = ν t ∧
        VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y T (k j)
          (fun s ↦ (μ s).map (fun x ↦ F (s,x))) t) atTop (ν t)) ∧
      (∀ j, 0 < k j) ∧ Tendsto k atTop (𝓝 0) ∧ Tendsto τ atTop (𝓝 (-1)) ∧
      (∀ j, τ j < 0 ∧ T + k j ^ 2 * τ j ∈ Ioo 0 T ∧
        (U j).position = (fun x ↦ (Real.sqrt (-τ j))⁻¹ •
          (parabolicMaterialPosition y T (k j) F (τ j,x))) ∧
        (U j).area = ENNReal.ofReal ((Real.sqrt (-τ j))⁻¹ ^ 2) •
          parabolicMaterialMeasure T (k j) μ (τ j)) ∧
      VagueMeasureTendsto (fun j ↦ (U j).varifold) atTop W ∧
      (∀ R : ℝ, 0 < R → Tendsto (fun j ↦ (U j).defectLIntegral 1 R) atTop (𝓝 0)) ∧
      ΛH.Regular ∧ ΛA.Regular ∧
      VagueMeasureTendsto (fun j ↦ (U j).meanCurvatureEnergyMeasure) atTop ΛH ∧
      VagueMeasureTendsto (fun j ↦ (U j).curvatureEnergyMeasure) atTop ΛA ∧
      (∀ R : ℝ, 0 ≤ R → ΛA (Metric.closedBall 0 R) ≤
        ENNReal.ofReal ((4*Real.pi*(G:ℝ)+96*C)+(18*C)*R^2)) ∧
      (∀ R ε : ℝ, 0 ≤ R → 0 < ε →
        (largeAtomSet ΛA (Metric.closedBall 0 R) (ENNReal.ofReal ε)).Finite ∧
        ((largeAtomSet ΛA (Metric.closedBall 0 R) (ENNReal.ofReal ε)).ncard : ℝ)*ε ≤
          (4*Real.pi*(G:ℝ)+96*C)+(18*C)*R^2) ∧
      ∀ x ∈ (ν (-1)).support, ∀ ε : ℝ≥0∞, ΛA {x} < ε →
        ∀ δ a b : ℝ, 0 < δ → 0 < a → a < b → 2 * Real.sqrt (b^2+2*δ*b) < 1 →
          HasSelectedGaussProjectionCovers U ΛA C x ε δ a b := by
  intro C
  let : Nonempty M := ⟨p 0 0⟩
  obtain ⟨κ,ρ,φ,_,_,hκ,hφ,hArea,η,τ,hη,hτ,hPhys,hneg,S,W,hPos,hMeasure,hW,hV,hMass,
      hStatic,hDil,hDef⟩ :=
    exists_radon_weakStaticSurfaceShrinker_of_prescribed_zoom_with_unit_defect
      hI hT hWin a hCover hChart ha p hp hInv F hFM hTrack hF hFrame hFlow
      (μ 0) (hμ 0 ⟨le_rfl,hT⟩) hD hInitial y scales hpos hzero
  obtain ⟨⟨_,_,_,hρ⟩,hAll⟩ := hArea
  have hSame (s : ℝ) (hs : s ∈ Ico 0 T) : μ s = κ s := by
    apply measure_eq_of_restrict_countable_cover_eq (fun l ↦ (a l).source)
      (fun l ↦ (a l).open_source.measurableSet)
    · rw [hCover, Measure.restrict_univ]
    · rw [hCover, Measure.restrict_univ]
    · exact fun l ↦ (hμ s hs l).trans (hκ s (hWin hs) l).symm
  have hEq (t : ℝ) (ht : t < 0) : ν t = ρ t := by
    obtain ⟨hReg,_,hTime,hLim⟩ := hν t ht
    let := hReg
    let := (hρ t ht).1
    refine VagueMeasureTendsto.unique ?_ (hAll t ht).1
    intro f hf hc
    refine ((hLim f hf hc).comp hφ.tendsto_atTop).congr' ?_
    filter_upwards [hφ.tendsto_atTop.eventually hTime] with j hj
    simp only [Function.comp_apply, parabolicAreaFlowRescale, hSame _ hj]
  have hUnit := hEq (-1) neg_one_lt_zero
  let := hW
  let k (j : ℕ) := scales (φ (η j))
  let t (j : ℕ) := T + k j ^ 2 * τ j
  have ht (j : ℕ) : t j ∈ Ico 0 T := ⟨(hPhys j).1.le,(hPhys j).2⟩
  let q (j : ℕ) := Real.sqrt (-τ j)
  have hq (j : ℕ) : 0 < q j := Real.sqrt_pos.mpr (neg_pos.mpr (hneg j))
  let U (j : ℕ) := (S j).parabolicZoom 0 (hq j)
  have hUSmooth (j : ℕ) : ContMDiff mod 𝓘(ℝ, E) ∞ (U j).position := by
    have hg : ContDiff ℝ ∞ (fun z : E ↦ (q j)⁻¹ • ((k j)⁻¹ • (z-y) - (0:E))) :=
      (((contDiff_id.sub contDiff_const).const_smul _).sub contDiff_const).const_smul _
    change ContMDiff mod 𝓘(ℝ, E) ∞ (fun x ↦ (q j)⁻¹ • ((S j).position x - 0))
    rw [hPos j]
    exact hg.contMDiff.comp (hSmooth _ (ht j))
  have hChartU (j i : ℕ) : ContDiffOn ℝ 3 ((U j).position ∘ (U j).inverse i)
      ((U j).charts i).target := by
    have h := ((hUSmooth j).comp_contMDiffOn ((U j).chartSmooth i)).contDiffOn
    exact (h.of_le (by simp : (3 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).congr
      (fun _ hz ↦ congrArg (U j).position ((U j).inverse_eq i hz))
  have hC : 0 ≤ C := by dsimp [C,gaussianBallGrowthConstant]; positivity
  obtain ⟨ζ,_,_,hζ,hGrowth,_⟩ := exists_weakAreaBlowupAt_and_area_ratio_of_spacetime_proper_mcf
      hI hT hWin a hCover hChart ha p hp hInv F hFM hTrack hF hFrame hFlow
      (μ 0) (hμ 0 ⟨le_rfl,hT⟩) hD hInitial y scales hpos hzero
  have hGrowthU (j : ℕ) (x : E) (r : ℝ) (_ : 0 < r) :
      surfaceVarifoldMass (U j).varifold (Metric.ball x r) ≤ ENNReal.ofReal (C*r^2) := by
    apply (S j).surfaceVarifoldMass_parabolicZoom_ball_le_of_quadratic_bound 0 (hq j) _ x r
    have hMap : (S j).area.map (S j).position = parabolicAreaFlowRescale y T (k j)
        (fun u ↦ (κ u).map (fun x ↦ F (u,x))) (τ j) := by
      rw [hMeasure j,hPos j]
      exact map_parabolicMaterialPosition y T (k j) (τ j) F hFM (fun u ↦ κ u)
    rw [hMap]
    intro z b hb
    apply parabolicAreaRescale_ball_le_of_quadratic_bound y z (hpos (φ (η j))) _ hb
    have heq : κ (t j) = ζ (t j) := by
      apply measure_eq_of_restrict_countable_cover_eq (fun l ↦ (a l).source)
        (fun l ↦ (a l).open_source.measurableSet)
      · rw [hCover, Measure.restrict_univ]
      · rw [hCover, Measure.restrict_univ]
      · exact fun l ↦ (hκ _ (hWin (ht j)) l).trans (hζ _ (hWin (ht j)) l).symm
    change ∀ z : E, ∀ b > 0, ((κ (t j)).map (fun w ↦ F (t j,w))) (Metric.ball z b) ≤ _
    rw [heq]
    exact hGrowth _ (ht j)
  obtain ⟨ΛH,ΛA,ψ,hψ,hH,hA,hV',hDef',hLH,hLA,_,_,hBudget,hCount,_⟩ :=
    exists_quadratic_concentration_of_smooth_low_defect_slices U W hV hDef hUSmooth hG hC hGrowthU
  have hSeq := (hφ.comp (hη.comp hψ)).tendsto_atTop
  refine ⟨W,ΛH,ΛA,φ ∘ η ∘ ψ,τ ∘ ψ,U ∘ ψ,hφ.comp (hη.comp hψ),hW,hStatic,hMass.trans hUnit.symm,?_,
    fun j ↦ hpos _,hzero.comp hSeq,hτ.comp hψ.tendsto_atTop,?_,hV',hDef',hH,hA,
    hLH,hLA,hBudget,hCount,?_⟩
  · intro s hs
    refine ⟨?_,(hDil s hs).trans (hEq s hs).symm, (hν s hs).2.2.2.comp hSeq⟩
    rw [hEq s hs,hUnit]
    exact (hAll s hs).2
  · intro j
    refine ⟨hneg _,hPhys _,?_,?_⟩
    · change (fun x ↦ (q (ψ j))⁻¹ • ((S (ψ j)).position x - 0)) = _
      simp only [hPos (ψ j),sub_zero]
      rfl
    · change ENNReal.ofReal ((q (ψ j))⁻¹ ^ 2) • (S (ψ j)).area = _
      rw [hMeasure (ψ j)]
      unfold parabolicMaterialMeasure
      change ENNReal.ofReal ((q (ψ j))⁻¹ ^ 2) • ENNReal.ofReal ((k (ψ j))⁻¹ ^ 2) • κ (t (ψ j)) =
        ENNReal.ofReal ((q (ψ j))⁻¹ ^ 2) • ENNReal.ofReal ((k (ψ j))⁻¹ ^ 2) • μ (t (ψ j))
      rw [hSame _ (ht (ψ j))]
  · intro x hx ε he δ l b hd hl hlb htilt
    let := hA
    rw [hUnit,← hMass] at hx
    exact exists_gauss_patch_projection_covers_on_selected_smallCurvature_slices
      (U ∘ ψ) (fun j ↦ hChartU (ψ j)) W ΛA hV' hLA hC (fun j ↦ hGrowthU (ψ j))
      hx he hd hl hlb htilt

end LeanGeometry.Ilmanen1995
