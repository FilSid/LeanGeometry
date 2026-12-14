module

public import LeanGeometry.Ilmanen1995.PrescribedZoomRadonLimit
import LeanGeometry.Ilmanen1995.GlobalMaterialCoarea

/-! # Every weak area blowup of a spacetime-proper immersed flow

The zooms witnessing the given blowup can be used in the static Radon
compactness theorem. On their subsequence, uniqueness of vague limits
identifies the weight at each negative time. Integer rectifiability of the
joint measure and integral Brakke compactness remain separate problems. -/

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

/-- Each specified weak area blowup has a Radon weak shrinker at time
`-1` whose dilations give that same family at every negative time. The
source areas need agree with the chart Gram measures only on `[0,T)`. -/
public theorem IsWeakAreaBlowupAt.exists_radon_weakStaticSurfaceShrinker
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
    (y : E) {ν : ℝ → Measure E}
    (hWeak : IsWeakAreaBlowupAt (Ico 0 T) (fun t ↦ (μ t).map (fun x ↦ F (t,x))) y T ν) :
    ∃ W : Measure (SurfaceVarifoldPoint E), W.Regular ∧ IsWeakStaticSurfaceShrinker W ∧
      surfaceVarifoldMass W = ν (-1) ∧ ∀ t < 0,
        ν t = dilateAreaMeasure (Real.sqrt (-t)) (ν (-1)) ∧
        surfaceVarifoldMass (weakShrinkerDilatedVarifold W t) = ν t := by
  obtain ⟨scales,hpos,hzero,hν⟩ := hWeak
  obtain ⟨κ,ρ,φ,_,_,hκ,hφ,hArea,_,_,_,_,_,_,_,W,_,_,hW,_,hMass,hStatic,hDil⟩ :=
    exists_radon_weakStaticSurfaceShrinker_of_prescribed_zoom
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
  refine ⟨W,hW,hStatic,hMass.trans hUnit.symm,fun t ht ↦ ?_⟩
  rw [hEq t ht,hUnit]
  exact ⟨(hAll t ht).2,hDil t ht⟩

end LeanGeometry.Ilmanen1995
