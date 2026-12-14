module

public import LeanGeometry.Ilmanen1995.PrescribedZoomRadonLimit
public import LeanGeometry.Ilmanen1995.PositiveDensityOfLowDefect

/-! # Integral low-defect approximants on the original prescribed zoom -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Huisken1990 MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal NNReal Manifold MeasureTheory Topology

local notation "Plane" => ℝ × ℝ
local notation "mod" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold mod ∞ M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 1600000 in
/-- The exact normalized low-defect slices of the single-source prescribed
zoom are integral and have uniform local mass and total first variation.
Their actual joint vague limit is the same weak static shrinker with the
negative-time blowup weight and positive area density on its support. -/
public theorem exists_integral_approximants_of_prescribed_zoom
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
    (ν₀ : Measure M) (hν₀ : ∀ l, ν₀.restrict (a l).source =
      (volume.withDensity (coareaAreaDensity (fun z ↦ F (0,p l z)) (a l).target)).map (p l))
    {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ x : E, ∀ q > 0,
      ν₀ {m | ‖F (0,m) - x‖ < q} ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    (y : E) (scales : ℕ → ℝ) (hpos : ∀ j, 0 < scales j)
    (hzero : Tendsto scales atTop (𝓝 0)) :
    ∃ (μ : Kernel ℝ M) (ν : ℝ → Measure E) (φ : ℕ → ℕ), IsSFiniteKernel μ ∧ μ 0 = ν₀ ∧
      (∀ s ∈ I, ∀ l, (μ s).restrict (a l).source =
        (volume.withDensity (coareaAreaDensity (fun z ↦ F (s,p l z)) (a l).target)).map (p l)) ∧
      StrictMono φ ∧
      (let m (t : ℝ) : Measure E := (μ t).map (fun x ↦ F (t,x))
       IsWeakAreaBlowupAt (Ico 0 T) m y T ν ∧
        (∀ t < 0, VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y T (scales (φ j)) m t)
          atTop (ν t) ∧ ν t = dilateAreaMeasure (Real.sqrt (-t)) (ν (-1)))) ∧
      ∃ (η : ℕ → ℕ) (τ : ℕ → ℝ), StrictMono η ∧ Tendsto τ atTop (𝓝 (-1)) ∧
        (∀ j, T + (scales (φ (η j)))^2 * τ j ∈ Ioo 0 T) ∧
        ∃ (hneg : ∀ j, τ j < 0) (S : ℕ → ProperImmersedSurfaceSlice M E)
            (W : Measure (SurfaceVarifoldPoint E)),
          (∀ j, (S j).position = fun x ↦ parabolicMaterialPosition y T (scales (φ (η j))) F (τ j,x)) ∧
          (∀ j, (S j).area = parabolicMaterialMeasure T (scales (φ (η j))) (fun s ↦ μ s) (τ j)) ∧
          W.Regular ∧
          VagueMeasureTendsto
            (fun j ↦ ((S j).parabolicZoom 0 (Real.sqrt_pos.mpr (neg_pos.mpr (hneg j)))).varifold)
            atTop W ∧ surfaceVarifoldMass W = ν (-1) ∧ IsWeakStaticSurfaceShrinker W ∧
          (∀ t < 0, surfaceVarifoldMass (weakShrinkerDilatedVarifold W t) = ν t)
            ∧ (∀ R : ℝ, 0 < R → Tendsto
              (fun j ↦ ((S j).parabolicZoom 0
                (Real.sqrt_pos.mpr (neg_pos.mpr (hneg j)))).defectLIntegral 1 R) atTop (𝓝 0))
            ∧ (let S' (j : ℕ) := (S j).parabolicZoom 0
                  (Real.sqrt_pos.mpr (neg_pos.mpr (hneg j)))
               (∀ j, IsIntegralSurfaceVarifold (S' j).varifold) ∧
                 (∀ U : Set E, MeasurableSet U → IsCompact (closure U) →
                   ∃ C : ℝ≥0, ∃ B : ℝ≥0, ∀ j,
                     surfaceVarifoldMass (S' j).varifold U ≤ C ∧
                       ((S' j).localFirstVariation U).variation U ≤ B) ∧
                 ∀ x ∈ (surfaceVarifoldMass W).support, ∃ θ : ℝ,
                   (128+(‖x‖+1)^2/2)⁻¹ ≤ θ ∧ 0 < θ ∧ Tendsto
                     (fun r : ℝ ↦ (surfaceVarifoldMass W).real (Metric.ball x r) / (Real.pi * r^2))
                     (𝓝[>] 0) (𝓝 θ)) := by
  obtain ⟨μ,ν,φ,hμFin,hμ₀,hμ,hφ,hArea,η,τ,hη,hτ,hPhys,hNeg,S,W,
      hSpos,hSarea,hW,hV,hWeight,hStatic,hDilation,hDef⟩ :=
    exists_radon_weakStaticSurfaceShrinker_of_prescribed_zoom_with_unit_defect
      hI hT hWin a hCover hChart ha p hp hInv F hFM hTrack hF hFrame hFlow
      ν₀ hν₀ hD hInitial y scales hpos hzero
  refine ⟨μ,ν,φ,hμFin,hμ₀,hμ,hφ,hArea,η,τ,hη,hτ,hPhys,hNeg,S,W,
    hSpos,hSarea,hW,hV,hWeight,hStatic,hDilation,hDef,?_⟩
  let S' (j : ℕ) := (S j).parabolicZoom 0 (Real.sqrt_pos.mpr (neg_pos.mpr (hNeg j)))
  refine ⟨fun j ↦ (S' j).isIntegralSurfaceVarifold,?_,?_⟩
  · intro U hU hUc
    obtain ⟨C,B,hBound⟩ :=
      exists_uniform_local_firstVariation_of_vague_unit_defect S' W hV hDef hU hUc
    exact ⟨C,B,fun j ↦ ⟨(hBound j).1, (measure_mono (subset_univ U)).trans (hBound j).2⟩⟩
  · intro x hx
    let : W.Regular := hW
    exact exists_positive_weakStaticShrinker_areaDensity_of_vague_unit_defect S' W hV hDef hStatic hx

end LeanGeometry.Ilmanen1995
