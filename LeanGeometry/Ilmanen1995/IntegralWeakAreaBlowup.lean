module

public import LeanGeometry.Ilmanen1995.ConvergingMaterialSlices
public import LeanGeometry.Ilmanen1995.IntegralPlaneEvolution
public import LeanGeometry.Ilmanen1995.DilatedIntegralVarifold
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Tactic.Positivity

/-! # Integral weak area blowups and spatial plane sums

Theorem 1, pp. 20–25, requires pointwise fiber counts for a limiting
immersion. Here the integer is obtained directly from the area density at
every support point, independently of that still missing immersion.
-/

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

/-- Integrality and all spatial tangents for the same limiting varifold
as the normalized material slices. The curvature measure and the marked
varifold must be limits along the same index. -/
public theorem exists_integral_tangent_graph_of_vague_unit_defect
    (S : ℕ → ProperImmersedSurfaceSlice M E)
    (h3 : ∀ i j, ContDiffOn ℝ 3 ((S i).position ∘ (S i).inverse j) ((S i).charts j).target)
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    {Λ : Measure E} [Λ.Regular]
    (hV : VagueMeasureTendsto (fun i ↦ (S i).varifold) atTop W)
    (hΛ : VagueMeasureTendsto (fun i ↦ (S i).curvatureEnergyMeasure) atTop Λ)
    (hDef : ∀ R : ℝ, 0 < R →
      Tendsto (fun j ↦ (S j).defectLIntegral 1 R) atTop (𝓝 0))
    (hW : IsWeakStaticSurfaceShrinker W) :
    ∃ (A : Set E) (θ : E → ℝ) (τ : A → SurfacePlane E),
      HasSurfaceTangentGraph W A θ τ ∧ IsIntegralSurfaceVarifold W ∧ HasIntegralPlaneTangents W θ := by
  obtain ⟨A,θ,τ,hg⟩ := exists_surfaceTangentGraph_of_vague_unit_defect S W hV hDef hW
  have ht := hg.hasIntegralPlaneTangents S h3 hV hΛ hW
  have hI : IsIntegralSurfaceVarifold W := hg.isIntegralSurfaceVarifold fun x hx ↦
    (ht x (hg.2.2.2.2.1 hx)).1.imp fun _ h ↦ h.2
  exact ⟨A,θ,τ,hg,hI,ht⟩

set_option maxHeartbeats 1900000 in
/-- For every given convergent sequence the same subsequence gives the
integer plane sums, actual slices of (3), curvature concentration and
the projected covers away from large atoms. The count bound concerns
concentration points. No immersion of the limiting support is presumed. -/
public theorem exists_integral_slices_of_convergent_zoom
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
    let B (R : ℝ) := (4*Real.pi*(G:ℝ)+96*C)+(18*C)*R^2
    ∃ (W : Measure (SurfaceVarifoldPoint E)) (A : Set E) (θ : E → ℝ)
        (τ : A → SurfacePlane E) (P : ℝ → E → SurfacePlane E),
      IsWeakStaticSurfaceShrinker W ∧ surfaceVarifoldMass W = ν (-1) ∧
      HasSurfaceTangentGraph W A θ τ ∧ HasRectifiableShrinkerEvolution W ν θ P ∧
      IsIntegralSurfaceVarifold W ∧ HasIntegralPlaneTangents W θ ∧
      (∀ t < 0, ν t = dilateAreaMeasure (Real.sqrt (-t)) (ν (-1)) ∧
        surfaceVarifoldMass (weakShrinkerDilatedVarifold W t) = ν t ∧
        IsIntegralSurfaceVarifold (weakShrinkerDilatedVarifold W t) ∧
        HasIntegralPlaneTangents (weakShrinkerDilatedVarifold W t)
          (fun z ↦ θ ((Real.sqrt (-t))⁻¹ • z))) ∧
      ∃ (Λ : Measure E) (σ : ℕ → ℕ) (s : ℕ → ℝ)
        (S : ℕ → ProperImmersedSurfaceSlice M E),
        StrictMono σ ∧ Λ.Regular ∧
        HasConvergingMaterialSlices F μ y T (scales ∘ σ) s S W (ν (-1)) Λ C ∧
        (∀ R : ℝ, 0 ≤ R → Λ (Metric.closedBall 0 R) ≤ ENNReal.ofReal (B R)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ Q, HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B ∧
          ∀ x ∈ (ν (-1)).support \ Q, ∀ δ a b : ℝ, 0 < δ → 0 < a → a < b →
            2 * Real.sqrt (b^2+2*δ*b) < 1 →
              HasSelectedGaussProjectionCovers S Λ C x (ENNReal.ofReal (ε^2)) δ a b := by
  intro C B
  obtain ⟨W,_,Λ,σ,s,U,hσ,hW,hStatic,hMass,hDil,hk,hk0,hs,hPhys,hV,hDef,_,
      hΛreg,_,hΛ,hBound,hCount,_⟩ :=
    exists_concentrating_slices_with_projection_covers_of_convergent_zoom
      hI hT hWin a hCover hChart ha p hp hInv F hFM hTrack hF hSmooth hFrame hFlow μ hμ
      hD hInitial hG y scales hpos hzero hν
  let : Nonempty M := ⟨p 0 0⟩
  let : Nonempty (SurfacePlane E) := ⟨(U 0).tangentPlane (p 0 0)⟩
  have hC : 0 ≤ C := by dsimp [C,gaussianBallGrowthConstant]; positivity
  obtain ⟨ζ,_,_,hζ,hGrowth,_⟩ := exists_weakAreaBlowupAt_and_area_ratio_of_spacetime_proper_mcf
    hI hT hWin a hCover hChart ha p hp hInv F hFM hTrack hF hFrame hFlow
    (μ 0) (hμ 0 ⟨le_rfl,hT⟩) hD hInitial y scales hpos hzero
  have hArea (t : ℝ) (ht : t ∈ Ico 0 T) (x : E) (r : ℝ) (hr : 0 < r) :
      ((μ t).map (fun z ↦ F (t,z))) (Metric.ball x r) ≤ ENNReal.ofReal (C*r^2) := by
    have he : μ t = ζ t := by
      apply measure_eq_of_restrict_countable_cover_eq (fun l ↦ (a l).source)
        (fun l ↦ (a l).open_source.measurableSet)
      · rw [hCover,Measure.restrict_univ]
      · rw [hCover,Measure.restrict_univ]
      · exact fun l ↦ (hμ _ ht l).trans (hζ _ (hWin ht) l).symm
    rw [he]
    exact hGrowth t ht x r hr
  obtain ⟨S,hS⟩ := exists_convergingMaterialSlices_of_normalized
    hFM hSmooth hArea hk hk0 hs U hPhys hMass hV hΛ hDef
  obtain ⟨A,θ,τ,hg⟩ := exists_surfaceTangentGraph_of_vague_unit_defect U W hV hDef hStatic
  have hTan : HasIntegralPlaneTangents W θ := by
    obtain ⟨_,_,_,hraw,hv,_,hl,_⟩ := hS
    exact hg.hasIntegralPlaneTangents S (fun i ↦ (hraw i).2.2.2.2.2.1) hv hl hStatic
  have hInt : IsIntegralSurfaceVarifold W := hg.isIntegralSurfaceVarifold fun x hx ↦
    (hTan x (hg.2.2.2.2.1 hx)).1.imp fun _ h ↦ h.2
  obtain ⟨P,hP⟩ := hg.exists_rectifiableShrinkerEvolution hStatic
    (ν := ν) (fun t ht ↦ (hDil t ht).2.1)
  refine ⟨W,A,θ,τ,P,hStatic,hMass,hg,hP,hInt,hTan,fun t ht ↦
    ⟨(hDil t ht).1,(hDil t ht).2.1,hInt.weakShrinkerDilatedVarifold ht,hTan.dilated ht⟩,
    Λ,σ,s,S,hσ,hΛreg,hS,hBound,?_⟩
  exact hS.exists_concentration_and_covers hMass hC B hCount

set_option maxHeartbeats 850000 in
/-- For every prescribed weak area blowup, all negative-time slices have
integral varifolds, integer densities at every support point and only integer
sums of planes as spatial tangents. The approximating sequence and curvature
bound come from the given smooth flow of finite capped genus. This does not
construct the branched immersion of Theorem 1. -/
public theorem IsWeakAreaBlowupAt.exists_integral_weakStaticSurfaceShrinker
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
    (hWeak : IsWeakAreaBlowupAt (Ico 0 T) (fun t ↦ (μ t).map (fun x ↦ F (t,x))) y T ν) :
    ∃ (W : Measure (SurfaceVarifoldPoint E)) (A : Set E) (θ : E → ℝ)
        (τ : A → SurfacePlane E) (P : ℝ → E → SurfacePlane E),
      IsWeakStaticSurfaceShrinker W ∧ surfaceVarifoldMass W = ν (-1) ∧
      HasSurfaceTangentGraph W A θ τ ∧ HasRectifiableShrinkerEvolution W ν θ P ∧
      IsIntegralSurfaceVarifold W ∧ HasIntegralPlaneTangents W θ ∧
      ∀ t < 0, ν t = dilateAreaMeasure (Real.sqrt (-t)) (ν (-1)) ∧
        surfaceVarifoldMass (weakShrinkerDilatedVarifold W t) = ν t ∧
        IsIntegralSurfaceVarifold (weakShrinkerDilatedVarifold W t) ∧
        HasIntegralPlaneTangents (weakShrinkerDilatedVarifold W t)
          (fun z ↦ θ ((Real.sqrt (-t))⁻¹ • z)) := by
  obtain ⟨scales,hpos,hzero,hν⟩ := hWeak
  obtain ⟨W,A,θ,τ,P,hW,hm,hg,hP,hI,hT,hd,_⟩ := exists_integral_slices_of_convergent_zoom
    hI hT hWin a hCover hChart ha p hp hInv F hFM hTrack hF hSmooth hFrame hFlow μ hμ
    hD hInitial hG y scales hpos hzero hν
  exact ⟨W,A,θ,τ,P,hW,hm,hg,hP,hI,hT,hd⟩

end LeanGeometry.Ilmanen1995
