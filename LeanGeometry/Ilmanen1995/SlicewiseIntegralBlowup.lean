module

public import LeanGeometry.Ilmanen1995.SlicewiseIntegralReference
public import LeanGeometry.Ilmanen1995.ShrinkerSelfSimilarity
public import LeanGeometry.Ilmanen1995.ShrinkerBrakkeEquality
import LeanGeometry.Ilmanen1995.PrescribedZoomFlowGeometry
import Mathlib.Tactic.Positivity

/-! # Integral blowups from the half-open slicewise proper flow -/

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

/-- Negative-time conclusions of Lemma 8 and the integral spatial
structure used at the start of Theorem 1. The field `P` is the actual
a.e. tangent field, and the densities are bounded by the limiting
Gaussian integral. This predicate does not posit any parametrization
of the limiting support. -/
@[expose] public def HasIntegralGaussianBlowup
    (m : ℝ → Measure E) (y : E) (T : ℝ) (ν : ℝ → Measure E)
    (W : Measure (SurfaceVarifoldPoint E)) (A : Set E) (θ : E → ℝ) (τ : A → SurfacePlane E)
    (P : ℝ → E → SurfacePlane E) (d : ℝ) : Prop :=
  IsWeakAreaBlowupAt (Ico 0 T) m y T ν ∧
  W.Regular ∧ IsWeakStaticSurfaceShrinker W ∧ surfaceVarifoldMass W = ν (-1) ∧
  HasSurfaceTangentGraph W A θ τ ∧ IsIntegralSurfaceVarifold W ∧ HasIntegralPlaneTangents W θ ∧
  HasRectifiableShrinkerEvolution W ν θ P ∧ Measurable (fun t : Iio (0:ℝ) ↦ ν t) ∧
  HasGaussianBlowupDensity m y T ν d ∧
  ∀ t < 0, let V := weakShrinkerDilatedVarifold W t
           let θt (x : E) := θ ((Real.sqrt (-t))⁻¹ • x)
           ν t = dilateAreaMeasure (Real.sqrt (-t)) (ν (-1)) ∧
           (∀ k > 0, ν t = parabolicAreaFlowRescale 0 0 k ν t) ∧
           surfaceVarifoldMass V = ν t ∧ IsIntegralSurfaceVarifold V ∧
           HasIntegralPlaneTangents V θt ∧
           ∀ x ∈ (ν t).support, 1 ≤ θt x ∧ θt x ≤ d

set_option maxHeartbeats 1250000 in
/-- The prescribed limit receives the whole integral evolution and
the same subsequence supplies the selections (21)–(22). Only the
original half-open time domain and properness of each slice are used.
No compactness or shrinker hypothesis on the marked limit is needed. -/
public theorem exists_integral_slices_of_slicewise_convergent_zoom [Nonempty M]
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s,x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ z : E, ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0,x)) ⁻¹' Metric.ball z q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    {G : ℕ} (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    (hT : 0 < T) (k : ℕ → ℝ) (hp : ∀ j, 0 < k j) (hz : Tendsto k atTop (𝓝 0))
    {ν : ℝ → Measure E}
    (hν : ∀ t < 0, (ν t).Regular ∧
      VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y T (k j)
        (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s,x))) t) atTop (ν t)) :
    let m := (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s,x)))
    let C := gaussianBallGrowthConstant * D
    let B (R : ℝ) := (4*Real.pi*(G:ℝ)+96*C)+(18*C)*R^2
    ∃ (W : Measure (SurfaceVarifoldPoint E)) (A : Set E) (θ : E → ℝ)
        (τ : A → SurfacePlane E) (P : ℝ → E → SurfacePlane E) (d : ℝ),
      d ∈ Icc 0 D ∧ HasIntegralGaussianBlowup m y T ν W A θ τ P d ∧
      ∃ (Λ : Measure E) (σ : ℕ → ℕ) (t : ℕ → ℝ)
          (S : ℕ → ProperImmersedSurfaceSlice M E),
        Λ.Regular ∧ StrictMono σ ∧
        HasGaussianBlowupSelection F (smoothFlowArea F hF) y T (k ∘ σ) t S W (ν (-1)) Λ C B := by
  intro m C B
  have hWeak : IsWeakAreaBlowupAt (Ico 0 T) m y T ν := by
    refine ⟨k,hp,hz,fun t ht ↦ ?_⟩
    let := (hν t ht).1
    refine ⟨this,inferInstance,?_,(hν t ht).2⟩
    simpa only [sub_self] using
      (eventually_parabolicTime_mem_Ioo hp hz ht hT (s := T)).mono
        (fun _ h ↦ Ioo_subset_Ico_self h)
  have h₀ : (-1:ℝ) < 0 := by norm_num
  let := (hν (-1) h₀).1
  obtain ⟨W,A,θ,τ,hW,hStatic,hMass,hGraph,hInt,hTan,Λ,σ,u,S,hΛ,hσ,hS⟩ :=
    exists_integral_slices_of_slicewise_reference_limit F hF hImm hProper hFlow y
      hD hInitial hG hT k hp hz (hν (-1) h₀).2
  obtain ⟨hRef,hconv⟩ := weak_area_blowup_of_reference_limit_of_slicewise_proper_flow F hF
    hImm hProper hFlow y hD (hInitial y) hT k hp hz (hν (-1) h₀).2
  have hDil (t : ℝ) (ht : t < 0) : ν t = dilateAreaMeasure (Real.sqrt (-t)) (ν (-1)) := by
    let := (hν t ht).1
    obtain ⟨_,_,_,hRef'⟩ := hRef
    let := (hRef' t ht).1
    exact (hν t ht).2.unique (hconv t ht)
  have hMass' (t : ℝ) (ht : t < 0) : surfaceVarifoldMass (weakShrinkerDilatedVarifold W t) = ν t := by
    rw [surfaceVarifoldMass_weakShrinkerDilatedVarifold,hMass,← hDil t ht]
  let : Nonempty (SurfacePlane E) := ⟨(S 0).tangentPlane (Classical.arbitrary M)⟩
  obtain ⟨P,hP⟩ := hGraph.exists_rectifiableShrinkerEvolution hStatic (ν := ν) hMass'
  obtain ⟨hA,d,hd,hGauss⟩ := hWeak.gaussian_density_of_slicewise_proper_flow F hF
    hImm hProper hFlow y hD hInitial hT
  refine ⟨W,A,θ,τ,P,d,hd,⟨hWeak,hW,hStatic,hMass,hGraph,hInt,hTan,hP,hP.measurable_area,
    hGauss,?_⟩,Λ,σ,u,S,hΛ,hσ,hS⟩
  intro t ht V θt
  have ht' : HasIntegralPlaneTangents V θt := hTan.dilated ht
  refine ⟨hDil t ht,fun _ hk ↦ hP.selfSimilar ht hk,hMass' t ht,
    hInt.weakShrinkerDilatedVarifold ht,ht',?_⟩
  intro x hx
  have hm : surfaceVarifoldMass V = ν t := hMass' t ht
  obtain ⟨⟨n,hn,he⟩,hlim,_⟩ := ht' x (hm.symm ▸ hx)
  rw [hm] at hlim
  have hC : 0 ≤ C := by dsimp [C,gaussianBallGrowthConstant]; positivity
  refine ⟨?_,hGauss.density_le ht x hC (hA t ht x) hlim⟩
  rw [he]
  exact_mod_cast (show 1 ≤ n from hn)

/-- Starting from a given weak blowup, recover scales realizing the
same negative-time family, including the original unnormalized good
slices on those scales. -/
public theorem IsWeakAreaBlowupAt.exists_integral_slices_of_slicewise_proper_flow [Nonempty M]
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s,x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ z : E, ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0,x)) ⁻¹' Metric.ball z q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    {G : ℕ} (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    (hT : 0 < T)
    {ν : ℝ → Measure E}
    (hWeak : IsWeakAreaBlowupAt (Ico 0 T)
      (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s,x))) y T ν) :
    let m := (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s,x)))
    let C := gaussianBallGrowthConstant * D
    let B (R : ℝ) := (4*Real.pi*(G:ℝ)+96*C)+(18*C)*R^2
    ∃ (k : ℕ → ℝ) (W : Measure (SurfaceVarifoldPoint E)) (A : Set E) (θ : E → ℝ)
        (τ : A → SurfacePlane E) (P : ℝ → E → SurfacePlane E) (d : ℝ)
        (Λ : Measure E) (u : ℕ → ℝ) (S : ℕ → ProperImmersedSurfaceSlice M E),
      d ∈ Icc 0 D ∧ HasIntegralGaussianBlowup m y T ν W A θ τ P d ∧
      Λ.Regular ∧
      (∀ t < 0, VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y T (k j) m t)
        atTop (ν t)) ∧
      HasGaussianBlowupSelection F (smoothFlowArea F hF) y T k u S W (ν (-1)) Λ C B := by
  intro m C B
  obtain ⟨k,hp,hz,hν⟩ := hWeak
  obtain ⟨W,A,θ,τ,P,d,hd,hGau,Λ,σ,u,S,hΛ,hσ,hS⟩ :=
    exists_integral_slices_of_slicewise_convergent_zoom F hF hImm hProper hFlow y hD hInitial
      hG hT k hp hz (ν := ν) (fun t ht ↦ ⟨(hν t ht).1,(hν t ht).2.2.2⟩)
  exact ⟨k ∘ σ,W,A,θ,τ,P,d,Λ,u,S,hd,hGau,hΛ,fun t ht ↦ (hν t ht).2.2.2.comp hσ.tendsto_atTop,hS⟩

/-- Starting from arbitrary positive scales tending to zero, there is
one strict subsequence on which every negative-time area limit and
all the conclusions of the weighted selection hold. The input contains
no limit, no tangent field, and no curvature growth estimates. -/
public theorem exists_integral_blowup_of_slicewise_proper_flow [Nonempty M]
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s,x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ z : E, ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0,x)) ⁻¹' Metric.ball z q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    {G : ℕ} (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    (hT : 0 < T) (k : ℕ → ℝ) (hp : ∀ j, 0 < k j) (hz : Tendsto k atTop (𝓝 0)) :
    let m := (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s,x)))
    let C := gaussianBallGrowthConstant * D
    let B (R : ℝ) := (4*Real.pi*(G:ℝ)+96*C)+(18*C)*R^2
    ∃ (σ : ℕ → ℕ) (ν : ℝ → Measure E) (W : Measure (SurfaceVarifoldPoint E)) (A : Set E) (θ : E → ℝ)
        (τ : A → SurfacePlane E) (P : ℝ → E → SurfacePlane E) (d : ℝ)
        (Λ : Measure E) (u : ℕ → ℝ) (S : ℕ → ProperImmersedSurfaceSlice M E),
      StrictMono σ ∧ d ∈ Icc 0 D ∧ HasIntegralGaussianBlowup m y T ν W A θ τ P d ∧
      Λ.Regular ∧
      (∀ t < 0, VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y T (k (σ j)) m t)
        atTop (ν t)) ∧
      HasGaussianBlowupSelection F (smoothFlowArea F hF) y T (k ∘ σ) u S W (ν (-1)) Λ C B := by
  intro m C B
  obtain ⟨φ,μ,hφ,_,hWeak,hν⟩ := exists_weak_area_blowup_of_slicewise_proper_flow F hF
    hImm hProper hFlow y hD (hInitial y) hT k hp hz
  let ν (t : ℝ) := dilateAreaMeasure (Real.sqrt (-t)) μ
  obtain ⟨_,_,_,hR⟩ := hWeak
  obtain ⟨W,A,θ,τ,P,d,hd,hGau,Λ,σ,u,S,hΛ,hσ,hS⟩ :=
    exists_integral_slices_of_slicewise_convergent_zoom F hF hImm hProper hFlow y hD hInitial
      hG hT (k ∘ φ) (fun j ↦ hp (φ j)) (hz.comp hφ.tendsto_atTop) (ν := ν)
      (fun t ht ↦ ⟨(hR t ht).1,hν t ht⟩)
  exact ⟨φ ∘ σ,ν,W,A,θ,τ,P,d,Λ,u,S,hφ.comp hσ,hd,hGau,hΛ,
    fun t ht ↦ (hν t ht).comp hσ.tendsto_atTop,hS⟩

end LeanGeometry.Ilmanen1995
