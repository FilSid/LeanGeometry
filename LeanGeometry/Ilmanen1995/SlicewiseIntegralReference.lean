module

public import LeanGeometry.Ilmanen1995.GaussianBlowupSelection
public import LeanGeometry.Ilmanen1995.SlicewiseAreaBlowup
public import LeanGeometry.Ilmanen1995.IntegralGaussianSlices
import LeanGeometry.Ilmanen1995.GaussianBlowupDensity
import LeanGeometry.Ilmanen1995.SlicewiseDefectSelection
import LeanGeometry.Ilmanen1995.NativeFlowCharts
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Tactic.Positivity

/-! # Integral shrinker and weighted selections from one reference limit -/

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

set_option maxHeartbeats 1700000 in
/-- A reference area limit at −1 and the original half-open smooth
flow suffice for integral plane tangents, the all-space Gaussian
selection and the quadratic concentration budget. The choices
of charts, weak static varifold and concentration limit are outputs. -/
public theorem exists_integral_slices_of_slicewise_reference_limit [Nonempty M]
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
    {ν : Measure E} [ν.Regular]
    (hν : VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y T (k j)
      (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s,x))) (-1)) atTop ν) :
    let C := gaussianBallGrowthConstant * D
    let B (R : ℝ) := (4*Real.pi*(G:ℝ)+96*C)+(18*C)*R^2
    ∃ (W : Measure (SurfaceVarifoldPoint E)) (A : Set E) (θ : E → ℝ) (τ : A → SurfacePlane E),
      W.Regular ∧ IsWeakStaticSurfaceShrinker W ∧ surfaceVarifoldMass W = ν ∧
      HasSurfaceTangentGraph W A θ τ ∧ IsIntegralSurfaceVarifold W ∧ HasIntegralPlaneTangents W θ ∧
      ∃ (Λ : Measure E) (σ : ℕ → ℕ) (t : ℕ → ℝ)
          (S : ℕ → ProperImmersedSurfaceSlice M E),
        Λ.Regular ∧ StrictMono σ ∧
        HasGaussianBlowupSelection F (smoothFlowArea F hF) y T (k ∘ σ) t S W ν Λ C B := by
  intro C B
  have hC : 0 ≤ C := by dsimp [C,gaussianBallGrowthConstant]; positivity
  let μ := smoothFlowArea F hF
  let m (s : ℝ) := (μ s).map (fun x ↦ F (s,x))
  have hGrowth := all_center_growth_of_slicewise_proper_flow F hF hImm hProper hFlow hD hInitial hT
  obtain ⟨φ,t,S,hφ,hwin,ht,hPhys,hGau,hDef⟩ :=
    exists_gaussian_low_defect_slices_of_slicewise_proper_flow F hF hImm hProper hFlow y hD
      (hInitial y) hT k hp hz (by norm_num : (-1:ℝ) < 0)
  let u (j : ℕ) := T + k (φ j)^2 * t j
  have hu (j : ℕ) : u j ∈ Ico 0 T := Ioo_subset_Ico_self (hPhys j).2.1
  have hX (j : ℕ) : ContMDiff IP 𝓘(ℝ, E) ∞ (S j).position := by
    rw [(hPhys j).2.2.1]
    have hd : ContDiff ℝ ∞ (fun z : E ↦ (k (φ j))⁻¹ • (z-y)) :=
      (contDiff_id.sub contDiff_const).const_smul _
    exact hd.contMDiff.comp (contMDiff_nativeFlowSlice hF _ (hu j))
  have hm (j : ℕ) : (S j).area.map (S j).position =
      parabolicAreaFlowRescale y T (k (φ j)) m (t j) := by
    rw [(hPhys j).2.2.1,(hPhys j).2.2.2]
    exact map_parabolicMaterialPosition y T (k (φ j)) (t j) (fun q ↦ F (u j,q.2))
      ((hProper _ (hu j)).continuous.measurable.comp measurable_snd) (fun _ ↦ μ (u j))
  have hA (j : ℕ) (x : E) (r : ℝ) (hr : 0 < r) :
      ((S j).area.map (S j).position) (Metric.ball x r) ≤ ENNReal.ofReal (C*r^2) := by
    rw [hm]
    exact parabolicAreaRescale_ball_le_of_quadratic_bound y x (hp (φ j)) (hGrowth _ (hu j)) hr
  have hN : VagueMeasureTendsto (fun j ↦ normalizedNegativeArea
      (fun _ ↦ (S j).area.map (S j).position) (t j)) atTop ν := by
    have hwin' : ∀ᶠ j in atTop, t j ∈ Icc (-2) (-1) :=
      (ht.eventually (lt_mem_nhds (by norm_num : (-2:ℝ)< -1))).mono fun j hj ↦ ⟨hj.le,(hwin j).2⟩
    simp_rw [hm]
    exact normalized_area_moving_of_slicewise_proper_flow F hF hImm hProper hFlow y hD (hInitial y)
      hT (k ∘ φ) (fun j ↦ hp (φ j)) (hz.comp hφ.tendsto_atTop) (hν.comp hφ.tendsto_atTop)
      (by norm_num : (-1:ℝ)<0) hwin'
  obtain ⟨W,A,θ,τ,Λ,ψ,hW,hStatic,hMass,hGraph,hInt,hTan,hΛ,hψ,hV,hΛv,hH,hB,hCount⟩ :=
    exists_integral_limit_of_gaussian_slices S (fun j ↦ (hPhys j).1) ht hGau hX hG hC hA hN
  let : W.Regular := hW
  let : Λ.Regular := hΛ
  have hσ := (hφ.comp hψ).tendsto_atTop
  have hS : HasConvergingMaterialSlices F μ y T (k ∘ φ ∘ ψ) (t ∘ ψ) (S ∘ ψ) W ν Λ C := by
    refine ⟨fun j ↦ hp _,hz.comp hσ,ht.comp hψ.tendsto_atTop,?_,hV,?_,hΛv,hH,
      fun R _ ↦ (hDef R).comp hψ.tendsto_atTop⟩
    · intro j
      obtain ⟨h1,h2,h3,h4⟩ := hPhys (ψ j)
      refine ⟨h1,h2,h3,h4,hX _,?_,?_⟩
      · intro i
        have h := ((hX (ψ j)).comp_contMDiffOn ((S (ψ j)).chartSmooth i)).contDiffOn
        exact (h.of_le (by simp : (3 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).congr
          (fun _ hz ↦ congrArg (S (ψ j)).position ((S (ψ j)).inverse_eq i hz))
      · rw [ProperImmersedSurfaceSlice.surfaceVarifoldMass_eq]
        exact hA (ψ j)
    · have hm' (j : ℕ) := ((S (ψ j)).surfaceVarifoldMass_eq).trans (hm (ψ j))
      simpa only [hm',hMass,Function.comp_apply,m] using hV.surfaceVarifoldMass
  obtain ⟨ι,hι,hsel⟩ := hS.exists_gaussianBlowupSelection (fun j ↦ (hwin (ψ j)).2)
    (hGau.comp hψ.tendsto_atTop) hMass hC B (by dsimp [B]; fun_prop)
    (by intros; dsimp [B]; positivity) hB hCount
  exact ⟨W,A,θ,τ,hW,hStatic,hMass,hGraph,hInt,hTan,Λ,φ ∘ ψ ∘ ι,t ∘ ψ ∘ ι,S ∘ ψ ∘ ι,
    hΛ,hφ.comp (hψ.comp hι),hsel⟩

end LeanGeometry.Ilmanen1995
