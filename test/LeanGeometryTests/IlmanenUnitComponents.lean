module

import LeanGeometry.MeanCurvatureFlow.TangentFlow.UnitComponents
import Mathlib.Tactic.Ring

/-! # Limits of all material components from a proper flow -/
namespace LeanGeometry.Ilmanen1995

open Topology Filter Function MeasureTheory Set Huisken1990
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
open ProperImmersedSurfaceSlice

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

-- All cuts and bounds refer to the very same raw approximations.
set_option maxHeartbeats 950000 in
example [Nonempty M]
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
    let μ := (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s,x)))
    let C := gaussianBallGrowthConstant * D
    let B (R : ℝ) := (4*Real.pi*(G:ℝ)+96*C)+(18*C)*R^2
    ∃ (σ : ℕ → ℕ) (ν : ℝ → Measure E) (W : Measure (SurfaceVarifoldPoint E))
        (A : Set E) (θ : E → ℝ) (τ : A → SurfacePlane E) (P : ℝ → E → SurfacePlane E)
        (d : ℝ) (Λ : Measure E) (u : ℕ → ℝ) (S : ℕ → ProperImmersedSurfaceSlice M E),
      StrictMono σ ∧ Λ.Regular ∧ d ∈ Icc 0 D ∧ HasIntegralGaussianBlowup μ y T ν W A θ τ P d ∧
      (∀ t < 0, VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y T (k (σ j)) μ t)
        atTop (ν t)) ∧
      HasGaussianBlowupSelection F (smoothFlowArea F hF) y T (k ∘ σ) u S W (ν (-1)) Λ C B ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ Q,
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B ∧
      ∀ p ∈ (ν (-1)).support \ Q, ∃ m : ℕ, 0 < m ∧ θ p = m ∧
        ∀ η > 0, ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ s ∈ Icc a (a*2),
          ∃ V : Fin m → Measure (SurfaceVarifoldPoint E),
            HasEmbeddedComponentSequence S p a s η V ∧ HasLocalUnitComponents W θ p s V ∧
            (∀ z ∈ Metric.ball p s, θ z =
              (Nat.card {j // z ∈ (surfaceVarifoldMass (V j)).support} : ℝ)) ∧
            ∀ j, (surfaceVarifoldMass (V j)).restrict (Metric.ball p s) =
              (μHE[2] : Measure E).restrict ((surfaceVarifoldMass (V j)).support ∩ Metric.ball p s) ∧
              ∀ z ∈ Metric.ball p s, ∀ r ∈ Ioc (0:ℝ) s,
                (surfaceVarifoldMass (V j)).real (Metric.ball z r) ≤ Real.pi*(1+η)*r^2 := by
  intro μ C B
  obtain ⟨σ,ν,W,A,θ,τ,P,d,Λ,u,S,hσ,hd,h,hΛ,hV,hS⟩ :=
    exists_integral_blowup_of_slicewise_proper_flow F hF hImm hProper hFlow y hD hInitial hG hT k hp hz
  exact ⟨σ,ν,W,A,θ,τ,P,d,Λ,u,S,hσ,hΛ,hd,h,hV,hS,h.unit_component_limits hS⟩

-- Both Hausdorff directions and actual unweighted image measures,
-- for the same approximations as the marked convergence.
example {X : ℕ → ProperImmersedSurfaceSlice M E} {W Z : Measure (SurfaceVarifoldPoint E)}
    [W.Regular] [Z.Regular] {p : E} {m : ℕ} {A : ℕ → Fin m → Set M}
    {a s : ℝ} {t : ℕ → ℝ} {θ : E → ℝ}
    (hθ : HasIntegralPlaneTangents W θ)
    (hl : ∀ i, (X i).IsComponentLabeling p a (t i) m (A i))
    (hts : Tendsto t atTop (𝓝 s))
    (hv : VagueMeasureTendsto (fun i ↦ (X i).varifold) atTop W)
    (he : ∀ R, 0 < R → Tendsto (fun i ↦ (X i).defectEnergy 1 R) atTop (𝓝 0))
    (j : Fin m) (hb : ∀ i, IsClosedEmbedding ((A i j).domRestrict (X i).position))
    (hc : VagueMeasureTendsto (fun i ↦ (X i).partVarifold (A i j)) atTop Z) :
    let D (i : ℕ) := (X i).position '' A i j
    let N := (surfaceVarifoldMass Z).support
    VagueMeasureTendsto (fun i ↦ (μHE[2] : Measure E).restrict (D i)) atTop
      (surfaceVarifoldMass Z) ∧
    ∀ K : Set E, IsCompact K → K ⊆ Metric.ball p s → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      K ∩ D i ⊆ Metric.thickening ε N ∧ K ∩ N ⊆ Metric.thickening ε (D i) :=
  IsComponentLabeling.image_limits hθ hl hts hv he j hb hc

-- Finite integrals and the normalized weak equation for a single component.
example {W : Measure (SurfaceVarifoldPoint E)} {θ : E → ℝ} {p : E} {s : ℝ}
    {m : ℕ} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    (h : HasLocalUnitComponents W θ p s V) (j : Fin m)
    (Y : E → E) (hY : ContDiff ℝ 1 Y) (hc : HasCompactSupport Y)
    (hs : tsupport Y ⊆ Metric.ball p s) :
    Integrable (surfaceVarifoldDivergence Y) (V j) ∧
    Integrable (surfaceVarifoldDriftTest Y) (V j) ∧
    surfaceVarifoldFirstVariation (V j) Y = (1/2:ℝ) * ∫ q, surfaceVarifoldDriftTest Y q ∂V j := by
  have he := (h.2.2.1 j).2.1
  exact ⟨(he.integrable hY hc).1,(he.integrable hY hc).2,he.2 Y hY hc hs⟩

-- A given weak limit, the original smooth flow, and one common strict
-- subsequence for marked, unweighted and local set convergence.
set_option maxHeartbeats 1300000 in
example [Nonempty M]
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
      HasGaussianBlowupSelection F (smoothFlowArea F hF) y T k u S W (ν (-1)) Λ C B ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ Q, HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B ∧
        ∀ p ∈ (ν (-1)).support \ Q, ∃ n : ℕ, 0 < n ∧ θ p = n ∧
          ∀ η : ℝ, 0 < η → ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ s ∈ Icc a (a*2),
            ∃ (V : Fin n → Measure (SurfaceVarifoldPoint E)) (φ : ℕ → ℕ) (t : ℕ → ℝ)
                (L : ℕ → Fin n → Set M),
              HasLocalUnitComponents W θ p s V ∧ StrictMono φ ∧ Tendsto t atTop (𝓝 s) ∧
              (∀ i, (S (φ i)).IsComponentLabeling p a (t i) n (L i)) ∧
              ∀ j, let D (i : ℕ) := (S (φ i)).position '' L i j
                   let N := (surfaceVarifoldMass (V j)).support
                   (∀ i, IsClosedEmbedding ((L i j).domRestrict (S (φ i)).position)) ∧
                   (∀ i, ∀ z ∈ Metric.closedBall p (t i), ∀ r ∈ Ioc (0:ℝ) (t i),
                     (S (φ i)).area.real (L i j ∩ (S (φ i)).position ⁻¹' Metric.ball z r) <
                       Real.pi*(1+η)*r^2) ∧
                   VagueMeasureTendsto (fun i ↦ (S (φ i)).partVarifold (L i j)) atTop (V j) ∧
                   VagueMeasureTendsto (fun i ↦ (μHE[2] : Measure E).restrict (D i)) atTop
                     (surfaceVarifoldMass (V j)) ∧
                   ∀ K : Set E, IsCompact K → K ⊆ Metric.ball p s → ∀ δ > 0, ∀ᶠ i in atTop,
                     K ∩ D i ⊆ Metric.thickening δ N ∧ K ∩ N ⊆ Metric.thickening δ (D i) := by
  intro m C B
  obtain ⟨k,W,A,θ,τ,P,d,Λ,u,S,hd,h,hΛ,hV,hS⟩ :=
    hWeak.exists_integral_slices_of_slicewise_proper_flow F hF hImm hProper hFlow y hD hInitial hG hT
  refine ⟨k,W,A,θ,τ,P,d,Λ,u,S,hd,h,hΛ,hV,hS,?_⟩
  filter_upwards [h.unit_component_limits hS] with ε hε
  obtain ⟨Q,hQ,hp⟩ := hε
  refine ⟨Q,hQ,fun p hx ↦ ?_⟩
  obtain ⟨n,hn,hθ,ha⟩ := hp p hx
  refine ⟨n,hn,hθ,fun η hη ↦ ?_⟩
  filter_upwards [ha η hη] with a ha'
  obtain ⟨s,hs,V,⟨hr,φ,t,L,hφ,ht,hl,he,hv⟩,hc,-⟩ := ha'
  refine ⟨s,hs,V,φ,t,L,hc,hφ,ht,hl,fun j ↦ ?_⟩
  have hEmb (i) := (he i j).1
  obtain ⟨_,hW,_,_,_,_,hTan,_⟩ := h
  have := hr j
  exact ⟨hEmb,fun i ↦ (he i j).2,hv j,IsComponentLabeling.image_limits (X := S ∘ φ) (A := L) hTan hl ht
    (hS.1.2.2.2.2.1.comp hφ.tendsto_atTop)
    (fun R hR ↦ (hS.1.unit_defect R hR).comp hφ.tendsto_atTop) j hEmb (hv j)⟩

end LeanGeometry.Ilmanen1995
