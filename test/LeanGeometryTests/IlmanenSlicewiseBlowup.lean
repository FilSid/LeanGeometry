module

import LeanGeometry.Ilmanen1995.SlicewiseIntegralBlowup
import Mathlib.Tactic.Positivity

/-! # A common sequence for parabolic limits, weighted defects and discrete concentration -/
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

-- The limit, a strict subsequence and the integer densities are outputs.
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
    let m := (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s,x)))
    let C := gaussianBallGrowthConstant * D
    let B (R : ℝ) := (4*Real.pi*(G:ℝ)+96*C)+(18*C)*R^2
    ∃ (σ : ℕ → ℕ) (ν : ℝ → Measure E) (d : ℝ) (u : ℕ → ℝ)
        (S : ℕ → ProperImmersedSurfaceSlice M E) (Λ : Measure E),
      StrictMono σ ∧ IsWeakAreaBlowupAt (Ico 0 T) m y T ν ∧
      Measurable (fun t : Iio (0:ℝ) ↦ ν t) ∧ d ≤ D ∧
      Tendsto (fun s ↦ surfaceGaussianMass (m s) y T s) (𝓝[<] T) (𝓝 d) ∧
      (∀ t < 0, VagueMeasureTendsto
        (fun j ↦ parabolicAreaFlowRescale y T (k (σ j)) m t) atTop (ν t) ∧
        (∀ r > 0, ν t = parabolicAreaFlowRescale 0 0 r ν t) ∧
        surfaceGaussianMass (ν t) 0 0 t = d ∧
        (∀ (z : E) (s : ℝ), t < s → surfaceGaussianMass (ν t) z s t ≤ d) ∧
        ∀ x ∈ (ν t).support, ∃ n : ℕ, 0 < n ∧ (n:ℝ) ≤ d ∧
          Tendsto (fun r ↦ (ν t).real (Metric.ball x r)/(Real.pi*r^2)) (𝓝[>] 0) (𝓝 (n:ℝ))) ∧
      Tendsto u atTop (𝓝 (-1)) ∧
      (∀ j : ℕ, let e := 1 / ((j : ℝ)+1)
            u j ∈ Ioc (-1-e) (-1) ∧ T + k (σ j)^2*u j ∈ Ioo 0 T ∧
            (S j).position = (fun x ↦ (k (σ j))⁻¹ • (F (T+k (σ j)^2*u j,x)-y)) ∧
            (S j).area = ENNReal.ofReal ((k (σ j))⁻¹^2) • smoothFlowArea F hF (T+k (σ j)^2*u j) ∧
            (S j).gaussianDefectLIntegral 0 0 (u j) < ENNReal.ofReal e ∧
            ∀ R ∈ Icc 0 ((j:ℝ)+1),
              (S j).curvatureEnergyMeasure (Metric.closedBall 0 R) < ENNReal.ofReal (B R+e)) ∧
      VagueMeasureTendsto (fun j ↦ (S j).curvatureEnergyMeasure) atTop Λ ∧
      TendstoLocallyHausdorff (fun j ↦ range (S j).position) (ν (-1)).support ∧
      ∀ ε : ℝ, 0 < ε → ∃ Q, HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B := by
  intro m C B
  obtain ⟨σ,ν,W,A,θ,τ,P,d,Λ,u,S,hσ,hd,h,hΛ,hV,hSel⟩ :=
    exists_integral_blowup_of_slicewise_proper_flow F hF hImm hProper hFlow y hD hInitial hG hT k hp hz
  obtain ⟨hw,_,_,_,_,_,_,_,hmeas,hDensity,hAll⟩ := h
  obtain ⟨hS,_,hI,_,hQ⟩ := hSel
  obtain ⟨_,_,ht,hp,_,_,hL,hH,_⟩ := hS
  refine ⟨σ,ν,d,u,S,Λ,hσ,hw,hmeas,hd.2,hDensity.1,?_,ht,?_,hL,hH,?_⟩
  · intro t ht
    obtain ⟨_,hSelf,hm,_,hPlane,hN⟩ := hAll t ht
    refine ⟨hV t ht,hSelf,(hDensity.2 t ht).1,fun z s hs ↦ ((hDensity.2 t ht).2 z s hs).2,?_⟩
    intro x hx
    obtain ⟨⟨n,hn,he⟩,hlim,_⟩ := hPlane x (hm.symm ▸ hx)
    rw [hm,he] at hlim
    exact ⟨n,hn,he ▸ (hN x hx).2,hlim⟩
  · intro j
    obtain ⟨_,hi,hx,ha,_⟩ := hp j
    exact ⟨(hI j).1,hi,hx,ha,(hI j).2⟩
  · intro ε he
    obtain ⟨Q,hq,_⟩ := hQ ε he
    exact ⟨Q,hq⟩

-- A caller with a prescribed blowup can use the exact spatial equation
-- and localized variation, without supplying or choosing a curvature field.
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
      (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s,x))) y T ν)
    {a b : ℝ} (hab : a ≤ b) (hb : b < 0)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∃ P : ℝ → E → SurfacePlane E, Measurable (uncurry P) ∧
      let H (t : ℝ) (x : E) := weakShrinkerLiftedMeanCurvature t (x,P t x)
      let B (t : ℝ) := ∫ x, -φ x * ‖H t x‖^2 +
        ⟪H t x,gradient φ x - (P t x).val (gradient φ x)⟫_ℝ ∂ν t
      (∀ t < 0, let μ := (ν t).restrict {x | 0 < φ x}
                let δ := μ.withDensityᵥ (fun x ↦ -H t x)
                IsFiniteMeasure δ.variation ∧ δ.variation ≪ μ ∧
                Integrable (fun x ↦ φ x * ‖H t x‖^2) (ν t)) ∧
      ContinuousOn B (Icc a b) ∧ IntervalIntegrable B volume a b ∧
      (∫ x, φ x ∂ν b) = (∫ x, φ x ∂ν a) + ∫ t in a..b, B t := by
  obtain ⟨k,W,A,θ,τ,P,d,Λ,u,S,_,h,_⟩ :=
    hWeak.exists_integral_slices_of_slicewise_proper_flow F hF hImm hProper hFlow
      y hD hInitial hG hT
  obtain ⟨_,hW,hw,_,_,_,_,he,_⟩ := h
  let : W.Regular := hW
  refine ⟨P,he.1,?_,(he.brakke_equality hw hab hb hφ hc).2⟩
  intro t ht
  obtain ⟨_,_,hf,ha,_,hi⟩ := he.positive_test_domain ht hφ hc
  exact ⟨hf,ha,hi⟩

-- Fix the scale sequence only at the reference time. Neither the
-- negative-time limits nor their measurability are extra hypotheses.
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
    (hT : 0 < T) (k : ℕ → ℝ) (hp : ∀ j, 0 < k j) (hz : Tendsto k atTop (𝓝 0))
    {ν : Measure E} [ν.Regular]
    (hν : VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y T (k j)
      (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s,x))) (-1)) atTop ν) :
    let m := (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s,x)))
    let V (t : ℝ) := dilateAreaMeasure (Real.sqrt (-t)) ν
    ∃ (W : Measure (SurfaceVarifoldPoint E)) (A : Set E) (θ : E → ℝ) (τ : A → SurfacePlane E)
      (P : ℝ → E → SurfacePlane E) (d : ℝ),
      d ≤ D ∧ HasIntegralGaussianBlowup m y T V W A θ τ P d := by
  intro m V
  obtain ⟨⟨_,_,_,hw⟩,hV⟩ := weak_area_blowup_of_reference_limit_of_slicewise_proper_flow F hF
    hImm hProper hFlow y hD (hInitial y) hT k hp hz hν
  obtain ⟨W,A,θ,τ,P,d,hd,h,_⟩ := exists_integral_slices_of_slicewise_convergent_zoom F hF
    hImm hProper hFlow y hD hInitial hG hT k hp hz (ν := V)
      (fun t ht ↦ ⟨(hw t ht).1,hV t ht⟩)
  exact ⟨W,A,θ,τ,P,d,hd.2,h⟩

end LeanGeometry.Ilmanen1995
