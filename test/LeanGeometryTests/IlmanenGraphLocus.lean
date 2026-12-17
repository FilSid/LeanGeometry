module

import LeanGeometry.Ilmanen1995.GaussianBlowupGraphs
import Mathlib.Tactic.Positivity

/-! # Weak graphs on the reference slice of a genuine parabolic limit -/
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

-- The geometric conclusion includes integrability, beyond the real-valued test identity.
example {W V : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W] [V.Regular]
    {p : ℕ → E} {x : E} {r : ℕ → ℝ} (h : IsWeakStaticSurfaceShrinker W)
    (hp : Tendsto p atTop (𝓝 x)) (hr : ∀ i, 0 < r i) (hz : Tendsto r atTop (𝓝 0))
    (hv : VagueMeasureTendsto (fun i ↦ parabolicSurfaceVarifoldRescale (p i) (r i) W) atTop V)
    (Y : E → E) (hY : ContDiff ℝ 1 Y) (hc : HasCompactSupport Y) :
    Integrable (surfaceVarifoldDivergence Y) V ∧ (∫ q, surfaceVarifoldDivergence Y q ∂V) = 0 := by
  obtain ⟨hs,hi⟩ := h.integrable_stationary_of_moving_limit hp hr hz hv
  exact ⟨hi Y hY hc,hs Y hY hc⟩

-- The graph locus and its weights are outputs of the flow construction.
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
    ∃ (σ : ℕ → ℕ) (ν : ℝ → Measure E) (W : Measure (SurfaceVarifoldPoint E))
        (θ : E → ℝ) (O : Set E) (d : ℝ),
      StrictMono σ ∧ IsWeakAreaBlowupAt (Ico 0 T) m y T ν ∧
      (∀ t < 0, VagueMeasureTendsto
        (fun j ↦ parabolicAreaFlowRescale y T (k (σ j)) m t) atTop (ν t)) ∧
      surfaceVarifoldMass W = ν (-1) ∧
      IsOpen O ∧ (ν (-1)).support ⊆ closure ((ν (-1)).support ∩ O) ∧
      d ≤ D ∧ surfaceGaussianMass (ν (-1)) 0 0 (-1) = d ∧
      ∀ x ∈ (ν (-1)).support,
        (d < 2 → θ x = 1 ∧ HasWeakShrinkerGraphAt W θ x) ∧
        (θ x = 1 → x ∈ O) ∧
        (x ∉ O ↔ ∀ r > 0, ∃ z ∈ Metric.ball x r ∩ (ν (-1)).support, θ z < θ x) ∧
        (x ∈ O → ∃ (U : Set E) (p : E →L[ℝ] Plane) (V : Set Plane)
            (G : Plane → E) (K : ℝ) (n : ℕ),
          x ∈ U ∧ p x ∈ V ∧ G (p x) = x ∧ IsOpen U ∧ IsOpen V ∧
          G '' V = (ν (-1)).support ∩ U ∧ (∀ z ∈ V, p (G z) = z) ∧
          (∀ z ∈ V, θ (G z) = n ∧ Injective (fderiv ℝ G z)) ∧ 0 < n ∧
          ContDiffOn ℝ 1 G V ∧ 0 ≤ K ∧
          (∀ a ∈ V, ∀ b ∈ V, ‖fderiv ℝ G b - fderiv ℝ G a‖ ≤ K * Real.sqrt ‖b-a‖) ∧
          (ν (-1)).restrict U = ENNReal.ofReal (θ x) •
            ((volume.withDensity (coareaAreaDensity G V)).restrict V).map G ∧
          ∀ Z : Plane → E, ContDiff ℝ 1 Z → HasCompactSupport Z → tsupport Z ⊆ V →
            let ρ := volume.withDensity (coareaAreaDensity G V)
            Integrable (chartTangentDivergence G frame Z) ρ ∧
            Integrable (fun z ↦ ⟪chartNormalPosition G frame 0 z,Z z⟫_ℝ) ρ ∧
            (∫ z, chartTangentDivergence G frame Z z ∂ρ) =
              (1/2 : ℝ) * ∫ z, ⟪chartNormalPosition G frame 0 z,Z z⟫_ℝ ∂ρ) := by
  intro m
  obtain ⟨σ,ν,W,A,θ,τ,P,d,_,_,_,hσ,hd,h,_,hV,_⟩ :=
    exists_integral_blowup_of_slicewise_proper_flow F hF hImm hProper hFlow y hD hInitial hG hT k hp hz
  obtain ⟨O,ho,hc,hO⟩ := h.dense_weak_graphs
  have ⟨hw,_,_,he,_,_,_,_,_,hDensity,_⟩ := h
  refine ⟨σ,ν,W,θ,O,d,hσ,hw,hV,he,ho,hc,hd.2,(hDensity.2 (-1) (by norm_num)).1,?_⟩
  intro x hx
  obtain ⟨h1,h2,h3⟩ := hO x hx
  refine ⟨fun hlt ↦ h.weak_graphs_of_mass_lt_two hlt hx,h1,h3,?_⟩
  intro hxo
  obtain ⟨U,p,V,g,K,n,hg,hx',hn,hθ,hh,hk,hK,heq,hA,_⟩ := h2.mp hxo
  obtain ⟨hxV,hgx⟩ := hg.regular.1 x hx'
  refine ⟨U,p,V,g,K,n,hx'.2,hxV,hgx,hg.1,hg.2.1,by rw [← he]; exact hg.2.2.1,
    hg.2.2.2.1,fun a ha ↦ ⟨(hh a ha).trans hθ,(hg.regular.2.2 a ha).2.2.1⟩,
    hn,hg.2.2.2.2,hk,hK,by rw [← he]; exact hA,heq⟩

end LeanGeometry.Ilmanen1995
