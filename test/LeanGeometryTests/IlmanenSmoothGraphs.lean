module

import LeanGeometry.Ilmanen1995.SmoothShrinkerEvolution
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Interior smoothness and normal motion on the graph locus -/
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

-- The smooth charts, their weights, and the time evolution are outputs of the flow construction.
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
      surfaceVarifoldMass W = ν (-1) ∧ d ≤ D ∧ HasGaussianBlowupDensity m y T ν d ∧
      (∃ (A : Set E) (τ : A → SurfacePlane E), HasSurfaceTangentGraph W A θ τ) ∧
      IsOpen O ∧ (ν (-1)).support ⊆ closure ((ν (-1)).support ∩ O) ∧
      ∀ x ∈ (ν (-1)).support, (d < 2 → θ x = 1 ∧ HasSmoothShrinkerGraphAt W θ x) ∧
        (θ x = 1 → x ∈ O) ∧ (x ∈ O ↔ HasSmoothShrinkerGraphAt W θ x) ∧
        (x ∈ O → ∃ (U : Set E) (p : E →L[ℝ] Plane) (V : Set Plane)
            (g : Plane → E) (n : ℕ),
          x ∈ U ∧ p x ∈ V ∧ g (p x) = x ∧ 0 < n ∧ θ x = n ∧
          ContDiffOn ℝ ∞ (fun z : ℝ × Plane ↦ Real.sqrt (-z.1) • g z.2) (Iio 0 ×ˢ V) ∧
          ∀ t < 0,
            let a := Real.sqrt (-t)
            let B := (fun z ↦ a⁻¹ • z) ⁻¹' U
            let gₜ := a • g
            a • x ∈ (ν t).support ∩ B ∧ IsOpen B ∧ IsOpen V ∧
            gₜ '' V = (ν t).support ∩ B ∧
            (ν t).restrict B = dilateAreaMeasure a (ENNReal.ofReal (θ x) •
              ((volume.withDensity (coareaAreaDensity g V)).restrict V).map g) ∧
            ∀ z ∈ V, Injective (fderiv ℝ gₜ z) ∧ θ (a⁻¹ • gₜ z) = n ∧
              chartShrinkerResidual (-t) gₜ frame 0 z = 0 ∧
              (Submodule.span ℝ (range (fun i ↦ fderiv ℝ gₜ z (frame i))))ᗮ.starProjection
                (deriv (fun s ↦ Real.sqrt (-s) • g z) t) = chartMeanCurvatureVector gₜ frame z) := by
  intro m
  obtain ⟨σ,ν,W,A,θ,τ,P,d,_,_,_,hσ,hd,h,_,hV,_⟩ :=
    exists_integral_blowup_of_slicewise_proper_flow F hF hImm hProper hFlow y hD hInitial hG hT k hp hz
  obtain ⟨O,ho,hc,hO⟩ := h.dense_smooth_graphs
  refine ⟨σ,ν,W,θ,O,d,hσ,h.1,hV,h.2.2.2.1,hd.2,h.2.2.2.2.2.2.2.2.2.1,
    ⟨A,τ,h.2.2.2.2.1⟩,ho,hc,?_⟩
  intro x hx
  obtain ⟨h1,h2,_⟩ := hO x hx
  refine ⟨fun hlt ↦ h.smooth_graphs_of_mass_lt_two hlt hx,h1,h2,?_⟩
  intro hxo
  obtain ⟨U,p,V,g,n,hxU,hxV,hg,hn,he,hsm,hh⟩ := h.smooth_patch_evolution (h2.mp hxo)
  refine ⟨U,p,V,g,n,hxU,hxV,hg,hn,he,hsm,?_⟩
  intro t ht
  obtain ⟨hB,hc,hμ,hv⟩ := hh t ht
  exact ⟨hB,hc.1,hc.2.1,hc.2.2.1,hμ,fun z hz ↦ ⟨(hc.regular.2.2 z hz).2.2.1,hv z hz⟩⟩

variable {W : Measure (SurfaceVarifoldPoint E)} {θ : E → ℝ} {x : E}

-- A single chart carries the strong equation and the small tangent
-- graphs. Each height estimate holds uniformly on its whole domain.
example (hx : HasSmoothShrinkerGraphAt W θ x) (η : ℝ) (hη : 0 < η) :
    ∃ (U : Set E) (p : E →L[ℝ] Plane) (V : Set Plane) (g : Plane → E),
      let L := LinearMap.range (fderiv ℝ g (p x)).toLinearMap
      x ∈ U ∧ g '' V = (surfaceVarifoldMass W).support ∩ U ∧
      ContDiffOn ℝ ∞ g V ∧ (∀ z ∈ V, chartShrinkerResidual 1 g frame 0 z = 0) ∧
      Module.finrank ℝ L = 2 ∧ ∃ H : L → E, H 0 = 0 ∧ fderiv ℝ H 0 = 0 ∧
        ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ Ω : Set L, IsOpen Ω ∧ Metric.ball (0:L) (r/4) ⊆ Ω ∧
          (fun a : L ↦ x + (a:E) + H a) '' Ω =
            (surfaceVarifoldMass W).support ∩ Metric.ball x (r/2) ∧
          ContDiffOn ℝ ∞ H Ω ∧ ∀ a ∈ Ω, H a ∈ Lᗮ ∧
            ‖H a‖/r + ‖fderiv ℝ H a‖ + r * ‖fderiv ℝ H a‖^2 ≤ η ∧
            ∀ v w : L, r * ‖fderiv ℝ (fderiv ℝ H) a v w‖ ≤ η * ‖v‖ * ‖w‖ := by
  obtain ⟨U,p,V,g,h,hU,_,_,hc,hs,H,hd,h0,hD,hb⟩ := hx.tangent_graph
  refine ⟨U,p,V,g,hU,h.2.2.1,hc,fun z hz ↦ (hs z hz).2,hd,H,h0,hD,?_⟩
  filter_upwards [hb η hη,self_mem_nhdsWithin] with r hr hr'
  have hpos : 0 < r := hr'
  obtain ⟨Ω,ho,hi,_,he,_,hc,hn,hH⟩ := hr (r/2) ⟨by linarith,le_rfl⟩
  rw [show r/2/2 = r/4 by ring] at hi
  exact ⟨Ω,ho,hi,he,hc,fun a ha ↦ ⟨hn a ha,hH a ha a ha a ha⟩⟩

end LeanGeometry.Ilmanen1995
