module

public import LeanGeometry.Ilmanen1995.SmoothShrinkerChart
public import LeanGeometry.Ilmanen1995.GaussianBlowupGraphs

/-! # The smooth graph locus of the parabolic reference slice -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {W : Measure (SurfaceVarifoldPoint E)} {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    {U : Set E} {p : E →L[ℝ] Plane} {V : Set Plane} {G : Plane → E} {m : ℝ}

/-- A smooth, positively weighted projected graph of the entire support
near the point. The weak equation, its pointwise full-trace version,
and both area equalities concern one and the same chart. -/
@[expose] public def HasSmoothShrinkerGraphAt (W : Measure (SurfaceVarifoldPoint E))
    (θ : E → ℝ) (x : E) : Prop :=
  ∃ (U : Set E) (p : E →L[ℝ] Plane) (V : Set Plane) (G : Plane → E) (K : ℝ) (n : ℕ)
    (h : IsProjectedSurfaceChart (surfaceVarifoldMass W).support U p V G),
    x ∈ (surfaceVarifoldMass W).support ∩ U ∧
    0 < n ∧ θ x = n ∧ (∀ z ∈ V, θ (G z) = θ x) ∧ 0 ≤ K ∧
    (∀ a ∈ V, ∀ b ∈ V, ‖fderiv ℝ G b - fderiv ℝ G a‖ ≤ K * Real.sqrt ‖b-a‖) ∧
    IsWeakShrinkerChartOn V G ∧ ContDiffOn ℝ ∞ G V ∧
    (∀ a ∈ V, chartShrinkerResidual 1 G frame 0 a = 0) ∧
    (surfaceVarifoldMass W).restrict U = ENNReal.ofReal (θ x) •
      ((volume.withDensity (coareaAreaDensity G V)).restrict V).map G ∧
    W.restrict (Prod.fst ⁻¹' U) = ENNReal.ofReal (θ x) •
      ((volume.withDensity (coareaAreaDensity G V)).comap (Subtype.val : V → Plane)).map
        h.marked

variable {x : E}

omit [BorelSpace E] in
/-- The chart already constructed by the weak graph theorem is smooth. -/
public theorem HasWeakShrinkerGraphAt.smooth (hx : HasWeakShrinkerGraphAt W θ x) :
    HasSmoothShrinkerGraphAt W θ x := by
  obtain ⟨U,p,V,G,K,n,h,hx,hn,he,hθ,hK,hh,hw,hμ⟩ := hx
  obtain ⟨hc,hs⟩ := hw.smooth_of_projected h hK hh
  exact ⟨U,p,V,G,K,n,h,hx,hn,he,hθ,hK,hh,hw,hc,hs,hμ⟩

omit [BorelSpace E] in
/-- Recover the original chart data without changing the underlying
measure, density or support point. -/
public theorem HasSmoothShrinkerGraphAt.weak (hx : HasSmoothShrinkerGraphAt W θ x) :
    HasWeakShrinkerGraphAt W θ x := by
  obtain ⟨U,p,V,G,K,n,h,hx,hn,he,hθ,hK,hh,hw,_,_,hμ⟩ := hx
  exact ⟨U,p,V,G,K,n,h,hx,hn,he,hθ,hK,hh,hw,hμ⟩

/-- A smooth chart for every relatively minimal density, including
locally constant multiplicity greater than one. -/
public theorem IsWeakStaticSurfaceShrinker.exists_smooth_graph_of_local_min
    (hw : IsWeakStaticSurfaceShrinker W) (hg : HasSurfaceTangentGraph W A θ τ)
    (hθ : HasIntegralPlaneTangents W θ)
    (hx : x ∈ (surfaceVarifoldMass W).support)
    (hmin : ∀ᶠ y in 𝓝 x, y ∈ (surfaceVarifoldMass W).support → θ x ≤ θ y) :
    HasSmoothShrinkerGraphAt W θ x :=
  (hw.exists_weak_graph_of_local_min hg hθ hx hmin).smooth

variable {m₀ ν : ℝ → Measure E} {y : E} {T : ℝ} {P : ℝ → E → SurfacePlane E} {d : ℝ}

/-- A relatively open dense smooth locus of the actual reference
slice. The complement is characterized by lower nearby densities. -/
public theorem HasIntegralGaussianBlowup.dense_smooth_graphs
    (h : HasIntegralGaussianBlowup m₀ y T ν W A θ τ P d) :
    ∃ O : Set E, IsOpen O ∧ (ν (-1)).support ⊆ closure ((ν (-1)).support ∩ O) ∧
      ∀ x ∈ (ν (-1)).support, (θ x = 1 → x ∈ O) ∧
        (x ∈ O ↔ HasSmoothShrinkerGraphAt W θ x) ∧
        (x ∉ O ↔ ∀ r > 0, ∃ z ∈ Metric.ball x r ∩ (ν (-1)).support, θ z < θ x) := by
  obtain ⟨O,ho,hc,hh⟩ := h.dense_weak_graphs
  refine ⟨O,ho,hc,fun x hx ↦ ?_⟩
  obtain ⟨h1,h2,h3⟩ := hh x hx
  exact ⟨h1,h2.trans ⟨HasWeakShrinkerGraphAt.smooth,HasSmoothShrinkerGraphAt.weak⟩,h3⟩

/-- No exceptional point remains on the reference slice when its
common Gaussian mass is strictly below two. -/
public theorem HasIntegralGaussianBlowup.smooth_graphs_of_mass_lt_two
    (h : HasIntegralGaussianBlowup m₀ y T ν W A θ τ P d) (hd : d < 2)
    (hx : x ∈ (ν (-1)).support) : θ x = 1 ∧ HasSmoothShrinkerGraphAt W θ x :=
  (h.weak_graphs_of_mass_lt_two hd hx).imp_right HasWeakShrinkerGraphAt.smooth

end LeanGeometry.Ilmanen1995
