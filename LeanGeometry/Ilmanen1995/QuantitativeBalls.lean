module

public import LeanGeometry.Ilmanen1995.ConcentrationTolerance
public import LeanGeometry.Ilmanen1995.WindowGraphDisks
public import LeanGeometry.Ilmanen1995.UniformFilledHalfBall
public import LeanGeometry.Ilmanen1995.AnnularDensityTransfer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Quantitative regular and exceptional balls for one filled atlas

Choose the threshold from the initial area bound alone. Both local
conclusions then use the curvature measure, the material sequence and the
regular inclusion of the exhaustion. The selection within a regular
ball can depend on that ball.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

universe uE

local notation "coeff" => ((3 + 8192 * 4) * 67108864 : ℝ)

section

variable {M E X : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace X]

/-- Whole marked components of the approximating slices, their sum as
varifolds and the graph estimate on the same labels. -/
@[expose] public def HasMarkedGraphDisks (S : ℕ → ProperImmersedSurfaceSlice M E)
    (W : Measure (SurfaceVarifoldPoint E)) (ν : Measure E) (Q : Set E) (θ : E → ℝ)
    (f : X → E) (A : EmbeddedShrinkerChartAtlas E) (D : ℝ) (p : E) (r ε : ℝ) : Prop :=
  ball p r ⊆ Qᶜ ∧ ∃ n : ℕ, 0 < n ∧ n ≤ windowCountBound D ∧ ∃ s ∈ Ioo (r/4) (r/2),
    ∃ V : Fin n → Measure (SurfaceVarifoldPoint E),
      HasEmbeddedComponentSequence S p (r/4) s (windowExcess D ε) V ∧
      HasLocalUnitSheets W θ p s (windowExcess D ε) V ∧
      (∑ j, V j) = W.restrict (Prod.fst ⁻¹' ball p s) ∧
      HasUniformSheetEstimates S W θ p r (r/4) (coeff*ε) V ∧
      HasAtlasGraphDisks W ν Q θ f A p r (s/819200) (coeff*ε) V

/-- At every admissible outer radius, the measures cover the cut at
some s between r/4 and r/2. The graph estimates apply on the inner
ball of radius s/819200. -/
@[expose] public def HasRegularBallEstimates (S : ℕ → ProperImmersedSurfaceSlice M E)
    (W : Measure (SurfaceVarifoldPoint E)) (Λ ν : Measure E) (Q : Set E) (θ : E → ℝ)
    (f : X → E) (A : EmbeddedShrinkerChartAtlas E) (D e : ℝ) : Prop :=
  ∀ ε ∈ Ioc 0 e, ∀ p ∈ ν.support, ∀ R > 0, ∀ r ∈ Ioc 0 (ε/R),
    ball p r ⊆ ball 0 R → Λ (ball p r) < ENNReal.ofReal (ε^2) →
    HasMarkedGraphDisks S W ν Q θ f A D p r ε

omit [BorelSpace M] [TopologicalSpace X] in
/-- The chosen threshold works at every regular point, including
points with a positive atom below that threshold. -/
public theorem HasRegularBallEstimates.eventually_at
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {Λ ν : Measure E} [Λ.Regular] {Q : Set E} {θ : E → ℝ} {f : X → E}
    {A : EmbeddedShrinkerChartAtlas E} {D e : ℝ}
    (h : HasRegularBallEstimates S W Λ ν Q θ f A D e) (he : 0 < e)
    (hQ : Q = {p | ENNReal.ofReal (e ^ 2) ≤ Λ {p}}) {p : E} (hp : p ∈ ν.support \ Q) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), HasMarkedGraphDisks S W ν Q θ f A D p r e := by
  let R := ‖p‖ + 1
  have hR : 0 < R := by unfold R; positivity
  have hl : Λ {p} < ENNReal.ofReal (e^2) :=
    lt_of_not_ge (fun hn ↦ hp.2 (hQ.symm ▸ show p ∈ {z | ENNReal.ofReal (e^2) ≤ Λ {z}} from hn))
  obtain ⟨U,hsub,ho,hU⟩ := ({p} : Set E).exists_isOpen_lt_of_lt _ hl
  have h0 : p ∈ ball 0 R := by rw [mem_ball,dist_zero_right]; exact lt_add_one _
  obtain ⟨d,hd,hb⟩ := Metric.mem_nhds_iff.mp
    ((ho.inter isOpen_ball).mem_nhds (show p ∈ U ∩ ball 0 R from ⟨hsub rfl,h0⟩))
  filter_upwards [Ioc_mem_nhdsGT (lt_min hd (div_pos he hR))] with r hr
  have hbr := (ball_subset_ball (hr.2.trans (min_le_left ..))).trans hb
  exact h e ⟨he,le_rfl⟩ p hp.1 R hR r ⟨hr.1,hr.2.trans (min_le_right ..)⟩
    (hbr.trans inter_subset_right) ((measure_mono (hbr.trans inter_subset_left)).trans_lt hU)

variable [ChartedSpace ℂ X]

/-- The prescribed half-ball alternative, with the actual inclusion
of the regular part in the branched parametrization. -/
@[expose] public def HasExceptionalBallEstimates (A : EmbeddedShrinkerChartAtlas E)
    (Λ : Measure E) (Q : Set E) (f : X → E) (i : A.manifold → X) (D C₁ e : ℝ) : Prop :=
  ∀ ε ∈ Ioc 0 e, ∀ q ∈ Q, ∀ R > 0, ∀ r ∈ Ioc 0 (ε/R),
    ball q r ⊆ ball 0 R → Λ (ball q r \ {q}) < ENNReal.ofReal (ε^2) →
    ∀ x ∈ A.immersion ⁻¹' (ball q (r/2) \ {q}), ∀ U : Opens A.manifold,
      (U : Set A.manifold) = connectedComponentIn (A.immersion ⁻¹' (ball q (r/2) \ {q})) x →
      A.HasFilledHalfBallComponent q r (sliceLengthFactor D) C₁ ε U f i

end

end LeanGeometry.Ilmanen1995
