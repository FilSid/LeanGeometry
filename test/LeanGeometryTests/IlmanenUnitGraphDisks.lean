module

import LeanGeometry.Ilmanen1995.UnitGraphDisks
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenUnitGraphDisks

open LeanGeometry.Ilmanen1995

open Filter MeasureTheory Set Topology
open scoped ContDiff Manifold InnerProductSpace
open ProperImmersedSurfaceSlice

assert_no_sorry HasConvexGraphDiskOnBall
assert_no_sorry HasGraphEstimateOnBall.convex_graph_disk
assert_no_sorry HasIntegralGaussianBlowup.unit_component_graph_disks

section Graph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Z Y : Set E} {p : E} {L : Submodule ℝ E} {H : L → E} {R S r s δ κ : ℝ}

example (h : HasGraphEstimateOnBall Z p L H r s δ) (hZ : IsClosed Z)
    (hlarge : HasGraphEstimateOnBall Y p L H R S κ) (hκ : κ ≤ 1 / 2)
    (hR : 0 < R) (hs : 0 < s) (hsS : s ≤ S / 2) :
    ∃ Ω : Set L, Convex ℝ Ω ∧ StarConvex ℝ (0 : L) Ω ∧ IsConnected Ω ∧ ContractibleSpace Ω ∧
      (fun a : L ↦ p + (a : E) + H a) '' Ω = Z ∩ Metric.ball p s ∧
      ∀ a ∈ Ω, ∀ b ∈ Ω, ∀ c ∈ Ω, ∀ d ∈ Ω,
        ‖H a‖ / r + ‖fderiv ℝ H b‖ + r * ‖fderiv ℝ H c‖ ^ 2 +
          r * ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ H) d) ≤ δ := by
  obtain ⟨Ω, _, _, _, _, hv, hstar, hc, ht, he, _, _, hb, _⟩ :=
    h.convex_graph_disk hZ hlarge hκ hR hs hsS
  exact ⟨Ω, hv, hstar, hc, ht, he, hb⟩

end Graph

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ ν : ℝ → Measure E} {σ : ℝ → Measure M} {y : E} {T : ℝ}
    {W : Measure (SurfaceVarifoldPoint E)} {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d : ℝ} {k t : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E} [Λ.Regular]
    {C : ℝ} {B : ℝ → ℝ}

/- Extract an actual embedding of the open Euclidean disk for every selected
limit sheet, with range the full support inside the common ambient ball. -/
example
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F σ y T k t S W (ν (-1)) Λ C B) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ Q,
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B ∧
      ∀ p ∈ (ν (-1)).support \ Q, ∃ m : ℕ, 0 < m ∧ θ p = m ∧
        ∀ η > 0, ∀ δ > 0, ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ s ∈ Icc (r/4) (r/2),
          ∃ V : Fin m → Measure (SurfaceVarifoldPoint E),
            HasEmbeddedComponentSequence S p (r/4) s η V ∧ HasLocalUnitComponents W θ p s V ∧
            ∀ j, (∃ (L : Submodule ℝ E) (H : L → E),
              HasGraphEstimateOnBall (surfaceVarifoldMass (V j)).support p L H r s δ) ∧
              ContractibleSpace ↥((surfaceVarifoldMass (V j)).support ∩ Metric.ball p s) ∧
              ∃ f : ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) → E,
                IsEmbedding f ∧ range f = (surfaceVarifoldMass (V j)).support ∩ Metric.ball p s := by
  filter_upwards [h.unit_component_graph_disks hsel] with ε hε
  obtain ⟨Q, hQ, hq⟩ := hε
  refine ⟨Q, hQ, ?_⟩
  intro p hp
  obtain ⟨m, hm, he, L, H, hsmall⟩ := hq p hp
  refine ⟨m, hm, he, ?_⟩
  intro η hη δ hδ
  filter_upwards [hsmall η hη δ hδ] with r hr
  obtain ⟨s, hs, V, hX, hV, _, e, hg⟩ := hr
  refine ⟨s, hs, V, hX, hV, ?_⟩
  intro j
  obtain ⟨hest, Ω, _, _, _, _, _, _, _, ht, _, _, _, _, ⟨g, _⟩, ⟨i⟩⟩ := hg j
  refine ⟨⟨L (e j), H (e j), hest⟩, g.contractibleSpace_iff.mp ht,
    Subtype.val ∘ i.symm, IsEmbedding.subtypeVal.comp i.symm.isEmbedding, ?_⟩
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact (i.symm x).property
  intro hz
  exact ⟨i ⟨z, hz⟩, congrArg Subtype.val (i.symm_apply_apply _)⟩

end LeanGeometryTests.IlmanenUnitGraphDisks
