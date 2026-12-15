module

public import LeanGeometry.Ilmanen1995.NestedMaterialCuts
import all LeanGeometry.Ilmanen1995.NestedMaterialCuts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Nested material cuts at an arbitrary multiplicity off the concentration set -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Manifold
open ProperImmersedSurfaceSlice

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

/-- Vague convergence of the two measures and the pointwise small-atom
bound yield the nested family without any shrinker hypothesis. -/
public theorem ProperImmersedSurfaceSlice.nested_cuts_of_vague_density {m : ℕ} {L : ℝ} [W.Regular]
    (hS : ∀ i, ContMDiff IP 𝓘(ℝ, E) ∞ (S i).position)
    (hV : VagueMeasureTendsto (fun i ↦ (S i).varifold) atTop W)
    (hΛ : VagueMeasureTendsto (fun i ↦ (S i).curvatureEnergyMeasure) atTop Λ)
    (hm : 0 < m)
    (hd : Tendsto (fun r ↦ (surfaceVarifoldMass W).real (Metric.ball y r) / (Real.pi*r^2)) (𝓝[>] 0) (𝓝 (m:ℝ)))
    (hL : 16*((m:ℝ)+1) ≤ L)
    (he : Λ {y} < ENNReal.ofReal (Real.pi / 16 / L^3)) :
    HasNestedMaterialCuts S y m :=
  nested_of_covering (covering_cuts_of_vague_density hS hV hΛ hm hd hL he)

/-- All components of cuts obtained from the same raw slices approach
the center, with inclusion bijections between fixed nested scales. -/
public theorem HasIntegralGaussianBlowup.nested_material_cuts
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F σ y T k t S W (ν (-1)) Λ C B) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ Q,
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B ∧
      ∀ p ∈ (ν (-1)).support \ Q, ∃ m : ℕ, 0 < m ∧ θ p = m ∧ HasNestedMaterialCuts S p m := by
  let L := 16*(max d 0 + 1)
  have hL : 0 < L := by unfold L; positivity
  have hs : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε^2 < Real.pi / 16 / L^3 := by
    have ht : Tendsto (fun ε : ℝ ↦ ε^2) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Tendsto (fun a : ℝ ↦ a) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).pow 2
    exact ht.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨_,hw,_,hW,_,_,hθ,_,_,_,ht⟩ := h
  obtain ⟨hc,_,_,_,hQ⟩ := hsel
  obtain ⟨_,_,_,ha,hV,_,hΛ,_⟩ := hc
  filter_upwards [self_mem_nhdsWithin,hs] with ε hε hsmall
  obtain ⟨Q,hset,_⟩ := hQ ε hε
  refine ⟨Q,hset,?_⟩
  rintro p ⟨hp,hp'⟩
  obtain ⟨⟨m,hm,he⟩,hd,_⟩ := hθ p (hW.symm ▸ hp)
  have hm' : (m:ℝ) ≤ d := by
    simpa [he] using ((ht (-1) (by norm_num)).2.2.2.2.2 p hp).2
  have hat : Λ {p} < ENNReal.ofReal (ε^2) := by
    rw [hset.1] at hp'
    exact lt_of_not_ge hp'
  rw [he] at hd
  refine ⟨m,hm,he,nested_cuts_of_vague_density
    (fun i ↦ (ha i).2.2.2.2.1) hV hΛ hm hd (L := L) ?_ ?_⟩
  · unfold L
    linarith only [hm',le_max_left d (0:ℝ)]
  exact hat.trans_le (ENNReal.ofReal_le_ofReal hsmall.le)

end LeanGeometry.Ilmanen1995
