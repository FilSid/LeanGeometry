module

public import LeanGeometry.Ilmanen1995.EmbeddedCutComponents
public import LeanGeometry.Ilmanen1995.GaussianBlowupNestedCuts
import Mathlib.Tactic.Linarith

/-! # Embedded components of the selected slices at arbitrary multiplicity -/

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

/-- Away from curvature concentration, the actual approximants split
into exactly the limiting number of embedded material components on the
selected regular cuts. Each component has area at most the prescribed
near-unit multiple of Euclidean disk area on all smaller balls.
No separation of the spatial images is asserted. -/
public theorem HasIntegralGaussianBlowup.embedded_components
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F σ y T k t S W (ν (-1)) Λ C B) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ Q,
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B ∧
      ∀ p ∈ (ν (-1)).support \ Q, ∃ m : ℕ, 0 < m ∧ θ p = m ∧ HasNestedMaterialCuts S p m ∧
        ∀ η > 0, ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ i in atTop,
          (∃ r, (S i).IsCoveringMaterialCut p a r m) ∧
          ∀ r, (S i).IsCoveringMaterialCut p a r m →
            ∀ c : ConnectedComponents ↥((S i).position ⁻¹' Metric.closedBall p r),
              IsClosedEmbedding ((materialComponent c).domRestrict (S i).position) ∧
              ∀ z ∈ Metric.closedBall p r, ∀ s ∈ Ioc (0:ℝ) r,
                (S i).area.real (materialComponent c ∩ (S i).position ⁻¹' Metric.ball z s) < Real.pi*(1+η)*s^2 := by
  filter_upwards [h.nested_material_cuts hsel] with ε hε
  obtain ⟨Q,hQ,hq⟩ := hε
  refine ⟨Q,hQ,?_⟩
  intro p hp
  obtain ⟨m,hm,he,hn⟩ := hq p hp
  obtain ⟨_,_,_,hW,_,_,hθ,_⟩ := h
  obtain ⟨_,hd,_⟩ := hθ p (hW.symm ▸ hp.1)
  rw [he] at hd
  refine ⟨m,hm,he,hn,?_⟩
  intro η hη
  exact hn.embedded_components hsel.1.2.2.2.2.1 hd hsel.1.unit_defect
    (by linarith only [mul_pos Real.pi_pos hη])

end LeanGeometry.Ilmanen1995
