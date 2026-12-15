module

public import LeanGeometry.Ilmanen1995.LabeledImageLimits
import Mathlib.Tactic.Linarith

/-! # Unit-density components and exact counts for the parabolic reference limit -/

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

variable {p : E} {a : ℝ} {m : ℕ} {V : Fin m → Measure (SurfaceVarifoldPoint E)}

/-- With the canonical global density this equality also holds off
the support. Its right hand side is the number of local labels. -/
public theorem HasLocalUnitComponents.count
    (hc : HasLocalUnitComponents W θ p a V) (hg : HasSurfaceTangentGraph W A θ τ)
    {z : E} (hz : z ∈ Metric.ball p a) :
    θ z = (Nat.card {j // z ∈ (surfaceVarifoldMass (V j)).support} : ℝ) := by
  obtain ⟨hf,hn⟩ := hc.2.2.2 z hz
  by_cases hs : z ∈ (surfaceVarifoldMass W).support
  · exact hn hs
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hθ,_⟩ := hg
  have hz0 : θ z = 0 := le_antisymm (le_of_not_gt (mt (hθ z).2.1.mp hs)) (hθ z).1
  let : IsEmpty {j // z ∈ (surfaceVarifoldMass (V j)).support} :=
    ⟨fun j ↦ hs (hf.mpr ⟨j.val,j.property⟩)⟩
  simp [hz0]

/-- Separate unit-density weak limits near every point outside the
concentration set. The sequence records marked vague convergence.
For these same witnesses, `IsComponentLabeling.image_limits` gives
unweighted image measures and both local Hausdorff inclusions. -/
public theorem HasIntegralGaussianBlowup.unit_component_limits
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F σ y T k t S W (ν (-1)) Λ C B) :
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
  filter_upwards [h.nested_material_cuts hsel] with ε hε
  obtain ⟨Q,hQ,hq⟩ := hε
  refine ⟨Q,hQ,?_⟩
  intro p hp
  obtain ⟨m,hm,he,hn⟩ := hq p hp
  obtain ⟨_,hw,_,hW,hg,_,hθ,_⟩ := h
  refine ⟨m,hm,he,?_⟩
  intro η hη
  filter_upwards [hn.exists_unit_limits hsel.1.2.2.2.2.1 hsel.1.unit_defect hθ
    (hW.symm ▸ hp.1) he hη] with a ha
  obtain ⟨s,hs,V,hX,hL⟩ := ha
  exact ⟨s,hs,V,hX,hL,fun _ hz ↦ hL.count hg hz,
    fun j ↦ ⟨hL.area hg j,fun _ hz _ hr ↦ hX.mass_le hη j hz hr⟩⟩

end LeanGeometry.Ilmanen1995
