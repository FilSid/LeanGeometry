module

public import TauCeti.Geometry.Manifold.GroupAction.Linearization
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Holomorphic linearization of a finite action

Use finite Bochner averaging over the complex field at analytic regularity.
The chart belongs to the maximal holomorphic atlas, and the linear action in
these coordinates is the derivative action. The same germ kernel criterion
detects faithfulness after splitting off trivial summands.
-/

public section
namespace LeanGeometry

open Filter Set IsManifold MulAction
open scoped Manifold ContDiff Topology

variable {E X H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [TopologicalSpace X] [ChartedSpace E X]
  [Group H] [Finite H] [MulAction H X] {x : X}

local notation "I" => 𝓘(ℂ, E)

/-- Holomorphic coordinates centered at a common fixed point, intertwining a
finite action with its tangent representation in both directions. -/
theorem exists_holomorphic_finite_action_chart [IsManifold I ω X]
    (hhol : ∀ h : H, ContMDiff I I ω fun y : X ↦ h • y) (hfix : ∀ h : H, h • x = x) :
    ∃ (σ : ContRepresentation ℂ H E) (e : OpenPartialHomeomorph X E),
      x ∈ e.source ∧ e x = 0 ∧ e ∈ maximalAtlas I ω X ∧
      (∀ h : H, ∀ y ∈ e.source, h • y ∈ e.source ∧ e (h • y) = σ h (e y)) ∧
      (∀ h : H, ∀ z ∈ e.target, σ h z ∈ e.target ∧ e.symm (σ h z) = h • e.symm z) ∧
      (∀ h : H, HasFDerivAt (e ∘ (h • ·) ∘ e.symm) (σ h) 0) ∧
      ∀ h : H, σ h = 1 ↔ h ∈ TauCeti.MulAction.germKernel H x := by
  obtain ⟨σ, e, hx, he, hf, hi, heq, hk⟩ :=
    TauCeti.exists_equivariant_contMDiff_chart hhol (by simp) hfix
  refine ⟨σ, e, hx, he, e.mem_maximalAtlas_of_contMDiffOn hf hi, heq, ?_, ?_, hk⟩
  · intro h z hz
    obtain ⟨hm, ht⟩ := heq h _ (e.map_target hz)
    rw [e.right_inv hz] at ht
    rw [← ht]
    exact ⟨e.map_source hm, e.left_inv hm⟩
  · intro h
    apply (σ h).hasFDerivAt.congr_of_eventuallyEq
    have h0 : 0 ∈ e.target := he ▸ e.map_source hx
    filter_upwards [e.open_target.mem_nhds h0] with z hz
    exact (heq h _ (e.map_target hz)).2.trans (congrArg (σ h) (e.right_inv hz))

/-- A representation detecting the germ kernel of a faithful finite holomorphic
action on a preconnected Hausdorff manifold is faithful. The representation
space can be a transverse slice. -/
theorem injective_of_holomorphic_germKernel [T2Space X] [PreconnectedSpace X]
    [FaithfulSMul H X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (hhol : ∀ h : H, ContMDiff I I ω fun y : X ↦ h • y)
    {ρ : ContRepresentation ℂ H F}
    (hk : ∀ h : H, ρ h = 1 ↔ h ∈ TauCeti.MulAction.germKernel H x) :
    Function.Injective ρ := by
  have he := TauCeti.germKernel_eq_ker (fun h ↦ (hhol h).of_le (by simp))
    (fun _ ↦ isMulTorsion_of_finite) x
  intro g h hgh
  have hker : g⁻¹ * h ∈ TauCeti.MulAction.germKernel H x := by
    rw [← hk, map_mul, ← hgh, ← map_mul, inv_mul_cancel, map_one]
  rw [he, MonoidHom.mem_ker] at hker
  apply inv_mul_eq_one.mp
  apply toPerm_injective (β := X)
  exact hker.trans (map_one (toPermHom H X)).symm

end LeanGeometry
