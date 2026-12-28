module

public import LeanGeometry.Geometry.Kahler.HomogeneousFlow
public import LeanGeometry.Geometry.Kahler.FiberRegular
public import LeanGeometry.Geometry.Kahler.GradientTrajectory
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! # Regular values of a homogeneous gradient quotient

Only the weight equation in the original manifold charts is needed.
A homogeneous coordinate may have a zero or complex weight.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Function Set Topology
open scoped Manifold ContDiff

variable {n d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
    {π : X → Y} {p : Y → Fin d → ℂ}
local notation "V" => (Fin n → ℂ)

/-- The quotient action, its ambient formula and the invariance of all
regular values follow from the weight at the gradient vector. -/
theorem IsPositiveForm.existsUnique_homogeneous_gradient_quotient (hw : IsPositiveForm w)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hΦ : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source → DifferentiableAt ℂ (q.val ∘ Φ t ∘ e.val.symm) z)
    (hπ : IsQuotientMap π) (hp : Injective p)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → DifferentiableAt ℂ ((p ∘ π) ∘ e.val.symm) z)
    (c : Fin d → ℂ)
    (hwgt : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ i,
      fderiv ℂ ((p ∘ π) ∘ e.val.symm) z (hw.chartGradient f e z) i = c i * p (π (e.val.symm z)) i) :
    ∃! Ψ : Flow ℝ Y, (∀ t x, π (Φ t x) = Ψ t (π x)) ∧
      (∀ t y i, p (Ψ t y) i = Complex.exp (c i * t) * p y i) ∧
      (∀ t y, HasHolomorphicGerm p (Ψ t) y) ∧ ∀ k, IsInvariant Ψ (regularValues n k π p) := by
  have hd (x : X) (i : Fin d) :
      HasDerivAt (fun t ↦ p (π (Φ t x)) i) (c i * p (π x) i) 0 := by
    let e := achart V x
    have hx : Φ 0 x ∈ e.val.source := by rw [Φ.map_zero_apply]; exact mem_chart_source _ _
    have hz := e.val.map_source hx
    have h := ((hh e _ hz).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
      0 ((hγ x 0 (mem_univ _)).2 e hx)
    have he := hwgt e _ hz i
    rw [e.val.left_inv hx, Φ.map_zero_apply] at he
    simp only [Φ.map_zero_apply, ContinuousLinearMap.coe_restrictScalars'] at h
    rw [← he]
    apply (hasDerivAt_pi.mp h i).congr_of_eventuallyEq
    filter_upwards [(hγ x 0 (mem_univ _)).1.eventually (e.val.open_source.eventually_mem hx)]
      with t ht
    exact congrArg (fun y ↦ p (π y) i) (e.val.left_inv ht).symm
  obtain ⟨Ψ, ⟨he,hd',hh'⟩, hu⟩ := existsUnique_descended_flow_of_homogeneous Φ hπ p hp c hd
  exact ⟨Ψ, ⟨he,hd',hh',regularValues_invariant hπ.continuous hh hΦ he hh'⟩,
    fun Ξ hΞ ↦ hu Ξ ⟨hΞ.1,hΞ.2.1,hΞ.2.2.1⟩⟩

end LeanGeometry.Kahler
