module

public import LeanGeometry.Geometry.Kahler.FiberFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Local analytic descent of a flow to an embedded quotient

The analytic direct-image hypothesis is stated on open subsets of
the base, for scalar functions, with ambient extensions only as germs.
It is separate from the algebraic direct-image condition. Applied to
affine coordinates it gives holomorphicity at every point of the
quotient, including singular points.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter Set Topology
open scoped ContDiff

variable {n d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] {π : X → Y}
local notation "W" => (Fin d → ℂ)

/-- The analytic direct-image condition for scalar functions in an
affine embedding. A function on an open set is represented by a local
ambient holomorphic function whenever its pullback is holomorphic. -/
@[expose] def HasAnalyticDescent (n : ℕ) {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] (π : X → Y) (p : Y → W) : Prop :=
  ∀ U : Set Y, IsOpen U → ∀ h : Y → ℂ, ContinuousOn h U →
    (∀ (e : Chart n X) z, z ∈ e.val.target → π (e.val.symm z) ∈ U →
      DifferentiableAt ℂ ((h ∘ π) ∘ e.val.symm) z) →
    ∀ y ∈ U, ∃ H : W → ℂ, ContDiffAt ℂ ω H (p y) ∧ (H ∘ p) =ᶠ[𝓝 y] h

/-- Holomorphicity at a point of the embedded space, expressed by a
representative in the ambient affine coordinates. -/
@[expose] def HasHolomorphicGerm (p : Y → W) (P : Y → Y) (y : Y) : Prop :=
  ∃ H : W → W, ContDiffAt ℂ ω H (p y) ∧ (H ∘ p) =ᶠ[𝓝 y] (p ∘ P)

/-- All time maps of the descended action have local holomorphic
representatives. Applying the same theorem at negative time supplies
the inverse on the embedded space. -/
theorem HasAnalyticDescent.hasHolomorphicGerm_of_flow {p : Y → W}
    (hd : HasAnalyticDescent n π p) (hp : Continuous p)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → DifferentiableAt ℂ ((p ∘ π) ∘ e.val.symm) z)
    {Φ : Flow ℝ X} {Ψ : Flow ℝ Y}
    (hΦ : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source → DifferentiableAt ℂ (q.val ∘ Φ t ∘ e.val.symm) z)
    (he : ∀ t x, π (Φ t x) = Ψ t (π x)) (t : ℝ) (y : Y) :
    HasHolomorphicGerm p (Ψ t) y := by
  have ht (e : Chart n X) z (hz : z ∈ e.val.target) :
      DifferentiableAt ℂ (((p ∘ Ψ t) ∘ π) ∘ e.val.symm) z := by
    have h : DifferentiableAt ℂ ((p ∘ π ∘ Φ t) ∘ e.val.symm) z :=
      differentiableAt_comp_chart hh ((Φ.continuous_toFun t).continuousAt.comp
        (e.val.continuousAt_symm hz)) (fun q hq ↦ hΦ t e q z hz hq)
    simpa only [Function.comp_def, he] using h
  have hcoord (i : Fin d) : ∃ H : W → ℂ, ContDiffAt ℂ ω H (p y) ∧
      (H ∘ p) =ᶠ[𝓝 y] fun z ↦ p (Ψ t z) i := by
    apply hd univ isOpen_univ _ ((continuous_apply i).comp
      (hp.comp (Ψ.continuous_toFun t))).continuousOn _ y (mem_univ y)
    intro e z hz _
    exact differentiableAt_pi.mp (ht e z hz) i
  choose H hH heq using hcoord
  refine ⟨fun z i ↦ H i z, contDiffAt_pi.mpr hH, ?_⟩
  filter_upwards [eventually_all.mpr heq] with z hz
  exact funext hz

end LeanGeometry.Kahler
