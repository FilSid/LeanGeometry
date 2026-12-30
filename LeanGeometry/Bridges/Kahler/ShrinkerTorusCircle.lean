module

public import LeanGeometry.Bridges.Kahler.ShrinkerTorusSmooth
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleReduction
public import Mathlib.Algebra.Group.Action.Faithful

/-! # Circle actions of integral directions in a holomorphic torus

The action is pulled back along the chosen integral homomorphism. Its time
variable uses the ordinary angular exponential, with no change of scale.
-/

public section
noncomputable section
namespace LeanGeometry.Kahler

open KAWA Multiplicative
open scoped ContDiff Manifold

variable (X : Type*) {G : Type*} [Group G] [TopologicalSpace G] [MulAction G X]
    {k : ℕ} (e : G ≃ₜ* (Fin k → Circle)) (v : Fin k → ℤ)

/-- Restriction of the original torus action to the circle of weights `v`. -/
@[expose, instance_reducible] def torusCircleAction : MulAction Circle X :=
  MulAction.compHom X (e.symm.toMulEquiv.toMonoidHom.comp (circleDirection v).toMonoidHom)

variable {X}

theorem torusCircleAction_smul (z : Circle) (x : X) :
    letI := torusCircleAction X e v
    z • x = e.symm (circleDirection v z) • x := rfl

/-- Primitive weights give an effective circle on every faithful torus space. -/
theorem faithfulSMul_torusCircleAction [FaithfulSMul G X] (hv : Finset.univ.gcd v = 1) :
    letI := torusCircleAction X e v
    FaithfulSMul Circle X := by
  let := torusCircleAction X e v
  exact ⟨fun h ↦ injective_circleDirection hv
    (e.symm.injective (eq_of_smul_eq_smul (α := X) h))⟩

variable [TopologicalSpace X] [ContinuousSMul G X]

/-- Joint continuity passes to the circle parametrization. -/
theorem continuousSMul_torusCircleAction :
    letI := torusCircleAction X e v
    ContinuousSMul Circle X := by
  let := torusCircleAction X e v
  exact ⟨(e.symm.continuous.comp ((circleDirection v).continuous.comp
    continuous_fst)).smul continuous_snd⟩

theorem torusCircleAction_exp_smul (t : ℝ) (x : X) :
    letI := torusCircleAction X e v
    Circle.exp t • x = torusFlow X e (fun i ↦ (v i : ℝ)) t x := by
  let := torusCircleAction X e v
  have h := torusOneParameter_smul_intCast v 1 t
  rw [one_smul, mul_one] at h
  rw [torusCircleAction_smul, torusFlow_apply, h]

variable {n : ℕ} [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "V" => (Fin n → ℂ)
local notation "M" => 𝓘(ℂ, V)

omit [ContinuousSMul G X] [IsManifold M ω X] in
/-- The restricted action consists of holomorphic maps. -/
theorem contMDiff_torusCircleAction (hh : ∀ g : G, ContMDiff M M ω (fun x : X ↦ g • x)) :
    letI := torusCircleAction X e v
    ∀ z : Circle, ContMDiff M M ω (fun x : X ↦ z • x) :=
  fun z ↦ hh (e.symm (circleDirection v z))

/-- The moment identity for the integral generator gives the actual velocity
required for the Hamiltonian circle reduction. -/
theorem IsPositiveForm.hasDerivAt_torusCircleAction [T2Space X]
    {w : ↥(closedForms n X)} (hw : IsPositiveForm w)
    (hh : ∀ g : G, ContMDiff M M ω (fun x : X ↦ g • x))
    (u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)
    (hu : ∀ (q : Chart n X) z, z ∈ q.val.target →
      torusGenerator e q z (fun i ↦ (v i : ℝ)) = Complex.I • hw.chartGradient u q z) :
    letI := torusCircleAction X e v
    ∀ (x : X) (q : Chart n X), x ∈ q.val.source →
      HasDerivAt (fun t ↦ q.val (Circle.exp t • x)) (Complex.I • hw.chartGradient u q (q.val x))
        0 := by
  let := torusCircleAction X e v
  intro x q hx
  have h := (torusGenerator_spec e hh (fun i ↦ (v i : ℝ))).2.2 x 0 q
    (by rw [Flow.map_zero_apply]; exact hx)
  rw [Flow.map_zero_apply, hu q _ (q.val.map_source hx)] at h
  simpa only [torusCircleAction_exp_smul e v] using h

end LeanGeometry.Kahler
