module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Tactic.Linarith

/-! # One-parameter subgroups and effective circles in a torus

In circle coordinates, lift each orbit through the identity to obtain its unique real
generator. Every neighborhood of a generator in positive dimension contains a positive
multiple of a primitive integral vector, hence a direction generating an effective circle.
The exponential convention here has period `2 * Real.pi`.
-/

public section
noncomputable section
namespace LeanGeometry

open Multiplicative
open scoped Topology

variable {k : ℕ}

/-- The one-parameter group with angular velocities `ξ` in the given circle coordinates. -/
@[expose] def torusOneParameter (ξ : Fin k → ℝ) : Multiplicative ℝ →ₜ* (Fin k → Circle) where
  toFun t i := Circle.exp (t.toAdd * ξ i)
  map_one' := funext fun i ↦ by
    change Circle.exp (0 * ξ i) = 1
    rw [zero_mul, Circle.exp_zero]
  map_mul' s t := funext fun i ↦ by
    change Circle.exp ((s.toAdd + t.toAdd) * ξ i) = _ * _
    rw [add_mul, Circle.exp_add]
  continuous_toFun := continuous_pi fun _ ↦
    Circle.exp.continuous.comp (continuous_toAdd.mul continuous_const)

@[simp] theorem torusOneParameter_apply (ξ : Fin k → ℝ) (t : Multiplicative ℝ) (i : Fin k) :
    torusOneParameter ξ t i = Circle.exp (t.toAdd * ξ i) := rfl

private theorem exists_angular_velocity (ρ : Multiplicative ℝ →ₜ* (Fin k → Circle)) (i : Fin k) :
    ∃ a : ℝ, ∀ t : ℝ, ρ (ofAdd t) i = Circle.exp (t * a) := by
  let g : C(ℝ, Circle) :=
    ⟨fun t ↦ ρ (ofAdd t) i, (continuous_apply i).comp (ρ.continuous.comp continuous_ofAdd)⟩
  have hzero : Circle.exp 0 = g 0 := by
    change Circle.exp 0 = ρ 1 i
    rw [Circle.exp_zero, map_one]
    rfl
  obtain ⟨F, ⟨hF, h⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts g 0 0 hzero
  have hl (t : ℝ) : Circle.exp (F t) = ρ (ofAdd t) i := congrFun h t
  have hadd (s t : ℝ) : F (s + t) = F s + F t := by
    refine congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq
      (g₁ := fun u ↦ F (s + u)) (g₂ := fun u ↦ F s + F u)
      (F.continuous.comp (continuous_const.add continuous_id))
      (continuous_const.add F.continuous) ?_ 0 ?_) t
    · funext u
      change Circle.exp (F (s + u)) = Circle.exp (F s + F u)
      rw [Circle.exp_add, hl, hl, hl, ofAdd_add, map_mul]
      rfl
    · rw [hF, add_zero, add_zero]
  let L : ℝ →+ ℝ := ⟨⟨F, hF⟩, hadd⟩
  refine ⟨F 1, fun t ↦ (hl t).symm.trans (congrArg Circle.exp ?_)⟩
  change L t = t * L 1
  simpa only [smul_eq_mul, mul_one] using map_real_smul L F.continuous t 1

/-- Every continuous one-parameter subgroup of a finite torus has a unique real generator. -/
theorem existsUnique_torusOneParameter (ρ : Multiplicative ℝ →ₜ* (Fin k → Circle)) :
    ∃! ξ : Fin k → ℝ, ρ = torusOneParameter ξ := by
  choose ξ hξ using exists_angular_velocity ρ
  refine ⟨ξ, ContinuousMonoidHom.ext fun t ↦ funext fun i ↦ hξ i t.toAdd, ?_⟩
  intro η hη
  funext i
  have he : Circle.exp ∘ (fun t : ℝ ↦ t * η i) = Circle.exp ∘ (fun t : ℝ ↦ t * ξ i) := by
    funext t
    exact (congrArg (fun g : Multiplicative ℝ →ₜ* (Fin k → Circle) ↦ g (ofAdd t) i)
      hη.symm).trans (hξ i t)
  have h := Circle.isCoveringMap_exp.eq_of_comp_eq
    (g₁ := fun t : ℝ ↦ t * η i) (g₂ := fun t : ℝ ↦ t * ξ i)
    (continuous_id.mul continuous_const) (continuous_id.mul continuous_const) he 0
    (by simp only [zero_mul])
  simpa only [one_mul] using congrFun h 1

/-- The circle homomorphism with integral weights `v`. -/
@[expose] def circleDirection (v : Fin k → ℤ) : Circle →ₜ* (Fin k → Circle) where
  toFun z i := z ^ v i
  map_one' := funext fun i ↦ one_zpow (v i)
  map_mul' z w := funext fun i ↦ mul_zpow z w (v i)
  continuous_toFun := continuous_pi fun i ↦ continuous_zpow (v i)

@[simp] theorem circleDirection_apply (v : Fin k → ℤ) (z : Circle) (i : Fin k) :
    circleDirection v z i = z ^ v i := rfl

/-- Primitive weights make the circle homomorphism injective. -/
theorem injective_circleDirection {v : Fin k → ℤ} (hv : Finset.univ.gcd v = 1) :
    Function.Injective (circleDirection v) := by
  apply (injective_iff_map_eq_one _).mpr
  intro z hz
  have hd : (orderOf z : ℤ) ∣ Finset.univ.gcd v :=
    Finset.dvd_gcd fun i _ ↦ orderOf_dvd_iff_zpow_eq_one.mpr (congrFun hz i)
  rw [hv, orderOf_dvd_iff_zpow_eq_one, zpow_one] at hd
  exact hd

/-- Scaling an integral generator amounts to reparametrizing its circle subgroup. -/
theorem torusOneParameter_smul_intCast (v : Fin k → ℤ) (c t : ℝ) :
    torusOneParameter (c • fun i ↦ (v i : ℝ)) (ofAdd t) =
      circleDirection v (Circle.exp (t * c)) := by
  funext i
  change Circle.exp (t * (c * (v i : ℝ))) = Circle.exp (t * c) ^ v i
  rw [← mul_assoc, mul_comm (t * c), Circle.exp_intCast_mul]

private theorem exists_ne_zero_lattice_approx (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℤ, m ≠ 0 ∧ |δ * m - x| ≤ δ := by
  have hl := (le_div_iff₀ hδ).mp (Int.floor_le (x / δ))
  have hu := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (x / δ))
  by_cases h : ⌊x / δ⌋ = 0
  · rw [h, Int.cast_zero] at hl hu
    refine ⟨1, one_ne_zero, ?_⟩
    rw [Int.cast_one, mul_one, abs_le]
    constructor <;> linarith
  · refine ⟨_, h, ?_⟩
    rw [mul_comm, abs_le]
    constructor <;> linarith

/-- In positive dimension, every neighborhood of any direction, including zero,
contains a positive multiple of a primitive integral direction. -/
theorem exists_primitive_direction_mem [NeZero k] (ξ : Fin k → ℝ)
    {U : Set (Fin k → ℝ)} (hU : U ∈ 𝓝 ξ) :
    ∃ (c : ℝ) (v : Fin k → ℤ), 0 < c ∧ Finset.univ.gcd v = 1 ∧
      (c • fun i ↦ (v i : ℝ)) ∈ U ∧ Function.Injective (circleDirection v) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hδ := half_pos hε
  choose m hm hdist using fun i ↦ exists_ne_zero_lattice_approx (ξ i) hδ
  obtain ⟨v, hv, hg⟩ := Finset.extract_gcd m Finset.univ_nonempty
  have hd : 0 < Finset.univ.gcd m :=
    lt_of_le_of_ne Finset.Int.finsetGcd_nonneg
      (Finset.gcd_ne_zero_iff.mpr ⟨0, Finset.mem_univ _, hm 0⟩).symm
  refine ⟨ε / 2 * ((Finset.univ.gcd m : ℤ) : ℝ), v, mul_pos hδ (Int.cast_pos.mpr hd), hg,
    hball (Metric.mem_ball.mpr ((dist_pi_lt_iff hε).mpr ?_)), injective_circleDirection hg⟩
  intro i
  rw [Real.dist_eq, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Int.cast_mul,
    ← hv i (Finset.mem_univ i)]
  exact (hdist i).trans_lt (half_lt_self hε)

/-- Given circle coordinates on a nontrivial torus, a nearby primitive direction
gives a continuous injective circle homomorphism into the original group. Its
time parametrization agrees with the perturbed one-parameter group. -/
theorem exists_injective_circle_of_torus_coordinates {G : Type*} [Group G] [TopologicalSpace G]
    [NeZero k] (e : G ≃ₜ* (Fin k → Circle)) (ξ : Fin k → ℝ)
    {U : Set (Fin k → ℝ)} (hU : U ∈ 𝓝 ξ) :
    ∃ (c : ℝ) (v : Fin k → ℤ) (γ : Circle →ₜ* G), 0 < c ∧ Finset.univ.gcd v = 1 ∧
      (c • fun i ↦ (v i : ℝ)) ∈ U ∧ Function.Injective γ ∧
      (∀ z i, e (γ z) i = z ^ v i) ∧
      ∀ t : ℝ, γ (Circle.exp (t * c)) =
        e.symm (torusOneParameter (c • fun i ↦ (v i : ℝ)) (ofAdd t)) := by
  obtain ⟨c, v, hc, hg, hu, hi⟩ := exists_primitive_direction_mem ξ hU
  let γ := (e.symm : (Fin k → Circle) →ₜ* G).comp (circleDirection v)
  refine ⟨c, v, γ, hc, hg, hu, e.symm.injective.comp hi, ?_, ?_⟩
  · intro z i
    exact congrFun (e.apply_symm_apply (circleDirection v z)) i
  · intro t
    rw [torusOneParameter_smul_intCast]
    rfl

end LeanGeometry
