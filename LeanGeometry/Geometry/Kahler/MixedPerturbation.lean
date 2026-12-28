module

public import LeanGeometry.Geometry.Kahler.MixedDensity
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Local integrability by finite perturbation of projections

The three perturbations of a coordinate v by tℓ, −tℓ and zero
recover |ℓ|² by the parallelogram law. Expand all the remaining
Hessian slots at once, so t may be chosen uniformly over a finite set.
-/

public section
namespace LeanGeometry.Kahler

open KAWA MeasureTheory Filter
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X] [MeasurableSpace X]
    {μ : Measure X} {l : Filter X}
local notation "V" => (Fin (n + 1) → ℂ)
local notation "W" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

omit [TopologicalSpace X] in
private theorem integral_sum {ι : Type*} (s : Finset ι) (f : ι → X → ℝ)
    (h : ∀ i, IntegrableAtFilter (f i) l μ) :
    IntegrableAtFilter (∑ i ∈ s, f i) l μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (integrableAtFilter_zero (l := l) (μ := μ)
      (E := ℝ))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i).add ih

/-- Integrability of all three-way coordinate perturbations on the
same filter implies integrability for the original projection.
No metric lower bound on the auxiliary coordinates is used. -/
theorem integrableAtFilter_mixedDensity_of_perturbations (w A : ↥(closedForms (n + 1) X))
    (v u : X → W) (t : ℝ) (ht : t ≠ 0)
    (p : Fin n → FunR) (hp : ∀ i x, p i x = ‖u x i‖ ^ 2)
    (g : (Fin n → Fin 3) → Fin n → FunR)
    (hg : ∀ r i x, g r i x =
      ‖v x i + ((t : ℂ) * ![1,-1,0] (r i)) * u x i‖ ^ 2)
    (hi : ∀ r, IntegrableAtFilter
      (mixedDensity w (Fin.cons A (fun i ↦ ddC _ X (g r i)))) l μ) :
    IntegrableAtFilter (mixedDensity w (Fin.cons A (fun i ↦ ddC _ X (p i)))) l μ := by
  let c (j : Fin 3) : ℝ := ![1,1,-2] j / (2 * t ^ 2)
  let G (i : Fin n) (j : Fin 3) := g (fun _ ↦ j) i
  have hcoord (i : Fin n) : p i = ∑ j, c j • G i j := by
    ext x
    rw [Fin.sum_univ_three]
    change p i x = c 0 * G i 0 x + c 1 * G i 1 x + c 2 * G i 2 x
    simp [c,G,hp,hg,← sub_eq_add_neg]
    have he := parallelogram_law_with_norm ℂ (v x i) ((t : ℂ) * u x i)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs] at he
    field_simp
    linear_combination -he
  let M := (mixedDensity w).curryLeft A
  change IntegrableAtFilter (M (fun i ↦ ddC _ X (p i))) l μ
  simp_rw [hcoord, map_sum, map_smul]
  rw [M.map_sum (α := fun _ ↦ Fin 3) (fun i j ↦ c j • ddC _ X (G i j))]
  apply integral_sum
  intro r
  rw [M.map_smul_univ (fun i ↦ c (r i)) (fun i ↦ ddC _ X (G i (r i)))]
  have he (i : Fin n) : G i (r i) = g r i := by
    ext x
    rw [show G i (r i) x = _ from hg _ i x,hg]
  simp_rw [he]
  exact (hi r).smul _

end LeanGeometry.Kahler
