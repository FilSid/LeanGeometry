module

public import LeanGeometry.GMT.QValued.DLSIntrinsicMoving
public import LeanGeometry.GMT.QValued.DLSRadialEnergy
import LeanGeometry.GMT.QValued.DLSJoin

/-! # Integral energy estimate for intrinsic interpolation -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TauCeti TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {p : ℝ≥0∞} {b c : Fin m → Source m → ℝ}
local notation "X" => Source m
local notation "Z" => Sym (Source n) Q
local notation "μΩ" => volume.restrict (Ω : Set X)
variable {τ : Source m → ℝ} {L : ℝ≥0} {F G : ℝ}

private theorem sum_sq_bound (b c : Fin m → ℝ) (C t : ℝ) :
    (∑ j, (C * (t + (b j + c j)))^2) ≤
      3 * C^2 * ((∑ j, b j^2) + (∑ j, c j^2) + (m:ℝ) * t^2) := by
  calc
    _ ≤ ∑ j, 3 * C^2 * (b j^2 + c j^2 + t^2) := by
      apply Finset.sum_le_sum
      intro j _
      rw [mul_pow,mul_comm 3,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      nlinarith [sq_nonneg (b j - c j),sq_nonneg (t - b j),sq_nonneg (t - c j)]
    _ = _ := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib]
      simp

/-- The coefficient in the Dirichlet energy estimate. -/
@[expose] def dlsIntrinsicEnergyCost (Q : ℕ) : ℝ := 3 * (dlsIntrinsicCost Q)^2

theorem dlsIntrinsicEnergyCost_pos (Q : ℕ) : 0 < dlsIntrinsicEnergyCost Q :=
  mul_pos (by norm_num) (pow_pos (dlsIntrinsicCost_pos Q) _)

/-- Interpolation costs the two endpoint energies plus the square of
the parameter's Lipschitz constant times the squared discrepancy. -/
theorem dls_intrinsic_energy [NeZero Q] (hb : IsBounded (Ω : Set X))
    (hf : HasDirichletEnergy Ω f F) (hg : HasDirichletEnergy Ω g G)
    (hτ : LipschitzWith L τ) :
    ∃ D : ℝ, HasDirichletEnergy Ω (fun x => dlsIntrinsicPath (τ x) (f x) (g x)) D ∧
      D ≤ dlsIntrinsicEnergyCost Q *
        (F + G + (m:ℝ) * (L:ℝ)^2 * (∫ x, dist (f x) (g x)^2 ∂μΩ)) := by
  obtain ⟨_,b,hb',rfl⟩ := hf
  obtain ⟨_,c,hc',rfl⟩ := hg
  have hu := hb'.1.intrinsic_path hb one_le_two hc'.1 hτ
  obtain ⟨D,hD,-⟩ := (hu.memMetric one_le_two).existsUnique_dirichletEnergy Ω.isOpen hb
  have hi : Integrable (fun x => ∑ j, b j x ^ 2) μΩ :=
    integrable_finsetSum _ fun j _ => (hb'.1.1 j).1.integrable_sq
  have hj : Integrable (fun x => ∑ j, c j x ^ 2) μΩ :=
    integrable_finsetSum _ fun j _ => (hc'.1.1 j).1.integrable_sq
  have hd := (hb'.1.dist_scalar hb one_le_two hc'.1).1.integrable_sq.const_mul
    ((m:ℝ) * (L:ℝ)^2)
  refine ⟨D,hD,(hD.le_bound_integral hu).trans ?_⟩
  refine (integral_mono (integrable_finsetSum Finset.univ fun j _ =>
    (hu.1 j).1.integrable_sq) (((hi.add hj).add hd).const_mul (dlsIntrinsicEnergyCost Q))
      ?_).trans_eq ?_
  · intro x
    simp only [Pi.add_apply]
    rw [mul_assoc (m:ℝ),← mul_pow]
    exact sum_sq_bound (fun j => b j x) (fun j => c j x) _ _
  rw [integral_const_mul,integral_add' (hi.add hj) hd,integral_add' hi hj,integral_const_mul]

end LeanGeometry.QValued
