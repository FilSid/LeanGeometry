module

public import LeanGeometry.GMT.QValued.DLSIntrinsicEnergy
public import LeanGeometry.GMT.QValued.DLSCylinderLift

/-!
# Erratum Proposition E.1 on a cylinder

The intrinsic path yields interpolation on every bounded open base.
No enlargement of the base or bound on the height is required. The
endpoint values hold for every representative and every axial slice
is Lipschitz, with a square-integrable speed bound.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

variable {m : ℕ} {ε : ℝ}
local notation "Y" => Source (m+1)

private theorem time_lipschitz (hε : 0 < ε) :
    LipschitzWith ⟨ε⁻¹,by positivity⟩ (fun y : Y => y 0 / ε) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos hε,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (PiLp.dist_apply_le x y 0) (by positivity)

private theorem cylinder_bound {E F G M k : ℝ} (hε : 0 < ε) (hE : 0 ≤ E)
    (hF : 0 ≤ F) (hG : 0 ≤ G) (hk : 1 ≤ k) :
    E * (ε*F + ε*G + k * (ε⁻¹)^2 * (ε*M)) ≤
      E*k * ε * (F+G) + E*k / ε * M := by
  have h : E * ε * (F+G) ≤ E*k*ε*(F+G) := by
    gcongr
    exact le_mul_of_one_le_right hE hk
  calc
    _ = E * ε * (F+G) + E*k / ε * M := by field_simp
    _ ≤ _ := add_le_add_left h _

/-- DLS Erratum E.1, including the unit cube by taking its open interior.
The speed estimate gives the endpoint traces along all normal lines. -/
theorem dls_proposition_E_1 (m Q : ℕ) [NeZero Q] :
    ∃ A : ℝ, 0 < A ∧ ∀ {n : ℕ} (U : Opens (Source m)), IsBounded (U : Set (Source m)) →
      ∀ ε : ℝ, 0 < ε → ∀ (f g : Source m → Sym (Source n) Q) (F G : ℝ),
      HasDirichletEnergy U f F → HasDirichletEnergy U g G →
      ∃ (h : Source (m+1) → Sym (Source n) Q) (D : ℝ),
        HasDirichletEnergy (dlsCylinder 0 ε U) h D ∧
        (∀ x, h (dlsCylCons (0,x)) = f x ∧ h (dlsCylCons (ε,x)) = g x) ∧
        (∀ s t : ℝ, ∀ x, dist (h (dlsCylCons (s,x))) (h (dlsCylCons (t,x))) ≤
          2 * dlsCenterCost Q * |s-t| / ε * dist (f x) (g x)) ∧
        D ≤ A * ε * (F+G) +
          A / ε * (∫ x in (U : Set (Source m)), matchingDist (f x) (g x)^2) := by
  have hE := dlsIntrinsicEnergyCost_pos Q
  refine ⟨dlsIntrinsicEnergyCost Q * ((m+1:ℕ):ℝ),by positivity,?_⟩
  intro n U hU ε hε f g F G hf hg
  let h (y : Source (m+1)) :=
    dlsIntrinsicPath (y 0 / ε) (dlsCylLift f y) (dlsCylLift g y)
  obtain ⟨D,hD,he⟩ := dls_intrinsic_energy (dlsCylinder_bounded hU)
    (hf.cylLift hε.le hU) (hg.cylLift hε.le hU) (time_lipschitz hε)
  refine ⟨h,D,hD,?_,?_,?_⟩
  · intro x
    simp only [h,dlsCylCons_zero,dlsCylLift_cons,zero_div,div_self hε.ne',
      dlsIntrinsicPath_start le_rfl,dlsIntrinsicPath_end le_rfl,and_self]
  · intro s t x
    simp only [h,dlsCylCons_zero,dlsCylLift_cons]
    refine (dlsIntrinsicPath_time _ _ _ _).trans_eq ?_
    rw [← sub_div,abs_div,abs_of_pos hε,mul_div_assoc]
  obtain ⟨b,hb⟩ := hf.1.2.2
  obtain ⟨c,hc⟩ := hg.1.2.2
  have hi := (hb.dist_scalar hU one_le_two hc).1.integrable_sq
  have hh := dlsCylLift_integral hi hε.le
  change (∫ y in (dlsCylinder 0 ε U : Set (Source (m+1))),
      dist (dlsCylLift f y) (dlsCylLift g y)^2) = _ at hh
  rw [hh,sub_zero] at he
  exact he.trans (cylinder_bound hε hE.le hf.nonneg hg.nonneg (by simp))

end LeanGeometry.QValued
