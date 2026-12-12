module

public import LeanGeometry.GMT.QValued.DLSIntervalBarycenter
public import LeanGeometry.GMT.QValued.DLSIntervalRegularity
import Mathlib.Data.List.OfFn

/-! # The one-dimensional rigidity step in Proposition 3.22

De Lellis–Spadaro, *Q-valued functions revisited*, arXiv:0803.0060v4,
pp. 51–52. The one-dimensional limit with zero average and an interior
point of full multiplicity has zero energy. This rules out a positive
energy limit. The existence of such a limit in dimension two is a separate
question.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set
attribute [local instance] matchingMetric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : ℕ} [NeZero Q]

theorem sheetBarycenter_replicate (P : E) : sheetBarycenter (Sym.replicate Q P) = P := by
  have he : (List.ofFn (fun _ : Fin Q => P) : Multiset E) = (Sym.replicate Q P).val := by
    rw [List.ofFn_const, Multiset.coe_replicate, Sym.val_replicate]
  rw [sheetBarycenter_of_labels he]
  simp [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, NeZero.ne Q]

variable [FiniteDimensional ℝ E] {a b : ℝ} {f : ℝ → Sym E Q}

/-- On a bounded interval a minimizer is either the diagonal copy of its
affine mean or has no interior point of full multiplicity. -/
theorem dls_interval_full_multiplicity (hab : a < b) (hf : IsIntervalDirMinimizing a b f) :
    (∀ t ∈ Icc a b, f t = Sym.replicate Q (sheetBarycenter (f t))) ∨
    ∀ x ∈ Ioo a b, ∀ P : E, f x ≠ Sym.replicate Q P := by
  by_cases hp : ∃ x ∈ Ioo a b, ∃ P : E, f x = Sym.replicate Q P
  · obtain ⟨x,hx,P,he⟩ := hp
    left
    intro t ht
    obtain ⟨y,hy⟩ := dls_interval_collapse hab hf hx he t ht
    rw [hy,sheetBarycenter_replicate]
  · exact Or.inr (fun x hx P he => hp ⟨x,hx,P,he⟩)

/-- The contradiction at the end of the planar blow-up argument, isolated
from the construction of the blow-up. Only the interior mean is prescribed. -/
theorem dls_interval_centered_collapse_energy (hab : a < b) (hf : IsIntervalDirMinimizing a b f)
    (hmean : ∀ t ∈ Ioo a b, sheetBarycenter (f t) = 0)
    {x : ℝ} (hx : x ∈ Ioo a b) {P : E} (hp : f x = Sym.replicate Q P)
    {B : ℝ → ℝ} (hB : IsLeastIntervalSobolevBound a b 2 f B) :
    (∀ t ∈ Icc a b, f t = Sym.replicate Q 0) ∧ (∫ t in Icc a b, (B t)^2) = 0 := by
  have hall := (dls_interval_full_multiplicity hab hf).resolve_right (fun h => h x hx P hp)
  have hzero : EqOn f (fun _ => Sym.replicate Q 0) (Ioo a b) := by
    intro t ht
    exact (hall t (Ioo_subset_Icc_self ht)).trans (congrArg (Sym.replicate Q) (hmean t ht))
  have he : EqOn f (fun _ => Sym.replicate Q 0) (Icc a b) :=
    hzero.of_subset_closure hf.1 continuousOn_const Ioo_subset_Icc_self (closure_Ioo hab.ne).ge
  refine ⟨fun _ ht => he ht,?_⟩
  rw [(hf.energy hab hB).2, he (left_mem_Icc.mpr hab.le), he (right_mem_Icc.mpr hab.le)]
  simp [matchingDist_self]

end LeanGeometry.QValued
