import LeanGeometry.Bridges.Kahler.DiracDenseRange
import LeanGeometry.Bridges.Kahler.DiracRellichCompact
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler LeanGeometry.Kahler.PolySection KAWA MeasureTheory
open scoped Manifold ContDiff InnerProductSpace

namespace TopologyEquationAnalysisReviewer

universe u
local notation "V(" n ")" => (Fin n → ℂ)

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [CompactSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}
    (hw : IsPositiveForm w) (he : hw.ricci + ddC n X f = a • w)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

include he

theorem energy (u v : PolySection hw f) :
    ⟪dirac hw f u, dirac hw f v⟫_ℂ =
      (∫ x, u.barPair v x ∂hw.weightedVolume f) +
      (a : ℂ) * ∫ x, u.degreePair v x ∂hw.weightedVolume f ∧
    ‖dirac hw f u‖ ^ 2 =
      (∫ x, (u.barPair u x).re ∂hw.weightedVolume f) +
      a * ∫ x, (u.degreePair u x).re ∂hw.weightedVolume f :=
  ⟨inner_dirac_dirac_of_ricci_add_ddC_eq hw he u v,
    norm_sq_dirac_of_ricci_add_ddC_eq hw he u⟩

theorem graph (ha : 0 ≤ a) (b : ℕ) :
    TotallyBounded {u : ↥(grade hw f b) | ‖u‖ ≤ 1 ∧ ‖gradeDirac hw f b u‖ ≤ 1} :=
  totallyBounded_gradeDirac_unit_graph_ball_of_ricci_add_ddC_eq hw ha he b

theorem both_parities (ha : 0 < a) :
    DenseRange (gradeDirac hw f 0) ∧
    (∀ u, ‖u‖ ≤ (Real.sqrt a)⁻¹ * ‖gradeDirac hw f 1 u‖) ∧
    Function.Injective (gradeDirac hw f 1) ∧
    ∀ b : ℕ, TotallyBounded {u : ↥(grade hw f b) | ‖u‖ ≤ 1 ∧ ‖gradeDirac hw f b u‖ ≤ 1} := by
  have hodd := odd_coercivity_of_ricci_add_ddC_eq hw ha he
  refine ⟨denseRange_gradeDirac_of_ricci_add_ddC_eq hw ha he, hodd, ?_, graph hw he ha.le⟩
  intro u v huv
  have h := hodd (u - v)
  rw [map_sub, huv, sub_self, norm_zero, mul_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

theorem kernel [PreconnectedSpace X] (ha : 0 < a) (u : PolySection hw f)
    (hu : dirac hw f u = 0) : ∃ c : ℂ, u = c • vacuum hw f := by
  obtain ⟨c, hc⟩ := exists_norm_sub_vacuum_le_of_ricci_add_ddC_eq hw ha he u
  rw [hu, norm_zero, mul_zero] at hc
  exact ⟨c, sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hc (norm_nonneg _)))⟩

assert_no_sorry energy
assert_no_sorry graph
assert_no_sorry both_parities
assert_no_sorry kernel
#print axioms energy
#print axioms graph
#print axioms both_parities
#print axioms kernel

end TopologyEquationAnalysisReviewer
