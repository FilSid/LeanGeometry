module

import LeanGeometry.GMT.QValued.DLSMinCompact
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedMinCompact
open LeanGeometry.QValued Set Metric
open scoped NNReal
section
attribute [local instance] matchingMetric
open MeasureTheory TopologicalSpace Filter
open scoped Topology
variable {m n Q : ℕ} [NeZero n] [NeZero Q] {Ω U : Opens (Source m)}
  {f : Source m → Sym (Source n) Q} {u : ℕ → Source m → Sym (Source n) Q}

example (h : DLSWeakConvergence Ω 2 u f) (hm : ∀ k, IsDirMinimizing Ω (u k))
    (hK : IsCompact (closure (U : Set (Source m))))
    (hs : closure (U : Set (Source m)) ⊆ (Ω : Set (Source m))) :
    IsDirMinimizing U f ∧ ∃ (d : ℕ → ℝ) (D : ℝ), HasDirichletEnergy U f D ∧
      (∀ k, HasDirichletEnergy U (u k) (d k)) ∧ Tendsto d atTop (𝓝 D) :=
  dls_proposition_3_20 h hm hK hs

example (h : DLSWeakConvergence Ω 2 u f) (hm : ∀ k, IsDirMinimizing Ω (u k))
    {x : Source m} {r : ℝ} (hs : closedBall x r ⊆ (Ω : Set (Source m)))
    (he : ∀ k, dlsBallEnergy (u k) x r = 1) :
    IsDirMinimizing ⟨ball x r,isOpen_ball⟩ f ∧ dlsBallEnergy f x r = 1 := by
  obtain ⟨hmin,ht⟩ := h.minimizing_ball_energy hm hs
  simp_rw [he] at ht
  exact ⟨hmin,tendsto_nhds_unique ht tendsto_const_nhds⟩

end

assert_no_sorry LeanGeometry.QValued.DLSWeakConvergence.energy_upper
assert_no_sorry LeanGeometry.QValued.dls_proposition_3_20
assert_no_sorry LeanGeometry.QValued.DLSWeakConvergence.minimizing_ball_energy
assert_no_sorry LeanGeometry.QValued.DLSWeakConvergence.energy_lower
assert_no_sorry LeanGeometry.QValued.dls_compact_blend
assert_no_sorry LeanGeometry.QValued.IsLeastSobolevBound.energy_eqOn
assert_no_sorry LeanGeometry.QValued.dls_minimizer_shell
assert_no_sorry LeanGeometry.QValued.dlsEnergyOn
assert_no_sorry LeanGeometry.QValued.dlsEnergyOn_nonneg
assert_no_sorry LeanGeometry.QValued.IsSobolevBound.integrable_density
assert_no_sorry LeanGeometry.QValued.IsSobolevBound.energy_mono
assert_no_sorry LeanGeometry.QValued.IsSobolevBound.energy_sdiff
assert_no_sorry LeanGeometry.QValued.IsLeastSobolevBound.energy_subdomain
assert_no_sorry LeanGeometry.QValued.dls_integral_sq_eq_eLpNorm
assert_no_sorry LeanGeometry.QValued.IsSobolevBound.energy_eq_norm_sq
assert_no_sorry LeanGeometry.QValued.MemMetricSobolev.memLp_distance
assert_no_sorry LeanGeometry.QValued.DLSWeakConvergence.metric_sq_tendsto
assert_no_sorry LeanGeometry.QValued.DLSWeakConvergence.energy_bounds
assert_no_sorry LeanGeometry.QValued.DLSWeakConvergence.mono_bounded

end LeanGeometryTests.QValuedMinCompact
