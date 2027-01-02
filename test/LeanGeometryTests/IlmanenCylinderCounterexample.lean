module

import LeanGeometry.Ilmanen1995.CylinderCounterexample
import LeanGeometry.Ilmanen1995.Theorem1Exhaustion
import Mathlib.Util.AssertNoSorry

/-! # Testing both corrections on the same shrinking cylinder -/

namespace LeanGeometryTests.ShrinkingCylinder

open LeanGeometry.Ilmanen1995 LeanGeometry.Ilmanen1995.ShrinkingCylinder
open MeasureTheory Set Function Filter Metric
open scoped Manifold ContDiff ENNReal Topology
local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- Apply the corrected joint theorem using the witnesses of the counterexample.
Its selected times lie in the interval in (3), and the very same branched
immersion has one sheet outside its discrete set, despite the zero raw limit. -/
theorem corrected_cylinder_client :
    ∃ (k : ℕ → ℝ) (j : ℕ → ℕ) (t : ℕ → ℝ) (Q : Set E)
      (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (f : X → E),
      StrictMono j ∧ (∀ n, 0 < k n) ∧ Tendsto k atTop (𝓝 0) ∧
      Tendsto t atTop (𝓝 (-1)) ∧ (∀ n, t n ∈ Ico (-1 / k (j n)^2) 0) ∧
      IsDiscrete Q ∧ IsBranchedShrinkerParametrization limitMass Q f ∧
      (∀ p : M, flow (0,p) ∉ Q → Nat.card (f ⁻¹' {flow (0,p)}) = 1) ∧
      (¬ ∀ z ∈ (limitMass (-1)).support \ Q, Tendsto (fun r ↦ limitMass (-1) (ball z r)) (𝓝[>] (0:ℝ))
        (𝓝 ((f ⁻¹' {z}).encard : ℝ≥0∞))) ∧
      ¬ ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 1) ∧ (∀ n, u n ∈ Ico (-1 / k (j n)^2) 0) := by
  obtain ⟨hF,hi,hp,he,h6,hg,_,_,hd,hn,k,hk,hz,hν,hbad⟩ :=
    theorem1_printed_counterexample.{0}
  have hfin : materialTwiceCappedGenus ∞ (univ : Set M) ≠ ⊤ := by rw [hg]; simp
  obtain ⟨j,t,_,_,_,_,_,_,hj,hflow,_⟩ :=
    theorem1_material_immersion_exhaustion_with_small_projections flow hF hi hp
      (fun s hs ↦ he s (Ioo_subset_Ico_self hs)) 0 (D := 8) (by norm_num) h6 hfin zero_lt_one
      k hk hz (ν := limitMass) hν
  obtain ⟨Q,θ,X,tX,cX,f,_,hdQ,_,_,hc,_,_,_,_,_,_,_,_,hG,_⟩ := hflow.cuts
  refine ⟨k,j,t,Q,X,tX,cX,f,hj,hk,hz,hflow.time_tendsto,?_,hdQ,hc.parametrization,?_,
    hn Q hdQ X f hc.parametrization.range_eq.ge,?_⟩
  · intro n
    obtain ⟨ht,ht',_⟩ := hflow.time_mem n
    refine ⟨(div_le_iff₀ (pow_pos (hk (j n)) _)).mpr ?_, ht.trans_lt (by norm_num)⟩
    change 0 < 1 + k (j n) ^ 2 * t n at ht'
    linarith
  · intro p hQ
    have h := hc.regular_fiber hG (show (-1:ℝ) < 0 by norm_num) (flow (0,p)) (by simpa using hQ)
    have h' : Tendsto (fun r ↦ (limitMass (-1)).real (ball (flow (0,p)) r) / (Real.pi * r^2))
        (𝓝[>] 0) (𝓝 (Nat.card (f ⁻¹' {flow (0,p)}) : ℝ)) := by simpa using h.2
    exact_mod_cast tendsto_nhds_unique h' (hd p).2.1
  · rintro ⟨u,hu,hmem⟩
    exact hbad ⟨j,u,hu,Eventually.of_forall hmem⟩

assert_no_sorry LeanGeometry.Ilmanen1995.ShrinkingCylinder.slices
assert_no_sorry LeanGeometry.Ilmanen1995.ShrinkingCylinder.limitMass
assert_no_sorry LeanGeometry.Ilmanen1995.ShrinkingCylinder.slices_eq
assert_no_sorry LeanGeometry.Ilmanen1995.ShrinkingCylinder.zoom
assert_no_sorry LeanGeometry.Ilmanen1995.ShrinkingCylinder.convergence
assert_no_sorry LeanGeometry.Ilmanen1995.ShrinkingCylinder.blowup
assert_no_sorry LeanGeometry.Ilmanen1995.ShrinkingCylinder.reference
assert_no_sorry LeanGeometry.Ilmanen1995.ShrinkingCylinder.normalized_density
assert_no_sorry LeanGeometry.Ilmanen1995.ShrinkingCylinder.mem_support
assert_no_sorry LeanGeometry.Ilmanen1995.ShrinkingCylinder.raw_mass_limit
assert_no_sorry LeanGeometry.Ilmanen1995.ShrinkingCylinder.not_raw_multiplicity
assert_no_sorry LeanGeometry.Ilmanen1995.ShrinkingCylinder.theorem1_printed_counterexample
assert_no_sorry corrected_cylinder_client

end LeanGeometryTests.ShrinkingCylinder
