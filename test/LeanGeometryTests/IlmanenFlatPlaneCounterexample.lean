module

import LeanGeometry.Ilmanen1995.FlatPlaneCounterexample
import LeanGeometry.Ilmanen1995.Theorem1Exhaustion
import Mathlib.Util.AssertNoSorry

/-! # Testing both corrections on the same stationary plane -/

namespace LeanGeometryTests.StationaryPlane

open LeanGeometry.Ilmanen1995 LeanGeometry.Ilmanen1995.StationaryPlane
open MeasureTheory Set Function Filter Metric
open scoped Manifold ContDiff ENNReal Topology
local notation "P" => ℝ × ℝ
local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- Apply the corrected joint theorem using the witnesses of the counterexample.
Its selected times lie in the interval in (3), and the very same branched
immersion has one sheet outside its discrete set, despite the zero raw limit. -/
theorem corrected_plane_client :
    ∃ (k : ℕ → ℝ) (j : ℕ → ℕ) (t : ℕ → ℝ) (Q : Set E)
      (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (f : X → E),
      StrictMono j ∧ (∀ n, 0 < k n) ∧ Tendsto k atTop (𝓝 0) ∧
      Tendsto t atTop (𝓝 (-1)) ∧ (∀ n, t n ∈ Ico (-1 / k (j n)^2) 0) ∧
      IsDiscrete Q ∧ IsBranchedShrinkerParametrization (fun _ ↦ mass) Q f ∧
      (∀ p : P, inclusion p ∉ Q → Nat.card (f ⁻¹' {inclusion p}) = 1) ∧
      (¬ ∀ z ∈ mass.support \ Q, Tendsto (fun r ↦ mass (ball z r)) (𝓝[>] (0:ℝ))
        (𝓝 ((f ⁻¹' {z}).encard : ℝ≥0∞))) ∧
      ¬ ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 1) ∧ (∀ n, u n ∈ Ico (-1 / k (j n)^2) 0) := by
  obtain ⟨hF,hi,hp,he,h6,hg,_,_,hd,hn,k,hk,hz,hν,hbad⟩ :=
    theorem1_printed_counterexample.{0}
  have hfin : materialTwiceCappedGenus ∞ (univ : Set P) ≠ ⊤ := by rw [hg]; simp
  obtain ⟨j,t,_,_,_,_,_,_,hj,hflow,_⟩ :=
    theorem1_material_immersion_exhaustion_with_small_projections flow hF hi hp
      (fun s hs ↦ he s (Ioo_subset_Ico_self hs)) 0 zero_le_one h6 hfin zero_lt_one
      k hk hz (ν := fun _ ↦ mass) hν
  obtain ⟨Q,θ,X,tX,cX,f,_,hdQ,_,_,hc,_,_,_,_,_,_,_,_,hG,_⟩ := hflow.cuts
  refine ⟨k,j,t,Q,X,tX,cX,f,hj,hk,hz,hflow.time_tendsto,?_,hdQ,hc.parametrization,?_,
    hn Q hdQ X f hc.parametrization.range_eq.ge,?_⟩
  · intro n
    obtain ⟨ht,ht',_⟩ := hflow.time_mem n
    refine ⟨(div_le_iff₀ (pow_pos (hk (j n)) _)).mpr ?_, ht.trans_lt (by norm_num)⟩
    change 0 < 1 + k (j n) ^ 2 * t n at ht'
    linarith
  · intro p hQ
    have h := hc.regular_fiber hG (show (-1:ℝ) < 0 by norm_num) (inclusion p) (by simpa using hQ)
    have h' : Tendsto (fun r ↦ mass.real (ball (inclusion p) r) / (Real.pi * r^2))
        (𝓝[>] 0) (𝓝 (Nat.card (f ⁻¹' {inclusion p}) : ℝ)) := by simpa using h.2
    exact_mod_cast tendsto_nhds_unique h' (hd p).2.1
  · rintro ⟨u,hu,hmem⟩
    exact hbad ⟨j,u,hu,Eventually.of_forall hmem⟩

assert_no_sorry LeanGeometry.Ilmanen1995.StationaryPlane.inclusion
assert_no_sorry LeanGeometry.Ilmanen1995.StationaryPlane.flow
assert_no_sorry LeanGeometry.Ilmanen1995.StationaryPlane.injective
assert_no_sorry LeanGeometry.Ilmanen1995.StationaryPlane.proper
assert_no_sorry LeanGeometry.Ilmanen1995.StationaryPlane.smooth
assert_no_sorry LeanGeometry.Ilmanen1995.StationaryPlane.immersion
assert_no_sorry LeanGeometry.Ilmanen1995.StationaryPlane.stationary
assert_no_sorry LeanGeometry.Ilmanen1995.StationaryPlane.area
assert_no_sorry LeanGeometry.Ilmanen1995.StationaryPlane.mass
assert_no_sorry LeanGeometry.Ilmanen1995.StationaryPlane.ball_mass
assert_no_sorry LeanGeometry.Ilmanen1995.StationaryPlane.initial_bound
assert_no_sorry LeanGeometry.Ilmanen1995.StationaryPlane.finite_compacts
assert_no_sorry LeanGeometry.Ilmanen1995.StationaryPlane.regular
assert_no_sorry LeanGeometry.Ilmanen1995.StationaryPlane.dilate
assert_no_sorry LeanGeometry.Ilmanen1995.StationaryPlane.slices
assert_no_sorry LeanGeometry.Ilmanen1995.StationaryPlane.zoom
assert_no_sorry LeanGeometry.Ilmanen1995.StationaryPlane.convergence
assert_no_sorry LeanGeometry.Ilmanen1995.StationaryPlane.blowup
assert_no_sorry LeanGeometry.Ilmanen1995.StationaryPlane.mem_support
assert_no_sorry LeanGeometry.Ilmanen1995.StationaryPlane.normalized_density
assert_no_sorry LeanGeometry.Ilmanen1995.StationaryPlane.gaussian_density
assert_no_sorry LeanGeometry.Ilmanen1995.StationaryPlane.raw_mass_limit
assert_no_sorry LeanGeometry.Ilmanen1995.StationaryPlane.not_raw_multiplicity
assert_no_sorry LeanGeometry.Ilmanen1995.StationaryPlane.not_positive_time
assert_no_sorry LeanGeometry.Ilmanen1995.StationaryPlane.theorem1_printed_counterexample
assert_no_sorry corrected_plane_client

end LeanGeometryTests.StationaryPlane
