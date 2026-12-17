module

import LeanGeometry.GMT.QValued.SingularSet
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedIsolated
open LeanGeometry.QValued MeasureTheory Filter Metric Set Topology TopologicalSpace
open scoped ENNReal
attribute [local instance] matchingMetric

variable {n P K L Q : ℕ} {Ω : Opens (Source 2)} {f g : Source 2 → Sym (Source n) Q}
  {x : Source 2} {R : ℝ}

example [NeZero n] [NeZero Q] (hmin : IsDirMinimizing Ω f) :
    IsClosed ((Subtype.val : Ω → Source 2) ⁻¹' dlsSingularSet Ω f) ∧
    IsDiscrete (dlsSingularSet Ω f) ∧ dimH (dlsSingularSet Ω f) = 0 ∧
    ∀ K : Set (Source 2), IsCompact K → K ⊆ (Ω : Set (Source 2)) →
      (K ∩ dlsSingularSet Ω f).Finite := dls_theorem_0_12 hmin

example [NeZero n] [NeZero Q] (hmin : IsDirMinimizing Ω f)
    (hK : closedBall x R ⊆ (Ω : Set (Source 2))) :
    (closedBall x R ∩ dlsSingularSet Ω f).Finite :=
  (dls_theorem_0_12 hmin).2.2.2 _ (isCompact_closedBall _ _) hK

example [NeZero n] [NeZero Q] (h : IsDLSCenteredMinimizer Ω f)
    (hx : x ∈ (Ω : Set (Source 2))) (hz : f x = Sym.replicate Q 0)
    (ih : ∀ (K : ℕ) [NeZero K], K < Q → ∀ (u : Source 2 → Sym (Source n) K),
        IsDirMinimizing (dlsUnitBall (Source 2)) u → ContinuousOn u (ball 0 1) →
        ∀ᶠ z in 𝓝[≠] (0:Source 2), ∀ᶠ w in 𝓝 z, dlsSupportCard (u w) = dlsSupportCard (u z)) :
    ∀ᶠ z in 𝓝[≠] x, ∀ᶠ w in 𝓝 z, dlsSupportCard (f w) = dlsSupportCard (f z) :=
  h.isolated_support hx hz ih

example (z : Source 2) (i : Fin P) :
    dlsPowerPoint P (dlsRootPoint i z) = z := dlsPowerPoint_root i z

example (A : Sym (Source n) Q) (u : Sym (Source n) K) (v : Sym (Source n) L)
    (he : u.val + v.val = A.val) (hd : ∀ a ∈ u, ∀ b ∈ v, a ≠ b) :
    dlsSupportCard A = dlsSupportCard u + dlsSupportCard v := dlsSupportCard_add he hd

example {U V : Sym (Source n) Q} {a b : Fin P → Sym (Source n) K}
    (hu : U.val = ∑ i, (a i).val) (hv : V.val = ∑ i, (b i).val)
    (ha : ∀ i j, i ≠ j → ∀ v ∈ a i, ∀ w ∈ a j, v ≠ w)
    (hb : ∀ i j, i ≠ j → ∀ v ∈ b i, ∀ w ∈ b j, v ≠ w)
    (hd : ∀ i j, i ≠ j → ∀ v ∈ a i, ∀ w ∈ b j, dist U V < dist v w) :
    (∑ i, dist (a i) (b i) ^ 2) ≤ dist U V ^ 2 :=
  dls_cluster_cost_of_separation hu hv ha hb hd

example (h : IsDirMinimizing ⟨ball x R,isOpen_ball⟩ f)
    (hc : ContinuousOn f (ball x R)) (hR : 0 < R) (hz : f x = Sym.replicate Q 0)
    (hD : ∀ r ∈ Ioo 0 R, 0 < dlsBallEnergy f x r)
    (ht : TendstoLocallyUniformly (dlsBlowup f x) g (𝓝[>] (0:ℝ))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℝ) (c : Source 2 → ℝ), 0 < r ∧
      DLSAngularApproximation (fun z => f (x + r • z)) g c ε :=
  dls_angular_approximation h hc hR hz hD ht hε

assert_no_sorry LeanGeometry.QValued.dlsSupportCard_add
assert_no_sorry LeanGeometry.QValued.dlsSupportCard_sum
assert_no_sorry LeanGeometry.QValued.dls_block_filter
assert_no_sorry LeanGeometry.QValued.dls_match_from_separated
assert_no_sorry LeanGeometry.QValued.dls_cluster_close
assert_no_sorry LeanGeometry.QValued.dls_cluster_cost_of_separation
assert_no_sorry LeanGeometry.QValued.IsDLSCenteredMinimizer.isolated_support
assert_no_sorry LeanGeometry.QValued.dls_theorem_0_12
assert_no_sorry LeanGeometry.QValued.dls_uniform_cluster_gap
assert_no_sorry LeanGeometry.QValued.dls_cluster_model_of_angular
assert_no_sorry LeanGeometry.QValued.dlsDiskDirection
assert_no_sorry LeanGeometry.QValued.dlsDiskDirection_mem
assert_no_sorry LeanGeometry.QValued.dlsDiskDirection_continuous
assert_no_sorry LeanGeometry.QValued.dlsDiskDirection_orbit
assert_no_sorry LeanGeometry.QValued.dlsDiskDirection_power
assert_no_sorry LeanGeometry.QValued.dlsPowerPoint_punctured
assert_no_sorry LeanGeometry.QValued.DLSClusterModel
assert_no_sorry LeanGeometry.QValued.DLSClusterSelection
assert_no_sorry LeanGeometry.QValued.DLSClusterModel.select
assert_no_sorry LeanGeometry.QValued.DLSClusterSelection.near_atom
assert_no_sorry LeanGeometry.QValued.DLSClusterSelection.disjoint
assert_no_sorry LeanGeometry.QValued.DLSClusterSelection.block_unique
assert_no_sorry LeanGeometry.QValued.DLSClusterSelection.local_cost
assert_no_sorry LeanGeometry.QValued.DLSClusterSelection.continuous
assert_no_sorry LeanGeometry.QValued.DLSClusterSelection.memMetric
assert_no_sorry LeanGeometry.QValued.DLSFixedSupport
assert_no_sorry LeanGeometry.QValued.DLSLowerSupports
assert_no_sorry LeanGeometry.QValued.DLSClusterModel.support_binary
assert_no_sorry LeanGeometry.QValued.dlsPowerPoint_root
assert_no_sorry LeanGeometry.QValued.dlsPowerPoint_map_nhds
assert_no_sorry LeanGeometry.QValued.dlsOrbitPoint_punctured
assert_no_sorry LeanGeometry.QValued.DLSClusterModel.support_cover
assert_no_sorry LeanGeometry.QValued.dls_isolated_from_split
assert_no_sorry LeanGeometry.QValued.dls_isolated_from_cover
assert_no_sorry LeanGeometry.QValued.DLSFixedSupport.unzoom
assert_no_sorry LeanGeometry.QValued.DLSAngularApproximation
assert_no_sorry LeanGeometry.QValued.dls_half_direction_mem
assert_no_sorry LeanGeometry.QValued.dls_angular_approximation

end LeanGeometryTests.QValuedIsolated
