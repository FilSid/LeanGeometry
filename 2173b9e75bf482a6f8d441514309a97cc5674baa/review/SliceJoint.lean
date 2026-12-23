module
import all SliceRectifiability
import all LeanGeometryTests.FixedTimeSlice
import LeanGeometry.MeanCurvatureFlow.Material
import LeanGeometry.GMT.Varifold.Basic
import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic
import Mathlib.Util.AssertNoSorry
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

open LeanGeometry.GMT.MeanCurvatureFlow LeanGeometry.GMT.Varifold MeasureTheory Set
open scoped Manifold ContDiff
local notation "V(" n ")" => EuclideanSpace ℝ (Fin n)

namespace ReviewSlice

theorem joint {n : ℕ} {P : Type*} [TopologicalSpace P] [ChartedSpace V(n) P]
    [IsManifold 𝓘(ℝ, V(n)) ∞ P] [CompactSpace P] [MeasurableSpace P] [BorelSpace P]
    {J : Set ℝ} (H : GeneralSmoothFlow n P J) {s : ℝ} (hs : s ∈ J) :
    let F := fun q ↦ H.position (s, q)
    let N := Set.range F
    MeasurableSet N ∧ TauCeti.CountablyRectifiable n N ∧
      (∀ U K : Set V(n+1), IsCompact K → K ⊆ U → μHE[n] (N ∩ K) < ⊤) ∧
      ∃ T : P → OpenGA.Grassmannian V(n+1) n, Continuous T ∧
        (∀ p, (T p).plane = (mvfderiv 𝓘(ℝ, V(n)) F p).range) ∧
        weight ((H.inducedArea s).map (fun p ↦ (F p, T p))) = (H.inducedArea s).map F := by
  obtain ⟨hm, hr, hμ⟩ := H.slice_carrier hs
  exact ⟨hm, hr, fun _ _ _ _ ↦ (measure_mono inter_subset_left).trans_lt hμ,
    exists_continuous_slice_plane H hs⟩

assert_no_sorry joint
#print axioms joint

end ReviewSlice
