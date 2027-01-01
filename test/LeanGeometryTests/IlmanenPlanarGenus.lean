module

import LeanGeometry.Ilmanen1995.PlanarCover
import LeanGeometry.Ilmanen1995.PlanarHomology
import LeanGeometry.Ilmanen1995.PlanarGenus
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.PlanarGenus

open Function LeanGeometry.Ilmanen1995 Set
open scoped ContDiff Manifold Topology

local notation "Plane" => ℝ × ℝ

example {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] {B : Set X}
    (hB : B = (𝓡∂ 2).boundary X) (ho : IsOpen Bᶜ)
    {f : X → ℂ} (hf : Continuous f) (hi : Injective f) :
    ∃ U V : Set (ConnectedComponents X × ℂ), IsOpen U ∧ IsOpen V ∧ U ∪ V = univ ∧
      Nonempty (↥Bᶜ ≃ₜ U) ∧ Nonempty (ContinuousMap.HomotopyEquiv ↥(U ∩ V) B) ∧
      ∃ (j : C(ConnectedComponents X × Circle, V)) (s : C(V, ConnectedComponents X × Circle)),
        s.comp j = ContinuousMap.id _ :=
  Planar.exists_complementary_cover hB ho hf hi

example {M B : Type} [TopologicalSpace M] [LocallyPathConnectedSpace M]
    [Finite (ConnectedComponents M)] [TopologicalSpace B] [T2Space B] [CompactSpace B]
    [Finite (ConnectedComponents B)] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) B]
    {U V : Set (ConnectedComponents M × ℂ)}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (i : C(M, U)) (r : C(U, M)) (hi : (r.comp i).Homotopic (ContinuousMap.id M))
    (j : C(ConnectedComponents M × Circle, V)) (s : C(V, ConnectedComponents M × Circle))
    (hj : (s.comp j).Homotopic (ContinuousMap.id _))
    (e : ContinuousMap.HomotopyEquiv ↥(U ∩ V) B) :
    2 * (Nat.card (ConnectedComponents M) : ℤ) - Nat.card (ConnectedComponents B) ≤
      materialEulerCharacteristic M :=
  Planar.euler_bound_of_cover hU hV hUV i r hi j s hj e

example (S : CompactSmoothSubsurface Plane 2) : S.twiceEulerDefect ≤ 0 :=
  S.twiceEulerDefect_nonpos_of_injective (by decide) continuous_subtype_val Subtype.val_injective

example : materialTwiceCappedGenus 2 (univ : Set Plane) = 0 :=
  materialTwiceCappedGenus_plane (by decide) _

example (A : TopologicalSpace.Opens Plane) : materialTwiceCappedGenus 2 (univ : Set A) = 0 :=
  materialTwiceCappedGenus_eq_zero_of_injective (by decide) _ continuous_subtype_val
    Subtype.val_injective

example : materialTwiceCappedGenus ∞ (Metric.ball (0 : Plane) 1) = 0 :=
  materialTwiceCappedGenus_plane (by decide) _

assert_no_sorry Planar.exists_complementary_cover
assert_no_sorry Planar.euler_bound_of_cover
assert_no_sorry CompactSmoothSubsurface.twiceEulerDefect_nonpos_of_injective
assert_no_sorry materialTwiceCappedGenus_eq_zero_of_injective
assert_no_sorry materialTwiceCappedGenus_plane

end LeanGeometryTests.PlanarGenus
