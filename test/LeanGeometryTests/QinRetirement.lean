module

import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Topology.SimplicialComplex.GeometricEulerCharacteristic
import DifferentialGeometry.External.Schoenflies.PrePolygonSep
import DifferentialGeometry.External.ClassificationOfSurfaces.PrePolygonTriangulation
import Mathlib.Util.AssertNoSorry

#check DifferentialGeometry.metric_inner_self_nonneg

example {m : ℕ} (P : Schoenflies.PrePolygon m) :
    ∃ K : Geometry.SimplicialComplex ℝ Schoenflies.Plane,
      K.faces.Finite ∧ K.space = closure (Schoenflies.inside P.carrier) ∧
        ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3 :=
  P.exists_simplicial_complex_inside

example {m : ℕ} (P : Schoenflies.PrePolygon m) :
    Schoenflies.IsSeparating P.carrier :=
  P.isSeparating_carrier

open scoped ContDiff

example {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    0 ≤ g.inner x v v :=
  DifferentialGeometry.metric_inner_self_nonneg g x v

open DifferentialGeometry.Topology.SimplicialComplex

universe u

example {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (k : Type u) [Field k] :
    DifferentialGeometry.Homology.eulerChar k (TopCat.of K.space) =
      faceEulerChar K.toPreAbstractSimplicialComplex :=
  eulerChar_geometricSpace_eq_faceEulerChar K k

assert_no_sorry DifferentialGeometry.metric_inner_self_nonneg
assert_no_sorry DifferentialGeometry.Topology.SimplicialComplex.eulerChar_geometricSpace_eq_faceEulerChar
assert_no_sorry Schoenflies.PrePolygon.isSeparating_carrier
assert_no_sorry Schoenflies.PrePolygon.exists_simplicial_complex_inside
