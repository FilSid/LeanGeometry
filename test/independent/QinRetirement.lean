module

import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Topology.SimplicialComplex.GeometricEulerCharacteristic
import DifferentialGeometry.External.Schoenflies.PolygonalJordan
import DifferentialGeometry.External.ClassificationOfSurfaces.PrePolygonTriangulation

#check DifferentialGeometry.metric_inner_self_nonneg

example : frontier (Schoenflies.inside Schoenflies.unitTriangle.carrier) =
    Schoenflies.unitTriangle.carrier :=
  Schoenflies.isSeparating_unitTriangle.frontier_inside

open DifferentialGeometry.Homology DifferentialGeometry.Topology.SimplicialComplex

-- Triangulation supplies the finiteness needed to change coefficients on the closed region.
example {m : ℕ} (P : Schoenflies.PrePolygon m) (k l : Type) [Field k] [Field l] :
    finiteHomologyType k (TopCat.of (closure (Schoenflies.inside P.carrier))) ∧
    eulerChar k (TopCat.of (closure (Schoenflies.inside P.carrier))) =
      eulerChar l (TopCat.of (closure (Schoenflies.inside P.carrier))) := by
  obtain ⟨K, hfin, hspace, _⟩ := P.exists_simplicial_complex_inside
  let : Finite K.faces := hfin.to_subtype
  rw [← hspace]
  exact ⟨finiteHomologyType_geometricSpace K k, eulerChar_geometricSpace_eq_of_coefficients K k l⟩

open scoped ContDiff

-- Recover the quadratic form from the length, including at the zero vector.
example {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    (Real.sqrt (g.inner x v v)) ^ 2 = g.inner x v v :=
  Real.sq_sqrt (DifferentialGeometry.metric_inner_self_nonneg g x v)
