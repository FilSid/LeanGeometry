module

public import LeanGeometry.GMT.Varifold.Basic
import LeanGeometry.Compat.Grassmannian.PaperLib
import QinCompat.Geometry.Metric.Basic
import Mathlib.Util.AssertNoSorry

open LeanGeometry MeasureTheory
open scoped ENNReal Manifold ContDiff

namespace Downstream

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ}

/-- A compact spatial window inside the open domain has finite mass even
when no bound on the mass of the entire varifold is available. -/
public theorem finite_window {V : Measure (E × OpenGA.Grassmannian E m)}
    {K U : Set E} (h : GMT.Varifold.IsOn U V) (hc : IsCompact K) (hs : K ⊆ U) :
    V (Prod.fst ⁻¹' K) < ⊤ := by
  rw [← GMT.Varifold.weight_apply V hc.measurableSet]
  exact h.2.2 K hc hs

example (P Q : OpenGA.Grassmannian E m) :
    dist (Compat.projectionGrassmannianEquiv E m P)
      (Compat.projectionGrassmannianEquiv E m Q) = dist P Q :=
  (Compat.projectionGrassmannianEquiv E m).isometry.dist_eq P Q

example {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    0 ≤ g.inner x v v := DifferentialGeometry.metric_inner_self_nonneg g x v

assert_no_sorry finite_window
assert_no_sorry LeanGeometry.Compat.projectionGrassmannianEquiv
assert_no_sorry DifferentialGeometry.metric_inner_self_nonneg
#print axioms finite_window

end Downstream
