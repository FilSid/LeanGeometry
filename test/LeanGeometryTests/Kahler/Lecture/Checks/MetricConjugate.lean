module

import LeanGeometry.KahlerRicciFlow
import LeanGeometry.Geometry.Kahler.ComponentPotential
import LeanGeometryTests.Kahler.Lecture.Reduction

#check KAWA.exists_ddC_of_connected

example : KahlerLecture.ComponentReduction := @KAWA.exists_ddC_of_connected

open KAWA Matrix
open scoped Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]

example (w : ↥(closedForms n X)) (e : Chart n X) {z : Fin n → ℂ}
    (hz : z ∈ e.val.target) (v : Fin n → ℂ) :
    wirtingerBar (metricMatrix w e) z v = (wirtinger (metricMatrix w e) z v)ᴴ :=
  metricMatrix_wirtingerBar w e hz v
