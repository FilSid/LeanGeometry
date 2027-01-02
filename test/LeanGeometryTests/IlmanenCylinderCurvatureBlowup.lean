module

import LeanGeometry.Ilmanen1995.CylinderCurvatureBlowup
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenCylinderCurvatureBlowup

open LeanGeometry.Ilmanen1995 LeanGeometry.Ilmanen1995.ShrinkingCylinder

open Filter
open scoped Topology

theorem curvature_blowup_client :
    Tendsto (fun t ↦ ‖materialImmersionMeanCurvature (slice (radius t)) base‖)
      (𝓝[<] (1:ℝ)) atTop :=
  curvature_blowup (fun _ ↦ base)

assert_no_sorry meanCurvature_norm
assert_no_sorry curvature_blowup
assert_no_sorry curvature_blowup_client

end LeanGeometryTests.IlmanenCylinderCurvatureBlowup
