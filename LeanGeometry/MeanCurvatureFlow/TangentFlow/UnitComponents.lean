module

public import LeanGeometry.Ilmanen1995.GaussianUnitComponents
public import LeanGeometry.Ilmanen1995.UnitComponentSmoothGraphs
public import LeanGeometry.Ilmanen1995.PlaneSheetPowers
public import LeanGeometry.Ilmanen1995.AtlasCurvatureDecay
public import LeanGeometry.Ilmanen1995.UniformHalfBall
public import LeanGeometry.Ilmanen1995.SelectedComponentDisks
public import LeanGeometry.Ilmanen1995.LabeledComponentFormula
public import LeanGeometry.Ilmanen1995.WindowGraphDisks
public import LeanGeometry.Ilmanen1995.WindowDiskLabels

/-! # Unit-density components and smooth sheet graphs of a parabolic reference limit

Each unit-density component limit outside the curvature concentration set admits
local smooth self-shrinker graphs solving equation (5) and evolving self-similarly
for negative times. `HasIntegralGaussianBlowup.window_graph_disks` keeps
the individual material components with their limit measures.
`HasConcentricGraphDisks.dimension_powers` gives the dimensional powers
for (23). The separate
`LeanGeometry.MeanCurvatureFlow.TangentFlow.BranchedShrinker` import
provides the global surface and the common subsequence of material cuts.
-/
