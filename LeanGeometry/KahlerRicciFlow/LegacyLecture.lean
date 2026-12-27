module

public import LeanGeometry.Analysis.Matrix.MaclaurinMatrix
public import LeanGeometry.Analysis.PDE.HolderShift
public import LeanGeometry.Analysis.SymmetricMean.Elementary
public import LeanGeometry.Analysis.SymmetricMean.Maclaurin
public import LeanGeometry.Analysis.SymmetricMean.MaclaurinBounds
public import LeanGeometry.Analysis.SymmetricMean.WedgeSpectrum
public import LeanGeometry.Bridges.Kahler.RealModel
public import LeanGeometry.Geometry.Complex.CanonicalLine
public import LeanGeometry.Geometry.Complex.ChartHessian
public import LeanGeometry.Geometry.Complex.ChartJacobian
public import LeanGeometry.Geometry.Complex.ClosedForms
public import LeanGeometry.Geometry.Complex.ExactForms
public import LeanGeometry.Geometry.Complex.ExteriorWedge
public import LeanGeometry.Geometry.Complex.LeviTransform
public import LeanGeometry.Geometry.Complex.ParameterIntegral
public import LeanGeometry.Geometry.Complex.RealModel
public import LeanGeometry.Geometry.Complex.VolumeFrame
public import LeanGeometry.Geometry.Complex.Wirtinger
public import LeanGeometry.Geometry.Kahler.Bisectional
public import LeanGeometry.Geometry.Kahler.ChernCurvature
public import LeanGeometry.Geometry.Kahler.ClassRay
public import LeanGeometry.Geometry.Kahler.CurvatureChange
public import LeanGeometry.Geometry.Kahler.CurvatureNorm
public import LeanGeometry.Geometry.Kahler.FirstChern
public import LeanGeometry.Geometry.Kahler.GlobalPotential
public import LeanGeometry.Geometry.Kahler.KahlerClass
public import LeanGeometry.Geometry.Kahler.KahlerCoordinates
public import LeanGeometry.Geometry.Kahler.KahlerDual
public import LeanGeometry.Geometry.Kahler.KahlerVolume
public import LeanGeometry.Geometry.Kahler.MetricDensity
public import LeanGeometry.Geometry.Kahler.MetricGradient
public import LeanGeometry.Geometry.Kahler.MetricTrace
public import LeanGeometry.Geometry.Kahler.PositiveForms
public import LeanGeometry.Geometry.Kahler.RealGram
public import LeanGeometry.Geometry.Kahler.RealMetric
public import LeanGeometry.Geometry.Kahler.RelativeDet
public import LeanGeometry.Geometry.Kahler.RicciContraction
public import LeanGeometry.Geometry.Kahler.SmoothMetricFamily
public import LeanGeometry.Geometry.Kahler.TraceDerivatives
public import LeanGeometry.Geometry.Kahler.Volume
public import LeanGeometry.Geometry.Kahler.VolumeRicci
public import LeanGeometry.Geometry.Metric.FlatTorus
public import LeanGeometry.KahlerRicciFlow.BoundedPotential
public import LeanGeometry.KahlerRicciFlow.CalabiControl
public import LeanGeometry.KahlerRicciFlow.CalabiInvariant
public import LeanGeometry.KahlerRicciFlow.FlowClass
public import LeanGeometry.KahlerRicciFlow.FlowEquation
public import LeanGeometry.KahlerRicciFlow.FlowInterval
public import LeanGeometry.KahlerRicciFlow.FlowMaximal
public import LeanGeometry.KahlerRicciFlow.IntervalPotential
public import LeanGeometry.KahlerRicciFlow.Normalization
public import LeanGeometry.KahlerRicciFlow.RescaledLimit
public import LeanGeometry.KahlerRicciFlow.ShiftJets
public import LeanGeometry.KahlerRicciFlow.SingularitySet
public import LeanGeometry.KahlerRicciFlow.SingularityTypes
public import LeanGeometry.KahlerRicciFlow.TraceBarrier
import Batteries.Tactic.Alias

/-!
# Stable names for generated lecture declarations

The original lecture modules exported 384 generated proof helpers and two
size functions. Keep their historical indices fixed, including the gaps.
This opt-in import gives each one a direct alias in `KAWA.Legacy` for clients
that require a literal name.
`test/independent/KahlerAuxiliary.lean` checks the compiled aliases.
-/

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting true
  let proofs : List (Name × List Nat) := [
    (`BoundedApprox, [1, 2, 3, 4, 5]),
    (`Flat.homeomorph, [1, 2]),
    (`Flat.parameter, [1]),
    (`Flat.reduce, [1, 2, 3]),
    (`H11, [1, 2, 3, 4]),
    (`IsKahler, [1, 2, 3]),
    (`IsKahlerRicciFlow, List.range' 1 7),
    (`IsKahlerRicciFlowOn, [1, 2, 3]),
    (`IsNormalizedFlow, List.range' 1 7),
    (`IsReal11, [1, 2]),
    (`IsTypeI, [1, 2, 3]),
    (`KahlerMetric, [1, 2, 3]),
    (`KahlerMetric.kahlerLog, [1]),
    (`KahlerMetric.partialZ, [1]),
    (`PositiveTopForm.toVolume, [1, 2, 3, 4]),
    (`PositiveVolume.toTopForm, [1, 2, 3, 4, 5]),
    (`SmoothIntervalMetric, [1, 2, 3]),
    (`SmoothLimitOn, List.range' 1 6),
    (`SmoothMetricFamily, [1, 2, 3]),
    (`SolvesKRF, [1, 2, 3]),
    (`TopNN, [1]),
    (`bisectionalCurvature, [1, 2, 3]),
    (`calabiEnergy, [1, 2, 3]),
    (`calabiFunction, [1, 2, 3, 4, 5]),
    (`canonicalCenterBasis, [1, 2]),
    (`canonicalCoordinates, [2, 3, 5, 6]),
    (`canonicalFrame, [1]),
    (`chartDerivativeSize, [1]),
    (`chartHessian, [1]),
    (`chartJac, [1, 2]),
    (`chernSymbol, [1, 2, 3]),
    (`classTime, [1, 2, 3, 4, 5]),
    (`closedForms, List.range' 1 7),
    (`closedRealTwoForms, [1, 2, 3]),
    (`complexLaplacian, [1]),
    (`curvatureComponents, [1, 2, 3]),
    (`dC, List.range' 1 27),
    (`ddC, [1, 2, 3]),
    (`ddCOfHessian, List.range' 1 41),
    (`euclideanModelEquiv, [1]),
    (`exactForms, [1]),
    (`exteriorFrame, [1]),
    (`firstChernClass, [1, 2]),
    (`flowTime, [1, 2, 3]),
    (`forgetFormType, [1, 2, 3, 4, 5]),
    (`gradientNormSq, [1]),
    (`gradientWedge, List.range' 1 12),
    (`h11ToDeRham, [1]),
    (`holderCusp, [1]),
    (`holomorphicPart, [1, 2, 3]),
    (`intervalPotential, [1]),
    (`kahlerCone, [1, 2]),
    (`kahlerDual, List.range' 1 7),
    (`kahlerLog, [1, 2, 3, 4]),
    (`kahlerVolume, [1, 2, 3, 4]),
    (`leviValue, [1, 2, 3, 4]),
    (`localDDC, [1, 2, 3]),
    (`logDensityDiff, [1]),
    (`logMetricTrace, [1, 2, 3, 4, 5]),
    (`maclaurin_estimate, [1, 3, 4]),
    (`metricMatrix, [1, 2, 3, 4]),
    (`metricTrace, [1, 2, 3]),
    (`normalizeFlow, [1]),
    (`normalizedESymm_first_two_bounds, [1, 3, 4]),
    (`normalizedESymm_le_pow, [1]),
    (`normalizedESymm_le_pow_of_support_card_le, [1]),
    (`normalizedESymm_newton, [1, 3, 5, 6]),
    (`normalizedESymm_one, [1]),
    (`normalizedESymm_printed_exponent_counterexample, [1]),
    (`positiveVolumeEquivTopForm, [1, 2]),
    (`preferredTrace, [1, 2, 3]),
    (`rawDDC, [1, 2, 3]),
    (`realFormTrace, [1]),
    (`realGram, [1]),
    (`realMetricPairing, List.range' 1 62),
    (`relativeDet, [1, 2, 3]),
    (`relativeMetricDerivative, [1, 2, 3]),
    (`ricciForm, [1, 2, 3]),
    (`ricciVolume, [1]),
    (`riemannNorm, [1, 2, 3, 4]),
    (`scalarCurvature, [1, 2, 3, 4]),
    (`scaleVolume, [1, 2, 3, 4]),
    (`singularitySet, [1, 2, 3]),
    (`smoothOneForms, List.range' 1 6),
    (`smoothRealModelEquiv, List.range' 1 6),
    (`sum_sq_sub_one_eq_normalizedESymm, [2, 3]),
    (`volumeFrame, [1, 2]),
    (`volumeLogRatio, [1]),
    (`wirtinger, [1])]
  for (stem, indices) in proofs do
    for i in indices do
      let source := (`KAWA ++ stem).str s!"_proof_{i}"
      let target := (`KAWA.Legacy ++ stem).str s!"proof_{i}"
      unless (env.find? source).isSome do throwError "Missing export {source}"
      elabCommand (← `(public alias $(mkIdent target):ident := $(mkIdent source):ident))
  -- Match Lean.Meta.mkSizeOfFn. The alias command would change the kernel
  -- hint to regular, and an ordinary abbrev would mark the name reducible.
  for stem in [`PositiveTopForm, `PositiveVolume] do
    let source := (`KAWA ++ stem).str "_sizeOf_1"
    let target := (`KAWA.Legacy ++ stem).str "sizeOf1"
    let some (.defnInfo decl) := env.find? source | throwError "Missing definition {source}"
    unless decl.hints matches .abbrev do throwError "Expected abbreviation {source}"
    liftCoreM <| withExporting do
      addDecl <| .defnDecl { decl.toConstantVal with
        name := target
        value := mkConst source (decl.levelParams.map Level.param)
        safety := .safe
        hints := .abbrev }
      enableRealizationsForConst target
      addDocStringCore target s!"Direct alias of `{source}`."
