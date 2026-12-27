import LeanGeometry.KahlerRicciFlow.LegacyLecture
import LeanGeometry.KahlerRicciFlow.LegacyIntegration
import Mathlib.Util.AssertNoSorry

/-!
# Direct clients and compiled identity checks for the opt-in Kähler names

Read bodies through an ordinary import. The public signature clients import
each entry separately. The provider, index and axiom lists below refer to
the historical KAWA and QinBridge public records and their relocated owners.
-/

example : (1 + 1).AtLeastTwo := KAWA.Legacy.holderCusp.proof_1
example : ContinuousAdd ℝ := KAWA.Legacy.timeSlab.proof_1

section
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X] [SizeOf X]

example (v : KAWA.PositiveVolume n X) :
    KAWA.Legacy.PositiveVolume.sizeOf1 v = sizeOf v := rfl

example (v : KAWA.PositiveTopForm n X) :
    KAWA.Legacy.PositiveTopForm.sizeOf1 v = sizeOf v := rfl
end

open Lean Elab Command

-- All other aliases depend on all three standard axioms.
private def historicalAxioms (target : Name) : List Name :=
  if ([
    `KAWA.Legacy.maclaurin_estimate.proof_1,
    `KAWA.Legacy.maclaurin_estimate.proof_4,
    `KAWA.Legacy.normalizedESymm_one.proof_1,
    `KAWA.Legacy.sum_sq_sub_one_eq_normalizedESymm.proof_3,
    `KAWA.Legacy.normalizedESymm_le_pow.proof_1,
    `KAWA.Legacy.normalizedESymm_first_two_bounds.proof_1,
    `KAWA.Legacy.normalizedESymm_first_two_bounds.proof_4,
    `KAWA.Legacy.normalizedESymm_le_pow_of_support_card_le.proof_1,
    `KAWA.Legacy.normalizedESymm_printed_exponent_counterexample.proof_1] : List Name).contains target
  then []
  else if ([
    `KAWA.Legacy.holderCusp.proof_1,
    `KAWA.Legacy.chartHessian.proof_1,
    `KAWA.Legacy.leviValue.proof_4,
    `KAWA.Legacy.closedForms.proof_7,
    `KAWA.Legacy.dC.proof_22,
    `KAWA.Legacy.dC.proof_27,
    `KAWA.Legacy.euclideanModelEquiv.proof_1,
    `KAWA.Legacy.wirtinger.proof_1,
    `KAWA.Legacy.classTime.proof_5,
    `KAWA.Legacy.firstChernClass.proof_2,
    `KAWA.Legacy.metricMatrix.proof_4,
    `KAWA.Legacy.holomorphicPart.proof_3,
    `KAWA.Legacy.IsReal11.proof_2,
    `KAWA.Legacy.realGram.proof_1,
    `KAWA.Legacy.realMetricPairing.proof_21,
    `KAWA.Legacy.chartDerivativeSize.proof_1] : List Name).contains target
  then [``propext]
  else if ([
    `KAWA.Legacy.maclaurin_estimate.proof_3,
    `KAWA.Legacy.sum_sq_sub_one_eq_normalizedESymm.proof_2,
    `KAWA.Legacy.normalizedESymm_newton.proof_1,
    `KAWA.Legacy.normalizedESymm_newton.proof_3,
    `KAWA.Legacy.normalizedESymm_newton.proof_5,
    `KAWA.Legacy.normalizedESymm_newton.proof_6,
    `KAWA.Legacy.normalizedESymm_first_two_bounds.proof_3] : List Name).contains target
  then [``propext, ``Quot.sound]
  else [``propext, ``Quot.sound, ``Classical.choice]

private def checkAlias (owner source entry target : Name) (isSize := false) :
    CommandElabM Unit := do
  let env ← getEnv
  for (name, provider) in [(source, owner), (target, entry)] do
    let some idx := env.getModuleIdxFor? name | throwError "Missing {name}"
    unless env.header.moduleNames[idx.toNat]! == provider do
      throwError "Expected {name} from {provider}"
  let some old := env.find? source | throwError "Missing {source}"
  let some aliasInfo := env.find? target | throwError "Missing {target}"
  match old, aliasInfo with
  | .thmInfo _, .thmInfo _ =>
    if isSize then throwError "Expected a size function at {target}"
  | .defnInfo a, .defnInfo b =>
    unless isSize && (a.hints matches .abbrev) && (b.hints matches .abbrev) &&
        (a.safety matches .safe) && (b.safety matches .safe) do
      throwError "Expected safe abbreviations at {source} and {target}"
    let s ← liftCoreM (getReducibilityStatus source)
    let t ← liftCoreM (getReducibilityStatus target)
    unless s == t do throwError "Reducibility changed at {target}"
  | _, _ => throwError "Wrong declaration kind for {source} or {target}"
  unless old.levelParams == aliasInfo.levelParams && old.type.equal aliasInfo.type do
    throwError "Type or universe mismatch for {target}"
  let some value := aliasInfo.value? (allowOpaque := true) | throwError "Missing body for {target}"
  unless value.equal (mkConst source (old.levelParams.map Level.param)) do
    throwError "Expected a direct reference to {source} in {target}"
  let expected := historicalAxioms target
  for name in [source, target] do
    let used ← liftCoreM (collectAxioms name)
    unless used.size == expected.length && expected.all used.contains do
      throwError "Axioms changed for {name}: {used}"
  elabCommand (← `(assert_no_sorry $(mkIdent target):ident))

private def checkAliases (entry : Name) (expected : Nat)
    (families : List (Name × Name × List Nat)) : CommandElabM Unit := do
  let env ← getEnv
  let some idx := env.getModuleIdx? entry | throwError "Missing {entry}"
  let data := env.header.moduleData[idx.toNat]!
  unless data.constants.size == expected && data.constNames.size == expected do
    throwError "Expected exactly {expected} aliases in {entry}"
  let mut checked : NameSet := {}
  for (provider, stem, indices) in families do
    for i in indices do
      let source := (`KAWA ++ stem).str s!"_proof_{i}"
      let target := (`KAWA.Legacy ++ stem).str s!"proof_{i}"
      if checked.contains target then throwError "Duplicate target {target}"
      checkAlias (`LeanGeometry ++ provider) source entry target
      checked := checked.insert target
  if entry == `LeanGeometry.KahlerRicciFlow.LegacyLecture then
    for (provider, stem) in [(`Geometry.Complex.VolumeFrame, `PositiveTopForm),
                              (`Geometry.Kahler.Volume, `PositiveVolume)] do
      let source := (`KAWA ++ stem).str "_sizeOf_1"
      let target := (`KAWA.Legacy ++ stem).str "sizeOf1"
      checkAlias (`LeanGeometry ++ provider) source entry target true
      checked := checked.insert target
  unless checked.toArray.size == expected && data.constNames.all checked.contains do
    throwError "Unexpected alias inventory in {entry}"

run_cmd
  checkAliases `LeanGeometry.KahlerRicciFlow.LegacyLecture 386 [
    (`Analysis.Matrix.MaclaurinMatrix, `maclaurin_estimate, [1, 3, 4]),
    (`Analysis.PDE.HolderShift, `holderCusp, [1]),
    (`Analysis.SymmetricMean.Elementary, `normalizedESymm_one, [1]),
    (`Analysis.SymmetricMean.Elementary, `sum_sq_sub_one_eq_normalizedESymm, [2, 3]),
    (`Analysis.SymmetricMean.Maclaurin, `normalizedESymm_le_pow, [1]),
    (`Analysis.SymmetricMean.Maclaurin, `normalizedESymm_newton, [1, 3, 5, 6]),
    (`Analysis.SymmetricMean.MaclaurinBounds, `normalizedESymm_first_two_bounds, [1, 3, 4]),
    (`Analysis.SymmetricMean.WedgeSpectrum, `normalizedESymm_le_pow_of_support_card_le, [1]),
    (`Analysis.SymmetricMean.WedgeSpectrum, `normalizedESymm_printed_exponent_counterexample, [1]),
    (`Bridges.Kahler.RealModel, `smoothRealModelEquiv, List.range' 1 6),
    (`Geometry.Complex.CanonicalLine, `canonicalCenterBasis, [1, 2]),
    (`Geometry.Complex.CanonicalLine, `canonicalCoordinates, [2, 3, 5, 6]),
    (`Geometry.Complex.CanonicalLine, `canonicalFrame, [1]),
    (`Geometry.Complex.ChartHessian, `chartHessian, [1]),
    (`Geometry.Complex.ChartHessian, `leviValue, [1, 2, 3, 4]),
    (`Geometry.Complex.ChartJacobian, `chartJac, [1, 2]),
    (`Geometry.Complex.ClosedForms, `closedForms, List.range' 1 7),
    (`Geometry.Complex.ExactForms, `closedRealTwoForms, [1, 2, 3]),
    (`Geometry.Complex.ExactForms, `exactForms, [1]),
    (`Geometry.Complex.ExactForms, `forgetFormType, [1, 2, 3, 4, 5]),
    (`Geometry.Complex.ExactForms, `h11ToDeRham, [1]),
    (`Geometry.Complex.ExactForms, `smoothOneForms, List.range' 1 6),
    (`Geometry.Complex.ExteriorWedge, `exteriorFrame, [1]),
    (`Geometry.Complex.LeviTransform, `dC, List.range' 1 27),
    (`Geometry.Complex.ParameterIntegral, `ddCOfHessian, List.range' 1 41),
    (`Geometry.Complex.RealModel, `euclideanModelEquiv, [1]),
    (`Geometry.Complex.VolumeFrame, `PositiveTopForm.toVolume, [1, 2, 3, 4]),
    (`Geometry.Complex.VolumeFrame, `PositiveVolume.toTopForm, [1, 2, 3, 4, 5]),
    (`Geometry.Complex.VolumeFrame, `TopNN, [1]),
    (`Geometry.Complex.VolumeFrame, `positiveVolumeEquivTopForm, [1, 2]),
    (`Geometry.Complex.VolumeFrame, `volumeFrame, [1, 2]),
    (`Geometry.Complex.Wirtinger, `wirtinger, [1]),
    (`Geometry.Kahler.Bisectional, `bisectionalCurvature, [1, 2, 3]),
    (`Geometry.Kahler.ChernCurvature, `chernSymbol, [1, 2, 3]),
    (`Geometry.Kahler.ClassRay, `classTime, [1, 2, 3, 4, 5]),
    (`Geometry.Kahler.CurvatureChange, `riemannNorm, [1, 2, 3, 4]),
    (`Geometry.Kahler.CurvatureNorm, `curvatureComponents, [1, 2, 3]),
    (`Geometry.Kahler.FirstChern, `firstChernClass, [1, 2]),
    (`Geometry.Kahler.FirstChern, `ricciForm, [1, 2, 3]),
    (`Geometry.Kahler.GlobalPotential, `ddC, [1, 2, 3]),
    (`Geometry.Kahler.GlobalPotential, `rawDDC, [1, 2, 3]),
    (`Geometry.Kahler.KahlerClass, `H11, [1, 2, 3, 4]),
    (`Geometry.Kahler.KahlerClass, `kahlerCone, [1, 2]),
    (`Geometry.Kahler.KahlerCoordinates, `KahlerMetric, [1, 2, 3]),
    (`Geometry.Kahler.KahlerCoordinates, `KahlerMetric.kahlerLog, [1]),
    (`Geometry.Kahler.KahlerCoordinates, `KahlerMetric.partialZ, [1]),
    (`Geometry.Kahler.KahlerDual, `kahlerDual, List.range' 1 7),
    (`Geometry.Kahler.KahlerVolume, `kahlerLog, [1, 2, 3, 4]),
    (`Geometry.Kahler.KahlerVolume, `kahlerVolume, [1, 2, 3, 4]),
    (`Geometry.Kahler.MetricDensity, `metricMatrix, [1, 2, 3, 4]),
    (`Geometry.Kahler.MetricGradient, `gradientNormSq, [1]),
    (`Geometry.Kahler.MetricGradient, `gradientWedge, List.range' 1 12),
    (`Geometry.Kahler.MetricGradient, `holomorphicPart, [1, 2, 3]),
    (`Geometry.Kahler.MetricTrace, `IsReal11, [1, 2]),
    (`Geometry.Kahler.MetricTrace, `complexLaplacian, [1]),
    (`Geometry.Kahler.MetricTrace, `metricTrace, [1, 2, 3]),
    (`Geometry.Kahler.MetricTrace, `preferredTrace, [1, 2, 3]),
    (`Geometry.Kahler.MetricTrace, `realFormTrace, [1]),
    (`Geometry.Kahler.PositiveForms, `IsKahler, [1, 2, 3]),
    (`Geometry.Kahler.RealGram, `realGram, [1]),
    (`Geometry.Kahler.RealMetric, `realMetricPairing, List.range' 1 62),
    (`Geometry.Kahler.RelativeDet, `relativeDet, [1, 2, 3]),
    (`Geometry.Kahler.RicciContraction, `scalarCurvature, [1, 2, 3, 4]),
    (`Geometry.Kahler.SmoothMetricFamily, `SmoothMetricFamily, [1, 2, 3]),
    (`Geometry.Kahler.TraceDerivatives, `relativeMetricDerivative, [1, 2, 3]),
    (`Geometry.Kahler.Volume, `logDensityDiff, [1]),
    (`Geometry.Kahler.Volume, `scaleVolume, [1, 2, 3, 4]),
    (`Geometry.Kahler.Volume, `volumeLogRatio, [1]),
    (`Geometry.Kahler.VolumeRicci, `localDDC, [1, 2, 3]),
    (`Geometry.Kahler.VolumeRicci, `ricciVolume, [1]),
    (`Geometry.Metric.FlatTorus, `Flat.homeomorph, [1, 2]),
    (`Geometry.Metric.FlatTorus, `Flat.parameter, [1]),
    (`Geometry.Metric.FlatTorus, `Flat.reduce, [1, 2, 3]),
    (`KahlerRicciFlow.BoundedPotential, `BoundedApprox, [1, 2, 3, 4, 5]),
    (`KahlerRicciFlow.CalabiControl, `calabiEnergy, [1, 2, 3]),
    (`KahlerRicciFlow.CalabiInvariant, `calabiFunction, [1, 2, 3, 4, 5]),
    (`KahlerRicciFlow.FlowClass, `IsKahlerRicciFlowOn, [1, 2, 3]),
    (`KahlerRicciFlow.FlowEquation, `IsKahlerRicciFlow, List.range' 1 7),
    (`KahlerRicciFlow.FlowInterval, `SolvesKRF, [1, 2, 3]),
    (`KahlerRicciFlow.FlowInterval, `intervalPotential, [1]),
    (`KahlerRicciFlow.FlowMaximal, `flowTime, [1, 2, 3]),
    (`KahlerRicciFlow.IntervalPotential, `SmoothIntervalMetric, [1, 2, 3]),
    (`KahlerRicciFlow.Normalization, `IsNormalizedFlow, List.range' 1 7),
    (`KahlerRicciFlow.Normalization, `normalizeFlow, [1]),
    (`KahlerRicciFlow.RescaledLimit, `SmoothLimitOn, List.range' 1 6),
    (`KahlerRicciFlow.ShiftJets, `chartDerivativeSize, [1]),
    (`KahlerRicciFlow.SingularitySet, `singularitySet, [1, 2, 3]),
    (`KahlerRicciFlow.SingularityTypes, `IsTypeI, [1, 2, 3]),
    (`KahlerRicciFlow.TraceBarrier, `logMetricTrace, [1, 2, 3, 4, 5])]

run_cmd
  checkAliases `LeanGeometry.KahlerRicciFlow.LegacyIntegration 32 [
    (`Bridges.Kahler.VolumeRatio, `positiveVolumeMeasure, [1, 2, 3, 4]),
    (`Geometry.Kahler.FirstMixedIntegral, `mixedRatio, [1, 2, 3]),
    (`Geometry.Kahler.Intersections, `mixedPowerIntegral, [1, 2, 3, 4]),
    (`Geometry.Kahler.NefAndBig, `topSelfIntersection, [1, 2, 3, 4]),
    (`Geometry.Kahler.NumericalDimension, `nefNumericalDimension, [1, 2, 3, 4]),
    (`Geometry.Kahler.TopPower, `topPowerIntegral, [1, 2, 3, 4]),
    (`Geometry.Kahler.VolumeRigidity, `kahlerMetricVolume, [1, 2, 3, 4]),
    (`Geometry.Riemannian.Divergence, `fieldInChart, [1]),
    (`KahlerRicciFlow.TimeSlab, `timeSlab, [1, 2, 3, 4])]
