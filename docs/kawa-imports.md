# Kähler geometry and the Kähler–Ricci flow

The [lecture index](../papers/Tosatti-KAWA/README.md) tracks the argument
of [Tosatti's KAWA lectures, v5](https://arxiv.org/pdf/1508.04823v5),
corrections and remaining problems. YijieMiao contributed the original
[Lean development](https://github.com/FilSid/LeanGeometry/tree/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA).
The subject modules preserve its `KAWA` names. Use an individual import
below for a narrow client. To collect the parent lectures and then
the negative first Chern class supplement, use these entries.

```lean
import LeanGeometry.KahlerRicciFlow
import LeanGeometry.KahlerRicciFlow.NegativeClass
```

The second publicly imports the first. For Poisson theory and volume
criteria see [QinBridge imports](#qinbridge-imports). All three entries
are explicit opt-ins.
Both former projects now build through the root. See the
[retirement entries](package-retirements.json), the
[historical locks and tests](https://github.com/FilSid/LeanGeometry/tree/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA)
and the [replay guide](../scripts/kawa/README.md). The
[lecture aliases](../LeanGeometry/KahlerRicciFlow/LegacyLecture.lean)
and [integration aliases](../LeanGeometry/KahlerRicciFlow/LegacyIntegration.lean)
expose compiler-generated helpers under `KAWA.Legacy` for direct
verification. Ordinary applications can use the subject imports alone.

## What the imports give a caller

- [Lemma 2.1, p. 4](https://arxiv.org/pdf/1508.04823v5#page=4).
  [ComponentPotential](../LeanGeometry/Geometry/Kahler/ComponentPotential.lean)
  restricts exact forms and their primitives to open components and
  glues potentials. `KAWA.exists_ddC_of_connected` **assumes** existence
  in the connected case. [Pluriharmonic](../LeanGeometry/Geometry/Kahler/Pluriharmonic.lean)
  gives one additive constant per component and identifies preconnectedness
  as the condition for a single constant. The [standalone client](../test/independent/KahlerLecture.lean)
  checks this reduction. [Potential](../LeanGeometry/Geometry/Kahler/Potential.lean)
  supplies connected existence using the scalar Poisson solver in
  positive dimension. [Gradient](../LeanGeometry/Bridges/Kahler/Gradient.lean)
  identifies the real divergence of the gradient with **twice** the complex
  Laplacian. One global constant requires preconnectedness. See the
  [counterexamples](../test/LeanGeometryTests/Kahler/Integration/Checks/Disconnected.lean).
  The map into real de Rham cohomology is injective. Finite dimensionality
  of de Rham cohomology is outside this formalization.
- [Theorem 3.5, pp. 14–16](https://arxiv.org/pdf/1508.04823v5#page=14).
  [TrialHeat](../LeanGeometry/KahlerRicciFlow/TrialHeat.lean) solves the
  scalar perturbation problem conditional on the stated Banach realization
  and linear heat existence. [PotentialDomain](../LeanGeometry/KahlerRicciFlow/PotentialDomain.lean)
  constructs a complete graph with zero initial trace.
  [HeatDomain](../LeanGeometry/KahlerRicciFlow/HeatDomain.lean)
  applies this graph and leaves the zero-initial heat existence problem.
  [HeatApproximation](../LeanGeometry/KahlerRicciFlow/HeatApproximation.lean)
  reduces this to smooth forcing data and two graph estimates.
  [HeatBounds](../LeanGeometry/KahlerRicciFlow/HeatBounds.lean)
  obtains all three from autonomous solvability at the two exponents.
  [HeatConstruction](../LeanGeometry/KahlerRicciFlow/HeatConstruction.lean)
  only needs one exponent and uses spatial jets for initial extension.
  [HeatRegularity](../LeanGeometry/KahlerRicciFlow/HeatRegularity.lean)
  proves time regularity on a closed slab given continuous spatial jets of every order.
  [HeatRecovery](../LeanGeometry/KahlerRicciFlow/HeatRecovery.lean)
  recovers a unique flow if the resulting sum is smooth on a shorter interval.
- [Theorem 3.11, p. 23](https://arxiv.org/pdf/1508.04823v5#page=23).
  [CalabiKato](../LeanGeometry/KahlerRicciFlow/CalabiKato.lean)
  proves the gradient bound. [CalabiFirst](../LeanGeometry/KahlerRicciFlow/CalabiFirst.lean)
  gives first-order chart bounds for global flows from a heat inequality.
  [CalabiSpace](../LeanGeometry/KahlerRicciFlow/CalabiSpace.lean)
  gives the exact heat identity.
  [CalabiCancellation](../LeanGeometry/KahlerRicciFlow/CalabiCancellation.lean)
  cancels its three metric variations and bounds the result in terms
  of the squared norm of the connection heat operator.
  [CalabiUniform](../LeanGeometry/KahlerRicciFlow/CalabiUniform.lean)
  derives the required heat bound and the first derivative estimate from comparison.
  [CalabiIntrinsic](../LeanGeometry/KahlerRicciFlow/CalabiIntrinsic.lean)
  bounds the Hermitian first norm on compact subsets for global flows.
  See the [scope and remaining steps](../papers/Tosatti-KAWA/docs/NewResults.md#first-derivatives-in-theorem-311).
- [Proposition 6.4, pp. 78–79](https://arxiv.org/pdf/1508.04823v5#page=78).
  Given a long-time solution, [CalabiYau](../LeanGeometry/KahlerRicciFlow/CalabiYau.lean)
  proves that one positive bound for all nonnegative times exists
  exactly when the first Chern class vanishes in real de Rham cohomology.
  The [uniform criterion](../test/LeanGeometryTests/Kahler/Integration/VolumeCriterion.lean)
  uses the integral of the top power, which is $n!$ times the real
  Riemannian volume. Existence of a solution remains a hypothesis.
- [Real models](../LeanGeometry/Bridges/Kahler/RealModel.lean).
  Keep the complex charts. The identity on coordinates defines a
  continuous real linear equivalence between the product and Euclidean
  models. Both directions preserve smoothness and evaluation.
  The [gradient pairing](../LeanGeometry/Geometry/Kahler/RealGradient.lean)
  uses the metric from the Kähler form and the convention
  $d^c f(v) = -df(iv)/2$. Coordinate identity does not imply isometry.
- [Theorem 5.2, p. 38](https://arxiv.org/pdf/1508.04823v5#page=38).
  With negative first Chern class, `KAWA.negative_uniform_rescaled`
  chooses a background, positive volume and **one continuous limit**
  before the initial metric and the given all-time flow. The rescaled
  identity holds for positive time. Uniform convergence of these
  potentials leaves existence and smooth convergence of metrics open.
- [Lemma 5.18, p. 63](https://arxiv.org/pdf/1508.04823v5#page=63).
  [HilbertSchmidtEstimate](../LeanGeometry/Analysis/Matrix/HilbertSchmidtEstimate.lean)
  applies in every size. The proof following the lecture for size at least
  two and the general matrix estimate have separate hypotheses.
  See the [original exercise](../test/LeanGeometryTests/Kahler/Lecture/Checks/Matrix518.lean).

## Trace an old import

Use the old suffix after `LeanWorkspace.KAWA.`, or the entire name for
the two top-level files. The table counts compiled public records at
**each new provider**, including generated equations. Where the old
module split, follow the declaration.

| Old provider | Declaration or family | New provider |
| --- | --- | --- |
| FlowEvolution | `KAWA.hasDerivWithinAt_det` | [JacobiDet](../LeanGeometry/Analysis/Matrix/JacobiDet.lean) |
| FlowJets | `KAWA.eventually_kahler_variation` | [FormOpen](../LeanGeometry/Geometry/Kahler/FormOpen.lean) |
| CurvatureChange | `KAWA.singularitySet_eq_riemannNorm` | [SingularitySet](../LeanGeometry/KahlerRicciFlow/SingularitySet.lean) |
| RealModel | `KAWA.smoothRealModelEquiv`, its two evaluation rules and six proof records | [Bridges.Kahler.RealModel](../LeanGeometry/Bridges/Kahler/RealModel.lean) |

### Adapting an existing narrow client

The current imports deliberately keep static curvature and determinants
usable without an evolution equation. To recover everything a former
entry exported, add the indicated imports **alongside** the corresponding
subject module. A client using only the subject result can omit them.

| Old suffix | Additional import below `LeanGeometry` | What it restores |
| --- | --- | --- |
| CurvatureChange, BisectionalChange, CurvatureScale | [KahlerRicciFlow.SingularitySet](../LeanGeometry/KahlerRicciFlow/SingularitySet.lean) | The singular set and its flow hypotheses |
| RealMetric, DualField | [Bridges.Kahler.RealModel](../LeanGeometry/Bridges/Kahler/RealModel.lean) | Transport of smooth real functions between chart models |
| RelativeDet | [KahlerRicciFlow.FlowJets](../LeanGeometry/KahlerRicciFlow/FlowJets.lean) | Initial time derivatives and linearization |

Use both RealModel entries for the split module. An older client without
`module` that relied on the **private** FlowJets import of TraceRigidity
should also import FlowJets directly. In the new library the rigidity
proof uses openness in FormOpen. The additional imports recover prior
public names and can expose more local names. Check inference at the
actual call sites, particularly for clients using open namespaces.

### Lecture entries

Read the [checklist](../papers/Tosatti-KAWA/docs/Checklist.md) for
coverage against the source. Follow [lecture prerequisites](../papers/Tosatti-KAWA/docs/order.tsv)
for the author's argument. The [original proof edges](../papers/Tosatti-KAWA/docs/edges.tsv)
and Lean import graph describe actual dependencies. An alternative proof
can settle a claim while a requested step in the lecture remains open.
The final column records **direct** checklist associations only. A dash
does not classify a helper as unneeded or a claim as proved.
Use the [inventory](p8-inventory.md) for the original owners and callers.

| Old entry | Current import below `LeanGeometry` | Public rows | Direct checklist IDs |
| --- | --- | ---: | --- |
| KAWANegative | [KahlerRicciFlow.NegativeClass](../LeanGeometry/KahlerRicciFlow/NegativeClass.lean) | 3 | 5.2 |
| LeanWorkspace.KAWA | [KahlerRicciFlow](../LeanGeometry/KahlerRicciFlow.lean) | 0 | — |
| AnalyticEquivalence | [Geometry.Complex.AnalyticEquivalence](../LeanGeometry/Geometry/Complex/AnalyticEquivalence.lean) | 5 | U2.analytic, U2.singular |
| AnalyticOperations | [Geometry.Complex.AnalyticOperations](../LeanGeometry/Geometry/Complex/AnalyticOperations.lean) | 20 | U2.dimension, U2.irreducible |
| AnalyticSet | [Geometry.Complex.AnalyticSet](../LeanGeometry/Geometry/Complex/AnalyticSet.lean) | 1 | U2.analytic |
| ApproxBarrier | [KahlerRicciFlow.ApproxBarrier](../LeanGeometry/KahlerRicciFlow/ApproxBarrier.lean) | 1 | 4.14 |
| AsymptoticComparison | [KahlerRicciFlow.AsymptoticComparison](../LeanGeometry/KahlerRicciFlow/AsymptoticComparison.lean) | 1 | U5.independence |
| BackgroundCurvature | [Geometry.Kahler.BackgroundCurvature](../LeanGeometry/Geometry/Kahler/BackgroundCurvature.lean) | 2 | U3.traceEvolution |
| BarrierHessian | [KahlerRicciFlow.BarrierHessian](../LeanGeometry/KahlerRicciFlow/BarrierHessian.lean) | 8 | U4.barrier |
| BarrierWeight | [KahlerRicciFlow.BarrierWeight](../LeanGeometry/KahlerRicciFlow/BarrierWeight.lean) | 2 | U4.barrier |
| Bisectional | [Geometry.Kahler.Bisectional](../LeanGeometry/Geometry/Kahler/Bisectional.lean) | 7 | U2.bisectional |
| BisectionalChange | [Geometry.Kahler.BisectionalChange](../LeanGeometry/Geometry/Kahler/BisectionalChange.lean) | 1 | U2.bisectional |
| Boundary | [Geometry.Kahler.Boundary](../LeanGeometry/Geometry/Kahler/Boundary.lean) | 1 | U2.pointed |
| BoundedPotential | [KahlerRicciFlow.BoundedPotential](../LeanGeometry/KahlerRicciFlow/BoundedPotential.lean) | 13 | 4.14, U4.bounded |
| CalabiControl | [KahlerRicciFlow.CalabiControl](../LeanGeometry/KahlerRicciFlow/CalabiControl.lean) | 13 | 3.11 |
| CalabiInvariant | [KahlerRicciFlow.CalabiInvariant](../LeanGeometry/KahlerRicciFlow/CalabiInvariant.lean) | 14 | 3.11 |
| CanonicalLine | [Geometry.Complex.CanonicalLine](../LeanGeometry/Geometry/Complex/CanonicalLine.lean) | 24 | 5.6 |
| Cartan | [Geometry.Complex.Cartan](../LeanGeometry/Geometry/Complex/Cartan.lean) | 2 | — |
| ChartHessian | [Geometry.Complex.ChartHessian](../LeanGeometry/Geometry/Complex/ChartHessian.lean) | 16 | — |
| ChartJacobian | [Geometry.Complex.ChartJacobian](../LeanGeometry/Geometry/Complex/ChartJacobian.lean) | 5 | — |
| ChartMaximum | [Geometry.Complex.ChartMaximum](../LeanGeometry/Geometry/Complex/ChartMaximum.lean) | 4 | U2.maximum |
| ChernCurvature | [Geometry.Kahler.ChernCurvature](../LeanGeometry/Geometry/Kahler/ChernCurvature.lean) | 16 | U2.chern, U2.curvature, U2.ricTensor |
| ChernSymmetry | [Geometry.Kahler.ChernSymmetry](../LeanGeometry/Geometry/Kahler/ChernSymmetry.lean) | 4 | U2.symmetry |
| ClosedFormCompactness | [Geometry.Complex.ClosedFormCompactness](../LeanGeometry/Geometry/Complex/ClosedFormCompactness.lean) | 2 | 5.2 |
| ClosedForms | [Geometry.Complex.ClosedForms](../LeanGeometry/Geometry/Complex/ClosedForms.lean) | 10 | U2.metric |
| ComponentPotential | [Geometry.Kahler.ComponentPotential](../LeanGeometry/Geometry/Kahler/ComponentPotential.lean) | 2 | 2.1 |
| ConeTime | [Analysis.Convex.ConeTime](../LeanGeometry/Analysis/Convex/ConeTime.lean) | 15 | 4.1 |
| CurvatureChange | [Geometry.Kahler.CurvatureChange](../LeanGeometry/Geometry/Kahler/CurvatureChange.lean) | 8 | U4.sigma |
| CurvatureContinuity | [KahlerRicciFlow.CurvatureContinuity](../LeanGeometry/KahlerRicciFlow/CurvatureContinuity.lean) | 1 | U6.scaling |
| CurvatureNorm | [Geometry.Kahler.CurvatureNorm](../LeanGeometry/Geometry/Kahler/CurvatureNorm.lean) | 13 | 4.7, U4.sigma |
| CurvatureScale | [Geometry.Kahler.CurvatureScale](../LeanGeometry/Geometry/Kahler/CurvatureScale.lean) | 2 | U6.scaling |
| DeterminantOrder | [Analysis.Matrix.DeterminantOrder](../LeanGeometry/Analysis/Matrix/DeterminantOrder.lean) | 3 | — |
| DifferencePotential | [KahlerRicciFlow.DifferencePotential](../LeanGeometry/KahlerRicciFlow/DifferencePotential.lean) | 2 | U3.max |
| DualField | [Geometry.Kahler.DualField](../LeanGeometry/Geometry/Kahler/DualField.lean) | 5 | — |
| EndpointApprox | [KahlerRicciFlow.EndpointApprox](../LeanGeometry/KahlerRicciFlow/EndpointApprox.lean) | 3 | 4.14, U4.collapsed, U4.limit |
| ExactForms | [Geometry.Complex.ExactForms](../LeanGeometry/Geometry/Complex/ExactForms.lean) | 43 | 2.1, U2.finite |
| ExteriorWedge | [Geometry.Complex.ExteriorWedge](../LeanGeometry/Geometry/Complex/ExteriorWedge.lean) | 9 | U2.ricDiff, U2.volumeClass, U2.wedgeTrace |
| FiberAdjunction | [Geometry.Complex.FiberAdjunction](../LeanGeometry/Geometry/Complex/FiberAdjunction.lean) | 3 | 5.6 |
| FiberAtlas | [Geometry.Complex.FiberAtlas](../LeanGeometry/Geometry/Complex/FiberAtlas.lean) | 6 | 5.6, U5.singular |
| FiberEstimate | [Geometry.Metric.ZeroMean](../LeanGeometry/Geometry/Metric/ZeroMean.lean) | 2 | 5.21 |
| FiberJacobian | [Geometry.Complex.FiberJacobian](../LeanGeometry/Geometry/Complex/FiberJacobian.lean) | 1 | 5.6 |
| FiniteBackground | [KahlerRicciFlow.FiniteBackground](../LeanGeometry/KahlerRicciFlow/FiniteBackground.lean) | 3 | U4.background, U4.ma |
| FiniteTime | [KahlerRicciFlow.FiniteTime](../LeanGeometry/KahlerRicciFlow/FiniteTime.lean) | 2 | 4.6, U4.localBound |
| FirstChern | [Geometry.Kahler.FirstChern](../LeanGeometry/Geometry/Kahler/FirstChern.lean) | 16 | U2.c1, U2.ricDiff, U2.ricci, U2.volumeClass, U3.background, U3.volume |
| FlatGeometry | [Geometry.Metric.FlatGeometry](../LeanGeometry/Geometry/Metric/FlatGeometry.lean) | 6 | 5.23 |
| FlatTorus | [Geometry.Metric.FlatTorus](../LeanGeometry/Geometry/Metric/FlatTorus.lean) | 26 | — |
| FlowBound | [KahlerRicciFlow.FlowBound](../LeanGeometry/KahlerRicciFlow/FlowBound.lean) | 4 | 3.7 |
| FlowClass | [KahlerRicciFlow.FlowClass](../LeanGeometry/KahlerRicciFlow/FlowClass.lean) | 20 | 3.2, 3.4, U1.flow, U3.class, U4.limit, U5.long |
| FlowEquation | [KahlerRicciFlow.FlowEquation](../LeanGeometry/KahlerRicciFlow/FlowEquation.lean) | 16 | 3.3, U1.flow |
| FlowEvolution | [KahlerRicciFlow.FlowEvolution](../LeanGeometry/KahlerRicciFlow/FlowEvolution.lean) | 7 | U3.evolution, U3.scalar |
| FlowHeat | [KahlerRicciFlow.FlowHeat](../LeanGeometry/KahlerRicciFlow/FlowHeat.lean) | 2 | U3.evolution, U3.traceTime |
| FlowInterval | [KahlerRicciFlow.FlowInterval](../LeanGeometry/KahlerRicciFlow/FlowInterval.lean) | 13 | 3.3, 3.4, U1.flow |
| FlowJets | [KahlerRicciFlow.FlowJets](../LeanGeometry/KahlerRicciFlow/FlowJets.lean) | 5 | 3.5, U3.jets, U3.linear, U3.scalar |
| FlowMaximal | [KahlerRicciFlow.FlowMaximal](../LeanGeometry/KahlerRicciFlow/FlowMaximal.lean) | 21 | 3.1, 3.2, 3.5, U3.maximal |
| FlowSpeed | [KahlerRicciFlow.FlowSpeed](../LeanGeometry/KahlerRicciFlow/FlowSpeed.lean) | 3 | 3.8 |
| FlowUniqueness | [KahlerRicciFlow.FlowUniqueness](../LeanGeometry/KahlerRicciFlow/FlowUniqueness.lean) | 1 | 3.1, 3.4, 3.5 |
| FormOpen | [Geometry.Kahler.FormOpen](../LeanGeometry/Geometry/Kahler/FormOpen.lean) | 2 | U2.open |
| GHClose | [Geometry.Metric.GHClose](../LeanGeometry/Geometry/Metric/GHClose.lean) | 1 | U2.gh |
| GHConverges | [Geometry.Metric.GHConverges](../LeanGeometry/Geometry/Metric/GHConverges.lean) | 1 | U2.ghLimit |
| GlobalPotential | [Geometry.Kahler.GlobalPotential](../LeanGeometry/Geometry/Kahler/GlobalPotential.lean) | 18 | U2.class |
| GromovHausdorff | [Geometry.Metric.GromovHausdorff](../LeanGeometry/Geometry/Metric/GromovHausdorff.lean) | 5 | U2.gh, U2.ghLimit |
| HilbertSchmidt | [Analysis.Matrix.HilbertSchmidt](../LeanGeometry/Analysis/Matrix/HilbertSchmidt.lean) | 2 | 5.18, U5.spectral |
| HolderShift | [Analysis.PDE.HolderShift](../LeanGeometry/Analysis/PDE/HolderShift.lean) | 18 | U3.shift |
| HolomorphicSubmersion | [Geometry.Complex.HolomorphicSubmersion](../LeanGeometry/Geometry/Complex/HolomorphicSubmersion.lean) | 5 | 5.6, U5.singular |
| InitialJets | [KahlerRicciFlow.InitialJets](../LeanGeometry/KahlerRicciFlow/InitialJets.lean) | 7 | 3.5, U3.jets, U3.shift |
| IntervalPotential | [KahlerRicciFlow.IntervalPotential](../LeanGeometry/KahlerRicciFlow/IntervalPotential.lean) | 6 | 3.3, U4.ma |
| Irreducible | [Geometry.Complex.Irreducible](../LeanGeometry/Geometry/Complex/Irreducible.lean) | 1 | U2.irreducible |
| JacobiDet | [Analysis.Matrix.JacobiDet](../LeanGeometry/Analysis/Matrix/JacobiDet.lean) | 3 | U2.ricFormula |
| JetCompactness | [Geometry.Complex.FormJetCompactness](../LeanGeometry/Geometry/Complex/FormJetCompactness.lean) | 2 | 5.2 |
| KahlerClass | [Geometry.Kahler.KahlerClass](../LeanGeometry/Geometry/Kahler/KahlerClass.lean) | 16 | 2.2, U2.class, U2.cone, U2.convex, U2.pointed |
| KahlerCoordinates | [Geometry.Kahler.KahlerCoordinates](../LeanGeometry/Geometry/Kahler/KahlerCoordinates.lean) | 38 | U2.chern, U2.curvature, U2.metric, U2.ricFormula, U2.ricTensor, U2.ricci, U2.scalar |
| KahlerDual | [Geometry.Kahler.KahlerDual](../LeanGeometry/Geometry/Kahler/KahlerDual.lean) | 15 | — |
| KahlerTime | [Geometry.Kahler.ClassRay](../LeanGeometry/Geometry/Kahler/ClassRay.lean) | 10 | U3.background, U3.time, U4.limit |
| KahlerVolume | [Geometry.Kahler.KahlerVolume](../LeanGeometry/Geometry/Kahler/KahlerVolume.lean) | 16 | U2.ricDiff |
| Lemma518 | [Analysis.Matrix.HilbertSchmidtEstimate](../LeanGeometry/Analysis/Matrix/HilbertSchmidtEstimate.lean) | 1 | 5.18 |
| LengthComparison | [Geometry.Metric.LengthComparison](../LeanGeometry/Geometry/Metric/LengthComparison.lean) | 3 | 5.23, U5.ghApplication, U5.ghLower |
| LeviTransform | [Geometry.Complex.LeviTransform](../LeanGeometry/Geometry/Complex/LeviTransform.lean) | 41 | — |
| LocalMetric | [KahlerRicciFlow.LocalMetric](../LeanGeometry/KahlerRicciFlow/LocalMetric.lean) | 4 | 4.7, 4.8, U4.localBound |
| LogDetComparison | [Analysis.PDE.LogDetComparison](../LeanGeometry/Analysis/PDE/LogDetComparison.lean) | 4 | — |
| LogJacobian | [Geometry.Complex.LogJacobian](../LeanGeometry/Geometry/Complex/LogJacobian.lean) | 4 | — |
| LogTraceLaplacian | [KahlerRicciFlow.LogTraceLaplacian](../LeanGeometry/KahlerRicciFlow/LogTraceLaplacian.lean) | 5 | — |
| LongPotential | [KahlerRicciFlow.LongPotential](../LeanGeometry/KahlerRicciFlow/LongPotential.lean) | 4 | U5.ma |
| LoweredCurvature | [Geometry.Kahler.LoweredCurvature](../LeanGeometry/Geometry/Kahler/LoweredCurvature.lean) | 5 | U2.curvatureFormula |
| Maclaurin | [Analysis.SymmetricMean.Maclaurin](../LeanGeometry/Analysis/SymmetricMean/Maclaurin.lean) | 9 | U5.maclaurin, U5.wedgeEstimate |
| MaclaurinBounds | [Analysis.SymmetricMean.MaclaurinBounds](../LeanGeometry/Analysis/SymmetricMean/MaclaurinBounds.lean) | 7 | 5.18 |
| MaclaurinMatrix | [Analysis.Matrix.MaclaurinMatrix](../LeanGeometry/Analysis/Matrix/MaclaurinMatrix.lean) | 5 | U5.maclaurin |
| MatrixApplication | [Analysis.Matrix.SpectralBounds](../LeanGeometry/Analysis/Matrix/SpectralBounds.lean) | 3 | 5.22, U3.eigen, U5.baseConvergence |
| MetricConjugate | [Geometry.Kahler.MetricConjugate](../LeanGeometry/Geometry/Kahler/MetricConjugate.lean) | 1 | — |
| MetricDensity | [Geometry.Kahler.MetricDensity](../LeanGeometry/Geometry/Kahler/MetricDensity.lean) | 23 | — |
| MetricEquivalence | [KahlerRicciFlow.MetricEquivalence](../LeanGeometry/KahlerRicciFlow/MetricEquivalence.lean) | 3 | 3.10 |
| MetricGradient | [Geometry.Kahler.MetricGradient](../LeanGeometry/Geometry/Kahler/MetricGradient.lean) | 38 | U2.gradient |
| MetricLogDerivative | [Geometry.Kahler.MetricLogDerivative](../LeanGeometry/Geometry/Kahler/MetricLogDerivative.lean) | 7 | U2.ricFormula |
| MetricOrder | [Geometry.Kahler.MetricOrder](../LeanGeometry/Geometry/Kahler/MetricOrder.lean) | 2 | 3.10 |
| MetricTrace | [Geometry.Kahler.MetricTrace](../LeanGeometry/Geometry/Kahler/MetricTrace.lean) | 40 | U2.laplacian, U2.maximum, U2.trace |
| MetricTraceDet | [Geometry.Kahler.MetricTraceDet](../LeanGeometry/Geometry/Kahler/MetricTraceDet.lean) | 3 | U5.traceDet |
| MetricTracePositive | [Geometry.Kahler.MetricTracePositive](../LeanGeometry/Geometry/Kahler/MetricTracePositive.lean) | 5 | U3.evolution, U3.traceTime |
| MongeAmpere | [KahlerRicciFlow.MongeAmpere](../LeanGeometry/KahlerRicciFlow/MongeAmpere.lean) | 5 | 3.3, U4.ma |
| Nef | [Geometry.Kahler.Nef](../LeanGeometry/Geometry/Kahler/Nef.lean) | 5 | 2.2, 2.3, U2.nef, U2.open |
| NegativeEinstein | [Geometry.Kahler.NegativeEinstein](../LeanGeometry/Geometry/Kahler/NegativeEinstein.lean) | 1 | 5.2, U5.keUnique |
| Normalization | [KahlerRicciFlow.Normalization](../LeanGeometry/KahlerRicciFlow/Normalization.lean) | 19 | U5.normalized, U5.rescale |
| NormalizedComparison | [KahlerRicciFlow.NormalizedComparison](../LeanGeometry/KahlerRicciFlow/NormalizedComparison.lean) | 1 | U5.independence |
| NormalizedConvergence | [Analysis.ExponentialCorrection](../LeanGeometry/Analysis/ExponentialCorrection.lean) | 4 | U5.localKE |
| NormalizedFlow | [KahlerRicciFlow.NormalizedFlow](../LeanGeometry/KahlerRicciFlow/NormalizedFlow.lean) | 6 | 5.2, 5.3, U5.class, U5.rescale, U6.scaling |
| NormalizedIndependence | [KahlerRicciFlow.NormalizedIndependence](../LeanGeometry/KahlerRicciFlow/NormalizedIndependence.lean) | 1 | 5.3, U5.independence |
| NormalizedLimit | [KahlerRicciFlow.NormalizedLimit](../LeanGeometry/KahlerRicciFlow/NormalizedLimit.lean) | 1 | 5.3, U5.localKE |
| NormalizedLower | [KahlerRicciFlow.NormalizedLower](../LeanGeometry/KahlerRicciFlow/NormalizedLower.lean) | 4 | U5.logLower |
| NormalizedMaximum | [KahlerRicciFlow.NormalizedMaximum](../LeanGeometry/KahlerRicciFlow/NormalizedMaximum.lean) | 2 | U5.weightedTrace |
| NormalizedMetric | [KahlerRicciFlow.NormalizedMetric](../LeanGeometry/KahlerRicciFlow/NormalizedMetric.lean) | 3 | 5.3, U5.localEstimates |
| NormalizedMix | [KahlerRicciFlow.NormalizedMix](../LeanGeometry/KahlerRicciFlow/NormalizedMix.lean) | 1 | U5.independence |
| NormalizedOrder | [KahlerRicciFlow.NormalizedOrder](../LeanGeometry/KahlerRicciFlow/NormalizedOrder.lean) | 3 | U5.independence, U5.ma |
| NormalizedPotential | [KahlerRicciFlow.NormalizedPotential](../LeanGeometry/KahlerRicciFlow/NormalizedPotential.lean) | 1 | 5.3, U5.ma |
| NormalizedRegular | [KahlerRicciFlow.NormalizedRegular](../LeanGeometry/KahlerRicciFlow/NormalizedRegular.lean) | 2 | 5.3, U5.independence, U5.weightedTrace |
| NormalizedReverse | [KahlerRicciFlow.NormalizedReverse](../LeanGeometry/KahlerRicciFlow/NormalizedReverse.lean) | 3 | U5.weightedTrace |
| NormalizedSpeed | [KahlerRicciFlow.NormalizedSpeed](../LeanGeometry/KahlerRicciFlow/NormalizedSpeed.lean) | 1 | U5.dotUpper |
| NormalizedTrace | [KahlerRicciFlow.NormalizedTrace](../LeanGeometry/KahlerRicciFlow/NormalizedTrace.lean) | 2 | U5.weightedTrace |
| NormalizedUpper | [KahlerRicciFlow.NormalizedUpper](../LeanGeometry/KahlerRicciFlow/NormalizedUpper.lean) | 2 | U5.phiUpper |
| ParabolicComparison | [Analysis.PDE.ParabolicComparison](../LeanGeometry/Analysis/PDE/ParabolicComparison.lean) | 4 | — |
| ParabolicSymbol | [KahlerRicciFlow.ParabolicSymbol](../LeanGeometry/KahlerRicciFlow/ParabolicSymbol.lean) | 6 | U3.linear |
| ParameterIntegral | [Geometry.Complex.ParameterIntegral](../LeanGeometry/Geometry/Complex/ParameterIntegral.lean) | 49 | 3.3 |
| Pluriharmonic | [Geometry.Kahler.Pluriharmonic](../LeanGeometry/Geometry/Kahler/Pluriharmonic.lean) | 11 | 2.1 |
| PolynomialIntegral | [Analysis.Polynomial.PolynomialIntegral](../LeanGeometry/Analysis/Polynomial/PolynomialIntegral.lean) | 2 | U6.volume |
| PositiveForms | [Geometry.Kahler.PositiveForms](../LeanGeometry/Geometry/Kahler/PositiveForms.lean) | 20 | U2.convex, U2.metric |
| PositiveOpen | [Analysis.ChartwisePositivity](../LeanGeometry/Analysis/ChartwisePositivity.lean) | 1 | — |
| PositivePolynomial | [Analysis.Polynomial.PositivePolynomial](../LeanGeometry/Analysis/Polynomial/PositivePolynomial.lean) | 2 | 6.3 |
| PotentialBound | [KahlerRicciFlow.PotentialBound](../LeanGeometry/KahlerRicciFlow/PotentialBound.lean) | 4 | 3.7 |
| PotentialComparison | [KahlerRicciFlow.PotentialComparison](../LeanGeometry/KahlerRicciFlow/PotentialComparison.lean) | 1 | U3.max |
| PrimitiveForms | [Geometry.Kahler.PrimitiveForms](../LeanGeometry/Geometry/Kahler/PrimitiveForms.lean) | 8 | — |
| RealGradient | [Geometry.Kahler.RealGradient](../LeanGeometry/Geometry/Kahler/RealGradient.lean) | 3 | — |
| RealGram | [Geometry.Kahler.RealGram](../LeanGeometry/Geometry/Kahler/RealGram.lean) | 7 | — |
| RealMetric | [Geometry.Kahler.RealMetric](../LeanGeometry/Geometry/Kahler/RealMetric.lean) | 73 | — |
| RealModel | [Geometry.Complex.RealModel](../LeanGeometry/Geometry/Complex/RealModel.lean) | 8 | — |
| RealModel | [Bridges.Kahler.RealModel](../LeanGeometry/Bridges/Kahler/RealModel.lean) | 9 | — |
| RelativeDet | [Geometry.Kahler.RelativeDet](../LeanGeometry/Geometry/Kahler/RelativeDet.lean) | 10 | U6.volume |
| RescaledLimit | [KahlerRicciFlow.RescaledLimit](../LeanGeometry/KahlerRicciFlow/RescaledLimit.lean) | 9 | 5.2, 5.3, U5.rescale |
| RicciContraction | [Geometry.Kahler.RicciContraction](../LeanGeometry/Geometry/Kahler/RicciContraction.lean) | 14 | U2.curvature, U2.ricFormula, U2.ricci, U2.scalar |
| RicciNormalization | [Analysis.Convex.RayNormalization](../LeanGeometry/Analysis/Convex/RayNormalization.lean) | 5 | 4.3, U4.background, U4.noncollapsed |
| RicciScale | [Geometry.Kahler.RicciScale](../LeanGeometry/Geometry/Kahler/RicciScale.lean) | 2 | U5.rescale |
| ScalarApplication | [KahlerRicciFlow.ScalarApplication](../LeanGeometry/KahlerRicciFlow/ScalarApplication.lean) | 5 | 4.14, 4.6, U4.ma |
| ScalarBlowup | [KahlerRicciFlow.ScalarBlowup](../LeanGeometry/KahlerRicciFlow/ScalarBlowup.lean) | 4 | 4.8 |
| ScalarEvolution | [KahlerRicciFlow.ScalarEvolution](../LeanGeometry/KahlerRicciFlow/ScalarEvolution.lean) | 10 | 4.6, U3.scalar |
| ScalarLogFlow | [KahlerRicciFlow.ScalarLogFlow](../LeanGeometry/KahlerRicciFlow/ScalarLogFlow.lean) | 6 | 3.5, U3.operator |
| ShiftJets | [KahlerRicciFlow.ShiftJets](../LeanGeometry/KahlerRicciFlow/ShiftJets.lean) | 13 | U3.holder, U3.shift |
| SingularApplication | [KahlerRicciFlow.SingularApplication](../LeanGeometry/KahlerRicciFlow/SingularApplication.lean) | 3 | 4.10, 4.11, 4.15 |
| SingularComparison | [KahlerRicciFlow.SingularComparison](../LeanGeometry/KahlerRicciFlow/SingularComparison.lean) | 1 | 4.10 |
| SingularMaximum | [Analysis.PDE.SingularMaximum](../LeanGeometry/Analysis/PDE/SingularMaximum.lean) | 13 | 4.10 |
| SingularMetric | [KahlerRicciFlow.SingularMetric](../LeanGeometry/KahlerRicciFlow/SingularMetric.lean) | 1 | 4.3 |
| SingularNormalization | [Analysis.PDE.SingularNormalization](../LeanGeometry/Analysis/PDE/SingularNormalization.lean) | 8 | U4.barrier |
| SingularPotential | [KahlerRicciFlow.SingularPotential](../LeanGeometry/KahlerRicciFlow/SingularPotential.lean) | 1 | 4.15 |
| SingularSpeed | [KahlerRicciFlow.SingularSpeed](../LeanGeometry/KahlerRicciFlow/SingularSpeed.lean) | 2 | 4.10 |
| SingularTrace | [KahlerRicciFlow.SingularTrace](../LeanGeometry/KahlerRicciFlow/SingularTrace.lean) | 1 | 4.11 |
| SingularitySet | [KahlerRicciFlow.SingularitySet](../LeanGeometry/KahlerRicciFlow/SingularitySet.lean) | 10 | 4.7, 4.8, U4.sigma |
| SingularityTypes | [KahlerRicciFlow.SingularityTypes](../LeanGeometry/KahlerRicciFlow/SingularityTypes.lean) | 12 | U6.finiteTypes, U6.infiniteTypes, U6.scaling |
| SmoothFamily | [Geometry.Kahler.SmoothMetricFamily](../LeanGeometry/Geometry/Kahler/SmoothMetricFamily.lean) | 15 | — |
| SpectralEstimate | [Analysis.SpectralEstimate](../LeanGeometry/Analysis/SpectralEstimate.lean) | 1 | — |
| SpeedBarrier | [KahlerRicciFlow.SpeedBarrier](../LeanGeometry/KahlerRicciFlow/SpeedBarrier.lean) | 2 | — |
| SpeedVolume | [KahlerRicciFlow.SpeedVolume](../LeanGeometry/KahlerRicciFlow/SpeedVolume.lean) | 3 | 4.10 |
| Symmetric | [Analysis.SymmetricMean.Elementary](../LeanGeometry/Analysis/SymmetricMean/Elementary.lean) | 12 | U5.spectral, U5.symm |
| TerminalJets | [KahlerRicciFlow.TerminalJets](../LeanGeometry/KahlerRicciFlow/TerminalJets.lean) | 3 | U3.limit |
| TerminalMetric | [KahlerRicciFlow.TerminalMetric](../LeanGeometry/KahlerRicciFlow/TerminalMetric.lean) | 4 | 3.1, U3.limit |
| TerminalPotential | [KahlerRicciFlow.TerminalPotential](../LeanGeometry/KahlerRicciFlow/TerminalPotential.lean) | 3 | 4.3, U3.limit |
| TimePrimitive | [KahlerRicciFlow.TimePrimitive](../LeanGeometry/KahlerRicciFlow/TimePrimitive.lean) | 7 | 3.3 |
| TorusWinding | [Geometry.Metric.TorusWinding](../LeanGeometry/Geometry/Metric/TorusWinding.lean) | 6 | — |
| TraceBarrier | [KahlerRicciFlow.TraceBarrier](../LeanGeometry/KahlerRicciFlow/TraceBarrier.lean) | 10 | 3.9 |
| TraceContraction | [Geometry.Kahler.TraceContraction](../LeanGeometry/Geometry/Kahler/TraceContraction.lean) | 5 | U3.traceEvolution |
| TraceDerivatives | [Geometry.Kahler.TraceDerivatives](../LeanGeometry/Geometry/Kahler/TraceDerivatives.lean) | 8 | U3.traceEvolution |
| TraceDet | [Analysis.Matrix.TraceDet](../LeanGeometry/Analysis/Matrix/TraceDet.lean) | 4 | U5.traceDet, U5.traceScalar |
| TraceDivergence | [Geometry.Kahler.TraceDivergence](../LeanGeometry/Geometry/Kahler/TraceDivergence.lean) | 5 | — |
| TraceEstimate | [KahlerRicciFlow.TraceEstimate](../LeanGeometry/KahlerRicciFlow/TraceEstimate.lean) | 3 | 3.10, 3.6, 3.9, U3.limit |
| TraceEvolution | [KahlerRicciFlow.TraceEvolution](../LeanGeometry/KahlerRicciFlow/TraceEvolution.lean) | 4 | 3.9, U3.logTrace, U3.traceEvolution |
| TraceIdentity | [KahlerRicciFlow.TraceIdentity](../LeanGeometry/KahlerRicciFlow/TraceIdentity.lean) | 1 | U3.logTrace |
| TraceRigidity | [Geometry.Kahler.TraceRigidity](../LeanGeometry/Geometry/Kahler/TraceRigidity.lean) | 5 | — |
| TraceSpatial | [KahlerRicciFlow.TraceSpatial](../LeanGeometry/KahlerRicciFlow/TraceSpatial.lean) | 6 | U3.logTrace, U3.traceEvolution |
| TraceSquare | [Analysis.Matrix.TraceSquare](../LeanGeometry/Analysis/Matrix/TraceSquare.lean) | 7 | U3.logTrace |
| TraceTime | [KahlerRicciFlow.TraceTime](../LeanGeometry/KahlerRicciFlow/TraceTime.lean) | 3 | U3.logTrace, U3.traceEvolution |
| UniformComparison | [KahlerRicciFlow.UniformComparison](../LeanGeometry/KahlerRicciFlow/UniformComparison.lean) | 1 | U5.dotUpper |
| UniformEstimates | [KahlerRicciFlow.UniformEstimates](../LeanGeometry/KahlerRicciFlow/UniformEstimates.lean) | 2 | 3.6, 3.7, 3.8, U3.timeBounds |
| VerticalBlock | [Analysis.Matrix.VerticalBlock](../LeanGeometry/Analysis/Matrix/VerticalBlock.lean) | 6 | 5.17, U5.verticalTrace |
| VerticalFamily | [Analysis.Matrix.VerticalFamily](../LeanGeometry/Analysis/Matrix/VerticalFamily.lean) | 2 | 5.17, U5.verticalTrace |
| Volume | [Geometry.Kahler.Volume](../LeanGeometry/Geometry/Kahler/Volume.lean) | 39 | U2.ricDiff, U3.volume |
| VolumeFrame | [Geometry.Complex.VolumeFrame](../LeanGeometry/Geometry/Complex/VolumeFrame.lean) | 56 | U2.volumeRic |
| VolumeGrowth | [Analysis.Polynomial.VolumeGrowth](../LeanGeometry/Analysis/Polynomial/VolumeGrowth.lean) | 8 | 6.3, 6.4, U6.abundantGrowth, U6.firstMixed |
| VolumeRicci | [Geometry.Kahler.VolumeRicci](../LeanGeometry/Geometry/Kahler/VolumeRicci.lean) | 19 | U2.volumeClass, U2.volumeRic, U3.volume |
| VolumeWedge | [Geometry.Complex.VolumeWedge](../LeanGeometry/Geometry/Complex/VolumeWedge.lean) | 8 | U2.wedgeTrace |
| WedgeEstimate | [Analysis.SymmetricMean.WedgeEstimate](../LeanGeometry/Analysis/SymmetricMean/WedgeEstimate.lean) | 3 | 5.13 |
| WedgeSpectrum | [Analysis.SymmetricMean.WedgeSpectrum](../LeanGeometry/Analysis/SymmetricMean/WedgeSpectrum.lean) | 5 | 5.13, U5.wedgeEstimate |
| WeightedBarrier | [KahlerRicciFlow.WeightedBarrier](../LeanGeometry/KahlerRicciFlow/WeightedBarrier.lean) | 4 | 4.15, U4.weighted |
| Wirtinger | [Geometry.Complex.Wirtinger](../LeanGeometry/Geometry/Complex/Wirtinger.lean) | 20 | U2.laplacian |

## QinBridge imports

For the entire former `KawaQin` entry use

```lean
import LeanGeometry.KahlerRicciFlow.PotentialAndVolume
```

For a narrower import, find the suffix after `KawaQin.` below. The old
name links to an example in the integration tests. The two tables give
the main destination and the declarations that moved separately. Prefix
each import with `LeanGeometry.`. The [checklist IDs](../papers/Tosatti-KAWA/docs/progress.tsv)
refer only to direct links for the indicated declarations. A dash means
the index lists none. See also the [standalone client](../test/independent/KahlerIntegration.lean)
and the [declaration](../test/LeanGeometryTests/Kahler/Integration/Checks/Inspect.lean)
and [dependency](../test/LeanGeometryTests/Kahler/Integration/Checks/Edges.lean) checks.

| Old entry · test | Main import | Direct IDs |
| --- | --- | --- |
| [KawaQin](../test/LeanGeometryTests/Kahler/Integration/Public.lean) | [KahlerRicciFlow.PotentialAndVolume](../LeanGeometry/KahlerRicciFlow/PotentialAndVolume.lean) | — |
| [Big](../test/LeanGeometryTests/Kahler/Integration/Checks/Big.lean) | [Geometry.Kahler.NefAndBig](../LeanGeometry/Geometry/Kahler/NefAndBig.lean) | U2.big |
| [CalabiYau](../test/LeanGeometryTests/Kahler/Integration/Checks/CalabiYau.lean) | [KahlerRicciFlow.CalabiYau](../LeanGeometry/KahlerRicciFlow/CalabiYau.lean) | 6.4 |
| [CanonicalGrowth](../test/LeanGeometryTests/Kahler/Integration/Checks/CanonicalGrowth.lean) | [KahlerRicciFlow.CanonicalGrowth](../LeanGeometry/KahlerRicciFlow/CanonicalGrowth.lean) | 6.3, U6.abundantGrowth |
| [Coefficient](../test/LeanGeometryTests/Kahler/Integration/Checks/Coefficient.lean) | [Analysis.Polynomial.IntegralCoefficient](../LeanGeometry/Analysis/Polynomial/IntegralCoefficient.lean) | — |
| [ComponentTrace](../test/LeanGeometryTests/Kahler/Integration/Checks/ComponentTrace.lean) | [Geometry.Kahler.ComponentTrace](../LeanGeometry/Geometry/Kahler/ComponentTrace.lean) | 6.4 |
| [Disconnected](../test/LeanGeometryTests/Kahler/Integration/Checks/Disconnected.lean) | [Geometry.Kahler.Disconnected](../LeanGeometry/Geometry/Kahler/Disconnected.lean) | 2.1 |
| [Divergence](../test/LeanGeometryTests/Kahler/Integration/Checks/Divergence.lean) | [Geometry.Riemannian.Divergence](../LeanGeometry/Geometry/Riemannian/Divergence.lean) | — |
| [DualField](../test/LeanGeometryTests/Kahler/Integration/Checks/DualField.lean) | [Bridges.Kahler.DualField](../LeanGeometry/Bridges/Kahler/DualField.lean) | — |
| [FlowCompactness](../test/LeanGeometryTests/Kahler/Integration/Checks/FlowCompactness.lean) | [KahlerRicciFlow.FlowCompactness](../LeanGeometry/KahlerRicciFlow/FlowCompactness.lean) | 5.2 |
| [FlowVolume](../test/LeanGeometryTests/Kahler/Integration/Checks/FlowVolume.lean) | [KahlerRicciFlow.FlowVolume](../LeanGeometry/KahlerRicciFlow/FlowVolume.lean) | 6.4, U6.firstMixed, U6.volume |
| [GeneralMass](../test/LeanGeometryTests/Kahler/Integration/Checks/GeneralMass.lean) | [KahlerRicciFlow.GeneralMass](../LeanGeometry/KahlerRicciFlow/GeneralMass.lean) | U5.limitMass |
| [Gradient](../test/LeanGeometryTests/Kahler/Integration/Checks/Gradient.lean) | [Bridges.Kahler.Gradient](../LeanGeometry/Bridges/Kahler/Gradient.lean) | 2.1 |
| [Growth](../test/LeanGeometryTests/Kahler/Integration/Checks/Growth.lean) | [KahlerRicciFlow.IntersectionGrowth](../LeanGeometry/KahlerRicciFlow/IntersectionGrowth.lean) | 6.3, U6.primitive |
| [Intersections](../test/LeanGeometryTests/Kahler/Integration/Checks/Intersections.lean) | [Geometry.Kahler.Intersections](../LeanGeometry/Geometry/Kahler/Intersections.lean) | U6.primitive |
| [Midpoint](../test/LeanGeometryTests/Kahler/Integration/Checks/Midpoint.lean) | [KahlerRicciFlow.Midpoint](../LeanGeometry/KahlerRicciFlow/Midpoint.lean) | 5.2 |
| [Mixed](../test/LeanGeometryTests/Kahler/Integration/Checks/Mixed.lean) | [Geometry.Kahler.FirstMixedIntegral](../LeanGeometry/Geometry/Kahler/FirstMixedIntegral.lean) | U6.firstMixed |
| [Monotonicity](../test/LeanGeometryTests/Kahler/Integration/Checks/Monotonicity.lean) | [Geometry.Kahler.VolumeMonotonicity](../LeanGeometry/Geometry/Kahler/VolumeMonotonicity.lean) | U6.abundanceIff, U6.volume |
| [NefRigidity](../test/LeanGeometryTests/Kahler/Integration/Checks/NefRigidity.lean) | [Geometry.Kahler.NefRigidity](../LeanGeometry/Geometry/Kahler/NefRigidity.lean) | U6.primitive |
| [NefTrace](../test/LeanGeometryTests/Kahler/Integration/Checks/NefTrace.lean) | [Geometry.Kahler.NefTrace](../LeanGeometry/Geometry/Kahler/NefTrace.lean) | U6.primitive |
| [NegativeBarrier](../test/LeanGeometryTests/Kahler/Integration/Checks/NegativeBarrier.lean) | [KahlerRicciFlow.NegativeBarrier](../LeanGeometry/KahlerRicciFlow/NegativeBarrier.lean) | U5.barrier |
| [NegativeMass](../test/LeanGeometryTests/Kahler/Integration/Checks/NegativeMass.lean) | [KahlerRicciFlow.NegativeMass](../LeanGeometry/KahlerRicciFlow/NegativeMass.lean) | 5.2, U5.limitMass |
| [Noncollapse](../test/LeanGeometryTests/Kahler/Integration/Checks/Noncollapse.lean) | [KahlerRicciFlow.Noncollapse](../LeanGeometry/KahlerRicciFlow/Noncollapse.lean) | U4.collapsed, U4.noncollapsed |
| [NumericalDimension](../test/LeanGeometryTests/Kahler/Integration/Checks/NumericalDimension.lean) | [Geometry.Kahler.NumericalDimension](../LeanGeometry/Geometry/Kahler/NumericalDimension.lean) | U6.abundanceIff, U6.abundantGrowth, U6.volume |
| [Potential](../test/LeanGeometryTests/Kahler/Integration/Checks/PoissonPublic.lean) | [Geometry.Kahler.Potential](../LeanGeometry/Geometry/Kahler/Potential.lean) | 2.1, U2.finite |
| [Scalar](../test/LeanGeometryTests/Kahler/Integration/Checks/Scalar.lean) | [Bridges.Kahler.Poisson](../LeanGeometry/Bridges/Kahler/Poisson.lean) | 2.1 |
| [Stokes](../test/LeanGeometryTests/Kahler/Integration/Checks/Stokes.lean) | [Geometry.Kahler.Stokes](../LeanGeometry/Geometry/Kahler/Stokes.lean) | 2.1 |
| [TensorLimit](../test/LeanGeometryTests/Kahler/Integration/Checks/TensorLimit.lean) | [KahlerRicciFlow.TensorLimit](../LeanGeometry/KahlerRicciFlow/TensorLimit.lean) | 5.2 |
| [TimeSlab](../test/LeanGeometryTests/Kahler/Integration/Checks/TimeSlab.lean) | [KahlerRicciFlow.TimeSlab](../LeanGeometry/KahlerRicciFlow/TimeSlab.lean) | 3.11, 5.2 |
| [TopPower](../test/LeanGeometryTests/Kahler/Integration/Checks/TopPower.lean) | [Geometry.Kahler.TopPower](../LeanGeometry/Geometry/Kahler/TopPower.lean) | U2.stokes, U6.firstMixed, U6.volume |
| [VolumeNormalization](../test/LeanGeometryTests/Kahler/Integration/Checks/VolumeNormalization.lean) | [Bridges.Kahler.VolumeNormalization](../LeanGeometry/Bridges/Kahler/VolumeNormalization.lean) | 6.4 |
| [VolumeRatio](../test/LeanGeometryTests/Kahler/Integration/Checks/VolumeRatio.lean) | [Bridges.Kahler.VolumeRatio](../LeanGeometry/Bridges/Kahler/VolumeRatio.lean) | U2.volumeRic |
| [VolumeRigidity](../test/LeanGeometryTests/Kahler/Integration/Checks/FlowVolume.lean) | [Geometry.Kahler.VolumeRigidity](../LeanGeometry/Geometry/Kahler/VolumeRigidity.lean) | 6.4, U2.volume |
| [WedgeExpansion](../test/LeanGeometryTests/Kahler/Integration/Checks/WedgeExpansion.lean) | [Geometry.Complex.WedgeExpansion](../LeanGeometry/Geometry/Complex/WedgeExpansion.lean) | — |
| [WedgeSymmetry](../test/LeanGeometryTests/Kahler/Integration/Checks/WedgeSymmetry.lean) | [Geometry.Complex.WedgeSymmetry](../LeanGeometry/Geometry/Complex/WedgeSymmetry.lean) | — |

### Split declarations

Names below omit the initial `KAWA.`. Use these imports directly.
For example, `Geometry.Kahler.NumericalDimension` treats nef classes, while
`KahlerRicciFlow.NumericalGrowth` relates the exponent to a given flow.

| Old suffix | Result | Import | Direct IDs |
| --- | --- | --- | --- |
| Big | `IsKahlerRicciFlow.noncollapsed_iff_nefAndBig` | [KahlerRicciFlow.NoncollapseCriterion](../LeanGeometry/KahlerRicciFlow/NoncollapseCriterion.lean) | U4.noncollapsed |
| CalabiYau | `class_zero_of_bounded_kahler_ray` | [Geometry.Kahler.BoundedRay](../LeanGeometry/Geometry/Kahler/BoundedRay.lean) | 6.4 |
| CanonicalGrowth | `VolumeGrowth.le_of_power_bounds` | [Analysis.Polynomial.PowerBounds](../LeanGeometry/Analysis/Polynomial/PowerBounds.lean) | — |
| FlowCompactness | `SmoothLimitOn.local_bounds` | [KahlerRicciFlow.SmoothLimitBounds](../LeanGeometry/KahlerRicciFlow/SmoothLimitBounds.lean) | — |
| GeneralMass | `positiveVolumeMeasure_poles_null` | [Geometry.Kahler.PositiveVolumeMeasure](../LeanGeometry/Geometry/Kahler/PositiveVolumeMeasure.lean) | U5.limitMass |
| Growth | `coeff_topPower_polynomial`, `mixedPowerIntegral_eq_of_class_eq` | [Geometry.Kahler.MixedPolynomial](../LeanGeometry/Geometry/Kahler/MixedPolynomial.lean) | U6.volume |
| Mixed | `IsKahlerRicciFlowOn.firstMixed_zero_of_bounded_volume` | [KahlerRicciFlow.FirstMixedVanishing](../LeanGeometry/KahlerRicciFlow/FirstMixedVanishing.lean) | U6.firstMixed |
| NegativeMass | `integral_positiveVolumeMeasure_exp_pos_iff` | [Geometry.Kahler.PositiveVolumeMeasure](../LeanGeometry/Geometry/Kahler/PositiveVolumeMeasure.lean) | — |
| NumericalDimension | `IsKahlerRicciFlowOn.large_time_growth_iff_numericalDimension`, `IsKahlerRicciFlowOn.same_volume_exponents`, `IsKahlerRicciFlowOn.volume_growth_iff_numericalDimension` | [KahlerRicciFlow.NumericalGrowth](../LeanGeometry/KahlerRicciFlow/NumericalGrowth.lean) | 6.3, U6.abundanceIff |
| Scalar | `exact_zero_dimensional` | [Geometry.Kahler.Stokes](../LeanGeometry/Geometry/Kahler/Stokes.lean) | 2.1 |
| Stokes | `kahler_divergence_eq_trace`, `realMetric_chartGram`, `realMetric_log_density` | [Bridges.Kahler.Divergence](../LeanGeometry/Bridges/Kahler/Divergence.lean) | — |
| TensorLimit | `integral_mul_complexLaplacian_comm` | [Geometry.Kahler.GreenIdentity](../LeanGeometry/Geometry/Kahler/GreenIdentity.lean) | — |
| TimeSlab | `chartNorm_le_of_metric_upper` | [Geometry.Kahler.ChartNorm](../LeanGeometry/Geometry/Kahler/ChartNorm.lean) | 3.11 |
| TopPower | `integral_kahlerVolume_one`, `topPowerIntegral_eq_volume` | [Bridges.Kahler.TopPower](../LeanGeometry/Bridges/Kahler/TopPower.lean) | U2.volume |

### Restoring an older public import

To recover the KAWA public declarations previously accessible
through one entry, use its main import **plus all additions in its row**.
Entries omitted below need only their main import. These combinations
can expose extra names. Retest clients that rely on inference.

| Old suffix | Additional imports below `LeanGeometry` |
| --- | --- |
| Big | [Bridges.Kahler.RealModel](../LeanGeometry/Bridges/Kahler/RealModel.lean), [KahlerRicciFlow.FlowJets](../LeanGeometry/KahlerRicciFlow/FlowJets.lean), [KahlerRicciFlow.NoncollapseCriterion](../LeanGeometry/KahlerRicciFlow/NoncollapseCriterion.lean) |
| CalabiYau, CanonicalGrowth, Growth | [KahlerRicciFlow.FlowJets](../LeanGeometry/KahlerRicciFlow/FlowJets.lean) |
| DualField, Stokes, VolumeRatio | [Bridges.Kahler.RealModel](../LeanGeometry/Bridges/Kahler/RealModel.lean) |
| FlowVolume, Noncollapse, VolumeNormalization, VolumeRigidity | [Bridges.Kahler.RealModel](../LeanGeometry/Bridges/Kahler/RealModel.lean), [KahlerRicciFlow.FlowJets](../LeanGeometry/KahlerRicciFlow/FlowJets.lean) |
| Intersections, Mixed, Monotonicity, NefRigidity, NefTrace | [Bridges.Kahler.RealModel](../LeanGeometry/Bridges/Kahler/RealModel.lean), [KahlerRicciFlow.FirstMixedVanishing](../LeanGeometry/KahlerRicciFlow/FirstMixedVanishing.lean), [KahlerRicciFlow.FlowJets](../LeanGeometry/KahlerRicciFlow/FlowJets.lean) |
| Midpoint, TimeSlab | [Geometry.Kahler.ChartNorm](../LeanGeometry/Geometry/Kahler/ChartNorm.lean) |
| NumericalDimension | [KahlerRicciFlow.FlowJets](../LeanGeometry/KahlerRicciFlow/FlowJets.lean), [KahlerRicciFlow.NumericalGrowth](../LeanGeometry/KahlerRicciFlow/NumericalGrowth.lean) |
| TopPower | [Bridges.Kahler.RealModel](../LeanGeometry/Bridges/Kahler/RealModel.lean), [Bridges.Kahler.TopPower](../LeanGeometry/Bridges/Kahler/TopPower.lean), [KahlerRicciFlow.FlowJets](../LeanGeometry/KahlerRicciFlow/FlowJets.lean) |

A file without `module` may also have picked up FlowJets through a
private import of TraceRigidity. If needed, add
`LeanGeometry.KahlerRicciFlow.FlowJets` for ComponentTrace, Gradient,
Potential, Scalar, Stokes or VolumeRatio.
