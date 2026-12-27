module

import LeanGeometry.KahlerRicciFlow.PotentialAndVolume
import LeanGeometry.KahlerRicciFlow.CalabiYau
import LeanGeometryTests.Kahler.Integration.VolumeCriterion
import Mathlib.Util.AssertNoSorry

#check KAWA.IsKahlerRicciFlowOn.bounded_topPower_iff_deRham_firstChern_zero

example : KahlerIntegration.UniformVolumeCriterion :=
  @KAWA.IsKahlerRicciFlowOn.bounded_topPower_iff_deRham_firstChern_zero

open KAWA MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff
attribute [local instance] KAWA.realEuclideanModel_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w a : ↥(closedForms n X)}
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (hw : IsKahler w) (ha : IsExactForm a) :
    (∫ x, metricTrace hw a x ∂(riemannianVolumeMeasure (I := realEuclideanModel n) (M := X) (realMetric hw))) = 0 :=
  integral_metricTrace_exact hw ha

example (hw : IsKahler w) (ha : IsExactForm a)
    (u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯) :
    complexLaplacian hw u = metricTrace hw a ↔ ddC n X u = a :=
  exact_poisson_iff_ddC hw ha u

example (hw : IsKahler w) (ha : IsExactForm a) (htr : metricTrace hw a = 0) :
    a = 0 :=
  exact_primitive_eq_zero hw ha htr

open Lean Elab Command

run_cmd do
  let env ← getEnv
  -- The aggregate directly reexports the split subjects. Transitive imports
  -- also contain the earlier lectures, which have their own audit.
  let entry := `LeanGeometry.KahlerRicciFlow.PotentialAndVolume
  let some idx := env.getModuleIdx? entry | throwError "Missing integration entry"
  let some data := env.header.moduleData[idx.toNat]? | throwError "Missing import data"
  let subjects := data.imports.filter (fun i ↦ i.isExported && (`LeanGeometry).isPrefixOf i.module)
    |>.map (·.module)
  unless subjects.contains `LeanGeometry.KahlerRicciFlow.CalabiYau do
    throwError "Missing Calabi–Yau criterion in the integration entry"
  let mut count := 0
  for modName in env.header.moduleNames, mod in env.header.moduleData do
    if modName == entry || subjects.contains modName then
      for name in mod.constNames do
        for a in ← liftCoreM (Lean.collectAxioms name) do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
            throwError "unapproved dependency {a} of {name}"
        do
          let id := mkIdent name
          elabCommand (← `(assert_no_sorry $id:ident))
          count := count + 1
  if count = 0 then throwError "no KAWA exports in environment"
