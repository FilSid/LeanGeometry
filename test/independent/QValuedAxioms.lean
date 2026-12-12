import LeanGeometry.GMT.QValued
import Lean

/-! Run from the root with `lake env lean test/independent/QValuedAxioms.lean`.
Print the principal results for Theorem 0.8, then audit every constant in
the imported Q-valued modules, including private auxiliary declarations. -/

#print axioms LeanGeometry.QValued.IsDLSLipschitzDomain.scalarTraceExists
#print axioms LeanGeometry.QValued.IsDLSLipschitzDomain.scalarTraceKernel
#print axioms LeanGeometry.QValued.dlsScalarTrace_unique
#print axioms LeanGeometry.QValued.dls_sobolev_trace_iff_probes
#print axioms LeanGeometry.QValued.IsDLSLipschitzDomain.rellich
#print axioms LeanGeometry.QValued.IsDLSLipschitzDomain.trace_compactness
#print axioms LeanGeometry.QValued.dls_theorem_0_8
#print axioms LeanGeometry.QValued.dls_dirichlet_of_trace

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut total : Nat := 0
  let mut priv : Nat := 0
  let mut modules : Nat := 0
  let mut axioms : NameSet := {}
  for name in env.header.moduleNames, data in env.header.moduleData do
    unless (`LeanGeometry.GMT.QValued).isPrefixOf name do continue
    modules := modules + 1
    for decl in data.constNames do
      for ax in ← Lean.collectAxioms decl do
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected axiom in {decl}: {ax}"
        axioms := axioms.insert ax
      total := total + 1
      if isPrivateName decl then priv := priv + 1
  if total == 0 then throwError "No Q-valued declarations found"
  logInfo m!"Checked {total} declarations ({priv} private) in {modules} modules. Axioms {axioms.toList}"
