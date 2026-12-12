import LeanGeometry.GMT.QValued
import Lean

/-!
Check the proof dependencies of the intrinsic results in DLS Chapter 4.
The root import also exposes the extrinsic proofs, so an import check alone
cannot distinguish them. Traverse the kernel declarations, including private
lemmas, restricted to the Q-valued modules. Each root must exist. We also
require the proof of 4.9 to reach the finite-net argument, and check that
the same traversal detects the embedding used in 2.4.
-/

open Lean Elab Command

private def reachable (env : Environment) (localNames : NameSet) (root : Name) :
    CommandElabM NameSet := do
  unless localNames.contains root do throwError "Missing declaration {root}"
  let mut todo := #[root]
  let mut seen : NameSet := {}
  let mut i := 0
  while i < todo.size do
    let c := todo[i]!
    i := i + 1
    if seen.contains c then continue
    seen := seen.insert c
    let some info := env.checked.get.find? c | throwError "Unknown dependency {c}"
    for d in info.getUsedConstantsAsSet do
      if localNames.contains d && !seen.contains d then todo := todo.push d
  return seen

set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let mut localNames : NameSet := {}
  let mut extrinsic : NameSet := {}
  for name in env.header.moduleNames, data in env.header.moduleData do
    unless (`LeanGeometry.GMT.QValued).isPrefixOf name do continue
    let ext := [`LeanGeometry.GMT.QValued.DLSEmbedding, `LeanGeometry.GMT.QValued.DLSWhiteEmbedding,
      `LeanGeometry.GMT.QValued.DLSGlobalRetraction, `LeanGeometry.GMT.QValued.DLSSimplicialRetraction,
      `LeanGeometry.GMT.QValued.AlmgrenDirections].contains name
    for c in data.constNames do
      localNames := localNames.insert c
      if ext then extrinsic := extrinsic.insert c
  let control ← reachable env localNames `LeanGeometry.QValued.dls_theorem_2_4
  let emb := `LeanGeometry.QValued.almgren_bilipschitz_embedding
  unless control.contains emb && extrinsic.contains emb do
    throwError "Failed to detect the embedding used in Theorem 2.4"
  let roots := [`LeanGeometry.QValued.dls_proposition_4_1,
    `LeanGeometry.QValued.dls_proposition_4_2, `LeanGeometry.QValued.dls_proposition_4_3,
    `LeanGeometry.QValued.dls_proposition_4_4, `LeanGeometry.QValued.dls_proposition_4_5_iff,
    `LeanGeometry.QValued.dls_proposition_4_6, `LeanGeometry.QValued.dls_proposition_4_8_corrected,
    `LeanGeometry.QValued.dls_proposition_4_9, `LeanGeometry.QValued.dls_separable_banach_embedding,
    `LeanGeometry.QValued.dls_lemma_4_11, `LeanGeometry.QValued.dls_lemma_4_12_all,
    `LeanGeometry.QValued.dls_lemma_4_12_pointwise, `LeanGeometry.QValued.dls_proposition_E_1,
    `LeanGeometry.QValued.dls_lemma_E_2]
  for root in roots do
    let deps ← reachable env localNames root
    for c in deps do
      if extrinsic.contains c then throwError "{root} uses {c}"
    if root == `LeanGeometry.QValued.dls_proposition_4_9 then
      unless deps.contains `LeanGeometry.QValued.dls_intrinsic_poincare_of_probes do
        throwError "Proposition 4.9 did not use the distance-probe argument"
  logInfo m!"Checked {roots.length} intrinsic proof dependencies and the control in Theorem 2.4."
