# LeanGeometry formalization certificate

**READY FOR FORMAL ACCEPTANCE** at `0e54ddf7f9ff3d4f597a0c61edd40f318bef12c2` for the following main-library claim only.

## Independent fidelity review

    Claim       For any natural m including zero, Borel N ⊆ M in a finite-dimensional real inner product space, x and a fixed m-plane P, assume normalized m-dimensional Hausdorff area of M is finite on some neighborhood of x, N has unit tangent P at x and the area of (M ∖ N) ∩ Bᵣ(x) is o(rᵐ) in open balls as r ↓ 0. Then M has unit tangent P at x. No membership premise or finiteness away from x is required.
    Source      Approved pointwise transfer specification in original/pilot/harness/Target.lean, SHA-256 4337d1c53bafd17075085d616ff13280723e3ff8c8a2013268f67be1783fcb90, and LeanGeometry f64c56c75e61dfc8f7d93c225814347c4bb7e6a3 roadmap/gmt-and-mcf.md lines 100–110. GMT-stack 6d830a85434f518f8bd2530f71eeeea850a550eb content/gmt-foundations/rectifiability.tex lines 24–35 supplies the unit tangent convention.
    Author      Hong-Rui (Codex lead, integrated proof)
    Reviewer    /root/transfer_review (independent Codex reviewer)
    Verdict     pass
    Comparison  The full expected type checked through the advertised import alone and separately through the root. The unchanged predicates require the same plane and all signed compactly supported continuous tests, with multiplicity one. The proof localizes to a finite ball of radius rR, proves integrability before subtracting the two localized integrals, and bounds the scaled difference by C times the omitted mass divided by rᵐ. Rescaling the positive-radius limit by C Rᵐ and adding the original limit works even for m = 0. In reviewer.lean I independently proved strict enlargement with a separated Borel set, tested the entire exterior of a ball against arbitrary signed tests, and added [1,∞) to {0} in dimension zero. Both source and registered tests passed strict Lean. The theorem uses only propext, Classical.choice and Quot.sound. See review.md, reviewer.log, reviewer-root.log and reviewer-sources.log. The chart application still needs piece tangents. The source's almost-everywhere existence and extension to general Hausdorff-measurable sets remain open.

## Passed checks

- `python3 scripts/check_dependency_lock.py`
- `python3 scripts/check_imports.py`
- `lake build --wfail`
- `lake test --wfail`
- `lake env lean -DwarningAsError=true --run test/independent/LibraryAxioms.lean`

Checked 23919 declarations (14960 private) in 1538 modules. Axioms [Quot.sound, Classical.choice, propext]

Public client with defining modules, `assert_no_sorry`, signatures and transitive axioms

```lean
module
public import LeanGeometry.GMT.Rectifiable.TangentTransfer
import Mathlib.Util.AssertNoSorry
open Lean in
run_cmd do
  let env := (← getEnv).setExporting true
  for n in [`LeanGeometry.GMT.HasUnitTangentAt.of_subset_of_tendsto_sdiff] do
    unless (env.find? n).isSome do throwError m!"Not exported: {n}"
    let some i := env.getModuleIdxFor? n | throwError m!"Missing provider: {n}"
    IO.println s!"Provider {n} {env.header.moduleNames[i.toNat]!}"
#print sig LeanGeometry.GMT.HasUnitTangentAt.of_subset_of_tendsto_sdiff
assert_no_sorry LeanGeometry.GMT.HasUnitTangentAt.of_subset_of_tendsto_sdiff
#print axioms LeanGeometry.GMT.HasUnitTangentAt.of_subset_of_tendsto_sdiff
```

```text
Provider LeanGeometry.GMT.HasUnitTangentAt.of_subset_of_tendsto_sdiff LeanGeometry.GMT.Rectifiable.TangentTransfer
theorem LeanGeometry.GMT.HasUnitTangentAt.of_subset_of_tendsto_sdiff.{u_1} : ∀ {E : Type u_1}
  [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  [inst_3 : MeasurableSpace E] [inst_4 : BorelSpace E] {m : ℕ} {N M : Set E} {x : E} {P : OpenGA.Grassmannian E m},
  MeasurableSet N →
    MeasurableSet M →
      N ⊆ M →
        (∃ s ∈ nhds x, ((MeasureTheory.Measure.euclideanHausdorffMeasure m).restrict M) s < ⊤) →
          LeanGeometry.GMT.HasUnitTangentAt N x P →
            Filter.Tendsto
                (fun r =>
                  (MeasureTheory.Measure.euclideanHausdorffMeasure m) (M \ N ∩ Metric.ball x r) / ENNReal.ofReal r ^ m)
                (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) →
              LeanGeometry.GMT.HasUnitTangentAt M x P
'LeanGeometry.GMT.HasUnitTangentAt.of_subset_of_tendsto_sdiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

The reviewer supplied the mathematical judgment. This unsigned record covers
the stated claim only. Other packages, parent claims and merge decisions
require separate evidence.

