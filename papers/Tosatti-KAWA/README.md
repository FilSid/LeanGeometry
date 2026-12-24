# Tosatti's KAWA lectures in Lean 4

[Source v5](https://arxiv.org/pdf/1508.04823v5) · [Status and code by item](docs/Checklist.md) · [Interactive dependency graph](docs/Dependencies.html) · [Dependency order](docs/order.tsv) · [Errata, counterexamples and corrections](docs/Errata.md) · [Axiom audit by item](docs/axioms.tsv)

[Integration and elliptic equations](QinBridge/) · [Independent review of the main statements](docs/IndependentReview.md) · [Limit mass review](docs/MassAudit.md) · [Verification report](docs/Verification.md) · [Recent proofs and outstanding hypotheses](docs/NewResults.md)

This project studies the Kähler–Ricci flow on compact Kähler manifolds. The lectures contain 52 numbered claims requiring proof. Of these, 15 are proved as stated and 1 has a counterexample on a disconnected manifold and a complete correction. The claims proved as stated are 2.2, 2.3, 3.3, 3.4, 3.7, 3.8, 3.9, 3.10, 4.6, 4.10, 4.11, 4.15, 5.6, 5.18 and 6.4. Lemma 2.1 also has a complete proof under the usual connectedness convention. It counts only in the counterexample and correction column. The checklist reflects the project's mathematical review and Lean checks. The author of the lectures has yet to confirm it.

| Scope | Total | Original claim proved | Definition implemented | Counterexample and correction proved | Partial | Incomplete |
|---|---|---|---|---|---|---|
| Numbered claims requiring proof | 52 | 15 | 0 | 1 | 17 | 19 |
| All tracked items, including unnumbered steps, examples, questions and conjectures | 275 | 52 | 24 | 3 | 54 | 142 |

The other two counterexamples and corrections concern the boundary convention for the Kähler cone in dimension zero on p. 5 and a missing power in the scalar trace estimate on p. 41. For Theorem 5.23 the counterexample is established at the level of a flat metric quotient. The Riemannian distance defined by the tensor still needs to be related to the quotient distance. See the [scope notes](docs/Errata.md).

## Main results available to clients

- [Lemma 2.1](QinBridge/KawaQin/Potential.lean) constructs a smooth real potential for each exact real (1,1)-form on a compact Kähler manifold and proves uniqueness up to a constant on each component. Uniqueness up to one global constant is equivalent to preconnectedness. [Two concrete counterexamples](QinBridge/KawaQin/Disconnected.lean) include the disjoint union of two copies of any nonempty compact Kähler manifold. See the [tests of each quantifier](QinBridge/checks/PoissonPublic.txt).
- [Proposition 6.4](QinBridge/KawaQin/CalabiYau.lean) proves that for a given long-time solution, the volume is uniformly bounded above if and only if the real first Chern class vanishes. Both volume conventions have [full-type tests](QinBridge/checks/CalabiYau.txt). The proof solves the Poisson equation componentwise for a constant-trace representative and uses the volume polynomial and variation of the trace.
- The [volume criterion in §4](QinBridge/KawaQin/Big.lean) proves that noncollapsing at a finite positive terminal time is equivalent to the limiting class being nef and big. It applies to any representative. The singularity formation set and the Null subvarieties still need separate treatment.
- The [numerical dimension result in §6](QinBridge/KawaQin/NumericalDimension.lean#L139) gives the volume growth exponent of any solution defined for all nonnegative times on a nonempty compact manifold. For a natural number $k$, two-sided bounds using $(1+t)^k$ for all nonnegative times or $t^k$ for $t\ge1$ are each equivalent to $k=\nu(K_X)$, independently of the initial metric. The [leading term and remainder](QinBridge/KawaQin/CanonicalGrowth.lean#L67) retain the $2\pi$ normalization. Equality with the Kodaira dimension, required for Conjecture 6.3, remains open.

## Finding declarations and dependencies

After unpacking the source, open [docs/Dependencies.html](docs/Dependencies.html) in a browser. Filter by number, status or Lean name and inspect direct prerequisites, later items that use the result and the full set of prerequisites. The 275 checklist items, equations and references together form 498 nodes. On GitHub, use the [checklist](docs/Checklist.md) directly.

After updating the progress table, run `python3 scripts/catalog.py` and `python3 scripts/explorer.py`, then `node scripts/check_explorer.cjs` to verify selection and filtering in the dependency graph.

## Reproducing the checks

This package retains Lean 4.36.0, the [dependency lock](lake-manifest.json) and the original KAWA declaration names. The outer LeanGeometry project, this package and QinBridge each have a separate build entry point and dependency lock. Run the following commands from the repository root.

```sh
cd papers/Tosatti-KAWA
lake exe mathlib/cache --cache-from=master get
lake build --wfail KAWALecture KAWATest
lake env python3 scripts/check.py --jobs 2
```

The [public entry point](LeanWorkspace/KAWA.lean) exports the lecture modules. The [supplement on negative first Chern class](KAWANegative.lean) imports the existing results separately through that public entry point. Use `import LeanWorkspace.KAWA` for the lectures alone and `import KAWANegative` for the supplement. For the complete proofs of Lemma 2.1 and Proposition 6.4, also build the [QinBridge](QinBridge/README.md) package from its own directory and use `import KawaQin`. This entry point also exports the parent package and the supplement.

The [Lake tests](KAWATest.lean) include three regression tests checking full types and traverse the library's transitive axiom dependencies, including private declarations. The [independent test script](scripts/check.py) performs additional checks.

- It runs each test file in [checks](checks/) and [review](review/) in a separate Lean process importing the corresponding public entry point. To check the supplement alone, run `lake env lean -DwarningAsError=true --stdin < review/negative-exports.txt`.
- It compares the source files with the set of modules actually imported and runs `assert_no_sorry`, `#print axioms` and `Lean.collectAxioms` for each declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. Automatically generated lemmas with identical names are imported separately for checking.
- It writes recomputed [declaration records](docs/axioms.tsv) and [direct dependencies](docs/edges.tsv) to `.lake/audit/`. Counts are by module and declaration name, with separate rows for repeated generated declarations of the same name. Add `--kernel` to replay each module containing declarations with leanchecker.

## Main gaps and references

1. As on [p. 4](https://arxiv.org/pdf/1508.04823v5#page=4), the [injection from H¹˒¹ into real de Rham cohomology](QinBridge/KawaQin/Potential.lean) has been proved using Lemma 2.1. Finite dimensionality still requires the corresponding theorem for compact manifolds. For the analytic background to the potential equation see [Błocki, Lemma 1.2](https://gamma.im.uj.edu.pl/~blocki/events/tln.pdf#page=4).
2. [Theorem 3.5](LeanWorkspace/KAWA/ScalarLogFlow.lean) reduces to a fully nonlinear scalar parabolic equation. Results proved include [initial compatibility to arbitrary order and smooth cutoffs](LeanWorkspace/KAWA/InitialJets.lean), [positivity of the principal symbol](LeanWorkspace/KAWA/ParabolicSymbol.lean), [convergence of the actual residual under coordinate shifts](LeanWorkspace/KAWA/ShiftJets.lean) and [uniqueness](LeanWorkspace/KAWA/FlowUniqueness.lean). The function spaces and short-time existence for the general initial value problem remain open. See [Amann's linear parabolic theory](https://arxiv.org/abs/1602.02232).
3. [Theorem 3.11](LeanWorkspace/KAWA/CalabiInvariant.lean) still requires local higher-order estimates independent of terminal time. See [Sherman and Weinkove](https://arxiv.org/abs/1107.1853). For [Theorem 3.1](LeanWorkspace/KAWA/FlowMaximal.lean), [local bounds on positive-order derivatives](LeanWorkspace/KAWA/TerminalMetric.lean) yield a smooth terminal potential and positive definiteness at terminal time. Short-time existence, positive-order estimates and continuation are still needed.
4. For [Theorem 5.2](QinBridge/KawaQin/TensorLimit.lean), the results in the negative class case establish weak trace convergence and the Einstein equation for subsequential limits that are smooth closed forms. Given a solution for all nonnegative times as in §5, [equivalent criteria for compactness and convergence](QinBridge/KawaQin/FlowCompactness.lean) are proved. After [reduction to the midpoint of a unit time interval](QinBridge/KawaQin/Midpoint.lean), interior estimates of positive order independent of the initial data are still needed. The [mass calculation on p. 42](QinBridge/KawaQin/GeneralMass.lean) holds for a given normalized flow and corresponding barrier. The general barrier with pole set exactly Null required in 5.3 still needs to be constructed.

For further items see the [full data](docs/progress.tsv) and [numbered references](docs/references.tsv). The repository includes formalization source files, independent tests and research records. Literature links point to public versions.
