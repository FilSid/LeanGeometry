# Independent statement review of Lemma 2.1 and Proposition 6.4

> Historical record. The [original projects](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/README.md) preserve their own sources, commands and locks.
> The candidate hashes below identify the reviewed files. Potential and CalabiYau changed before the linked snapshot.
> Consult the [current import guide](../../../docs/kawa-imports.md) and [kernel replay instructions](../../../scripts/kawa/README.md) for the main library.

This review checked pp. 4, 78 and 79 of the uploaded PDF against the TeX of arXiv:1508.04823v5. Line numbers below refer to that TeX version. The uploaded file and the local copy of the public PDF both had SHA-256 `898475fc61323c7632f8c96baed381d611b412154c263f4757c4ea668adbc453`. The review identified three candidate `KawaQin` files by name and the first 16 digits of their SHA-256 hashes, `Potential.lean f42882c066d079f1`, `ComponentTrace.lean 72f12ce47ea07cf1` and `CalabiYau.lean 7242b91c28739bc2`. Later changes require verification against the new version. The reviewer helped implement the auxiliary modules `ComponentPotential`, `VolumeNormalization` and `Disconnected`.

## Inputs and conclusions

The table lists shared inputs to the two main statements once. A denotes the outer inputs to `KAWA.ddbar_lemma_on_components` and `KAWA.ddbar_lemma_iff_preconnected`. B denotes `KAWA.IsKahlerRicciFlowOn.bounded_topPower_iff_deRham_firstChern_zero`. Braces mark implicit inputs and brackets mark typeclasses. Parenthetical expansions explain the corresponding inputs without adding to the binder count.

| Applies to | Source binder | Category | Source lines and interpretation |
|---|---|---|---|
| A, B | `{n : ℕ}` | TYPING | 99–102, complex dimension with no lower bound imposed |
| A, B | `{X : Type*}` | SOURCE | 110, 2591, any compact Kähler manifold |
| A, B | `[TopologicalSpace X]` | TYPING | 99, manifold topology |
| A, B | `[ChartedSpace (Fin n → ℂ) X]` | TYPING | 99–102, complex charts |
| A, B | `[IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]` | TYPING | 99, complex analytic chart transitions, no boundary |
| A, B | `[T2Space X]` | TYPING | 99, Hausdorff manifold convention |
| A, B | `[CompactSpace X]` | SOURCE | 110, 2591, compactness |
| A | `{w : ↥(closedForms n X)}` | SOURCE | 99–102, 110, smooth closed real (1,1)-form witnessing the Kähler property |
| A | `{a : ↥(closedForms n X)}` | SOURCE | 110, the given α, closed by exactness |
| A | `(hw : IsKahler w)` | SOURCE | 99–102, ω(v,iv)>0 for every nonzero vector v |
| A | `(ha : IsExactForm a)` | SOURCE | 110, a global smooth real one-form β exists with dβ=α |
| B | `{w₀ : ↥(closedForms n X)}` | SOURCE | 68–75, 2591, initial form of the flow |
| B | `{w : ℝ → ↥(closedForms n X)}` | SOURCE | 2591, one common path for nonnegative times |
| B | `(hw : IsKahlerRicciFlowOn w₀ w ⊤)` | SOURCE | 68–75, 2591, joint smoothness on each finite half-open interval, initial value, positivity, equation and right derivative at zero |
| B | `(h₀ : IsKahler w₀)` | SOURCE | 68–75, the initial metric is Kähler, also derivable from the flow |
| Additional in A's single-constant version | `[PreconnectedSpace X]` | EXCESS | 110, unstated and cannot be added unconditionally if disconnected manifolds are allowed |

Counting outer source binders, A and B each have SOURCE 6, TYPING 5, STANDING 0, RULED 0 and EXCESS 0. Only `ddbar_lemma` has EXCESS 1 under the reading that allows disconnected manifolds. The definitions and quantifiers are checked below. No public input was found assuming the desired potential, solvability of the scalar equation, spectral estimates, intersection inequalities or volume rigidity.

**Lemma 2.1.** On each open chart target, `ClosedForms.lean` requires real smoothness, vanishing exterior derivative, a Hermitian representation and compatibility under pullback on overlaps. Setting values outside the chart to zero only fixes a representative. `PositiveForms.lean` proves equivalence of the vector test and matrix positive definiteness. The global real primitive in `ExactForms.lean` has no prescribed special type. `KAWA.metricMatrix_ddC` corresponds to the complex Hessian, and the real Laplacian is twice the complex Laplacian. Stokes proves that the trace integral of an exact form vanishes. `Potential.lean` applies Qin's mean-zero Poisson theorem on connected components of positive dimension, handles dimension zero separately and glues along clopen components to obtain a global smooth real potential.

The lectures first choose a potential u, then for each v solving the same potential equation choose a constant c such that v=u+c everywhere. This global constant conclusion is equivalent to preconnectedness, including for the empty space. Without a connectedness assumption, line 218 of `Pluriharmonic.lean` constructs a counterexample using the indicator of a nontrivial clopen set and the zero function. Lines 52 and 119 of `Disconnected.lean` give concrete witnesses on a zero-dimensional two-point space and on the disjoint union of two copies of any nonempty compact Kähler manifold. Both refute single-constant uniqueness for the zero form. `ddbar_lemma_on_components` gives existence and componentwise uniqueness for arbitrary X. State the connectedness convention explicitly or record the project's correction. Componentwise uniqueness does not give unconditional uniqueness up to a single constant.

**Proposition 6.4.** For a given long-time solution, the left side of the equivalence requires one C>0 bounding the volume for all t≥0. The right side requires the real first Chern class to vanish, following lines 193, 1456 and 1492. `H11` is the space of closed real (1,1)-forms modulo i∂∂̄ of global potentials. `deRhamH2` is the space of all closed real two-forms modulo exterior derivatives of global real one-forms. `firstChernClass` is the Ricci class divided by 2π and is proved independent of the initial metric. `h11ToDeRham_injective` follows from existence in 2.1, without assuming finite dimensionality, semiampleness, holomorphic triviality of the canonical bundle or vanishing curvature. `ComponentTrace.lean` subtracts the mean on each component before solving and gluing. The volume polynomial, nonnegativity of the trace and strict variation give rigidity, including in dimensions zero and one and on disconnected manifolds. This proof leaves some of the Hodge–Riemann theory cited in the lectures unformalized.

Lines 2582 and 2600 use ∫ωⁿ. `kahlerMetricVolume` is Riemannian volume, and `topPowerIntegral_eq_volume` gives the positive conversion factor n!. `bounded_topPower_iff_bounded_volume` proves that the two uniform upper bounds convert using C/n! and n!C, respectively. The reviewed `CalabiYau.lean` connects this to the real cohomology version, matching the normalization in the lectures.

## Limits of machine verification

At review time the Qin version was `260d78bde1734eea2c25ed8b015c254d680f481f`. The reviewer compiled `VolumeNormalization.lean` and `Disconnected.lean` single-threaded with warnings treated as errors. Using inlined source with the then-current entry point, the reviewer ran full-type calls, `assert_no_sorry` and `#print axioms`, finding only the three standard axioms. The three candidate files were still awaiting the Poisson dependency, so the findings above cover only statements, definitions and proof strategy. Use the actual post-integration logs for independent calls through the final public entry point, transitive axioms, builds and tests. The review found no separate inventory of statements frozen by the author. This record does not sign off on a frozen version.

## Post-integration review

At integration, the review revisited pp. 4 and 78–79 and checked the final binders, matrix and volume conventions, the source of the zero-mean condition for the Poisson equation and connectedness. Relative to the candidates above, `Potential` changed the title and local instance syntax, `CalabiYau` explicitly used the proof that subtracting a potential leaves the class unchanged, and `ComponentTrace` was unchanged. In that order, the first 16 SHA-256 digits of the final files were `346347d4528a46e3`, `2b371417071d91f0` and `72f12ce47ea07cf1`.

The [potential equation](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/QinBridge/checks/PoissonPublic.txt), [constant-trace representatives](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/QinBridge/checks/ComponentTrace.txt), [disconnected counterexamples](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/QinBridge/checks/Disconnected.txt) and [bounded volume criterion](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/QinBridge/checks/CalabiYau.txt) each passed a client call via `import KawaQin` in a separate Lean process. The two versions of 6.4 use Riemannian volume and the top-power integral, respectively. Both choose C before t. See the [verification report](Verification.md).
