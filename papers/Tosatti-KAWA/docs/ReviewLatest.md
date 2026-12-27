# Independent statement review of mixed intersection numbers and long-time convergence

> Historical record. The [original projects](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/README.md) preserve their own sources, commands and locks.
> Consult the [current import guide](../../../docs/kawa-imports.md) and [kernel replay instructions](../../../scripts/kawa/README.md) for the main library.

**Findings on the candidate version.** Both vanishing statements needed on p. 79 have proofs for arbitrary nef classes, using an argument different from the one in the lectures. The review recommended additional independent entry point tests for a canonical class representative and two slots. Given a long-time flow, the conclusion of Theorem 5.2 reduces to local bounds on spatial derivatives of all orders for the normalized flow. The reduction leaves these derivative bounds open, so 5.2 should remain **Partial**.

## Version and scope of evidence

This review uses [version 5 of the lectures](https://arxiv.org/pdf/1508.04823v5). Text line numbers refer to the TeX with SHA-256 `2bdfec5bc8d306f1e19c666135e7783dcdd17647f896cacb584084194d631e7c`. The review checked the relevant statements on pp. 38, 41 and 79 and revisited the definitions and higher-order estimates on pp. 4, 5 and 23. The table identifies the source snapshots reviewed.

| File | SHA-256 | Lines checked |
|---|---|---|
| [Intersections.lean](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/QinBridge/KawaQin/Intersections.lean) | `eeb373543ba17dd71277d4f1cb3474d627a653e349d29b039b76405f0d515ef2` | 26, 76, 97, 107, 112, 119, 144 |
| [JetCompactness.lean](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/LeanWorkspace/KAWA/JetCompactness.lean) | `dee59b4efce32ae68b3a562576819e72a840b94d2e4a2ffab8d6190aa1251180` | 93, 208 |
| Candidate `FlowCompactness.lean` | `44f5a8dcfbd75e547a299a46d64993c5ce6d17877d1c89361ce61b550e642855` | 45, 93, 130. At the time, line 3 imported a temporary module. |

This review followed `lean-statement-audit` to check the mathematical statements and actual calls in the proofs. It did not run Lean. No inventory of individually frozen statements for these new declarations was available at review time. This document certifies neither a frozen version nor successful compilation, axiom closure or public entry point verification. Later revisions require fresh identification and checks against the new files.

## Inputs and quantifiers

The table checks each outer binder. A denotes `KAWA.nef_mixed_vanishing`, targeting the inference on p. 79. B denotes `KAWA.negative_normalized_smooth_limit_of_bounds` and C denotes `KAWA.negative_rescaled_convergence_iff_bounds`. Both B and C use the context of §5, where a long-time solution is given. Braces indicate implicit inputs and brackets indicate instances.

| Scope | Binder | Category | Source lines and content |
|---|---|---|---|
| A, B, C | `{n : ℕ}` | TYPING | 99, complex dimension |
| A, B, C | `{X : Type*}` | SOURCE | 99, 1233, 2591, the manifold itself |
| A, B, C | `[TopologicalSpace X]` | TYPING | 99, topology of the underlying space |
| A, B, C | `[ChartedSpace (Fin n → ℂ) X]` | TYPING | 99–102, local complex coordinates |
| A, B, C | `[IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]` | TYPING | 99–102, complex analytic chart transitions |
| A, B, C | `[T2Space X]` | TYPING | 99, Hausdorff manifold convention |
| A, B, C | `[CompactSpace X]` | SOURCE | 99, 1233, 2591, compactness |
| A | `{w : ↥(closedForms n X)}` | SOURCE | 2591, 2602, fixed background form |
| A | `{a : ↥(closedForms n X)}` | SOURCE | 104–106, 2602–2605, arbitrary representative, generalizing the canonical class case |
| A | `(hn : 0 < n)` | SOURCE | 2602, the first mixed integral is used only in positive dimension. The quadratic term additionally requires n ≥ 2. |
| A | `(hw : IsKahler w)` | SOURCE | 99–102, 2591, positive definiteness |
| A | `(ha : IsNef n X (classOf n X a))` | SOURCE | 128, 2603, nefness of the class |
| A | `(hz : firstMixedIntegral hn hw a = 0)` | SOURCE | 2602, this step starts from vanishing of the first mixed integral |
| B, C | `{w₀ : ↥(closedForms n X)}` | SOURCE | 1233, initial form |
| B, C | `{w : ℝ → ↥(closedForms n X)}` | SOURCE | 1233, 1259–1269, normalized flow in B and original flow in C |
| B, C | `(h₀ : IsKahler w₀)` | SOURCE | 1233, positive definite initial metric |
| B, C | `(hneg : -firstChernClass w₀ h₀ ∈ kahlerCone n X)` | SOURCE | 116–117, 193, 1245–1247, open cone condition |
| B | `(hw : IsNormalizedFlow w₀ w)` | SOURCE | 1233, 1259–1269, equivalent normalization as in the lectures |
| C | `(hw : IsKahlerRicciFlowOn w₀ w ⊤)` | SOURCE | 71–78, 1233, the same solution given for all nonnegative times |
| B | `(hb : ∀ e m K, …)` | EXCESS | 1371–1373, higher-order estimates to be derived in the proof, absent from the hypotheses in 1245–1247 |

| Target | SOURCE | STANDING | TYPING | RULED | EXCESS |
|---|---:|---:|---:|---:|---:|
| A | 8 | 0 | 5 | 0 | 0 |
| B against 5.2 | 7 | 0 | 5 | 0 | 1 |
| C against 5.2 | 7 | 0 | 5 | 0 | 0 |

The next table expands `hw` for B and C. Replacing the corresponding row above gives SOURCE 10 for each, with other categories unchanged. The right side of the equivalence in C still needs an independent proof. Having no EXCESS among the external inputs is insufficient to deduce the left side.

| Expanded input | Category | Source lines |
|---|---|---|
| Joint smoothness on every finite initial half-open interval, expressed by local smooth spacetime extensions | SOURCE | 71–78, 1233, 1259–1269 |
| The same path satisfies `w 0 = w₀` | SOURCE | 71–78, 1233, 1259–1269 |
| Kähler positivity at each time in the interval | SOURCE | 99–102, 1233 |
| At every coordinate point the derivative within the interval equals −Ric, with a further subtraction of w after normalization and a right derivative at zero | SOURCE | 71–78, 1259–1269 |

In every chart `closedForms` requires real smoothness, vanishing exterior derivative, a Hermitian expression and pullback compatibility on overlaps. Zero values outside a chart only fix a representative. Positivity tests ω(v,iv)>0 on nonzero vectors v. Real (1,1) classes use the quotient by i∂∂̄ of global smooth real potentials as in lines 104–106. The open cone is the image of positive representatives. Nefness uses its closure in the quotient topology. [Nef.lean](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/LeanWorkspace/KAWA/Nef.lean#L48) proves equivalence to the lectures' condition of choosing a separate potential for every ε>0. No smooth semipositive representative is assumed for an arbitrary nef class. The first Chern class is the Ricci class divided by 2π, and the canonical class is its negative. None of the three targets assumes connectedness.

## Exact scope of U6.primitive

[Page 79](https://arxiv.org/pdf/1508.04823v5#page=79), lines 2602–2608, uses nefness and vanishing of the first mixed integral to deduce that the quadratic mixed integral and the class both vanish. The original proof uses Khovanskii–Teissier followed by the Hodge–Riemann relations. A first obtains vanishing of the class from [NefRigidity.lean](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/QinBridge/KawaQin/NefRigidity.lean#L44), then deduces vanishing of the mixed integral of every positive degree from cohomological invariance of the top-power integral and uniqueness of polynomial coefficients. The first step finds a constant-trace representative on each connected component, then uses nonnegativity of the trace and negativity on primitive forms. It does not assume the vanishing established in the second step. This covers disconnected manifolds without equating vanishing of one global integral with primitivity on each component.

- Slot i of `mixedPowerIntegral hw a S` takes a when i∈S and w otherwise. For r=|S| this is ∫ wⁿ⁻ʳ∧aʳ. The signed sum over two permutations comes from [VolumeWedge.lean](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/LeanWorkspace/KAWA/VolumeWedge.lean#L24), with transposition corresponding to the antiholomorphic row index. With w in every slot the coefficient is n! det G. Integration against the real metric volume divides only by det G. See also the first mixed term n!∫ tr_w(a)/n in [Mixed.lean](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/QinBridge/KawaQin/Mixed.lean#L47). The binomial coefficient is used only to extract the contribution of a single choice of slots from the polynomial.
- `mixedDetRatio` is an arithmetic helper on arbitrary matrices. Lean defines division even with a zero denominator, so the helper need not be a geometric volume ratio on arbitrary matrices. Actual integrals use only positive definite G and do not require invertibility of A. The right side of `mixedDetRatio_interpolation` is chart independent. `continuous_mixedDetRatio` gives continuity, and compactness and finite volume give integrability. `mixedPowerIntegral_card` handles slot choices of equal cardinality. No general mixed cohomology ring is constructed here.
- For n≥2 two distinct slots give the quadratic term in the lectures. When n=1 only the linear term is available and A already gives vanishing of the class. A does not apply when n=0. At review time the entry point test already made the call given |S|=2. A further client test could use a canonical class representative and construct S from n≥2. For a long-time flow, [nef_of_immortal](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/LeanWorkspace/KAWA/FlowClass.lean#L160) and [firstMixed_zero_of_bounded_volume](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/QinBridge/KawaQin/Mixed.lean#L64) supply the two mathematical hypotheses. A proof of the full Proposition 6.4 cannot take `hz` as a hypothesis of the proposition.
- Record this step's consequences separately from the two general external theories. A neither proves the general Khovanskii–Teissier inequality nor defines and proves Hodge–Riemann positivity on all primitive classes.

## Compactness in 5.2 and the precise gap

[Page 38](https://arxiv.org/pdf/1508.04823v5#page=38), line 1233, fixes a maximal solution and then assumes T=∞. In that context a long-time flow may be given. Constructing such a flow from an arbitrary initial metric and negative first Chern class would also require the existence direction of Theorem 3.1 or Corollary 3.2.

1. `smooth_limit_of_local_bounds` takes finite-dimensional real normed source and target spaces, an open set s, an ultrafilter u on real time and a family smooth in space at each time. For each m and compact subset K one first chooses C, then requires an eventual bound along u uniform over all points of K. Order m+1 gives equicontinuity. Locally uniform convergence and differentiation theorems identify the limits at each order. This lemma alone neither specifies that u tends to positive infinity nor gives convergence of time derivatives.
2. `closedForms_limit_of_local_bounds` uses the same u in all charts. The zeroth-order limit preserves the Hermitian property and chart transition relations. The first-order limit preserves closedness. The result is a global smooth closed real (1,1)-form. Compactness alone does not ensure positive definiteness.
3. `exists_pointwise_sequence_of_chart_limit` uses u finer than the time tail filter, compactness and locally uniform zeroth-order convergence to obtain a common sequence of times tending to infinity from a finite cover. Changing charts gives tensor convergence at each point. The sequence need not be strictly increasing and there is no assertion of simultaneous convergence at all orders along this sequence.
4. B uses [negative_normalized_tensor_cluster](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/QinBridge/KawaQin/TensorLimit.lean#L257) to show that this closed form is positive definite and satisfies Ric(b)=−b. Uniqueness among all negative Einstein metrics then identifies each ultrafilter limit, proving convergence on the entire time tail. C recovers the lectures' w(s)/s through [rescaled_limit_iff](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/LeanWorkspace/KAWA/RescaledLimit.lean#L90). The value of division at time zero has no effect on the limit at positive infinity. `SmoothLimitOn ⊤` requires uniform convergence in each chart, at every spatial order including zero, on every compact coordinate subset. Pointwise or subsequential convergence alone would not suffice. Uniqueness quantifies over every Kähler metric satisfying the equation.
5. On the right side of C, for each chart e, each m≥0 and each compact K⊂e.target there exist C and a time threshold beyond which ‖Dᵐw_normalized(t,z)‖≤C for all t and z∈K. Both the constant and the threshold may depend on these three parameters. The equivalence in C identifies the remaining task but cannot supply its own right side. The existing two-sided zeroth-order metric estimates in the negative class case alone do not suffice for arbitrary m. This reduction also leaves out the degenerate case of 5.3 with a class only assumed nef and big.

### Mathematical check of the passage from 3.11 to 5.2

[Page 41](https://arxiv.org/pdf/1508.04823v5#page=41), lines 1371–1373, uses higher-order estimates. Theorem 3.11 on [p. 23](https://arxiv.org/pdf/1508.04823v5#page=23), lines 739–750, is stated for the unnormalized equation. For each s≥0 set

$$
v_s(σ)=(1+s)^{-1}w(s+(1+s)σ)
      =(1+σ)w_{\rm normalized}(\log((1+s)(1+σ))),\quad 0≤σ\lt 1.
$$

Since the Ricci form is invariant under positive constant rescaling, v_s solves the unnormalized equation. The fixed two-sided bounds on the normalized flow give two-sided bounds independent of s. Use the second part of 3.11 with ε=1/2 fixed so the constants are independent of the varying initial data v_s(0). For each t≥log(3/2) take s=(2/3)exp(t)−1 to get v_s(1/2)=(3/2)w_normalized(t). The required interior higher-order estimates still need proof. One must also compare background covariant derivative bounds with coordinate derivative bounds on fixed compact coordinate patches or prove the corresponding coordinate estimates directly. This is a mathematical derivation. The review did not run Lean on it.


## Post-integration checks

The extraction using finitely many charts in the candidate moved to [ClosedFormCompactness](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/LeanWorkspace/KAWA/ClosedFormCompactness.lean). The integrated version of [FlowCompactness](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/QinBridge/KawaQin/FlowCompactness.lean) has SHA-256 `9a1f00eb3e4840da61329e5a5c3b93b02d076bd2f980e4f8b62a4199e9f3876c`. The [FlowCompactness tests](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/QinBridge/checks/FlowCompactness.txt) and [Growth tests](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/QinBridge/checks/Growth.txt) call the final interfaces. The latter choose two slots given the actual flow, a volume upper bound, a canonical class representative and the dimension condition. The time rescaling argument above is now complete in [TimeSlab](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/QinBridge/KawaQin/TimeSlab.lean) and [Midpoint](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/QinBridge/KawaQin/Midpoint.lean). Positive-order interior estimates remain unproved. See also the [hypotheses of the final version](NewResults.md) and the [verification results](Verification.md).
