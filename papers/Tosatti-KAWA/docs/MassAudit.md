# Statement review of limit mass in §5

This review checked pp. 38–42 of the [KAWA lectures](https://arxiv.org/abs/1508.04823v5), especially the choice of barrier on p. 39 and the passage on two mass limits on p. 42. It also checked the hypotheses and conclusion of [Collins–Tosatti, Theorem 1.1](https://arxiv.org/abs/1304.5216).

## Quantifiers and normalizations

- On each finite time window `IsNormalizedFlow` requires joint smoothness, positive definiteness, the initial value and the flow equation, including the right derivative at zero. `normalized_iff_potential` derives the scalar equation and proves the converse. All large-time results use only ordinary derivatives at positive times.
- The local coefficient of `kahlerVolume` is n! times the Hermitian determinant. `positiveVolumeMeasure` uses the same normalization, is proved independent of the reference metric and identifies ωⁿ with n! times the real Riemannian measure. `topPowerIntegral` handles arbitrary closed real (1,1) representatives and identifies the limit by cohomological invariance and `normalized_flow_class`. The minus sign and 2π enter the limiting class before taking the nth power.
- `negative_class_limit_mass` fixes χ, Ω and L before quantifying over all initial metrics and all given solutions. Upper and lower velocity bounds imply uniform decay of the time derivative to zero and uniform convergence of the exponential density. `normalized_topPowerIntegral_tendsto` holds for general normalized flows without requiring the limiting class to be positive definite.

## General mass argument

`normalized_exponential_mass` derives the pointwise limit U = lim exp φ ≥ 0 on the whole space from the scalar equation. Set F = ∫ exp φ Ω and G = ∫ ω(t)ⁿ. After differentiating F under the integral, we use convexity of the exponential and the upper velocity bound to obtain F + F′ ≤ G ≤ exp(C(1+t)exp(−t)) F. Dominated convergence gives the limit of F, and the real mean value theorem gives a sequence of times along which F′ tends to zero. Thus the two integrals have the same limit. No convergence of velocity or metrics is assumed.

`normalized_limit_mass_with_barrier` uses the given barrier on p. 39. The L¹ condition is expressed by an integrable real-valued representative for one smooth positive volume measure and equality almost everywhere. Mutual absolute continuity of positive volume measures makes the pole set null for every smooth positive volume measure. Extend L by zero on the pole set, where exp L is then 1. Only almost everywhere equality of exp L and U is required. Strict positivity of mass is equivalent to nonemptiness of X. Positive self-intersection in 5.3 of the lectures excludes the empty manifold.

## Further tensor results in the negative class case

`negative_class_barrier` takes a positive background χ and the identically zero barrier. It gives an empty pole set, an L¹ representative, supremum zero when the space is nonempty and a uniform Hessian comparison in each chart. This case needs no general barrier existence result.

`negative_rescaled_weak_trace_limit` gives a common limit of trace pairings for the lectures' ω(t)/t, any fixed Kähler reference metric and any smooth test function. Green's second identity transfers the complex Laplacian from the potential to the test function. The factor 2 in the volume normalization cancels on the two sides. `negative_normalized_tensor_cluster` and `negative_rescaled_tensor_cluster` require only that the pointwise subsequential limit be a smooth closed real (1,1)-form. The proved lower metric bound gives positivity, and decay of the velocity to zero determines the smooth logarithmic density. Taking limits of the trace pairings separately for all reference metrics and applying trace rigidity identifies the tensor and gives Ric(b) = −b.

The additional hypothesis in `negative_rescaled_convergence_of_subsequences` is that every sequence of times tending to infinity has a subsequence converging locally smoothly in space to some smooth closed real (1,1)-form. The proof derives positive definiteness, agreement of the limits and the Einstein equation. None of the three is assumed.

## Local derivative bounds and smooth convergence

`closedForms_limit_of_local_bounds` extracts local limits of all orders along any ultrafilter and proves compatibility under coordinate changes, smoothness, Hermitian symmetry and closedness of the resulting tensor. On a compact manifold, `closedForms_smooth_subsequence` gives a common strictly increasing subsequence of indices along which derivatives of every order converge uniformly on every compact subset in every chart. First extract zeroth-order convergence from a finite chart cover, then use uniqueness of pointwise limits to identify the limits at all orders. Only an eventual bound for each chart, derivative order and compact subset of the chart image is required. Both the constant and the starting time may depend on all three.

`negative_normalized_smooth_limit_of_bounds` proves that under these bounds the normalized flow converges to the unique negative Kähler–Einstein metric. Given a long-time solution in the negative class case, `negative_rescaled_convergence_iff_bounds` and `negative_rescaled_convergence_iff_rescaled_bounds` reduce smooth convergence of the entire flow ω(t)/t in the lectures and uniqueness of its limit to local bounds of all orders on the normalized flow and on the directly rescaled flow, respectively. Neither criterion assumes a candidate limit or subsequential compactness.

## Limits of the results

- U5.limitMass has a complete integral argument given the flow and the barrier conditions on p. 39. Construction of this barrier from nefness and positive self-intersection alone remains open, as does identification here of its pole set with the geometrically defined Null locus. Collins–Tosatti Theorem 1.1 identifies the non-Kähler locus with Null. A construction of a closed positive current with analytic singularities is also needed. The general cases of 4.9 and U5.barrier remain open.
- Long-time existence from the initial data remains unproved. Applying the compactness results above still requires local higher-order metric estimates from the flow equation. In the general singular case smooth convergence and the Einstein equation on the regular set remain to be proved. These results do not justify marking 5.2, 5.3, U5.localEstimates or U5.localKE as fully proved.
- Equality of masses for the same limiting class alone cannot imply equality of potentials or tensors. Identifying limits for different initial metrics requires another argument such as a comparison principle.

## Local verification

All 8 public results in `NegativeMass` and 4 in `GeneralMass` passed independent calls checking their full types. Temporary independent modules ran `assert_no_sorry`, `#print axioms` and transitive axiom allowlist checks on 19 and 15 constants, respectively. All passed, and independent kernel replay returned 0. The 8 public results across `JetCompactness`, `ClosedFormCompactness` and `FlowCompactness` passed independent calls, with checks on 12, 8 and 8 constants, respectively. Kernel replay returned 0 for each of the three modules. For the formal package's build and audit use its own logs.
