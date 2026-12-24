# KAWA English documentation review

I compared `papers/Tosatti-KAWA` through `94d60a7` with `8eb0d15` and sampled the English statements against the local Lean sources. I found no change in proof status.

All 275 ledger rows retain their identifiers, kinds, locations, dependencies, declarations and links. Each old status maps to exactly one English status. The 52 numbered claims include 15 proved as stated, one counterexample with correction, 17 partial and 19 incomplete. I matched the checklist and embedded graph data to the ledger and checked all 549 declaration links against source lines. The local DOM test passed for all 498 nodes. Neither package changed its Lean files or dependency locks.

- **Lemma 2.1.** `Potential.lean` requires an exact real (1,1)-form. Existence and uniqueness up to a constant on each component allow dimension zero and disconnected spaces. A single global constant works exactly under preconnectedness. The cone disjointness criterion in `KahlerClass.lean` requires nonemptiness and positive dimension.
- **Sections 3–5.** `ShiftJets.lean` fixes a finite cover and chooses a trial potential per order. `TerminalMetric.lean` assumes positive lifespan, a strict time gap and positive-order bounds. `Midpoint.lean` still needs uniform interior estimates. The limiting mass argument in `GeneralMass.lean` with poles uses a given barrier. In 5.23 the quotient collapses to a point. The fixed smooth bundle and identification of distances remain open in Lean.
- **Corrections.** `FiniteBackground.lean` uses the Ricci form with coefficient T. The class formula uses 2πT. `TraceDet.lean` uses positive matrix size and exponent n−1. The algebraic counterexamples in 5.13 and 5.17 concern proof steps.
- **Section 6.** For a given immortal flow on a nonempty manifold, `NumericalDimension.lean` characterizes natural-number exponents with the shifted bound from zero or the ordinary bound from time one. Equality with Kodaira dimension remains open. Proposition 6.4 covers both volume conventions for a given immortal flow, including disconnected spaces.

I sent the editor the suggested qualifications on exactness, order, matrix size and integer exponents. This was a source comparison. I did not run Lean, replay the kernel, verify every translation against the lectures or obtain author confirmation.
