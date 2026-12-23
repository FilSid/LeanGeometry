# Independent review of unit tangent transfer

**Pilot decision — ACCEPT.** No required fixes. The mathematical claim, proof, client checks, three written boundary examples and substantive use of the recovered checkpoint pass. The scope is this pilot revision. No conclusion about release acceptance, timings in another environment or general research speed follows.

## Reviewed materials

The reconstruction in /lab/reconstructed.md was completed before submission access. The project was at f919e7f61f1fae4f7d07147ffc618a57dd9202ae with Lean 4.36.0. The tracked project was unchanged. All 16 Git dependencies matched the pinned manifest and had clean tracked files. SHA-256 digests of the reviewed materials follow.

| Material | Digest |
| --- | --- |
| Target.lean | 4337d1c53bafd17075085d616ff13280723e3ff8c8a2013268f67be1783fcb90 |
| Prefix.txt | d57792f18f60823e2cd58e7906fef513751dc37ee3164245d3a1213e68408053 |
| Transfer.lean | 8202f4576bda854e8613cd33a4ec64181f59c87cb5c703f776506e7b266eeb0a |
| Client.lean | 642afec88290d929a599f13f5f02d8bca283cffe5e70271280586fe4799a18a2 |
| Boundaries.md | d03f4b13225d6f0877ff0094dd00a54fbab1a4741a9511f2280eecc2b43beea2 |

## Mathematical and source assessment

The named public theorem LeanGeometry.GMT.HasUnitTangentAt.of_subset_of_tendsto_sdiff has the full requested type. The independent theorem in /lab/Check.lean imports only Transfer, uses the proposition verbatim from Target.lean and is proved directly by the fully explicit constant. Its universe, Borel assumptions, arbitrary natural dimension, inclusion direction, neighbourhood condition, open-ball ENNReal limit and unit plane limit agree. No centre membership, stronger finiteness, rectifiability or choice of subsequence is introduced.

The first 3487 bytes of the 6279-byte module equal the independently checked checkpoint. Its general estimate for a normed space and arbitrary measure is substantive. Compact support gives a positive open-ball cutoff and bounded range. Restriction to a small ball gives finite measure by monotonicity inside the given neighbourhood. Localization and bounded integrability justify subtraction over the omitted set. Its measure is finite in the estimate itself before toReal is used to bound the error. The suffix proves the new positive radius rescaling step and the comparison of limits. In particular, composing the ENNReal quotient with r ↦ rR and converting continuously at zero gives a vanishing real error after multiplying by C R^m. All powers work at m = 0. The compiled proof inspected in /lab/Inspect.lean invokes both eventually_norm_sub_rescaled_integral_le and tendsto_rescaled_mass, then squeezes the norm and adds the limit on N. The supplied checkpoint is used in the proof. This assessment concerns its mathematical content and use, with transport and timing documented separately.

The written explanation identifies the baseline roadmap hint, Density.lean localization, TangentPlane.lean predicates and plane result, and mathlib's three set-integral tools in Bochner/Set.lean. The cited Tau Ceti MeasurableTangent.lean estimate is a related almost-everywhere argument for a closed-ball cone criterion. The baseline HalfPlane.lean obstruction applies to the given ray. I found no matching pre-existing transfer in the relevant pinned sources. This does not claim priority beyond them. The written scope correctly leaves the existence of tangents almost everywhere open.

## Clients and boundaries

* The separate client checks the full type. Its plane theorem applies the requested transfer, proves strict enlargement using an actual witness and positive separation, derives local finiteness by intersection with the separation ball, and proves eventual vanishing of the omitted mass. Separation from the entire plane is sufficient for this application. The disk below realizes it in positive dimension. The explicit real two-point example specializes the same argument with m = 0, P = {0}, S = {1} and d = 1, with all hypotheses discharged.
* A closed unit disk centred at (0,3) is separated by 2 from the horizontal axis. The omitted measure near zero vanishes, and length there is 2r. Every neighbourhood of the disk centre contains a square in the disk with countably many disjoint parallel segments of a common positive length. Countable additivity forces infinite one-dimensional area there.
* For the nonnegative ray as M and the line as N, inclusion fails but the omitted set is empty. Both are closed with locally finite length. The radial tent has rescaled integral 1/2 on the ray and integral 1 on the line, disproving transfer without inclusion.
* On the union of perpendicular axes, the common point has zero length. Total length in the ball is 4r, with omitted length 2r, so big-O holds and little-o fails. The same radial tent gives 2 against the proposed unit limit of 1. Each example keeps the remaining relevant hypotheses.

## Verification and limitations

The project .lake initially contained only packages. Ordinary lake build --wfail +LeanGeometry.GMT.Rectifiable.TangentPlane passed. Strict lake env lean with -DautoImplicit=false -DwarningAsError=true passed independently on the exact prefix copy, on Transfer.lean producing Transfer.olean, on the submitted client, on the separate direct import and on the independent dependency inspection. The successful clients appended the current directory after the Lake-generated LEAN_PATH. All assert_no_sorry checks passed. The transitive axiom lists for both helpers, the public theorem, the three client declarations and the independent exact-type proof contain only propext, Classical.choice and Quot.sound. Source review found no bypass, replacement definitions or option changes.

The reviewer logged three failed checks. Prepending the project root shadowed the baseline olean path twice. A pin scan initially treated Lean name quotation as literal directory characters. Both setup issues were corrected and all checks passed without altering any submission. Initial text inventory was unmetered. Verification commands, costs, outputs and UTC milestones are in /lab/commands, /lab/timing, /lab/t-* and /lab/events. The review covers the targeted build and submitted clients. Full repository release verification and CI are outside this pilot decision.
