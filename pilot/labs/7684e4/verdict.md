# Independent blind pilot review

**ACCEPT for the pilot. No required mathematical or verification fixes.** The submission proves the specified implication, reuses the checkpoint in the final argument, and passes the independent client and boundary checks. This verdict concerns the files below and the targeted trial only.

## Scope and evidence

I recorded the target and rubric before receiving the submission in /lab/reconstructed.md (SHA-256 5b2288b4d35137d1e2325e86c6360d8f70b3394ea95c120c39b3aa241ab5c5e5). The line beginning “exit 0” under the type in that note is timing output from copying the specification. The target SHA-256 matches the protocol. Base f919e7f61f1fae4f7d07147ffc618a57dd9202ae, Lean 4.36.0, tracked diff clean. The three delivered files were the only untracked files reported by Git. I checked that all 16 upstream Git HEADs agree with lake-manifest.json. The first optional revision probe treated Lean's name delimiters as directory characters for cslib-frontier. Rerunning with the actual directory spelling passed. The built OpenGACompat source confirms that a plane is a submodule of the specified real finrank.

| File | SHA-256 |
| --- | --- |
| Transfer.lean | e3db835f73a92f4928f681a1fb4018d42ca813e261da595ceceb9b469761ded1 |
| Client.lean | 303afb4c610dfb77f89e19d22fcc6028e73033d58034697b3e71ef8aa105e80b |
| Boundaries.md | d5ae79c396c89abe7b5b5f0973a438885d7b87afaba0ad00a473241f6bb561db |
| Prefix.txt | c77a1013e89d70129c4b3051afc5323c6ec6579fbd76e8a5d2927e993f09ebb4 |

Initially .lake contained only pinned packages. The following strict commands all exited 0. The /lab files are independent checks or copies for review. Timing and raw diagnostics are logged separately.

```
lake build --wfail +LeanGeometry.GMT.Rectifiable.TangentPlane
lake env lean -DautoImplicit=false -DwarningAsError=true /lab/PrefixReview.lean
lake env lean -DautoImplicit=false -DwarningAsError=true -o Transfer.olean Transfer.lean
env LEAN_PATH=. lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean
env LEAN_PATH=. lake env lean -DautoImplicit=false -DwarningAsError=true /lab/Direct.lean
env LEAN_PATH=. lake env lean -DautoImplicit=false -DwarningAsError=true /lab/Witness.lean
lake env lean -DautoImplicit=false -DwarningAsError=true /lab/Dependency.lean
```

Direct.lean imported Transfer alone and assigned @LeanGeometry.GMT.hasUnitTangentAt_of_subset_of_tendsto_zero directly to the entire proposition extracted from /trial/Target.lean. Its printed type retains the arbitrary universe, all typeclasses, argument order, both measurability premises, inclusion, neighborhood finiteness, the original tangent predicate, ENNReal open-ball limit and the entire conclusion. The unused measurability argument for M preserves the requested interface. Client.lean independently uses the full theorem at lines 13–24. All six submitted assert_no_sorry commands passed. All transitive axiom reports for both library claims, all four client claims and my direct and concrete applications list exactly propext, Classical.choice and Quot.sound. Source inspection found no substituted predicates, hidden assumptions, axioms, unsafe code, placeholders, option changes or untrusted shortcuts.

## Mathematics and recovery

The 3,213 bytes of Prefix.txt agree byte for byte with the beginning of the 5,681-byte Transfer.lean. PrefixReview.lean was an exact copy. The prefix proves a substantive estimate before the limit argument. Transfer.lean lines 20–62 use an arbitrary measure, a single finite neighborhood and a compactly supported test. The positive support radius R and uniform bound C precede the eventual quantifier. For 0 < r < d/R the dilated ball lies inside the neighborhood. Monotonicity first gives finite M-mass there and then finite omitted mass. Outside the ball the test vanishes. Localizing both integrals, using bounded integrability on the larger patch and measurability of the smaller one, justifies subtraction via setIntegral_sdiff. The bound uses norm_setIntegral_le_of_norm_le_const with explicit finiteness. This is independent of global local finiteness.

The final theorem at lines 73–109 obtains this estimate at lines 84–85 and uses it at lines 98–106. In an unchanged scratch copy followed by #print, the elaborated term explicitly eliminates the result of eventually_norm_sub_setIntegral_le_of_subset hN hNM hfin φ. The new step proves positive-scale dilation, composes the ENNReal hypothesis with r ↦ rR, uses continuity of toReal at zero, and bounds the normalized difference by C R^m q(rR) in reals. Although the last bound uses h.2, its construction in the prefix already requires hsmall. Infinity cannot masquerade as zero. Powers of positive r and R never vanish, including m=0. Squeezing and adding the N limit give exactly the unit-plane test result. The finite neighborhood is carried over. This verifies substantive reuse and a new checked step from the available sources. Transport integrity, timing of the original interruption and machine independence require separate experiment logs.

## Applications and written checks

Client.lean lines 28–57 derive proper inclusion using a point of D and positive distance from the plane. They use hasUnitTangentAt_plane, derive local finiteness on a smaller ball, and prove the added mass eventually vanishes. Separation from the whole plane is stronger than separation from x and suffices for this test. Lines 59–77 both simplify the zero-dimensional denominator and prove an application to two distinct points. To exclude inconsistent premises I appended two closed examples to an unchanged copy of the client. Witness.line takes E = ℂ as a real inner-product space, P the real span of 1 and D = {i}. Imaginary parts exclude i from P and closedness provides a positive separation radius. It obtains strict enlargement and unit tangent at zero. Witness.zero takes E = ℝ, P = ⊥, and the two points 0 and 1. Neither witness needs any hypotheses.

Boundaries.md gives the correct pointwise statement, local finiteness, normalization and scope. I checked all three examples with one-dimensional Euclidean Hausdorff measure as length on a line.

* The closed disk centered at (0,3) of radius 1 misses balls of radius below 2 at the origin. Every neighborhood of its center contains a square inside the disk and disjoint segments of fixed positive length in that square. Countable additivity gives infinite mass there.
* For a full line N and positive ray M, M ∖ N is empty, with finite local ray length r. The compact bump at (−1,0) vanishes on every scaled ray and has a positive line integral. Inclusion fails and so does the conclusion.
* The transverse line adds 2r after removing the null intersection, giving bounded ratio 2. The radial tent integrates to one on each line at every normalized scale. The union yields two in place of one.

The proof accurately identifies the original predicate and plane theorem, the localization pattern of Density.lean lines 37–69, and applicable Mathlib lemmas. The compact-support strategy is already in roadmap/gmt-and-mcf.md. The pinned TauCeti closed-ball estimate and the density theorem have different conclusions. I found no matching transfer theorem on this pin. The new public name supplies the proposed pointwise step and the estimate applies to more general measures. No a.e. existence, measurable field, broad novelty, release acceptance or comparative speed claim follows from these checks.
