# R-SZ49-55 · Stage 1 · Independent source expectation

**Scope.** Local generic branches and the ramification/Jacobian contribution in Sun–Zhang (3.3)–(3.4), as a prerequisite to Xu–Zhang. This is a pre-candidate mathematical expectation and client, with no verdict or proposed change to the printed source.

**Independence.** Fresh review with the assignment, standing environment and workflow instructions. The environment contained a general project memory summary. No inherited discussion of this result, candidate, proposed types, local proof files, project handoff, roadmap, previous expectations, prior judgments or searches consulted. I have neither worked on the proof nor run Lean. First read checkout AGENTS.md and ran the reviewer focus command without a topic. I inspected the original pages and the relevant manuscript source only.

**Source.** Song Sun and Junsheng Zhang, *Kähler-Ricci shrinkers and Fano fibrations*, arXiv 2410.09661v2 as assigned, local ../references/sun--zhang.pdf, printed pp. 5–7. See Theorem 3.1, (3.1)–(3.2), Lemma 3.3, the paragraph before Lemma 3.4 with (3.3), Lemma 3.4 with (3.4), its proof (3.5)–(3.15), and (3.16). Xu–Zhang, *On the Structure of Kähler-Ricci Shrinkers*, local ../references/manuscript.tex, lines 159–208, 233–243 and 259–285. The latter imports Sun–Zhang Theorem 3.1 for a Kähler–Ricci shrinker. The local computation below is a reconstruction of the needed justification. These pages do not explicitly prove a cyclic slice theorem, a Jacobian or Poincaré–Lelong formula, or the extension from the free locus.

## Inputs and choices to keep together

- Sun–Zhang treat the noncompact case of a smooth Kähler–Ricci shrinker of complex dimension n, with ξ = J∇f. Use the same torus, a fixed sufficiently close generator η of an effective circle action, its proper bounded-below moment u = uη with η = J∇u and (3.2), and the same normalized soliton. No Ricci sign restriction is available at this step. The reduction is for each regular value z with nonempty level. Do not restrict to a large positive tail or to a free action. At a regular point the stabilizer has zero Lie algebra and is finite cyclic. This does not make every stabilizer trivial.
- The reduction X_z has complex dimension m = n−1, can have quotient singularities, and carries the reduced orbifold metric ω_z. For every prime divisorial branch B = D_{z,α}, r = r_{z,α} is the order of the stabilizer along a generic point of that component. It is a positive integer, greater than 1 for genuine branching, and can vary by component. The orbifold cone angle there is 2π/r. Equation (3.3) assigns the rational coefficient (r−1)/r = 1−1/r. Use this same r throughout the normal action, map, Jacobian, integration weight and coefficient. A special intersection may have a different isotropy. If m = 0 there are no divisors. The unbranched comparison r = 1 has zero coefficient.
- **Printed dimension issue left open.** Page 6 after (3.3) says “complex codimension 2 loci (in X)”. A smooth circle-stabilizer stratum of complex codimension c in X meeting this regular level transversely has real dimension 2(n−c)−1 on the level and 2(n−c)−2 after the circle quotient. Its image has complex codimension c in X_z. On a smooth fixed locus of the stabilizer, both η and Jη are tangent, and du(−Jη) = |∇u|² > 0 on this level. Thus the usual divisorial branch computation uses c = 1 (real codimension two). A complex codimension two stratum alone does not supply such a divisor. No correction was agreed. Keep the printed assertion distinct from a conditional calculation at an already given generic divisor. Do not certify the disputed identification on the strength of that calculation.

## Local mathematical expectation

At a generic smooth point of a chosen branch away from crossings, the required transverse model is a finite holomorphic quotient with faithful cyclic action on one complex normal line and trivial action on the tangent directions. In adapted coordinates (t,y) upstairs and (x,y) downstairs it has
```
A = {t = 0},    B = {x = 0},    q(t,y) = (t^r,y).
```
The normal character must have order r. A generator can act by any primitive r-th root, or equivalently one can rechoose the generator. A full passage from regular reduction to this model needs the stabilizer representation, effectiveness on the normal line, local linearization and the identification with the actual quotient near generic points. In the model the normal power is invariant, fibers are the cyclic orbits, and the map has local degree r, with r distinct sheets off B and one point over each point of B. A calculation starting with this model can be useful independently. It has not thereby constructed it from η. Distinguish existence at generic points from a formula at every singular point or a globally chosen coordinate.

For every such r and every tangential dimension m−1 including zero, the complex differential is diagonal with normal entry r t^(r−1) and identity on tangential vectors. The first coordinate vanishes to order r along A, the complex Jacobian determinant to order r−1 with unit r. In general volume coordinates there may be an additional nonvanishing holomorphic factor. The real volume multiplier is the squared modulus
```
|Jac_C q|² = r² |t|^(2(r−1)) = r² (|x|²)^(1−1/r)    (x=t^r, off A).
```
At zero handle r = 1 and r > 1 directly. Logarithms, division by the Jacobian and inverse branches apply only off A unless interpreted by an integrability argument. A general change of coordinates preserves the order and contributes a smooth pluriharmonic log of a squared holomorphic unit. Equivalently q*B = r A and the ramification divisor is (r−1) A, which accounts for the **fractional** downstairs coefficient. A pointwise zero of a derivative alone does not give its order, the determinant of a whole chart, or the quotient degree.

## Intended client and scope for currents

1. On a genuine local reduced chart as above, use a single upstairs smooth positive volume density Ṽ of the lifted metric and the downstairs density V of the same ω_z on the unbranched locus. Use matching coordinates, so Ṽ = (V ∘ q) |Jac_C q|². Thus in the displayed model
   ```
   log V = ψ − (1−1/r) log |x|²,     ψ ∘ q = log Ṽ − log(r²)
   ```
   off the branch. The nonsingular part descends from an invariant smooth function upstairs, and need not be smooth in x downstairs. Prove the locally integrable interpretation and handle that part as a distribution too. In particular a smooth equality off the branch does not determine the supported term.
2. With Ric = −i∂∂̄ log V as in (3.7) and i∂∂̄ log |x|² = 2π [B], the contribution is **+2π(1−1/r)[B]**. Equivalently, in a degree r chart the local identity for the Ricci current reads
   ```
   Ric(ω_z) = (1/r) q_* Ric(ω̃) + 2π (r−1)/r [B].
   ```
   Here q restricted to A has degree one in these coordinates, whereas ordinary smooth volume is counted on r sheets. In applying pushforward one needs a proper local chart over a suitably small neighborhood, the change of variables and distributional derivative rules. For every compactly supported smooth test form β of bidegree (m−1,m−1) in this chart the correction is 2π(r−1)/r times the integral of β over B. This normalization tests both sign and multiplicity. For r = 2 it is π times that integral. An equivalent argument via canonical divisors alone still needs an analytic identification for a current claim.
3. The client combines all components with the smooth free-locus formula (3.5)–(3.15), including the vanishing of C from (3.2), to get the actual global (1,1)-current equality
   ```
   Ric(ω_z) = 2π δ_{D_z} + ω_z − z ∂_z ω_z
                + i∂∂̄(−f + log |∇u|²).
   ```
   The horizontal forms, level variation and descended potential refer to the same reduction. In particular |∇u|² is positive on the regular level. Show that the other current terms have the asserted extensions, the local expressions agree, and no residual current survives on the remaining higher-codimension set, including crossings and quotient singularities. This can use an appropriate chart or support argument with its hypotheses verified. Equality on the free locus, or even the generic divisor coefficient, does not alone give this statement. It is needed in the passage to the log pair (3.16) and ultimately the polarized Fano fibration in Xu–Zhang §2. It does not by itself prove (3.16), Theorem 3.1 or the Xu–Zhang targets.

A conditional lemma may discharge an individual step above without discharging the others. The comparison should specify exactly which hypotheses are supplied, which conclusions are proved, and which links to the actual regular reduction and to the current remain to be made. No candidate has been examined at this stage.
