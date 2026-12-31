# Regular circle reduction at the 30 December 2026 pause

The [31 December 2026 milestone](BranchPause.md) supersedes the
status and restart point below. This earlier record remains available
for its mathematical details, local files and historical checks.

**Paused by the author.** Development stopped after SZ55. The mathematical
revision is `f2eee92afa0d4cf68214a069b37f5dab66906264` on
`feat/xu-zhang-kahler-shrinkers`, based on
`47237b412871b993ccf3679e06c352b8523724b0`. Later documentation commits
record the same Lean tree. There is no authorization for a PR or merge.
All four paper claims remain unfrozen.

The batch establishes the **smooth Ricci identity on each uniformizing
chart** and local results needed for its branch term. The next mathematical gap is passage to currents on the actual
quotient, including points with several incident branches. The external
structure theorem and the noncompact topology theorem are open. The
[older pause](LocalPause.md#remaining-mathematics-and-paths-tried) and
[earlier route](Roadmap.md#earlier-analytic-route-through-96f3c171)
explain why the previous product proof does not supply them.

## Restart after authorization

1. Read the actual worktree's [AGENTS.md](../../AGENTS.md) first. Check
   `git status --short --branch`, `git rev-parse HEAD` and the upstream.
   Keep local changes, the existing worktree, Lean 4.36.0 and all pins.
   Use `python3 scripts/focus.py papers/XuZhang-Shrinkers/Roadmap.md "Current task"`
   here and after each compression. The helper is local. The same section
   is [readable directly](Roadmap.md#current-task).
2. Read [source order](Reviews/SourceOrderExpectationLocal.md),
   [scope of the prior result](Reviews/SourceOrderCurrentLocal.md),
   [expectations](Expectations.md), [prerequisites](Prerequisites.md) and
   [review index](Review.md). Independent reviewers first record their
   own expectations from the actual sources before seeing candidates
   or reports. Use the local `../references/manuscript.tex` and PDF,
   `sun--zhang.pdf` v2, pp. 5–12, `berndtsson.pdf` and `li--zhang.pdf`.
   The source index identifies the versions. Scratch text extractions
   can lose signs and fractions.
3. Inspect the registered clients for
   [the chosen circle](../../test/LeanGeometryTests/ShrinkerSolitonCircle.lean),
   [smooth Ricci](../../test/LeanGeometryTests/ShrinkerCircleRicci.lean),
   [the branch chart](../../test/LeanGeometryTests/ShrinkerCircleBranchModel.lean),
   [its Jacobian](../../test/LeanGeometryTests/NormalPowerMap.lean) and
   [the weak Hessian](../../test/LeanGeometryTests/PoincareLelongCoordinate.lean).
   Read the precise scopes below before using the statements.
4. Confirm the configured gate, paths and run attribution before any
   Lean invocation. The local wrappers `../scratch/xzcheck`,
   `../scratch/xzbuild` and `../scratch/withenv` share five compiler
   slots. Use `../experiment/mega` for premise search and check signatures
   against pinned sources. In this run the main agent and fresh reviewers
   used Max, with up to eight concurrent subagents including reviewers.
   Any future scheduling follows the author's instructions then in force.
   The integrator owns import builds, registration, caller checks,
   joint audits and small scoped commits.

## Mathematical record

All the steps below precede the desired splitting. They require no
assumption that Ricci is nonnegative. Application to Xu–Zhang 1.2
will use that hypothesis later. The independent assessments and
their revision limits are in [Review.md](Review.md).

| Items | Result and source scope | Revisions |
| --- | --- | --- |
| SZ0 | The quadratic drift inequality and upper distance supports give real and complex scalar nonnegativity for complete preconnected Kähler shrinkers, including dimension zero, at every positive scale. This is the Kähler use of Lemma 2.2. | [Scalar](../../LeanGeometry/Bridges/Kahler/ShrinkerScalarNonneg.lean) `39344ee7` |
| SZ1–2 | Finite coverings, compact simple connectivity and complete holomorphic flows. Compact topology uses a weighted Dirac obstruction. | `bd76ff61`, `c71d5c0c` |
| SZ3–5, 7–11, 14 | Properness, normalized Hamiltonians, the closure of the rotated gradient, absence of small subgroups, torus, primitive directions and a covering criterion. For a single orbit traversal the proof descends fixedness from a minimum in a fixed component. | [Torus review](Reviews/sz02/R-SZ3-Reconciliation.md) through `d9c0f0d1` |
| SZ12–26, 31 | Equivariant Darboux models, local convexity, proper closed convex moment image and the perturbation estimate in Lemma 3.3. Connected levels on covers, regular values and finite cyclic stabilizers for the selected effective circle. | [Moment map](../../LeanGeometry/Bridges/Kahler/ShrinkerSolitonTorus.lean) `19c77a2f`, `e227f296`, [circle](../../LeanGeometry/Bridges/Kahler/ShrinkerSolitonCircle.lean) `ad037c1b` |
| SZ27–30, 35 | Proper orbit models, finite holomorphic linearization, complex flow boxes and real level graphs give faithful finite charts of the ordinary quotient at every regular orbit. | `3740a7a1`, `bfcd7e59`, `29e8d9ad`, `67848f45`, `ef39a628` |
| SZ32, 40, 46, 49, 55 | Dense free orbits, generic pointwise stabilizers, linear reflection coordinates, the actual branch power model on a relatively open dense set and its complex Jacobian. | `ede3c1f6`, `e87a1ec7`, `f35a5b45`, `7770dc56`, `34ea208b` |
| SZ33–34, 36–39 | Positive Schur complement, restriction to a real section, density potential, holomorphic pullback, pluriharmonic log Jacobian and cancellation of the two trace terms. | `dafd9de6`, `86c3d75d`, `0b8f71d7`, `fcd0d1e1`, `72544c22`, `d6385082` |
| SZ41–42, 44–45, 47 | Equivariant changes of chart at common orbits, phases, heights, linearly identified stabilizer actions, real level pairing and invariance of the reduced form. | `7c4390b2`, `bb3b1ff7`, `bd390c41`, `745c91a1`, `a45ea9db` |
| SZ43, 48, 50 | The actual level derivative and smooth Ricci formula, with a unit-scale shrinker client. | `9a828dff`, `dad87358`, [Ricci](../../LeanGeometry/Bridges/Kahler/ShrinkerCircleRicci.lean) `839646f1` |
| SZ51–52 | Planar Poincaré–Lelong and the weak Hessian of a first-coordinate logarithm, including mixed components. | `d098edf5`, `81e0d764` |
| SZ53–54 | Local holomorphic orbit-line multipliers, metric and curvature. Continuous correction on the ordinary orbit space with smooth pullback. The proof of `gradient_smul` is unchanged and now public. | [Orbit line](../../LeanGeometry/Bridges/Kahler/ShrinkerCircleOrbitLine.lean) `cc16856a`, [correction](../../LeanGeometry/Bridges/Kahler/ShrinkerCircleRicciCorrection.lean) `f2eee92a` |

### The available equations

For a noncompact connected shrinker, `hs.exists_regular_hamiltonian_circle`
gives one effective circle preserving the form and potential, with a
proper normalized Hamiltonian `u`. Every sufficiently small positive
level is attained, compact, connected and regular. The order bound is
uniform on a fixed such level. The last implication requires simple
connectivity of the **ordinary** orbit quotient of one such level.

Let `C` be a chart at an orbit in the regular level `t`. Write
$D= i\partial\bar\partial$ for `KAWA.localDDC`,
$q=|\nabla u|^2$ and $\psi=\log q-f$ restricted to its real section.
The ambient Hermitian determinant in the flow coordinates is $q/2$
times the reduced determinant. The derivatives of the pulled-back
density potential along the real and imaginary orbit directions are $0$ and $-2at$ on
the section. Hence the correction is fixed by (3.2), with no free
additive constant in the coefficient of the variation.

* `C.reducedRicci_eq_height` gives
  $\mathrm{Ric}_{U}=a\omega_t-at(2D y_t)+D\psi$ throughout the uniformizing
  open set, including points with isotropy.
* `C.eventually_reducedRicci_eq` gives the actual derivative
  $\partial_t\omega_t=2D y_t$ and the resulting Ricci formula near
  the chart center. This neighborhood qualification matters.
  At $a=1$ the two coefficients are $1$ and $-t$.
* `C.exists_orbitLine_transition` gives the holomorphic multiplier
  $g\exp(-i B)$ with metric $\exp(-2y_t)$. Its real curvature
  $2D y_t$ agrees with the derivative near the center. The formula
  for `circleRicciCorrection` gives a continuous $\psi$ downstairs.
  Smoothness was proved for its lifts.

The calculation follows the potential and volume argument of
Sun–Zhang pp. 6–7 in straightened coordinates. The manuscript uses
$dd^c=2D$. The file proves the smooth identity directly using (3.2)
and the section height. It does not provide separate statements for
every displayed intermediate equation (3.5)–(3.15).

### The gap between the two local calculations

At a generic branch the stabilizer order is $r>1$. The quotient chart
is locally modeled topologically by $(z,w)\mapsto(z^r,w)$ and the
normalized holomorphic power map has complex Jacobian $rz^{r-1}$.
Its transverse order is $r-1$ along a transverse analytic curve.
On p. 6 the supplied
PDF describes complex codimension two in X. The reflection model has
complex codimension one in the transverse chart, hence real codimension
two there. The printed wording needs clarification. No change to the
source has been assumed.

For a compactly supported real $C^2$ test $\varphi$ on $\mathbb C^{m+1}$,
the pairing of $\log |z_0|^2$ with $D\varphi(u,v)$ equals

$$
2\pi\,\operatorname{Im}(\overline{u_0}v_0)
\int_{\mathbb C^m} \varphi(0,w)\,dw.
$$

The measure is product Lebesgue measure. The proof uses the pinned
TauCeti planar Newtonian kernel for the negative Laplacian, then
Fubini and integration by parts. Its client applies the scalar
coefficient $1-1/r$ to a coordinate logarithm with a locally integrable
background. The identified generic order still has to be related to
the **coarse volume density**. Establish its change of variables, the
appropriate multiplicity and the locally integrable regular part.
Justify all complementary test forms, transition invariance, the
integration current of each divisor and absence of residual terms on
higher codimension strata. A formula on the free locus alone leaves
the branch mass undetermined. The target at unit scale remains

$$
\mathrm{Ric}(\omega_t)=2\pi[ D_t ]+\omega_t-t\partial_t\omega_t+D\psi.
$$

The global divisor of (3.3), the analytic quotient, angle statement,
klt assertion, line bundle and positivity in (3.16) remain open.

## Preserved work and unproved steps

Only searches and plans exist for SZ56–58. No new proof was started for
these items. Keep these identifiers on resumption. None of the following
calls or proposed compositions is certified by this pause.

* **SZ57, local integration by parts.** The first analytic input to try
  is `TauCeti.integral_lineDeriv_mul_eq_neg_of_contDiffOn` twice, with
  support inside the chart. The candidate is in
  `TauCeti/Analysis/Calculus/LineDeriv/IntegrationByParts.lean` at line 456.
  Use the direction convention of `PoincareLelongCoordinate`, the
  private `ddc_eval` and `deriv_eval` calculations and the public
  `integrable_mul_localDDC`. Both integrals must exist for an open
  domain, a real function smooth only there and a compactly supported
  real test inside it. A cutoff equal to one near the support is a
  possible way to localize. The smooth Ricci identity and the continuous
  correction supply the intended geometric client.
* **SZ58, non-coordinate hyperplanes.** See
  `../scratch/sz02/SZ58-resume.md`. For a complex linear change of
  coordinates $e$ and $\ell(z)=(ez)_0$, account for the absolute inverse
  real determinant, transform both vectors by $e$ and the test by
  $e^{-1}$. Check
  `Measure.map_linearMap_addHaar_eq_smul_addHaar`,
  `KAWA.extDeriv_dC_comp_complex` and
  `integral_log_normSq_firstCoord_mul_localDDC`. Prove independence
  of the equation of the hyperplane. Finite sums over reflecting
  hyperplanes are candidates for the ramification term upstairs.
  This still needs comparison with the intrinsic pairing downstairs.
* **SZ56, line descent.** The existing bound in
  `exists_bound_stabilizer_circleLevel` suggests taking the factorial N
  of the bound on the chosen level. Test `Nat.dvd_factorial` and
  `pow_card_eq_one'` for the character. For representatives satisfying
  $g\cdot\sigma_C(z)=\sigma_D(v)$, investigate the Nth power of
  $g\exp(y_D(v)-y_C(z))$ as a transition on the orbit quotient.
  Prove independence of the lifts using `C.smul_eq_iff` and height
  invariance, prove the triple cocycle and compare with the holomorphic
  multipliers of SZ53 via `C.exists_equivariant_transition`. Ordinary
  local trivializations and the Hermitian metric still need assembly.
  `VectorBundleCore` is a possible topological interface. A holomorphic
  structure and the identification as a rational Cartier class require
  further arguments.

### Alternatives considered and local files

All scratch paths here are relative to the repository root. The source
of truth for completed proofs is the committed Lean tree. Drafts can
have old names or failed experiments. They are outside all imports.

* The representation construction in SZ4 uses pinned TauCeti. SZ6's
  alternative character separation route is preserved in
  `../scratch/sz02/SZ6.md`, `SZ6Pontryagin.lean`, `SZ6Dual.lean` and
  `SZ6Lie.lean` in the same directory. It would require a separate
  provenance and dependency review. No Stacks code from these probes
  was added. The Schwarz displacement argument supplies absence of
  small subgroups. The Hamiltonian construction avoids assuming simple
  connectivity of the whole space.
* The pinned smooth reduction theorem requires freeness. Regular levels
  can have nontrivial finite stabilizers. The later TauCeti orbifold
  source has different pins. The local finite-slice construction retains
  the actual isotropy. See `../scratch/SZGlobalCandidates.md`,
  `../scratch/sz02/SZ6.md` and [external reuse](Prerequisites.md#additional-candidates-for-sunzhang)
  for the MMP, Stacks, reduction and algebraization investigations.
  No compatible imported theorem for the full log pair or the analytic
  to algebraic comparison was established.
* `../scratch/sz02/` contains the item handoffs `SZ*-handoff.md`, notably
  SZ33, 38, 45, 52 and 54. `dens.lean`, `cric.lean`, `SZ52joint.lean`,
  `SZ53Combined.lean`, `SZ54pre.lean` and `SZ55Power.lean` are working
  copies. `R-SZ*-*` contains original review notes, probes, hashes and
  logs. The files `s*.lib`, `s*.tests`, `s*.build` and `s*.audit`
  are per-item records. Some indices have mnemonic suffixes, and their
  scopes overlap. The `pause/` subdirectory holds the final inventories
  and verification scripts. Original local handoff edits and the
  [older draft inventory](LocalPause.md#local-work-preserved) are preserved.
  The scratch area and experiment records are outside the pushed worktree.

### Later source obligations

1. Prove compactness of the entire zero set in Sun–Zhang Proposition
   3.5 on p. 7. Compactness of individual components
   is insufficient. Handle critical levels and the changes of log pairs,
   the uniform log discrepancy bound, big complements and volume
   argument of Lemmas 3.7–3.8. Establish high-level stabilization,
   projectivity, nefness and semi-ampleness. Extend the proper map,
   construct homogeneous sections by the required estimates and obtain
   the equivariant embeddings (3.17)–(3.18) and Stein factorization.
   Identify the resulting polarized Fano fibration of the same X,
   its sheaf identity, relative anticanonical ampleness, torus, weights
   and quasi-projectivity. Also supply the compact Fano case.
2. For Proposition 3.10 the small regular quotient still needs its klt
   weak Fano geometry and ordinary simple connectivity (the use of HM07
   on p. 12). Connectedness of the levels on covers, control of orbit
   stabilizers and the conditional implication in SZ24–26 do not imply
   this premise. Keep both inputs independent of preliminary splitting.
3. Return to Xu–Zhang lines 259–303, 539–550 and 778–784. Work over the
   regular locus of that same map. The previous family supplier used
   parallel coordinates. The varying-fiber direct image, descent of the
   potential and currents, rescaled estimates, exact measure equality,
   eigenvalue saturation, Bochner arguments, complete horizontal leaves,
   density and final de Rham splitting remain to be connected in order.
   Retain all complex dimensions and the original potential. The
   [detailed checklist](LocalPause.md#theorem-12-and-the-two-external-inputs)
   records the measure normalizations.
4. Reconnect Corollary 1.3 and the direct deduction of 1.4 from the new
   1.2. The direct 1.4 client at `6ed87c0c` has already been checked
   conditionally. The [singular proof of 1.5](Review.md#theorem-15-at-e7c2ab90)
   and its conventions are unchanged. It still needs current acceptance
   for a freeze, along with the other three claims.

## Verification at the pause

All counts below refer to the Lean tree at `f2eee92a`. Scopes overlap.
The comparison is against `47237b41`. The strict checks used the existing
build cache, the pinned compiler and the local shared gate. All axiom
checks used `test/independent/LibraryAxioms.lean`, with private bodies and
transitive dependencies. The only axioms found were `propext`,
`Classical.choice` and `Quot.sound`.

| Scope | Strict build and clients | Declarations audited |
| --- | --- | --- |
| Revision diff | 100 new production modules and 71 new registered tests, plus test-root registration. Focused build passed, 14,207 jobs. | 1,272, including 605 private |
| Shrinker imports | 1,738 library modules in the dependency closure, including the batch. The project build includes the 836 topic tests. | 23,582, including 13,985 private |
| Whole root project | 2,683 library modules and 1,190 test modules including the roots. The default library and test driver passed together, 25,551 jobs. The separate root import build passed, 25,511 jobs. | 37,434, including 22,812 private |

The import parser found exactly the 100 production modules and 71
individual tests plus the test root in the reverse closure of the new
production files. It found no additional static independent user or
starter example. The wider audit starts with local library and test
module names containing `.Shrinker`, the batch, and the 73 independent
Xu–Zhang clients. It follows imports to local production sources. The
whole-project check includes the singular branch as well.

**Independent clients.** All 87 files listed by
`scripts/check_independent.py` passed separately, including the 73
Xu–Zhang clients, the dependency tests for the earlier smooth route,
the cone client, all three Kähler clients and the named Gaussian
checks. The replay used the script's exact inventory, compiler check,
individual Lean commands with warnings as errors and Gaussian output
checks. Three gated workers kept each client's imports separate.
Passing these clients leaves the source-order objection to the older
smooth proof in force.

The compiler and 15 locked packages, 17 active upstream sample endpoints,
the starter in the root environment, and 15 topic entries across 14
Kähler imports in the wider closure were checked. The new Ricci test
initially lacked `open scoped ComplexOrder`. This was fixed before the
checked commit. In the postprocessing script the unfiltered audit was
initially expected to print module names. It prints only a summary.
The Lean audit succeeded. The corrected comparison checks the source
inventory and count in that mode and uses exact module lists for the
two restricted audits. A second full build and audit reproduced the
first full audit exactly. The union of the 58 per-item lists matches
the Git diff. The tests contain 420 distinct `assert_no_sorry`
checks, including four statements split across lines.

### Reproduction and preservation

From the LeanGeometry root, `../scratch/sz02/pause/` contains
`scope.py`, `scope.log`, `callers.log`, `batch.sha256`, the `affected.*`,
`batch.*`, `joint.*` and `all.*` inventories and logs, `roots.build`,
`clients.py`, `clients.log`, individual client outputs in `clients/`,
`results.txt`, `extra.py`, `extra.log`, `verify.py` and `check-run.py`. The final
inventories come from Lean's parsed import graph and the Git diff.
The original SZ3 and SZ7 joint check used the label `s37` in
scratch. That label was later reused by SZ37. Use the distinct
`s3and7.*` replay for the current versions, and R-SZ3 for the earlier
revision. The joint checks derive their scope directly from the diff.

A local archive under the same directory,
`drafts-through-f2eee92a.tar.gz`, preserves 695 working files including
253 Lean drafts and probes. Its members were read back and compared by
SHA-256 against `draft-manifest.sha256`. Check the archive itself with
`drafts.sha256`. The repository contains the mathematical results and
review reports. Local probes are evidence for their recorded versions
only.

For a future replay, keep a copy of the logs before rerunning any
local script. These are the main commands used by the wrappers.

```sh
../scratch/withenv python3 scripts/check_imports.py $(cat ../scratch/sz02/pause/batch.lib)
python3 ../scratch/sz02/pause/verify.py batch joint roots project
../scratch/withenv python3 ../scratch/sz02/pause/clients.py
../scratch/withenv python3 ../scratch/sz02/pause/extra.py
python3 ../scratch/sz02/pause/check-run.py
```

### Limits of the checks

The [review of SZ49 and SZ55](Review.md#branch-charts-and-the-coordinate-current)
requires a fresh independent judgment before a freeze. SZ53 had a
supplementary review of its local line data. All global claims beyond
the recorded local results need source review of their actual statements,
proof dependencies and real clients. The earlier KAWA retirement-table
comparison is described in the [prior verification record](LocalPause.md#open-verification-and-publication-gates).
This pause did not repeat a historical migration, issue a certificate,
test a fresh toolchain install or run PR or merge CI. Recheck the actual
destination and head before any future authorized PR. No PR, merge or
author confirmation of a freeze is part of this pause.
