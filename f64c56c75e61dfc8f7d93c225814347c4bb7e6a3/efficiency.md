# Where time went in the unit tangent transfer pilot

Both arms reached a strictly checked proof in about seven minutes. The client, written checks, transfer
to review and blind review took another **542.03 s in A and 675.65 s in B**, or **56.65% and 61.57%** of
elapsed time. Try preparing the client and independent review criteria earlier. The data establish no
gain in research speed.

## Time to the same pilot decision

Pilot paths are relative to `pilot/` in evidence commit `5f13d4957be2f9ca9d61eeef247a6edd44f224b4`. See
`harness/protocol.md`, `harness/prompt`, `record/draw.json` and `labs/<id>/`. A ran first (`16333b`,
`78d344`, `70c15d`), then B (`e6b978`, `a4d5ed`, `7684e4`). Each used one researcher at a time, a fresh
successor and a blind reviewer. Both passed without review rework. The shared host had a four-vCPU
quota and 16 GiB limit. Each run used three Lean threads, empty project outputs and prebuilt upstreams.
One pair and different optional reviewer probes limit inference. Independent-machine recovery was untested.

The rows partition seconds from initial allocation to reviewer session exit. The command columns are
subsets of those intervals, counting overlapping timestamps once and omitting the two daemon lifetimes.
They include asynchronous work.

| Interval ending at | A elapsed | A commands | B elapsed | B commands |
| --- | ---: | ---: | ---: | ---: |
| First checked estimate | 166.85 | 25.10 | 227.25 | 45.50 |
| Unchanged prefix rechecked after restart | 92.75 | 20.37 | 94.38 | 21.05 |
| Full proof checked in fresh Lean | 155.19 | 27.18 | 100.00 | 21.74 |
| Direct client passed | 117.72 | 12.40 | 120.93 | 12.51 |
| Research submission finished | 91.10 | 0.04 | 81.64 | 0.03 |
| Reviewer session started | 33.33 | 0 | 28.76 | 0 |
| Reviewer exited | 299.88 | 49.56 | 444.32 | 48.87 |
| Total before rounding | **956.82** | **134.66** | **1097.28** | **149.70** |

Research took 623.61 and 624.20 s. B took 60.40 s longer to reach the first estimate and 55.19 s less
from replay to full proof. A normalized inside its estimate. B normalized later. The 144.44 s review
session difference exceeds the 140.47 s overall difference. B's reviewer also tested an unconditional
positive-dimensional example and retried a rejected long write. The records cannot allocate specific
seconds to either cause. Before candidate reveal the reviewers spent 58.02 and 85.87 s in session
(`record/*.reveal`). One testable change is to overlap independent reconstruction with research while
withholding the submission until the criteria are fixed.

Metered commands covered 14.07% and 13.64% of elapsed time. Even deleting every such interval while
holding all other time fixed gives only `T / (T − command union)` ≈ 1.164× and 1.158×. This bound
concerns only that substitution. Better mathematics may remove whole iterations. Search, reading,
drafting, inference, communication and transport overlap. After full proof, 92.39 and 95.01 s elapsed
before the first client invocation. The logs cannot identify net blocking time or divide these gaps by
activity.

## Repeated work and reuse

* Both had the same baseline `f919e7f`. The proposed bound on the ball of radius Rr and the plane test
  already appeared in `roadmap/gmt-and-mcf.md` at `b22f375`. Both adapted support localization from
  `LeanGeometry/GMT/Rectifiable/Density.lean`, used Mathlib's `setIntegral_sdiff` and
  `norm_setIntegral_le_of_norm_le_const`, and called `hasUnitTangentAt_plane` from the existing library.
  The related unmerged Tau Ceti estimate was unavailable on the pin. This compares two ways to implement
  a known route. There is no observation without prior knowledge.
* The two `Probe.lean` files share eight distinct queries out of 19 and 14 `#check` lines, including the
  same unknown `CompactlySupportedContinuousMap.norm_coe_le_norm`. A used compactness of the range. B
  used `HasCompactSupport.exists_bound_of_continuous`. Both corrected simplification of `id` in dilation
  and an underspecified `measure_mono` target in the client. Keep an example of the checked call. Test
  one transfer interface against the next chart application.
* Both saved estimates survived byte-for-byte and were used after restart. Initial exit to successful
  replay was 73.43 and 76.65 s. Both tried the last command before building imports. The follow-up at
  `16735fa` records the narrow build and search-path order. No uninterrupted control measures net restart
  cost.

Of 60 and 71 commands, 8 and 9 returned nonzero. Classifying each by its first cause in `events` and
`t-*.out` gives the following totals across arms.

| Nonzero category | Count | Command seconds |
| --- | ---: | ---: |
| Expected absent daemon | 2 | 0.15 |
| Discovery probes with unknown names | 2 | 22.00 |
| Missing import on restart | 2 | 14.20 |
| Estimate or limit draft diagnostics | 5 | 25.35 |
| First client elaboration | 2 | 13.43 |
| Review search path shadowing | 2 | 5.98 |
| Review package name quoting | 2 | 0.12 |

The 81.24 s include useful probes. Time spent interpreting errors and revising drafts was unmetered.
Recompute with `summary.py`, `milestones.py` and `compare.py`, whose outputs matched `metrics.json`,
`times.txt` and `post/compare.txt`. Join `commands` to `timing` by start stamp, intersect intervals with
consecutive milestones, and use raw statuses, including the failed import corrected in A’s hand log.
Estimated command CPU was 141.41 and 143.56 s, omitting the ambiguous B stop CPU. The broader cgroup
counters through cleanup were 152.78 and 204.35 CPU s. Neither covers model compute. Provisioning,
post-run replay, formal acceptance and CI are outside the measured decision.

## What can scale

A used Lean, Lake and search. B also consulted research, retrieval, naming and workflow skills and ran
the shared checker. Neither used Beam, so this pilot cannot assess it. B's restarted checker took 15.807
s to load and 0.326 and 0.332 s on two edits. In the separate six-version comparison (`record/extra`),
warm medians were 0.157 s shared, 1.535 s with the Lake path resolved once and 4.467 s with fresh Lake
each time. Including setup and teardown the totals were 15.62, 15.18 and 29.64 s. All 18 expected
outcomes matched. Prefer an existing session for many edits and a verified path for short batches. In
`docs/agent-feedback.md` at `f64c56c`, the earlier 248× warm figure concerned an internal API. The strict
follow-up measured 47× on warm edits and 3× over twelve checks.

The varifold trial at `508ac15` compared one prover against three on three independent pairs and one
joint client, with two compiler slots. Wall time fell 8.6% (61.677 to 56.370 s) while summed worker
windows rose 84.3% (60.156 to 110.849 s) and compiler CPU rose 10.1% (10.301 to 11.339 s). The last
worker began 16.40 s after the first. Gate waits totaled 6 and 7 ms. All three workers fixed the same
unused Borel assumption. A later untimed replay shared one projection proof and separately tested weaker
assumptions. Share a checked interface before splitting independent work. Extra slots could recover at
most the observed queue wait if all else stayed fixed.

See [the retained source traces and calculation](parallel/README.md) and the
[original account](https://github.com/FilSid/LeanGeometry/blob/f64c56c75e61dfc8f7d93c225814347c4bb7e6a3/roadmap/agent-workflow.md#first-parallel-proof-trial).
This single warm, solo-first comparison excluded setup, initial dispatch, independent
review and release. Worker windows include waiting.

For scale, **100×** faster than A on this one objective would allow just 9.57 s through review,
less than the observed 15.82 s to A’s first session. A long-run throughput goal needs a separate test.
Preselect equivalent unseen mathematical tasks and freeze the same acceptance
standard, pins, resource limits and cache conditions. Match model and reasoning settings and randomize
order across independent machines. Count each accepted objective once. Compare time to equal acceptance
and accepted objectives per wall hour at fixed resources. Also compare objectives per model cost and per
CPU-hour, including failures, aborted work, review and integration. Report timeouts as censored and model
usage as unknown when absent. Record first-use costs and later reuse separately. With upfront cost F and
saving s per comparable use, reuse pays for itself after more than F/s uses if s is positive and
maintenance is included. Both quantities remain unknown.

## Reading the critical path

The time from allocation to reported localization was 36.384 s and 54.322 s. Initial dependency
builds completed at 41.992 s and 47.704 s while the researchers read. A reached a strict estimate
on its first mathematical draft after the probe. In B, ambiguous set names, a tactic failure and an
unused finite-dimensional assumption required two revisions. The first new checked step after the
unchanged prefix took 124.18 s and 94.92 s respectively. B resumed a cold checker while exploring,
then switched back to a fresh process. B's `labs/a4d5ed/events` reports roughly 22 s, 37 s and 31 s
for three transport round trips. These are participant observations overlapping work. Adding them to
the totals, subtracting them as pure wait or treating all unexplained time as reasoning would be unjustified.

The study reached submission at a ratio A/B of 0.9990 and ended at 0.8720 through pilot review.
Blind review here stops before integration and release. A perfect elimination of the whole pre-review
interval at the observed downstream times would give only 2.87× and 2.32× on this pair. This thought
experiment shows why client preparation, independent reading and transitions matter. It cannot
predict the effect of changing the task or reusing accepted theorems.

### A cheaper next observation

1. With the existing independent reviewer, freeze expected uses and a distinguishing failure case
   early. Where independence permits, reconstruct them while the author works. Separate that setup
   from time spent on the submitted proof. Keep separate fresh tests and the same audit.
2. A single owner can carry a short dependent chain from the estimate to the limit. For a longer
   project, schedule separate mathematical questions once their shared definitions and a sample call
   check. For competing proofs sharing a prefix, one owner can try candidates in the same Beam
   session, check the input again and strictly check the selected source. This is a proposal for
   ordinary work. Blind trial arms and independent reviewers cannot share exploratory state.
3. Four concurrent agent slots were available during this retrospective, including the lead.
   This limits instantaneous fan-out. No evidence identifies that cap as a critical wait in the solo
   arms. Compiler queue times measure a different resource. Startup skew and duplicate repairs matter
   before adding more workers. Count work discarded after duplicated search or proof as a cost.
4. On the next unrelated goal, use existing commits, first successful applications, logs and review
   decisions. Compare a direct use of an old result with the best available alternative at the same
   pins and assumptions when one exists. Distinguish merely finding a name from eliminating a proof.
   A reused counterexample can reject a faulty plan even without supplying a lemma. Keep that finding,
   leaving speculative time avoided unpriced. A no-restart comparison is needed for net recovery cost.
   No additional reporting form is required.
