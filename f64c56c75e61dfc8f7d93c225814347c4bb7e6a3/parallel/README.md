# P2.4 varifold proof timings

On LeanGeometry `508ac1576473d212e32b95106320dfc66216407e`, one prover
solved three pairs of lemmas first. Three fresh provers then took one
pair each. Each pair concerns weight and local finiteness under restriction
(A), addition (B) or mapping a finite measure to positions and planes (C).
Both groups used the same signatures and a seventh proof combining all
three operations. Lean 4.36.0 used prebuilt imports on four CPUs with
16 GiB and two compiler slots. Both joint clients passed.

Run `python3 -B report.py` here to recompute the archived measurements.

| Measure | One prover | Three provers |
| --- | ---: | ---: |
| First worker start through joint pass, seconds | 61.677 | 56.370 |
| Worker windows summed, seconds | 60.156 | 110.849 |
| Joint invocation through pass, seconds | 1.492 | 1.537 |
| Invocations including joint check | 6 | 7 |
| Nonzero exits | 2 | 3 |
| Compiler CPU, seconds | 10.301 | 11.339 |
| Gate wait, seconds | 0.006 | 0.007 |

Use monotonic times in the six `trace.jsonl` files. Each worker window ends
at the last solo check or team handoff and includes waiting. Team starts
span 16.40 s, from A at 17359.566921763 to C at 17375.968245619.
The `repeat` column counts nonzero exits. Sum each gate field by arm.
The largest individual peak memory reading is in MiB. It cannot establish
the team's peak memory. Relative to solo, elapsed time decreased 8.6%,
worker windows increased 84.3% and compiler CPU increased 10.1%.
One warm run per arm in fixed order excludes setup, dispatch before the
first start, independent review and release. Model usage is unknown.

## Untimed follow-up

The project roadmap attributes three team repairs to an unused
`BorelSpace E` parameter. The original timed traces retain exit codes
without the failed drafts or their diagnostics. A separate replay at
`b2b2d4f2dcabf470aac7c504764ba3506c2b57c5` tested that explanation.
`replay/Control.log` records three errors after substituting `measurable_fst`.
The shared proof of measurability via `continuous_fst.measurable` preserved
the seven signatures. `replay/Shared.log` gives the same axiom output as both
original joint logs. `replay/Weaker.log` prints the seven revised signatures.
Only restriction and mapping of local varifolds and their joint client need
`OpensMeasurableSpace E` in these proofs. The replay measured no speedup.

## Archive provenance

* `trial.zip` SHA-256 `a0ed9d65edde5aac199e24cfc6754ef5154551a82a9ba2602a9c8f260ee6cad7`.
  The traces and report script are byte copies. In `gate/log/2026-12-21.jsonl`
  only the 13 timed calls remain. File labels use the relative prefix `trial/`.
  Only result, wait, run, CPU and memory fields accompany each label.
* `shared-projection.zip` SHA-256 `879aeb813308bbd6e41257de79a163bb6962967f98706cee148c510531e11ed0`.
  The three logs under `replay/` are byte copies. The replay input matched
  the timed team's joint source. This extract supports arithmetic and log
  inspection. It omits proof files and launch scripts.
