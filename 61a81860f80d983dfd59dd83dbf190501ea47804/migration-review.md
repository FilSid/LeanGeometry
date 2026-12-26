# Independent review of the Ilmanen extraction

**The mathematical extraction meets the phase 1 design. Acceptance remains pending.**
I reviewed 40 changed library files against `6230611fd2cc03ed4a32dbb502b2986fc4a7aa3f`,
including nine new files. I authored separate first-variation and Brakke tests and
did not implement the migration. I ran no builds for this review.

## Statements and implementation

I compared the public source blocks in the diff and followed their public imports.
All 42 moved declarations from 11 files keep their names and are reachable from
their original defining modules. I independently traversed the expression trees
in `abi/old.jsonl` and `abi/new.jsonl`. The 42 types and 16 available definition
or abbreviation bodies match after aligning universe parameters by position and
ignoring generated binder hygiene suffixes. I also checked the smooth flow
structure, its constructor and normal velocity, and the two general material
variation and transport statements. The dumps exclude theorem proofs.

The full trace and normal projection remain intact. The integrated vector MCF
proof specializes the arbitrary-velocity derivative by uniqueness on the cutoff
support. It still assumes the full vector equation. The smooth flow definition
still allows tangential velocity. Surface multiplicity, strong versus approximate
tangency and the explicit derivative hypothesis for squared cutoffs remain intact.

## Dependencies and client risk

Counting local modules including each entry and all import kinds, smooth MCF
drops from three Ilmanen modules to zero. Its Basic entry drops from six local
modules to two. None of the ten destination modules depends on Ilmanen.
The broad varifold entry now exports the general theory and keeps all 53
Ilmanen dependencies through the immersed-surface result. The root retains its
previous public local imports. PaperLib remains opt-in.

Narrow imports lose collateral exports. Users of Basic needing chart variation
should import `Geometry.Submanifold.Variation.Chart`, and users of Variation
needing the two vector MCF corollaries should add `MeanCurvatureFlow.ChartArea`.
Clients of `Compat.Rectifiable.Surface` relying on the old integrality theorem
need `Ilmanen1995.IntegralSurfaceVarifold`. The Gaussian chart test now imports
the power differentiation rule directly. These cases limit compatibility claims.

## Checks still required at review time

Five new clients are registered, including isolated root and varifold imports.
`IlmanenFoundations` combines six historical imports, so a re-export missing
from one path could be supplied by another. Check the original paths separately,
especially the chart results. Confirm paper-index links, the strict downstream
build, registered tests and both transitive axiom audits. The
extraction supplies no new proof of Ilmanen Theorems 1, 2 or 4. The corrected
Theorem 3 range remains `0 < ε ≤ 1`.
