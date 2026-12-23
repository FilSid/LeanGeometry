# C1 · Generalized rectifiability iff at 40736215147b127c8bde9fecc8697fa398019575

Original author Hong-Rui. Generalization by Codex /root.
Independent review by Codex P6-BC /root/review_models.

I derived target-general.md before inspecting the changed implementation.
The starting comparison in comparison-original.md applies unchanged to the
two Grassmannian adapters. The only changed files since 264de5e3c42f1ccb393d8792227fb0087e05295c
were LeanGeometry/Compat/Rectifiable/Surface.lean and its registered test
test/LeanGeometryTests/RectifiableCompat.lean. The test now calls both
directions at the broader type.

## Statement

For every E : Type u, with exactly NormedAddCommGroup E, MeasurableSpace E
and BorelSpace E, and every A : Set E, the two full predicates agree.
These are the instance inputs of the local definition itself. The norm
induces the extended metric used in TauCeti. No separate hypothesis
of finite dimension, completeness, real multiplication, set measurability,
local finiteness or positive area occurs. This is as general as the local
definition permits. The two parameter spaces and the Hausdorff dimension
remain two. TauCeti's bare Borel extended metric targets beyond the local
definition have no asserted local counterpart.

The previous statement follows by specialization in any finite-dimensional
real normed space with the Borel structure, and in particular in the
Ilmanen setting of an inner product. Specialize.lean checks both and gives
a direct use with every new instance argument explicit. Usual inferred
calls are unchanged. Source code spelling out all arguments with @ and
passing the two deleted class parameters would have to omit them. A search
of tracked Lean sources found no such use.

## Proof

Lines 23–34 are unchanged. The forward proof uses only Lipschitz stability
and countable unions in the Borel extended metric target. The finite ranks
still used to build a continuous linear equivalence e are those of the
parameter planes, not E.

Lines 35–51 now extract the actual TauCeti witnesses and choose one scalar
Lipschitz bound per patch. For each natural i the function f i has domain
the subtype D i. Mathlib's Function.extend along Subtype.val fills points
off D i with zero. Its application lemma for injective functions shows
that restricting the extension F i to D i is exactly f i. Any choice of
preimage on the image is forced by injectivity. The Lipschitz bound is
transported by lipschitzOnWith_iff_restrict solely to D i. The proof
does not claim continuity across the boundary of D i. See Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842, Logic/Function/Basic.lean
lines 841–871 and Topology/EMetricSpace/Lipschitz.lean lines 100–102,
326–328.

The product-plane domain is the preimage of D i by e.symm. The map is
F i composed with e.symm. Its on-domain bound is the original K i times
the Lipschitz constant of the inverse parameter change. The image of
that preimage under e.symm is all of D i by surjectivity. Thus each
composite image equals range (f i), including when D i is empty. The same
ambient set difference and hence the same normalized null estimate transfer
directly. Neither zero outside the domain nor possible choices of the bound
alter this image. The public iff still identifies predicates only. It
does not prescribe a bijection of witness data or yield a tangent,
multiplicity or area formula. This comparison adds a genuine bridge
between two existing definitions that use different parameter norms
and patch quantifiers.

## Independent evidence

The two strict invocations recorded in before-general/ and general4073621/
use the identical Group.lean (SHA256 2ae76f08dd671904187149031520cede70ef07a8e0736d44c3dd1b039730d188).
It requires the iff, both directions, and a positive-area instance in
ℤ × EuclideanSpace ℝ (Fin 2). The old theorem required unavailable
real normed-space instances. The new theorem passed. GroupInputs.lean
checks the lack of any half of (1,0), so the additive group cannot carry
compatible real scalar multiplication. The inclusion x ↦ (0,x) is an
isometry, so μHE[2] of this slice equals the positive Euclidean volume
of the whole plane. This makes the gain in scope geometrically nonvacuous.
This control and the unchanged older finite-dimensional clients pass.
The narrow Rect.lean tests additionally distinguish the parameter
metrics on the diagonal and exhibit the possible change to a singleton
exceptional set when a patch's domain is expanded. The revised proof
avoids that enlargement.

general4073621/ records seven successful strict clients on that revision.
All seven target declarations have only propext, Classical.choice and
Quot.sound in the individual axiom queries. No additional source result
is being claimed from the clients. The issuance and whole-library checks
remain the lead's responsibility.
