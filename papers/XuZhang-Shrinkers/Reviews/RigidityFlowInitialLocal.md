# Supplemental initial comparison before previous reports

Independent reviewer `rigidity_review`. The first expectation and comparison are
preserved separately. New checks at `13b82c6d9c2c45592493b8c58e8e04014ab85662`.

* **Pass for the flow and sign** in `ConstantScalarGradient` (2fde46e0),
  `ConstantScalarEvolution` (58661fd5), `ConstantScalarFlow` (c18a07be).
  `affine_gradientSq` uses Hamilton's conserved quantity with twice the
  Hermitian scalar. For nonzero slope parameter a the potential
  p=(f−c/(2a))/a has |∇p|²=2p. Exponential speed controls lengths
  up to finite endpoints in the original complete metric. Local ODE
  uniqueness and continuation give all trajectories. Time rescaling
  recovers ∇f. Zero slope is handled separately by bounded speed. This
  helper does not need a soliton or a curvature sign. Smooth joint flow
  and holomorphic time slices then yield the pullback on all pairs in
  every valid chart. The shifted homogeneous law kills the additive
  constant after ddᶜ. The derivative-zero integration and direct
  negative-infinity limit give aΦ*ω→Ric(ω). Positivity on (v,iv)
  implies the sign, without using `RicciSign` or `GradientFlow` to
  obtain the initial flow. The signs, rate, shared witnesses,
  positive scale and real normalization agree with lines 795–817.
* **Pass for the replacement compact integration** in `ConstantScalar`
  (13b82c6d). The trace of ddᶜf is a constant a·dimℂ(N)−R/2. The
  exact-trace Stokes identity on the actual metric measure now directly
  annihilates this constant. That measure is finite and positive on the
  nonempty open universe, and constant functions are integrable. The
  empty case is vacuous. Exact primitive rigidity and the componentwise
  maximum principle finish the calculation. This supersedes the earlier
  observation about the extrema proof.
* The alternate Theorem 1.2 `exists_product_via_global_projection`
  (893afbd7) now gives a same-universe compact connected factor and a
  global holomorphic product at the required scale. Its proof obtains
  simple connectivity via a compact covering obstruction and uses
  whole-space projection. Its public statement has no Ricci premise
  beyond the nonnegativity supplied by the flow. This is a mathematical
  splitting input, with its own separate fidelity question under the
  user's requirement for the §3 fibration argument. No final combined
  rigidity endpoint has yet been reviewed here.

Rechecked from `LeanGeometry` using
`../scratch/xzcheck ../scratch/RigidityFlowClient.lean`,
`../scratch/xzcheck ../scratch/RigidityCompactClient.lean` and
`../scratch/xzcheck ../scratch/RigidityProductClient.lean`. All three passed
with fatal warnings, successful `assert_no_sorry` and only propext,
Classical.choice and Quot.sound in the transitive axiom prints.
The first two client digests are
`501cde9715d2545a163628d8f907d4d0d63fce3fc713118e73b1c41763b2a42e` and
`f71b2d73bb0f146bc56cf08d9eb9bba27e4ae7198799f064855933db8fdb9ff9`.
A first scratch print on a privately imported helper required its defining
module as an explicit import. The actual flow client uses equality at
every pair for the real scalar on the canonical metric. It makes no
assumption on the flow, sign or covering. The direct checks used current
build products. They establish no full branch or CI status.
