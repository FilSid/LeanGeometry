# Recheck criteria for the announced fibration revision

The standing input and application goals remain those sealed in
JointSmoothExpectationLocal.md. I have seen the older implementation,
the earlier reviews and the lead's plan to separate a holomorphically
trivial family and at most a one-point choice of normalization. I have
not inspected the new candidate declarations or bodies. This is a
revision check by the same reviewer, with no involvement in proving
the results.

1. First test the unchanged public goals in JointSmoothClientLocal.lean.
   In addition check how the aligned tuple is obtained. A purely analytic
   input can consist of a proper surjective holomorphic submersion with
   compact connected fibers carrying a holomorphic family trivialization
   and homogeneous coordinates for Q. A coordinate convention at one
   point can be legitimate if it is obtained by ordinary linear algebra
   and change of base labels for such a map. Check sign, homogeneity,
   normalization and transported data on this change. It must not encode
   global radiality, isometry, volume equality or parallelism.
2. Check that the Xu–Zhang application from this input gives curvature
   and the equivariant regular flow, actual concavity, normalized
   measures, descended limit and projection saturation. The global
   radial norm or Euclidean metric of the whole base should be a
   consequence after the first Bochner and leaf argument. Check the
   second Bochner frame, corresponding product, labels and slice mass
   use this same derived normalization. No replacement of π between
   the direct-image/measure and product steps is allowed without a
   proved coordinate change relating the witnesses.
3. Independently inspect the provider. If it still uses whole-space
   saturation or the parallel frame, distinguish derivation of the
   external prerequisite from the interior Xu–Zhang argument. It must
   actually discharge the geometric premises from the shrinker,
   avoid invocation of the final product on X, and make its own
   departures clear. The root mathematical statements must consume the
   new chain. A separate unused conditional theorem leaves the previous
   proof-order objection unchanged.
