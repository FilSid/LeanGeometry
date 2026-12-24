```json
{
  "revision": "bd30a18bb0b18f50246950ae7875d183c7bd6527",
  "claim": "For any normed additive commutative group E, natural n, x in E and reals w, t, T with w > 0 and t < T, the Starter example proves 0 < w * backwardGaussian n T x t, including n = 0.",
  "source": "The opening example in examples/starter/README.md and its strict-sign convention at this revision. The kernel is defined in LeanGeometry/MeanCurvatureFlow/Gaussian.lean lines 21–35, following the backward Gaussian in Huisken (1990), p. 288.",
  "author": "Hong-Rui",
  "reviewer": "Codex /root/models66",
  "comparison": "I compared the example, kernel, Lake configurations and lock with 0a5a96949da3c54f54bcfbfcbd982f7779b9ef7b and f919e7f61f1fae4f7d07147ffc618a57dd9202ae. Their bytes agree. The revised instructions retain the same strict example and separate the exercise for w ≥ 0. The gap T − t is positive, so the denominator 4(T − t) is nonzero and the real power of 4π(T − t) with exponent −n/2 is positive. The exponential of −‖x‖²/(4(T − t)) is positive. The actual proof is mul_pos hw (backwardGaussian_pos n ht x). The independent starter.lean checks the expanded kernel at x − y and n = 0 on ℤ. The named starterWeightProbe reproduces the anonymous argument for the axiom check. No inner product, immersion or dimension hypothesis enters. The endpoint t = T and zero weight lie outside the strict claim. The client in the downstream package and the root Mathlib-only invocation exercise different entry points. I matched the fresh export to this commit and checked starter.log against the runner, both stdin files and starter-checks.json. The downstream strict build, tests, both client invocations and axiom check all exited zero. Lake warned about missing nested manifests for QinCompat and OpenGACompat during initial resolution, as documented. Both paths resolved within the candidate, all 16 inherited Git revisions and URLs matched, and the root manifest stayed unchanged. The fresh local builds shared the verification checkout’s pinned upstream products. Both the named proof probe and backwardGaussian_pos reported only propext, Classical.choice and Quot.sound. I also checked the separate Mathlib-only replay output for the independent translated and zero-dimensional examples. In the recorded commands A denotes the directory containing the attached tests and axiom probe.",
  "verdict": "pass",
  "package": "examples/starter",
  "build": {
    "command": "lake --keep-toolchain build --wfail",
    "exit": 0
  },
  "tests": {
    "command": "lake env lean -DautoImplicit=false -DwarningAsError=true --stdin < \"$A/starter-tests.lean\"",
    "exit": 0
  },
  "client": {
    "command": "lake env lean -DautoImplicit=false -DwarningAsError=true GeometryStarter.lean && (cd ../.. && lake -f examples/starter/mathlib.toml --wfail lean examples/starter/GeometryStarter.lean -- -DautoImplicit=false -DwarningAsError=true)",
    "exit": 0
  },
  "axioms": {
    "command": "lake env lean -DautoImplicit=false -DwarningAsError=true --stdin < \"$A/starter-axioms.lean\"",
    "exit": 0,
    "used": [
      "Classical.choice",
      "Quot.sound",
      "propext"
    ]
  },
  "log_sha256": "0bf967c2bd6e9b95087ff71ee0abd0e7440594e2bc248eb0b17210ea9168343e"
}
```