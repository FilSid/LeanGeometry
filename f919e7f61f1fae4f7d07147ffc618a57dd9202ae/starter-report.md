```json
{
  "revision": "f919e7f61f1fae4f7d07147ffc618a57dd9202ae",
  "claim": "For every normed additive commutative group E, natural n including zero, x in E and real w, t, T with 0 < w and t < T, the Starter example proves 0 < w * backwardGaussian n T x t.",
  "source": "P6 Starter specification for strict positivity of a positively weighted backward Gaussian at strictly preterminal times, with arbitrary real-valued norm and no dimension restriction. See examples/starter/README.md, opening paragraph and exercise, at f919e7f61f1fae4f7d07147ffc618a57dd9202ae.",
  "author": "Hong-Rui",
  "reviewer": "Codex /root/de_early",
  "comparison": "I compared the prior independent review at 0a5a96949da3c54f54bcfbfcbd982f7779b9ef7b to this revision. Starter, both configurations, the Gaussian module, pins and toolchain match byte for byte. The surface and curvature compatibility changes lie outside this import. The strict-sign analysis remains valid. In (4π(T−t))^(−n/2) exp(−‖x‖²/(4(T−t))), T−t is positive, the denominator is nonzero and the real power and exponential are positive. mul_pos then uses w > 0. No vector space or inner product is needed. The endpoint T and the nonnegativity exercise remain outside scope. I replayed the archived independent starter.lean downstream through the Gaussian import with strict options, including the expansion at x−y and n = 0 on ℤ. I matched the archived current sources to Git, checked all 16 inherited Git pins and URLs, and verified starter.log against starter-checks.json, SHA-256 d58a02d8d00ecf24304eb1432f73253a2d09cbf30afc930352b03c20333b0b00. The strict downstream build, stdin tests, downstream client, root Mathlib-only client and axiom audit all exited zero. Initial resolution reported missing optional manifests for QinCompat and OpenGACompat. The named probe reproduces the example, passed assert_no_sorry and shares the three standard axioms propext, Classical.choice and Quot.sound with backwardGaussian_pos. I confirm the Starter claim at this revision.",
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
  "log_sha256": "d58a02d8d00ecf24304eb1432f73253a2d09cbf30afc930352b03c20333b0b00"
}
```
