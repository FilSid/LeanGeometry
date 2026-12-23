# Independent P6.1 D clients

[Target](target.md) records the mathematics derived from primary sources. [Review](review.md) contains the proof comparison and limits. Read [final review](final-review.md) for the exact delivered revision.

From this directory on a trusted strict build of the reviewed checkout, use the full commit from final/Integral.json for the command below. The review scripts run Lean on stdin and write no repository files. The following environment variables also support a fresh checkout and a relocated evidence archive.

```bash
export LG_REPO=/absolute/path/to/LeanGeometry
export LG_LEAN_PATH="$(cd "$LG_REPO" && lake env printenv LEAN_PATH)"
SHA=$(python3 -c 'import json; print(json.load(open("final/Integral.json"))["revision"])')
bash replay.sh "$SHA"
```

The checked-in test is concatenated in memory with Multiplicity.lean.in to exercise private lemmas in the same compilation. WrongPlane.lean is a standalone client generated from Integral.lean and WrongPlane.lean.in with the public Plane import. replay.sh checks it byte for byte before use. To run a single client, for example, use `bash check.sh WrongPlane.lean`. The local `../leanpath` fallback applies only to the original development environment. The lead's separate issuer handles the package-wide build and transitive audit.
