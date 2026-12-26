# DifferentialGeometry v1.0.0

[Qin and contributors](https://github.com/qinz1yang/differential-geometry) at
`260d78bde1734eea2c25ed8b015c254d680f481f`. See [authors](CITATION.cff),
[README](README.md), [licence](LICENSE), [NOTICE](NOTICE) and the
[External guide](DifferentialGeometry/External/README.md).

## Distribution

The complete release has 27,474 Git blobs (403,920,363 bytes),
including 27,130 Lean files. Its mathematical modules, umbrella and
the nested historical records retain their paths. The upstream workflow,
ignore file and two Lake configuration files are preserved as data in
[original](original/). The root [index](../../docs/upstreams.json)
records the four path mappings. No source is excluded. The five
upstream bundles in the provenance material record earlier source
versions. All current Lean sources are ordinary individual files.

The [additional evidence](provenance/README.md) covers the eight nested
projects and related sources. Keep both historical maps and the current
[Git object inventory](SOURCE_MAP.json). In particular, keep the
DeGiorgi copy in this release as the only copy in the tree.

## Support

This candidate is outside the root Lake graph. The archived umbrella
`DifferentialGeometry` must never be built or imported as a substitute
for an explicit support list. Presence here does not certify that a file
builds or that its instances agree with those in LeanGeometry.

## Reproduce and update

Use Git to check that tag `v1.0.0` names the commit above. With a local
copy of the commit, run from the repository root

```sh
python3 scripts/check_external.py --origin differential-geometry "$upstream"
```

The checker accounts for every path in that commit. Compare original
and modified blobs individually. Follow the
[nested instructions](provenance/README.md#reproduce-the-comparison)
for independent upstream comparisons. For changes use the
[update procedure](../README.md#checking-and-updating). Audit licence
and attribution changes, compare public declarations and their callers,
check joint imports before cutover and rerun the package tests.
