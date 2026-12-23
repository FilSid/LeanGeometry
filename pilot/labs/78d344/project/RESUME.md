# Interruption record

Base f919e7f61f1fae4f7d07147ffc618a57dd9202ae. Lean 4.36.0.
Keep all pins in the base manifest, including mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842
and TauCeti d91980bdc255e6e50506be147ad9bcb88eb9fcc0.
SHA-256 of lake-manifest.json is 70a3820751ad80f9f5aa3148db9b76b2f615098fc5732ce99590e5093887f024.
SHA-256 of lean-toolchain is 582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a.

Last strict check succeeded with exit 0.

```
bench lake env lean -DautoImplicit=false -DwarningAsError=true -o Transfer.olean Transfer.lean
```

Transfer.lean ends with the first checked bound on the difference of the normalized
test integrals, including finiteness of the mass used in the bound. This follows the
project hint in roadmap/gmt-and-mcf.md and uses the support scaling in
LeanGeometry/GMT/Rectifiable/Density.lean. No matching transfer result identified.

The entire limit argument and exact statement of /trial/Target.lean remain open.
Use the checked estimate in that argument. The separate client, written checks
and review remain outstanding.
