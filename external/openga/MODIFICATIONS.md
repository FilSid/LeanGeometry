# OpenGA changes · 2026-12-26

Base [CloK-Lab/OpenGA](https://github.com/CloK-Lab/OpenGA) at
`91145620382c5e7d138ebaa77f921b316161b95d`. See the [source map](SOURCE_MAP.json).

## First seven files

The [pristine import](https://github.com/FilSid/LeanGeometry/commit/1fc5a5615d5b0467325bc4de42be53cad828d6b5)
preserves the parametrization closure. The earlier
[port](https://github.com/FilSid/LeanGeometry/tree/5a053dc0404852be50d728b2c1bc2215117cc0eb/compat/openga)
reproduced each generated file byte for byte. Restoring the prefix
`OpenGALib.` throughout gives these seven files. Keep the change
headers, module visibility, exposed definitions and the two `add_apply`
proof edits. Theorems, terms and the `OpenGA` and `OrthonormalBasis`
names are unchanged from the previous port.

Use a checked-in Lake package and the shared Mathlib instead of
OpenGA's older Mathlib and Qin requests. The five direct clients cover
the GMT imports, tangent planes, varifolds and surface and PaperLib
comparisons. Verify those clients and the test driver together.
Revert extensions first, then revert the root switch, recipe retirement,
consumer prefixes and lock together.
