# A first LeanGeometry project

[GeometryStarter.lean](GeometryStarter.lean) proves that a positive weight
times the backward Gaussian is positive before the terminal time. It imports
only the [Gaussian module](../../LeanGeometry/MeanCurvatureFlow/Gaussian.lean).

## Try it in a checkout or fork

With Git, Python 3.11 or later and Elan installed, run these commands from
the repository root to use the library's existing workspace and caches.

```sh
python3 scripts/prepare_paperlib_checkout.py
lake exe mathlib/cache get
lake build LeanGeometry.MeanCurvatureFlow.Gaussian
lake env lean -DwarningAsError=true examples/starter/GeometryStarter.lean
```

To build the example as a downstream Lake package, run
`cd examples/starter` and then `lake --keep-toolchain build --wfail`.
Elan reads the [root toolchain](../../lean-toolchain). The local dependency
`path = "../.."` uses your checkout, so edits on your branch are visible.
This package has its own manifest and may download dependencies again.

## Use a pinned Git revision in a separate project

Copy `GeometryStarter.lean`, `lakefile.toml` and the repository's
`lean-toolchain` into a new directory. Replace the entire `[[require]]`
block with the following dependency, using the full SHA of your chosen
commit from `git rev-parse HEAD` in the source checkout.

```toml
[[require]]
name = "LeanGeometry"
git = "https://github.com/FilSid/LeanGeometry.git"
rev = "<full commit SHA>"
```

Use your fork's URL if the commit is only on your fork. Run
`lake update LeanGeometry`, `lake exe mathlib/cache get` and
`lake build --wfail` in the new directory. Commit the generated
`lake-manifest.json` there to record the resolved dependencies.
