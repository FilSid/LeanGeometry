module

import Lake

open Lake DSL System

public section

package ShortTimeCompat where
  leanOptions := #[⟨`autoImplicit, false⟩]

def shortTimeRevision := "7b15b01b2d957ffa977396b3d555ad37b27cb515"

require ShortTime from git "https://github.com/micah541/parabolic-short-time-lean.git" @ shortTimeRevision

def shortTimeSourceDir : FilePath := ".lake/build/shorttime-src"

target prepareShortTime pkg : Unit := do
  let some upstream ← findPackageByName? `ShortTime
    | error "ShortTimeCompat requires ShortTime"
  let recipe := pkg.dir / "prepare.py"
  (← inputTextFile recipe).mapM fun _ =>
    proc { cmd := "python3", args := #[recipe.toString, upstream.dir.toString,
      shortTimeRevision, (pkg.dir / shortTimeSourceDir).toString] }

@[default_target]
lean_lib ShortTimeCompat where
  srcDir := shortTimeSourceDir
  roots := #[`ShortTimeCompat.Linear.Continuity]
  needs := #[prepareShortTime]
