# Bundled Lean research tools

These source snapshots keep a fork usable without an additional remote or
submodule. They include the MIT notices, Cargo packages, examples and tests.

| Tool | Source | Role |
| --- | --- | --- |
| [Megaloogle](megaloogle/LICENSE) | [0.1.0](https://github.com/FilSid/Megaloogle/commit/c1d496b2de8fd477414f45593b5552bb80018260) | SQLite search, reference graph and proof uses |
| [Megalurbo](megalurbo/LICENSE) | [0.3.1](https://github.com/FilSid/Megalurbo/commit/b453f041f780c90f47af491f015425b901ad13dc) | Lean and Beam sessions, scheduling and strict checks |

The first import commit contains the upstream files unchanged. Review later
changes here before refreshing either tool. Keep the [query](megaloogle/src/Interface.lean)
and [adapter](megalurbo/src/interface.py) in sync. The latter recognizes
specific script digests. Verify both a resident hit and agreement with fresh
Lean. A change to the index representation requires a new format identifier.

Both binaries build offline with Cargo once Rust and system SQLite are
installed. Their embedded scripts use the Python standard library and
the pinned Lean toolchain. They add no dependency to the Lean library.
