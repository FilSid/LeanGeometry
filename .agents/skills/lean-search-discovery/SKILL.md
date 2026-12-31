---
name: lean-search-discovery
description: Use when searching Mathlib for existing declarations, likely theorem names, relevant files, or proof ingredients before attempting a new Lean proof.
---

# Lean Search Discovery

Use this skill when the next bottleneck is not proving a statement from scratch, but finding the right declaration, namespace, import, or existing theorem. The default posture is: search before you prove.

## Search Workflow

1. Decide what you are searching for.
   - a theorem name
   - a namespace or file
   - a rewrite lemma
   - a theorem with a recognizable type signature
2. Predict likely names from Mathlib conventions.
   - use conclusion-driven names such as `foo_of_bar`
   - translate symbols into name fragments like `mem`, `inter`, `union`, `nonneg`, `inj`
3. Search [locally](#local-search-rules) first.
   - inside Lean: `exact?`, `apply?`, `rw?`, `simp?`, `#check`, `#print`
   - in the terminal: `rg`, `find`, `ls`, targeted file inspection
4. Verify each candidate you rely on. A successful exact application can cover these checks together.
   - confirm the statement shape
   - confirm the namespace and import path
   - try specializing the candidate to the intended statement with the original assumptions
   - if two definitions look similar, look for an example that separates them and check which implications are proved
5. Only after two or more search strategies fail should you assume the theorem is missing and start proving it yourself.

## Local Search Rules

- Start with a known caller or the repository's local index when available.
  Otherwise use `rg` in `.lake/packages/mathlib/Mathlib` or the relevant project tree.
- Search both likely names and nearby concepts.
- Limit output aggressively so inspection stays local and readable.
- Inspect the relevant source span if the signature or use leaves a question.
  Reuse a checked example on unchanged inputs.

## In-Proof Search Rules

- `exact?` is for “this goal should be one lemma.”
- `apply?` is for “this looks like the head of a useful theorem.”
- `rw?` is for normal-form mismatches.
- `simp?` is for turning exploratory simplification into explicit `simp only [...]`.
- None of these should remain in finished code.

## Online Search

If online access is available, use Loogle or LeanSearch when local name search is not enough. Treat them as discovery tools, not proof authorities: always verify the result locally with `#check`, `#print`, or direct file inspection.

## References

- Consult [references/search-and-discovery.md](references/search-and-discovery.md) for additional theorem-name heuristics or search-service guidance.
- Read [references/tools.md](references/tools.md) when choosing between search tactics, terminal search, API docs, and broader workflow tools.
