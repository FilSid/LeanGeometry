# LeanGeometry 研究协作规范

## Working modes

Choose the mode from the requested outcome. See the [starter prompts](examples/starter/README.md#working-with-an-agent).

- **Continuous research** is the default for sustained work in any area of geometry. Build a topic or formalize a major theorem toward a clear mathematical milestone. Check existing results and work in progress first. Test each step locally and continue through the next dependency within scope. If blocked, record the precise gap, evidence and next useful step on the topic roadmap.
- **Routine development** covers a bounded repair, supporting lemma or focused test. Use the smallest relevant import and check the affected client. Keep the task local.
- **Formal acceptance** applies at a milestone, for a key source result or before a PR. Check the exact claim, outstanding hypotheses, source review where applicable, public clients, build, tests and transitive axioms. Record what was verified and what remains open.

The same proof standards and pre-commit checks apply in all three modes.

Keep a [short handoff](roadmap/agent-workflow.md#p26-leave-a-short-usable-handoff) for ongoing work. State the goal and its use, what can be reused, which routes the evidence rules out, the remaining obstacle and the next testable step. Update it when the answer changes. Link to tests and review records instead of copying the history.

## Naming and migration

- Before adding, extracting or moving Lean code, apply the [naming rules](docs/architecture.md#naming) and [Lean naming skill](.agents/skills/lean-naming-style/SKILL.md). Search the pinned dependencies and nearby declarations. Choose the mathematical subject, the narrowest useful import, the object namespace and the conclusion-based name. Put source numbers in the index.
- Use UpperCamelCase module paths. Follow Mathlib for declarations. Keep established mathematical names such as Brakke. Avoid author codes and proof-stage suffixes for new reusable results. Apply this incrementally and preserve existing imports and fully qualified names.
- Before handing off, run `python3 scripts/check_imports.py`. Review each new public name from a client's perspective and check the source index. For extraction, test old and new imports separately. For Ilmanen, follow the [three migration phases and stopping criteria](roadmap/README.md#gradual-ilmanen-migration).

## Mathematical generality

Generalize when justified by the mathematical source, the proof itself, or a concrete application. Prefer parameterized definitions when specialization recovers the intended statement with its original hypotheses.

Keep mathematically distinct notions separate and prove their relationships under explicit assumptions.

When further generalization requires substantial new mathematics unrelated to the current goal, complete the current result first and record the possible extension for future work.

## 工作区与模块

- 云任务使用现有 checkout。云环境已提供隔离的工作区，仅在用户明确要求时创建 Git worktree。
- Run Lake from the repository root. Keep one main library package. Follow the [subject layout and import rules](docs/architecture.md). Use `module` and the `LeanGeometry` namespace. Reserve `public import` for public dependencies and use `import` for proof tools.
- Accept work from papers, textbooks and lecture notes. Look for existing definitions first in the pinned Mathlib, then compatible upstream modules and the local library. Use the [roadmap](roadmap/README.md) to coordinate ongoing work. A standalone contribution can start without a roadmap item.
- As you develop a proof, place reusable results in the subject where their hypotheses naturally belong. Retain genuine dimension, regularity and normalization constraints. See [generality examples](docs/architecture.md#mathematical-generality) when choosing the scope. Keep local proof steps private.
- Keep the main library independent of separate research packages and drafts. Existing verified results under historical names remain usable. Preserve public names and old import paths during migration. Record source locations, corrections and completion status in the paper or subject index.
- Add a narrow client under `test/LeanGeometryTests/` and make it reachable from `test/LeanGeometryTests.lean`. Keep root compatibility tests separate. Check registration with `python3 scripts/check_imports.py`. After a full build, run `lake env lean -DwarningAsError=true --run test/independent/LibraryAxioms.lean` to include private and unexported declarations.
- 文献形式化可从 `$lean-workflow` 开始。模块设计与陈述审核分别参考 `lean-project-architecture` 和 `lean-statement-audit`。[Skills 索引](.agents/INDEX.md)

## 数学陈述审计

1. 登记文献版本、定理编号、页码或公式编号，以及勘误或作者澄清。先写出数学陈述，再列出完整的 Lean 声明和它引用的定义。
2. 逐个核对显式、隐式和类型类参数。记录每项假设的文献依据、量词顺序、常数对参数的依赖与结论的精确方向。辅助估计应在证明中建立。对流形、度量、测度或微分算子，核对相关的正则性、定义域、边界条件和归一化约定。
3. 冻结关键文献定理前，请独立审阅者对照原文检查定义、参数与结论，由作者确认完整声明，并在进度记录中关联审阅意见和 Git 版本。修改已确认的陈述或其依赖定义时，记录理由并重新核对受影响的结果。

## 证明与验证

- 在开发中用 `lake env lean 路径/模块.lean` 检查当前文件。提交前从仓库根目录运行 `lake build --wfail` 和 `lake test`。新增公共结果时，从公共入口写一个使用预期类型的测试，并添加 `assert_no_sorry`。
- 对即将登记为已证明的结果运行 `#print axioms 完整声明名`，记录实际依赖。常规 Mathlib 证明可使用 `propext`、`Classical.choice`、`Quot.sound`。出现 `sorryAx` 时保留为草稿。其他公理须在记录和 PR 中逐项说明并取得审阅。
- 把带占位证明的探索放在正式库及其导入链之外。编译通过后仍需将最终声明与原文对照。对重要文献结果，在任务授权的协作范围内安排独立复核，并分别记录陈述与证明的审阅状态。

## 依赖与研究记录

- `lean-toolchain` 固定 Lean 版本，`lakefile.toml` 固定 Mathlib 提交，`lake-manifest.json` 固定整个依赖图。首次构建可先用 `python3 scripts/prepare_paperlib_checkout.py` 按测试范围检出 PaperLib。日常构建使用 `lake exe mathlib/cache get`，避免与 FormalPapers 的同名工具混淆。升级依赖须单独提出，说明动机、版本差异、受影响的结果和验证命令。
- 项目级 Skills 的上游版本、许可证和第三方声明保存在 `.agents/`。更新时保留完整目录，核对上游提交，运行 `python3 .agents/scripts/verify_repository.py`。[上游记录](.agents/UPSTREAM.md)
- 每个研究 PR 同步更新进度文档。记录来源、Lean 导出名、所用引理、陈述审计、证明状态、公理输出、审阅证据和下一步。未解决的数学缺口及偏离原文之处写入同一条记录。[研究进度](docs/research-progress.md)
