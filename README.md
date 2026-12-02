# LeanGeometry

LeanGeometry 是一个用 Lean 4 和 Mathlib 形式化几何分析文献的研究项目。当前库用整数格点平移的复原和闭球内两点的距离上界这两个例子验证环境与公共接口。首个文献定理待选定。[研究进度](docs/research-progress.md)

## 构建与测试

在装有 Git 和 Elan 的终端进入仓库根目录。Elan 会按照 `lean-toolchain` 选择 Lean 4.35.0。Lake 使用锁文件中的 Mathlib v4.35.0（`56a005855ea17e0b0958f73ec801ae140b0a1679`）及其传递依赖。[工具链](lean-toolchain) · [Lake 配置](lakefile.toml) · [依赖锁文件](lake-manifest.json)

```sh
lake exe cache get
lake build --wfail
lake test
```

第一条命令获取或复用 Mathlib 官方预编译缓存。第二条编译整个项目库，并把警告视为失败。第三条从用户入口 `import LeanGeometry` 检查两个例子的精确类型和证明依赖。要查看公理列表，可运行 `lake env lean LeanGeometry/ClosedBall.lean`。

## 仓库结构

| 路径 | 用途 |
| --- | --- |
| [LeanGeometry.lean](LeanGeometry.lean) | 库的公共导入入口 |
| [LeanGeometry/](LeanGeometry/) | 按主题组织的定义、引理和证明 |
| [test/](test/) | 由 `lake test` 编译的公共接口测试 |
| [docs/research-progress.md](docs/research-progress.md) | 文献定位、陈述审计、证明状态与待办事项 |
| [.agents/skills/](.agents/skills/) | 随仓库版本控制的 12 个 LeanAutoformalizationSkills |
| [.github/workflows/lean.yml](.github/workflows/lean.yml) | Pull Request 和 `main` 推送上的自动验证 |

从项目根目录打开 Codex 即可使用 `$lean-workflow`。Skills 辅助脚本需要 Python 3.10 或以上版本，可用 `python3 .agents/scripts/verify_repository.py` 检查安装目录、元数据与本地链接。研究协作流程和第三方许可证均随仓库提供。[协作规范](AGENTS.md) · [Skills 索引](.agents/INDEX.md) · [来源及署名](.agents/UPSTREAM.md)
