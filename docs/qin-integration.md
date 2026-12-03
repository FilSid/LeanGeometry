# 秦库的两个公共端点

本项目使用官方 Qin `13c41a632efb8fbf93101c8a20f2a9214ab33240` 的度量和平凡丛联络源码。在 Lean 4.35.0 的单一 Mathlib 环境中，普通 `lake build --wfail` 会生成并编译这两个模块。消费方只需 `import LeanGeometry`。[度量入口](../LeanGeometry/Imports/Riemannian.lean) · [联络入口](../LeanGeometry/Imports/Bundles.lean) · [真实调用](../test/LeanGeometryTests.lean)

| 数学用途 | 官方文件 | 构建生成的模块 | 测试中的用法 |
| --- | --- | --- | --- |
| 显式光滑度量的平方长度 | `DifferentialGeometry/Geometry/Metric/Basic.lean` | `QinCompat.Geometry.Metric.Basic` | `Real.sq_sqrt (DifferentialGeometry.metric_inner_self_nonneg g x v)` 给出平方根的平方等于原二次型，包括零向量。 |
| 平凡丛的协变导数 | `DifferentialGeometry/Geometry/Connection/Trivial.lean` | `QinCompat.Geometry.Connection.Trivial` | 用 `CovariantDerivative.trivial_apply` 重写联络，在给定切向量处得到截面的流形导数。 |

度量端点需要实赋范模型、带角图模型、C∞ 流形及一个光滑正定度量；无需有限维。联络端点允许一般非平凡赋范域、赋范模型和赋范纤维、带图册底空间，以及任意截面和点，采用 Mathlib 的全域导数定义。两个端点的完整类型、定义与具体调用见[上游索引](upstreams.json)与[知识图](knowledge-map.md)。

## 构建与来源

1. 根 manifest 固定官方 Qin Git 提交和实际解析的 Mathlib 提交 `56a005855ea17e0b0958f73ec801ae140b0a1679`。仓内 `QinCompat` 通过相对路径引入，随 LeanGeometry 的 Git 版本复现。[主锁](../lake-manifest.json) · [适配包配置](../compat/qin/lakefile.lean)
2. Lake 在编译叶模块之前执行 `prepareQin`。生成器检查实际检出的 HEAD，从指定 Git 对象读取两个文件，在隔离目录应用已提交的补丁。补丁仅调整模块头、导入可见性及 section。生成源添加出处与变更标记，保留上游声明名、类型、定义体和证明；源码内容变化时才原子替换适配包构建目录下的文件。[生成器](../compat/qin/prepare.py) · [补丁](../compat/qin/qin-13c41a6-module.patch)
3. 生成目录在 `compat/qin/.lake/build/qin-src/`；官方 Git checkout 保持干净。带项目共同分发的上游许可证和 NOTICE 与锁定原文一致。[Apache-2.0](../compat/qin/LICENSE) · [NOTICE](../compat/qin/NOTICE)
4. 新模块名用于区分编译单元。声明仍使用 Qin 的原名，因此一个导入闭包只应选择同一声明的一种提供方式。上游将这些文件正式迁移到 `module` 后，验证原生导入、替换主题入口并移除对应适配。扩大到秦库曲率或 Levi-Civita 构造时需单独检查其传递依赖。

项目内完整验收和根入口的公理输出见[进度记录](research-progress.md)。检查范围是两个 Qin 叶模块及其在本项目的消费者，秦库全库和其原生 rc3 工具链构建未运行。

## 官方版本

官方 `main` 解析为 `13c41a632efb8fbf93101c8a20f2a9214ab33240`。Lake 包和库均名为 `DifferentialGeometry`，包版本 0.1.5。它固定 Lean `v4.35.0-rc3`，直接依赖 Mathlib `v4.35.0-rc3`（`c55e6e786f49471c72fbddbec5415808896aec1e`）。其余八个传递包由 Mathlib 引入，各自的 SHA 见上游 manifest。仓库采用 Apache-2.0，并附第三方来源说明。[Lake 配置](https://github.com/qinz1yang/differential-geometry/blob/13c41a632efb8fbf93101c8a20f2a9214ab33240/lakefile.toml) · [工具链](https://github.com/qinz1yang/differential-geometry/blob/13c41a632efb8fbf93101c8a20f2a9214ab33240/lean-toolchain) · [锁文件](https://github.com/qinz1yang/differential-geometry/blob/13c41a632efb8fbf93101c8a20f2a9214ab33240/lake-manifest.json) · [LICENSE](https://github.com/qinz1yang/differential-geometry/blob/13c41a632efb8fbf93101c8a20f2a9214ab33240/LICENSE) · [NOTICE](https://github.com/qinz1yang/differential-geometry/blob/13c41a632efb8fbf93101c8a20f2a9214ab33240/NOTICE)

独立复核枚举了当日 Git 可见的 48 个分支与 6 个标签，共 50 个不同的 tip commit。没有 tip 固定 Lean `v4.35.0` 正式版。扫描这些树中 `DifferentialGeometry*.lean` 的 68,246 个不同 Git blob，跳过空白及普通注释后，只有 8 个 blob 以 `module` 起始，均在 `External/RiemannMapping` 或 `External/TauCeti`。这些文件未提供所选 Qin 端点。历史中间提交未穷举。

## 未改动的官方源码为何需要适配

以下命令从 LeanGeometry 根目录运行，在新的临时目录中用 Lake 的 Git dependency 获取秦库。取修改前基线 manifest 的九个固定版本，将项目名改为探针名。两行下游文件已经足以触发导入检查。

```sh
probe=$(mktemp -d)
cp lean-toolchain "$probe/"
git show dec193a9667f12b12db1bf480d620c8570bd59ee:lake-manifest.json > "$probe/lake-manifest.json"
cd "$probe"
python3 - <<'PY'
import json
from pathlib import Path
p = Path("lake-manifest.json")
manifest = json.loads(p.read_text())
manifest["name"] = "QinProbe"
p.write_text(json.dumps(manifest))
PY

cat > lakefile.toml <<'TOML'
name = "QinProbe"

[leanOptions]
autoImplicit = false

[[require]]
name = "DifferentialGeometry"
git = "https://github.com/qinz1yang/differential-geometry.git"
rev = "13c41a632efb8fbf93101c8a20f2a9214ab33240"

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "56a005855ea17e0b0958f73ec801ae140b0a1679"

[[lean_lib]]
name = "QinProbe"
TOML
mkdir -p QinProbe
printf 'module\npublic import %s\n' DifferentialGeometry.Geometry.Metric.Basic > QinProbe/UseMetric.lean
printf 'module\npublic import %s\n' DifferentialGeometry.Geometry.Connection.Trivial > QinProbe/UseConnection.lean
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update DifferentialGeometry
lake exe cache get Mathlib.Geometry.Manifold.VectorBundle.Riemannian Mathlib.Geometry.Manifold.VectorBundle.Tangent Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic Mathlib.Geometry.Manifold.ContMDiffMFDeriv
lake build +QinProbe.UseMetric +QinProbe.UseConnection
```

在交付配置中首次执行 `lake update` 时，Lake 可提示 `QinCompat: ignoring missing manifest`。该本地包使用根项目随附的锁。已验证独立消费者从空目录解析相同的官方 pin；使用已提交锁执行普通 build/test 时没有此提示。

实测上述原版实验使用了相同版本的独立 Mathlib 构建缓存，并在两个消费文件中加入了与两个上游定理类型相符的实际调用。Lake 从官方 Git URL 获取 Qin，定向 update 成功。与项目 manifest 核对，实际解析为项目原九项及 Qin 一项。一次未沿用基线锁文件的空 manifest 探索曾尝试签出 rc3 的传递 `plausible`，其不完整的临时 Git 对象库返回 `error: Could not read c2a010650e60499f6fddc22f747d08e112d32563`。上述从基线锁文件定向更新的复现实验解决了这次装配错误。两个未经修改的 Qin 源文件均成功编译，Lake 各报告两条从旧式文件导入 Mathlib 模块的 warning。后续 build 退出码为 1。

```text
error: QinProbe/UseMetric.lean:1:0: cannot import non-`module` DifferentialGeometry.Geometry.Metric.Basic from `module`
error: QinProbe/UseConnection.lean:1:0: cannot import non-`module` DifferentialGeometry.Geometry.Connection.Trivial from `module`
error: build failed
```

用同一编译器、同一 Mathlib 与同一批未改动的 Qin 源进行对照。在临时消费文件中去掉 `module`，将 `public import` 改为 `import`，两个 theorem 调用、公理打印及 `assert_no_sorry` 均通过。这把本次失败定位到 Qin 叶节点自身的 module 模式。旧式消费文件只用于对照；项目根规范要求正式库与测试使用 `module`。工具链原生 rc3 全库构建未运行；改用该版本还需要另行论证现有代码回归，而且两个源文件头仍缺少 `module`。
