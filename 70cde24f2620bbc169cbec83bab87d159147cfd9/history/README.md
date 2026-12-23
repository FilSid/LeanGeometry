# 清单外数学范围

[基准](../base)到[本批源码](../final-head)的 LeanGeometry/ 目录下，56 个变动文件恰为 24 个清单内定义模块与 [32 个文件](files.tsv)的不交并。以下检查另外覆盖根入口 LeanGeometry.lean。目录以外的测试、独立工程和说明仍需纳入最终差异复核。

[独立复核](independent.md)与双版本对照相符。32 份中有 21 个纯入口，3 个仅改导入路径，1 个移出覆盖结构与选择函数，5 个接收既有声明，2 个原位置改写私有证明。14 个显式公开声明移位，未发现遗漏的新公开数学交付。四个支撑集乘积连续性证明改用 Mathlib 的连续性引理，其中两个随模块移动。历史 Compat.Varifold.Density 中的七条结果已在 [Stationary](../certificates/9.md) 计入。

## 实际导入与 Lean 环境

- [Lean 解析的闭包](closures.log)从两个 Git 树取得。根入口本库公开闭包从 1,395 到 1,415，QValued 从 486 到 493，两者均含入口自身，未丢旧节点。直接边数含隐式 Init。三个旧调用者的公开闭包失去旧 MaterialVariation 路径，均可达新声明模块。原路径仍可直接导入。不能依赖未显式导入的旧模块身份。
- [旧版十个源文件](old.log)在独立路径严格编译，复用了未变依赖的已建产物。对比新旧两侧的 [公开环境](public.tsv) 与 [完整环境](full.tsv)，均按所查文件中定义的非私有名称比较。123 个名称两侧一致，其中 51 个改变定义模块，包含生成的投影、构造子等。名称与模块归属应分别判断。导出层有些条目按 Lean 模块机制隐藏证明，须以完整环境和[传递公理检查](../checks/batch.log)核对实际公理。
- [比较程序](Compare.lean)在两个独立载入的环境中按位置对齐全称宇宙参数，检查声明种类、类型、外层参数名和绑定方式。每行依次列出类型比较、名称、种类、旧模块、新模块、定义正文、外层绑定、两侧宇宙参数。`module` 行是读取模块时得到的原始常量数。`exact` 表示对齐后 Expr.equal 相同，`alpha` 表示进一步用 Expr.eqv 判断相同。123 个类型中 72 个 exact、51 个 alpha。涉及材料覆盖的 21 项宇宙参数发生改名。未见外层参数名去除卫生标记后或显隐性发生变化。
- 完整环境中 40 个定义正文有 17 个 exact、22 个 alpha。唯一的 CHECK 是 classicalMaterialCover。[单独比对](CoverProofs.lean)只替换随模块移动的四个辅助证明全名，对齐宇宙参数后，四个证明及该定义的类型与正文[全部相同](cover.log)。并未比较每个定理的证明项或所有自动化环境状态。三组 17 项实际公理查询逐字节一致，见[基准旧入口](legacy-before.log)、[当前旧入口](legacy-after.log)与[当前根入口](legacy-root.log)。
- [旧版来源记录](extra.tsv)中第一项为 LeanGeometry 在 CovariantDerivative 命名空间提供的实例，另四项分别由 Tau Ceti 和 Mathlib 提供。通过指定公共入口验证复用。它们位于静态 101 项之外，不能解释为本次新增五个本库定理。历史客户端比对复用现有程序生成探针，未将旧版审阅自动续期。

## 复查方法

在受审提交、已完成严格构建的可信项目根目录中，先核对证据完整性。用可写副本进行历史比对，以免改动归档。需具有基准提交的完整 Git 历史。下列命令中的 E 是解出的证据目录。时间和实际路径会因环境不同而变化。

```sh
export W=$(mktemp -d)
cp -R "$E/$(git rev-parse HEAD)/." "$W/"
lake env printenv LEAN_PATH > "$W/leanpath"
python3 "$W/history/closures.py"
bash "$W/history/old.sh" > "$W/history/old.log" &&
  bash "$W/history/compare.sh" &&
  bash "$W/history/legacy.sh"
cat "$W/history/cover.log"
```
