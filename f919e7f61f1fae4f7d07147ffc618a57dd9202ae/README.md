# P6.1 联合审阅收束 · 整 Varifold 与 Brakke 流

[开发提交 f919e7f](https://github.com/FilSid/LeanGeometry/commit/f919e7f61f1fae4f7d07147ffc618a57dd9202ae) · [对照基准](base) · [来源索引](https://github.com/FilSid/LeanGeometry/blob/f919e7f61f1fae4f7d07147ffc618a57dd9202ae/papers/GMT-stack/README.md) · [持续验证的平面重数测试](https://github.com/FilSid/LeanGeometry/blob/f919e7f61f1fae4f7d07147ffc618a57dd9202ae/test/LeanGeometryTests/BrakkeMultiplicity.lean)

**本次数学范围的审阅已结束。合并状态仍为 NOT READY。** 以本版的具体声明、约定和实际调用为限。三位独立 Codex 审阅者从原文和锁定数学上游重建目标，另三位对 A、B/C 和更早的记录进行当前版本复判。均为独立 AI 审阅，尚无人类同行评审。以下新增的推论及反例保存在测试或证据中，未增设公开 API。

## 三个数学问题

### 一、权测度决定了什么

[独立目标](integral/target.md) · [逐项分析](integral/review.md) · [最终复判](integral/final-review.md)

在有限维实内积 Borel 空间的同一开集上，**两个满足本库可求长表示的 Varifold，若空间权测度相同，则联合测度相同**。[证明](integral/Integral.lean)先用密度正性恢复载体到零集之差，再用未加权载体的单位吹起唯一性识别切平面，最后在共同权测度上推前。无须两套代表逐点相同。

- [错误平面标签](integral/WrongPlane.lean)把平面中的横轴长度仍放在横轴上，却给它配上纵向切线。所得联合测度保留原权重和局部有限性，失去可求长表示。只核对位置边缘会遗漏错误。
- [零集修改](integral/NullChange.lean)对任一非零正维整 Varifold，在载体一点把重数改为 $1/2$，并任选平面。仍可表示同一个整 Varifold。零维按点计数，此修改可能改变测度。[重数补充检查](integral/Multiplicity.lean.in)核对了双倍原子和半权原子。
- [从平面到投影](bridge/D.lean)对任意位置和投影可测矩形核对联合质量。转换保留同一载体和重数，正维条件保留，不要求余维一。[去点例](bridge/Puncture.lean)中原点质量为零，原点仍属于环境空间支集。域外零质量没有排除这一现象。

### 二、整性约束的是哪些时间片

[独立目标](time/target.md) · [定义、积分与端点](time/review.md) · [实际检查](checks/second-look.log)

设 $m>0$，$E$ 的维数是 $m+1$，$P$ 是过原点的线性超平面。记 $\nu=\mathcal H^m\!\restriction P$，$I$ 是 Lebesgue 测度非零的区间，允许无界。对 $c\in[0,\infty]$，全空间常值族 $\mu_t=c\nu$ 满足

$$
\text{LeanGeometry 整 Brakke 流}\quad\Longleftrightarrow\quad c\in\mathbb N
\quad\Longleftrightarrow\quad\text{PaperLib 整 Brakke 流}.
$$

[附加证明](clients/Classification.lean.inc)和[独立复判](clients/verification.md)涵盖零和无穷。任取一个满足整性条件的时间片，限制其权测度恒等式到平面，对非零且 σ 有限的平面面积使用密度唯一性。无需假设环境 Hausdorff 测度 σ 有限，也不预设提升、载体或平面场。反向用零流和静止整平面。另有[独立的次单位重数排除法](bridge/Subunit.lean)，在 PaperLib 侧只需权重支配与单位球面积。正整数重数还可以在任意时刻消失，消失时刻的值为零。

- 正时间测度保证能选出好切片。[初时例](time/HalfEnd.lean.inc)给出仅在初时取半权平面的流，初始权测度没有任何整提升。更一般地，在右半时间轴初时可放置任意紧集上有限的测度，随后立即取零。时间积分忽略该点，有序端点的不等式仍须逐一检查。
- [右端检验](time/MassDrop.lean)在任意开域取内部紧支撑凸起函数 $g$，以 $(t-a)g(x)$ 检测终点。若 $a<b$ 且 $[a,b)$ 一直为零，则 $\mu_b=0$。[两种历史](time/Plane.lean)也说明保留到终点和恰在终点消失都可能合法，二者时间上几乎处处相等。随意更改终点可能使流失效。

### 三、与 PaperLib 比较到哪一步

[原定目标](bridge/target.md) · [逐项比较](bridge/review.md) · [端点反例](bridge/Endpoints.lean)

本库从全空间流沿同一测度族正向转换，保留统一选取的切片和曲率见证。一般局部开域的零延拓、一般逆向命题，以及各类代表的完全等价性均未声称。上述双向分类依赖特定平面族。PaperLib 可以把消失流限制到两个分立时刻，本库要求时域为区间。这个反例不处理相同区间上的一般逆命题。

[只在时间片上非负](bridge/NoExtension.lean)的 $t f(x)$ 在 $[0,1]$ 可作测试。取 $f(0)=1$，若保持片上原值并作全局非负的光滑延拓，原点处的时间导数既要为零又要为一。[逐时紧支撑](time/Test.lean)的 $g(tx)$ 也可能没有共同的紧支撑集。这些区别说明测试类需要单独比较，未排除通过逼近得到其他结论。

**保留的数学边界。** 半平面边缘与完整平面的半权重已在[上一批](../70cde24f2620bbc169cbec83bab87d159147cfd9/README.md)区分。本次没有证明一般仿射平移、单位正则性或光滑流到 Brakke 流的 Proposition 14.6.2。未预做 P6.4 的可忽略面积扰动下单位切平面转移。

## 交付范围与证据

[101 项静态清单](scope.tsv)与[清单外 5 项](extra.tsv)合成 [106 个去重主张](claims.txt)。它们含定义、结构、定理、实例与上游复用，不能计作 106 个新定理。令 $D$ 为此目录，`reviews/NN.json` 对应 `certificates/N.md`。前八份审阅的原始副本也保留在各自的独立重放目录，字节完全相同。

| 本版范围 | 项数 | 原始审阅与证书 |
|---|---:|---|
| D 可求长表示、线性平面、投影 | 13 | [表示 6](certificates/1.md) · [平面 6](certificates/2.md) · [转换 1](certificates/3.md) |
| E 时间片、整流、消失与兼容 | 15 | [定义 7](certificates/4.md) · [整流 3](certificates/5.md) · [静止 1](certificates/6.md) · [消失 2](certificates/7.md) · [转换 2](certificates/8.md) |
| A 密度、切平面和第一变分 | 33 | [复判日志](reuse-a/check.log) · [9](certificates/9.md)–[11](certificates/11.md) |
| B、C 吹起、锥、平面和模型 | 30 | [复判日志](reuse-bc/verify.log) · [12](certificates/12.md)–[20](certificates/20.md) |
| 早期范围及五项额外核对 | 10 + 5 | [复判说明](reuse-early/README.md) · [21](certificates/21.md)–[26](certificates/26.md) |
| Starter 独立包 | 单列 | [独立审阅和命令](starter-report.md) · [原日志](starter.log) |

[基准至本版](checks/diff.tsv)共 262 个路径。主库目录下 56 个文件分为 24 个直接定义模块和[逐项复查的 32 个文件](../70cde24f2620bbc169cbec83bab87d159147cfd9/history/files.tsv)，另核对了根入口。自[历史比对](../70cde24f2620bbc169cbec83bab87d159147cfd9/history/README.md)以来，[仅五个路径变化](checks/changes.txt)。`LeanGeometry/` 整棵 Git 树、顶层入口及锁定输入均未改变。32 份中有 21 个纯入口、3 个仅改导入、1 个移出定义、5 个接收既有声明、2 个原位改写私有证明。此前核对的 123 个名称中 51 个更换定义模块，不能从名称稳定推断归属不变。未发现应额外作为本批公开交付的新条目。此结论保留原历史比对的边界，未逐一比较所有战术环境和证明项。

额外核对的 `CovariantDerivative.trivial_contMDiff` 由本库提供。另四项是经指定入口复用的 Tau Ceti、Mathlib 成果。错换公开入口不能用同名声明出证。所有旧版证书仅支持各自的原提交。本次依据原审、实际变化和当前复判重发，未迁移旧证书。

## 复核与恢复

1. 使用可信 Git 副本和精确提交，先在解出的证据根目录 `E` 执行 `sha256sum --quiet -c SHA256SUMS`。确认审阅者、数学范围、原文和依赖。不要把摘要检查视为来源认证。
2. 切到对应源码版本，按项目说明准备锁定的依赖。先核查证据中的脚本。下面从源码根目录运行。第二条复核已构建的公开入口及 Starter 日志，余下两条分别重放 D、E 的独立调用和扩展常数分类。

```bash
D="$E/$(git rev-parse HEAD)"
bash "$D/replay.sh"
bash "$D/checks/second-look.sh" "$D"
lake env bash "$D/clients/classify.sh"
```

3. 在证据的可写副本中可用 [recover.sh](checks/recover.sh) 复核本轮抽查。`W` 指向可写的本版证据副本。在已有对应目标的可信源码仓库中运行 `W="$D" bash "$D/checks/recover.sh"`。它通过 Git bundle 建新检出，复用已备外部包，禁用 Lake 制品缓存，隔离本库和两个路径包。`cold-root` 记录新目录。脚本跑完后在该目录重复上面的客户端。工具链为 Lean 4.36.0，[锁定输入](checks/locks.sha256)共 18 个依赖。证据内绝对路径只标识当时的机器。
4. 需要重新出证时，在已审阅的可信检出用 `python3 -B scripts/acceptance.py --batch "$new_dir" "$D"/reviews/*.json`，指定不存在的输出目录。若版本有变化，先作当前独立复判。检查是否仍覆盖交付，再决定能复用哪些历史分析。Starter 的测试和公理探针及依赖身份见 [独立准备](starter-setup.sh)、[依赖版本](starter-setup.log)和[检查命令](starter-evidence.py)。初次解析时有 QinCompat、OpenGACompat 缺省清单提示，16 个 Git 包和根清单复核通过。完整配置、Mathlib 轻量入口、下游调用和公理检查均成功。

### 验证层次

- [官方批处理](checks/batch.log)采用当前开发环境的已有构建输出和隔离的制品缓存设置。[恢复检出逐份重放](checks/replay.log)逐项复现类型和公理列表。主库严格构建、注册测试及全库传递公理审计通过。1,537 个模块，23,914 个声明，含 14,956 个私有声明，仅 propext、Classical.choice 和 Quot.sound。26 个独立公开导入探针均核对声明归属、类型、无占位和公理。
- [独立专项](checks/audit.log)包括 DLS、Ilmanen、Q 值函数、高斯理论、PaperLib、Starter 及 15 个知识索引导入。另有[工作流测试](checks/unittest.log)和[Skills 完整性](checks/skills.log)。[恢复构建](checks/recover.log)从空的本地包输出编译 90 个主库、13 个测试、2 个本地兼容模块。抽查[39 个目标](checks/targets)的公开、私有、服务器产物共 117 份，逐字节一致。[D、E 客户端重放](checks/second-look.log)与[扩展分类](checks/cold-classify.log)通过。复用已有上游产物，未证明全部上游的独立构建来源。
- [范围复核](checks/scope.log)逐份删除一份主库证书，26 次全部准确拒绝。漏 Starter、错日志、错公开入口、混入 19 份旧记录也被拒绝。[离线 PR 接收模拟](checks/intake.log)使用本次真实差异和记录，模拟三页数据。缺页、错误的 PR 归属、收集过程中正文改变、错误版本和检查范围不足均被拒绝。改写审阅文字后仍可能通过格式检查，但规范化正文摘要改变。需比对 PR 中实际归档的原文和摘要。没有调用 GitHub 创建 PR、评论或运行 CI。

### P6.2 新上下文继续推导

一名未继承此前对话的 Codex 审阅者只获得从 bundle 恢复的已构建检出、本次交接片段和一个问题。固定平面的重数为 $3/2$，是否可以持续存在，换一种整提升或仅保留初值如何？

[实际结果](resumed/README.md)比仅套用常值分类多走了一步。[新证明](resumed/ThreeHalves.lean.inc)对任一全空间整流，无须事先假设它是平面族，在同一零测时间集外同时排除所有重数 $3/2$ 的线性平面。量词是先取几乎所有时间，再取任意平面。理由是先选出一个整切片，再用密度唯一性排除任意候选平面，避免对不可数个例外集取并集。若时间区间有最小元，只保留初时质量仍同时满足两套定义。

首次时钟读数后约 5 秒定位、21 秒完成首次重放、81 秒首次通过新调用。计时不含环境准备、先前数学探索和正式独立验收。这个例子只核对能否接着证明。它没有比较两种研究方式、不同机器或模型，不能用于估计 100 倍目标。新调用保存在证据侧，不另作主库主张。

重放可在干净且已构建的项目根目录执行 `bash "$D/resumed/restore.sh"`。[还原脚本](resumed/restore.sh)用[清单](resumed/inputs.sha256)提取当时提供的 187 个文件。当时的 README 仅含数学部分，保留[初稿](resumed/initial-readme.txt)以还原原摘要。其他内容直接从此版证据中提取。[重新提取后的检查](checks/resume.log)核对了同一批输入和五条新增证明。该检出和原工程共用机器与已备外部依赖，尚需按 Roadmap 进行真正的异机中断与恢复。

### P6.3 首次接入与论文工程

基准提交没有本版的范围选择和证书程序。依工作流首次接入的保守安排，根包、Tosatti-KAWA 与 QinBridge 都应接受检查。报告的范围由实际数学交付决定，本次需主库及 Starter 记录。论文工程变动仅涉及 README 与递归核对模块的审计脚本。未新增论文数学主张。

本机使用恢复检出，逐文件比较论文工程源码和清单后，复用已有论文构建输出。在父子工程各自的环境中，先检查目标状态，再运行原工程的数学调用和公理、依赖边审计。[父包与首轮记录](checks/papers.log)保留了一次有意义的失败。父包 186 个模块、2,628 个声明、12,164 条边与 163 份测试通过。子包首份 DifferentialGeometry 依赖有正确的源码提交，但缺整个构建目录。禁止重编时 Lake 正确拒绝，不能把依赖锁匹配当成环境可用。

[复核并重试](checks/qin-retry.log)时，核对两个副本的锁定 URL、提交 `260d78bde1734eea2c25ed8b015c254d680f481f`、源码树、已跟踪文件状态与工具链，仅将独立检出中的依赖指向有产物的同版副本。QinBridge 在禁止重编时确认目标有效，35 个模块、432 个声明、3,102 条边和 33 份测试通过。两个包生成的公理表、依赖边表逐字节符合库内记录。复现方式见[首次检查](checks/papers.sh)及[子包恢复](checks/qin-retry.sh)，参数为当时可用的预构建副本。未进行论文工程的全冷重编或可选逐模块内核重放。

**后续。** 按[已有 Roadmap](https://github.com/FilSid/LeanGeometry/blob/f919e7f61f1fae4f7d07147ffc618a57dd9202ae/roadmap/README.md#p6-integration-and-recovery)推进跨机器接续实验与长期证据保存。本表不保证覆盖未来提交。正式候选冻结后，重新确认完整差异、构建来源与独立审阅，按精确版本重新出证。首次上线须独立核查工作流、实际 base、head、测试合并版本、GitHub Actions 检查和证据原文。LG4 正式更新仍留到合并后。
