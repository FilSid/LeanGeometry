# LeanGeometry P6 evidence

[GitHub math display follow-up at 8eb0d15](8eb0d155dc708fb48904d155ed40ebc2534762be/README.md)

[Homepage, corrections and subject reviews at 618b71b](618b71b62787d45ae313a9860275edde3a96647c/README.md) (documentation review)

[Unit tangent transfer, review and replay at 0e54ddf](0e54ddf7f9ff3d4f597a0c61edd40f318bef12c2/README.md)
· [Certificate](0e54ddf7f9ff3d4f597a0c61edd40f318bef12c2/certificate.md)

[Remote history audit and independent-machine procedure](f64c56c75e61dfc8f7d93c225814347c4bb7e6a3/README.md)
· [Research time and reuse](f64c56c75e61dfc8f7d93c225814347c4bb7e6a3/efficiency.md)

Find the folder named by the **full source commit**. Keep the evidence commit separately.
For historical P6.1 use the [fixed scope](f919e7f61f1fae4f7d07147ffc618a57dd9202ae/claims.txt).
A newer tree can contain older records. Check the revision in each report. Historical analyses
describe their own dates. In a full clone after fetching both branches, with a separately
verified evidence commit in `EVIDENCE`, run in Bash

```bash
set -euo pipefail
snapshot=$(mktemp -d)
git archive "${EVIDENCE:?supply the full evidence commit}" | tar -xC "$snapshot"
(cd "$snapshot" && sha256sum --quiet -c SHA256SUMS)
```

## Historical snapshots

[远端恢复与重放](pilot/recovery.md) · [P6.4 单位切平面转移，两组同机可行性试验](pilot/README.md)

**P6.1 已按当前数学范围收束。P6.2、P6.3 继续，合并状态仍为 NOT READY。**
这是独立于开发树的历史快照，按受审提交定位。请从本批源码的 `roadmap/README.md` 中 P6 integration and recovery 一节继续。这里不维护第二份计划。

- [P6.2 断点接续、P6.3 恢复与 P6.4 题面](2173b9e75bf482a6f8d441514309a97cc5674baa/README.md)对应开发提交 `2173b9e75bf482a6f8d441514309a97cc5674baa`，收录两次实际数学接续及独立审阅。历史证书继续绑定原版本。
- [D、E 联合审阅和全范围复判](f919e7f61f1fae4f7d07147ffc618a57dd9202ae/README.md)对应开发提交 [f919e7f](https://github.com/FilSid/LeanGeometry/commit/f919e7f61f1fae4f7d07147ffc618a57dd9202ae)，包括 [101 个条目](f919e7f61f1fae4f7d07147ffc618a57dd9202ae/scope.tsv)、[5 项额外归属与复用](f919e7f61f1fae4f7d07147ffc618a57dd9202ae/extra.tsv)、26 份主库证书、Starter 及[独立重放](f919e7f61f1fae4f7d07147ffc618a57dd9202ae/checks/replay.log)。
- [第二批联合审阅、历史比对和重放](70cde24f2620bbc169cbec83bab87d159147cfd9/README.md)对应 `70cde24f2620bbc169cbec83bab87d159147cfd9`。上一批记录按原版本保存。
- [第一批联合审阅、实际反例及重放说明](f2d5ae9cb53fabfc375861db1970cb97fe18b293/README.md)对应开发提交 [f2d5ae9](https://github.com/FilSid/LeanGeometry/commit/f2d5ae9cb53fabfc375861db1970cb97fe18b293)。
- [较早的六份证书和 Starter 证据](0a5a96949da3c54f54bcfbfcbd982f7779b9ef7b/README.md)只适用于 [0a5a969](https://github.com/FilSid/LeanGeometry/commit/0a5a96949da3c54f54bcfbfcbd982f7779b9ef7b)。
- [独立研究留存](research/README.md)包括静态平面 Brakke 流、三个上游入口的迁移和候选版本补丁。未将这些试验计入主库验收。

使用包含本快照的 Git 仓库或已保存的 Git bundle。在开发树中也可先运行 `git fetch origin refs/heads/evidence/p6`，使用 `FETCH_HEAD` 取得证据提交。请核对它与独立记录的精确提交一致。

```sh
snapshot=$(git rev-parse refs/heads/evidence/p6)  # 刚从远端获取时可换成 FETCH_HEAD
git cat-file -e "$snapshot":f919e7f61f1fae4f7d07147ffc618a57dd9202ae/README.md || exit 1
echo "$snapshot"
E=$(mktemp -d)
git archive "$snapshot" | tar -xC "$E"
(cd "$E" && sha256sum --quiet -c SHA256SUMS)
```

每次重放需使用相应的源代码提交和依赖锁。摘要仅检查文件完整性。Git 分支可移动，尚未取得受保护的发布归档、异地恢复证明或真实合并 CI 记录。请另外保存证据提交和导出副本。原有日志中的时间、工作路径与旧署名按当时环境保留。历史脚本只用于说明当时的实验，先核查路径和输入再使用。项目方确认全部原创贡献适用 Apache 2.0，见本批源码的 LICENSE 和 README.md。上游材料保留原有许可与署名。
