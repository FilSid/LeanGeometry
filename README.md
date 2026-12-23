# LeanGeometry · P6 验收与研究资料

**第一批三个主题已经过独立审阅及本地出证。全分支仍为 NOT READY。**
这是独立于开发树的历史快照，按受审提交定位。请从[已有 Roadmap](https://github.com/FilSid/LeanGeometry/blob/f2d5ae9cb53fabfc375861db1970cb97fe18b293/roadmap/README.md#p6-integration-and-recovery)继续。这里不维护第二份计划。

- [第一批联合审阅、实际反例及重放说明](f2d5ae9cb53fabfc375861db1970cb97fe18b293/README.md)对应开发提交 [f2d5ae9](https://github.com/FilSid/LeanGeometry/commit/f2d5ae9cb53fabfc375861db1970cb97fe18b293)。
- [较早的六份证书和 Starter 证据](0a5a96949da3c54f54bcfbfcbd982f7779b9ef7b/README.md)只适用于 [0a5a969](https://github.com/FilSid/LeanGeometry/commit/0a5a96949da3c54f54bcfbfcbd982f7779b9ef7b)。
- [独立研究留存](research/README.md)包括静态平面 Brakke 流、三个上游入口的迁移和候选版本补丁。未将这些试验计入主库验收。

从任意已获取本项目的 Git 仓库恢复，先记下证据提交。以后可直接用该提交重建同一份材料。

```sh
git fetch origin refs/heads/evidence/p6
snapshot=$(git rev-parse FETCH_HEAD)
echo "$snapshot"
E=$(mktemp -d)
git archive "$snapshot" | tar -xC "$E"
(cd "$E" && sha256sum --quiet -c SHA256SUMS)
```

每次重放需使用相应的源代码提交和依赖锁。摘要仅检查文件完整性。Git 分支可移动，尚未取得受保护的发布归档、异地恢复证明或真实合并 CI 记录。请另外保存证据提交和导出副本。原有日志中的时间、工作路径与旧署名按当时环境保留。历史脚本只用于说明当时的实验，先核查路径和输入再使用。原创材料适用[项目许可范围](https://github.com/FilSid/LeanGeometry/blob/f2d5ae9cb53fabfc375861db1970cb97fe18b293/README.md#许可与署名)，上游和历史贡献保留原有权利。
