# LeanGeometry · P6 验收与研究资料

**第二批 B、C 两组已完成独立审阅及本地出证。全分支仍为 NOT READY。**
这是独立于开发树的历史快照，按受审提交定位。请从本批源码的 `roadmap/README.md` 中 P6 integration and recovery 一节继续。这里不维护第二份计划。

- [第二批联合审阅、历史比对和重放](70cde24f2620bbc169cbec83bab87d159147cfd9/README.md)对应 `70cde24f2620bbc169cbec83bab87d159147cfd9`。上一批记录按原版本保存。
- [第一批联合审阅、实际反例及重放说明](f2d5ae9cb53fabfc375861db1970cb97fe18b293/README.md)对应开发提交 [f2d5ae9](https://github.com/FilSid/LeanGeometry/commit/f2d5ae9cb53fabfc375861db1970cb97fe18b293)。
- [较早的六份证书和 Starter 证据](0a5a96949da3c54f54bcfbfcbd982f7779b9ef7b/README.md)只适用于 [0a5a969](https://github.com/FilSid/LeanGeometry/commit/0a5a96949da3c54f54bcfbfcbd982f7779b9ef7b)。
- [独立研究留存](research/README.md)包括静态平面 Brakke 流、三个上游入口的迁移和候选版本补丁。未将这些试验计入主库验收。

使用含本快照的本地仓库或已保存的 Git bundle。先确认取到本批版本，再重建同一份材料。

```sh
snapshot=$(git rev-parse refs/heads/evidence/p6)
git cat-file -e "$snapshot":70cde24f2620bbc169cbec83bab87d159147cfd9/README.md || exit 1
echo "$snapshot"
E=$(mktemp -d)
git archive "$snapshot" | tar -xC "$E"
(cd "$E" && sha256sum --quiet -c SHA256SUMS)
```

每次重放需使用相应的源代码提交和依赖锁。摘要仅检查文件完整性。Git 分支可移动，尚未取得受保护的发布归档、异地恢复证明或真实合并 CI 记录。请另外保存证据提交和导出副本。原有日志中的时间、工作路径与旧署名按当时环境保留。历史脚本只用于说明当时的实验，先核查路径和输入再使用。项目方确认全部原创贡献适用 Apache 2.0，见本批源码的 LICENSE 和 README.md。上游材料保留原有许可与署名。
