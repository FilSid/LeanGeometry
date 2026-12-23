# P6.2–3 · 从远端资料重建

本轮使用 2026-12-23 UTC 的[双分支推送](push.log)及[远端提交](refs)。GitHub 重新下载开发树 `2173b9e` 和独立证据 `6f00d75`。主库、锁与 `f919e7f` 相同。新增注册测试不在旧证书范围。[新上下文读者的复核](reader/README.md)覆盖 583 文件的来源、反例、恢复缺口、迁移资料和历史范围。静态审计逐字节重放，44 份跨版证书有重叠。不可从残留 JSON 反推应有范围。

[新建输入](inputs)在隔离目录重取，未借用原 Lean、外部包或本库缓存。按 release.sh 的发行摘要和 Git 修订核对 4.36.0，fetch.py 取 15 份锁定包，PaperLib 在临时限制单文件大小的首次尝试中 index-pack 失败，保留[记录](record/paper)。随后 partial.py 使用 Git blob:none 取同一锁，稀疏闭包 48 模块通过原检查。此适配仅用于本次补取。scope.py 从题面、切片及半平面目标求依赖并生成临时 subset.toml 供窄范围冷建，略去无关 PaperLib，未修改库或锁。用 Mathlib 原生 cache --cache-from=master get 取 3367 项。[定向严格构建](record/restore)成功，审阅和试验用原始 lakefile。[有关计时](record)有重叠，记录的准备首尾相隔 218 秒，包括预检与编排，不代表用户的固定安装时长。

[断网重放](replay)依赖上述临时路径及新的内存盘。按输入建立相同环境后可照录其中检验步骤，恢复时请替换路径。实际检查了 FixedTimeSlice、TangentPlane、HalfPlaneTangent、SliceRectifiability、题面、历史切片断点、14 个公理查询和证书 9、10、20、23 的数学客户端。四份输出逐字节一致。[断言和诊断](replayed)与[命令结果](record/replay)可复核。直接用像上面积替换诱导面积的重写未通过，说明仍缺过渡，不否定面积公式。这里没有重跑全部历史构建、独立审阅与 CI。

当前工具没有可创建独立计算实例的远端任务入口。读者是独立上下文，重建在同机新目录，Lean 重放另用 Linux 命名空间限制可见路径并断网。内核及物理资源仍相同。未验证真正异机、远端留存期限、离线长期存储或跨模型恢复。主库正式交付仍为 NOT READY。

### 复原当次远端指针

reader 下的复核脚本针对下载当时的 `refs/remotes/origin/*`，会严格拒绝已经移动的引用。随附 Git 包包括当时的三个远端跟踪引用和更新的两条本地分支。可在空目录按以下方式重放，不需要回退现有工程。

```bash
set -euo pipefail
# E 为导出的 pilot 绝对路径，B 为提供的 Git bundle 绝对路径。
git init -q recovered
git -C recovered fetch --no-tags "$B" 'refs/remotes/origin/*:refs/remotes/origin/*'
mkdir snapshot
git -C recovered archive 6f00d7545ccb92cb8e6bdca5033fa4c3c9674d12 | tar -xC snapshot
cp -R "$E/reader" .
(cd reader && bash restore.sh)
```

这会向历史快照进行核对，不能用整个新增的试验树替代历史快照。
