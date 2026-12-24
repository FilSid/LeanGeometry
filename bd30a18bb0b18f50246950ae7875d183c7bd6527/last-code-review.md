# Independent tooling review

I reviewed `9b7e276` and `4bf8d30` against the repository instructions, Lean orchestrator’s shared-tree rules and PR acceptance requirements. I found no new regression in these changes.

- **Shared worktree.** I reproduced the loss of an uncommitted replacement directory before the fix and its preservation after it. A missing file still matches an incoming deletion. Live and dangling symlinks, a FIFO and an unreadable replacement survived the conflict check. On a failed merge, both tracked and untracked files set aside by sync remained recoverable when a new dangling symlink occupied the original path.
- **PR evidence.** Both reads still check the expected head, base SHA, main branch, target repository and open state. The final body comparison remains in place. The new test varies the second read’s target repository. I found no tracked use of the removed `FIELDS` constant.

**Pre-existing data-loss risk.** In `pool.py` lines 140–141, failed-merge cleanup unconditionally unlinks temporarily restored paths. I deleted a file locally and upstream, then injected a fresh edit immediately before the real Git merge. Git refused to overwrite the edit, but cleanup deleted it on both revisions of the sync implementation. Limit the fix’s guarantee to replacements it checks. Guard this cleanup against subsequent edits and add a regression test.

All 53 offline tests passed (14 pool, 24 PR collector, 15 acceptance). I used temporary Git repositories and mocked PR responses. I did not build Lean, contact GitHub, run upstream CI or audit the full pipeline.

## Follow-up review of the deletion rollback fix

**Resolved.** I reviewed the revised `pool.py` (Git blob `38c5eec8`) and `test_pool.py` (`a8c1d2cc`). All 15 pool tests passed. In independent temporary repositories with Git 2.56.1, a path deleted on both sides stayed absent until the real merge and fast-forwarded cleanly. I then inserted a new draft, dangling symlink or directory containing notes just before separate real merges. Git refused each merge. All replacements survived, HEAD and the index stayed unchanged, and sync restored another file it had set aside. An unrelated merge conflict also left the matching deletion intact.

The same experiment at `9b7e276` lost the draft and symlink and interrupted rollback on the directory. Removing temporary checkouts and their cleanup closes this failure mode. These tests exercised writes before merge and did not cover arbitrary writes during Git’s own filesystem operations.

I also verified that the subsequent `pool.py` blob `439c8c09` differs only in its help text explaining stash recovery. All 15 tests passed again on that version.

## Final review at `cecc01f6271c043cebe85b9fb19743e0e6c0d874`

The checked-out `pool.py` matches committed blob `68ac45d57a1457b9eb79e107d32e964fe5dc5768`. All 15 pool tests and the separate rapid-retry reproducer passed. I independently forced two real Git merge failures on the same file and then a successful retry with a fixed timestamp. The original `9b7e276` reused a single recovery path and deleted it on success. The final code allocated separate directories with `tempfile.mkdtemp`. Both reported recovery copies survived the retry at their original paths with unchanged bytes and inodes. Both intervening drafts also survived in the locations where I saved them. I found no outstanding issue in the reviewed changes under the documented rule to finish writing affected files before sync.
