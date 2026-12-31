"""Real filesystem event checks, independent of Lean."""
import os
from pathlib import Path
from runpy import run_path
import errno
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

module = run_path(Path(__file__).resolve().parents[1] / "src/version.py")
Guard, Inotify = module["Guard"], module["Inotify"]


class VersionTests(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.parent = self.root / "Project"
        self.parent.mkdir()
        self.src = self.parent / "A.lean"
        self.src.write_bytes(b"ab")

    def guard(self, *paths):
        guard = Guard(paths)
        self.addCleanup(guard.close)
        self.assertTrue(guard.valid())
        return guard

    def test_overwrite_preserving_length_and_content_is_sticky(self):
        guard = self.guard(str(self.src), self.src)
        with self.src.open("r+b") as f:
            os.pwrite(f.fileno(), b"x", 0)
            os.pwrite(f.fileno(), b"a", 0)
            self.assertEqual(self.src.read_bytes(), b"ab")
            self.assertFalse(guard.valid())
        self.assertFalse(guard.valid())
        guard.close()

    def test_atomic_replace_and_ancestor_rename(self):
        guard = self.guard(self.src)
        temp = self.parent / "new"
        temp.write_bytes(b"ab")
        self.assertTrue(guard.valid())
        temp.replace(self.src)
        self.assertFalse(guard.valid())
        guard = self.guard(self.src)
        self.parent.rename(self.root / "Moved")
        self.assertFalse(guard.valid())

    def test_missing_target_and_siblings(self):
        missing = self.parent / "new" / "P.olean"
        guard = self.guard(missing, self.src)
        self.src.with_suffix(".ilean").write_bytes(b"x")
        missing.parent.mkdir()
        self.assertTrue(guard.valid())
        (missing.parent / "Q.olean").write_bytes(b"x")
        self.assertTrue(guard.valid())
        missing.write_bytes(b"x")
        self.assertFalse(guard.valid())

    def test_links_and_targets(self):
        alias = self.root / "alias"
        alias.symlink_to(self.parent.name)
        src = alias / self.src.name
        guard = self.guard(src)
        self.src.write_bytes(b"cd")
        self.assertFalse(guard.valid())
        guard = self.guard(src)
        replacement = self.root / "replacement"
        replacement.symlink_to(self.parent)
        replacement.replace(alias)
        self.assertFalse(guard.valid())
        link = self.root / "dangling"
        link.symlink_to("alias/B.lean")
        guard = self.guard(link)
        (self.parent / "B.lean").write_bytes(b"x")
        self.assertFalse(guard.valid())

    def test_reads_are_harmless_but_attribute_changes_revoke(self):
        guard = self.guard(self.src)
        self.assertEqual(self.src.read_bytes(), b'ab')
        self.assertTrue(guard.valid())
        self.src.chmod(0o400)
        self.assertFalse(guard.valid())

    def test_loop_and_denied_open_fail_closed(self):
        loop = self.root / "loop"
        loop.symlink_to("loop")
        with self.assertRaises(OSError):
            Guard([loop])
        with patch("os.lstat", side_effect=PermissionError):
            with self.assertRaises(PermissionError):
                Guard([self.src])

    def test_real_backend(self):
        if sys.platform in ("linux", "darwin"):
            backend = Inotify if sys.platform == "linux" else module["Kqueue"]
            self.assertIsInstance(self.guard(self.src)._events, backend)

    def test_polled_paths_when_watch_budget_runs_out(self):
        guard = self.guard(self.src)
        with patch.object(guard._events, 'watch', return_value=-1):
            other = self.parent / "B.olean"
            other.write_bytes(b"1")
            guard.extend([other])
        self.assertTrue(guard.valid())
        other.write_bytes(b"22")
        self.assertFalse(guard.valid())

    def test_queue_overflow_discards_generation(self):
        events = Inotify.__new__(Inotify)
        events.fd = -1
        with patch.dict(Guard.__init__.__globals__, monitor=lambda: events), \
                patch.object(events, "close"), \
                patch("os.read", return_value=Inotify.EVENT.pack(-1, 0x4000, 0, 0)):
            guard = Guard([])
            self.assertFalse(guard.valid())
            self.assertFalse(guard.valid())
            events.close.assert_called_once()

    @unittest.skipUnless(sys.platform == "linux", "Linux watch limit")
    def test_watch_limit(self):
        events = Inotify()
        self.addCleanup(events.close)
        with patch.object(events, 'add', return_value=-1), patch.object(events, 'error', return_value=errno.ENOSPC):
            self.assertEqual(events.watch(self.src, self.src.stat()), -1)

    def test_extend_reuses_and_preserves_old_changes(self):
        other = self.parent / "B.olean"
        other.write_bytes(b"B")
        guard = self.guard(self.src)
        previous = guard.watched
        guard.extend([self.src, other, other])
        self.assertEqual(guard.watched, previous + 1)
        self.assertTrue(guard.valid())
        other.write_bytes(b"C")
        self.assertFalse(guard.valid())
        with self.assertRaises(OSError):
            guard.extend([self.src])
        guard = self.guard(self.src)
        self.src.write_bytes(b"cd")
        guard.extend([other])
        self.assertFalse(guard.valid())

    def test_metadata_overflow_and_close(self):
        missing = self.parent / "future"
        with patch.dict(Guard.__init__.__globals__, monitor=lambda: None):
            guard = self.guard(self.src, missing)
            missing.write_bytes(b"x")
            self.assertFalse(guard.valid())
            guard = self.guard(self.src)
            self.src.unlink()
            self.assertFalse(guard.valid())
        guard = self.guard(self.parent)
        guard.close()
        self.assertFalse(guard.valid())


if __name__ == "__main__":
    unittest.main()
