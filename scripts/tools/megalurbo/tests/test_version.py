"""Real filesystem event checks, independent of Lean."""
import os
from pathlib import Path
from runpy import run_path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

Guard = run_path(Path(__file__).resolve().parents[1] / "src/version.py")["Guard"]


@unittest.skipUnless(sys.platform == "darwin", "macOS vnode events")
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
        # Exercise the descriptor path even on Macs with a low soft limit.
        with patch("resource.getrlimit", return_value=(512, 512)), \
                patch("os.open", side_effect=PermissionError):
            with self.assertRaises(PermissionError):
                Guard([self.src])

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
        with patch("resource.getrlimit", return_value=(256, 256)):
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
