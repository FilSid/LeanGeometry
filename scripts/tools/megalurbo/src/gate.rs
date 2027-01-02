//! Short-lived CLI processes share a private directory. No daemon or history.
//! A kernel file lock guards the queue. Waiting clients can be killed safely.
use std::env;
use std::fs::{self, DirBuilder, File, TryLockError};
use std::io::{self, Error};
use std::os::unix::fs::{DirBuilderExt, FileExt, MetadataExt};
use std::path::{Path, PathBuf};
use std::thread::sleep;
use std::time::{Duration, Instant};

pub fn state() -> io::Result<PathBuf> {
    let path = env::var_os("MEGALURBO_HOME")
        .map(PathBuf::from)
        .or_else(|| env::var_os("HOME").map(|h| PathBuf::from(h).join(".cache/megalurbo")))
        .ok_or_else(|| Error::other("set MEGALURBO_HOME to a private absolute directory"))?;
    if !path.is_absolute() {
        return Err(Error::other("MEGALURBO_HOME must be absolute"));
    }
    DirBuilder::new()
        .recursive(true)
        .mode(0o700)
        .create(&path)?;
    let m = fs::symlink_metadata(&path)?;
    if !m.is_dir() || m.mode() & 0o077 != 0 || m.uid() != current_uid() {
        return Err(Error::other(
            "expected your own private state directory (0700)",
        ));
    }
    Ok(path)
}

fn current_uid() -> u32 {
    unsafe extern "C" {
        fn geteuid() -> u32;
    }
    // SAFETY: POSIX geteuid takes no pointers and has no error case.
    unsafe { geteuid() }
}

fn lock_file(path: &Path) -> io::Result<File> {
    File::options()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(path)
}

pub fn mutex(path: &Path) -> io::Result<File> {
    let f = lock_file(path)?;
    f.lock()?;
    Ok(f)
}

pub fn try_take(f: &File) -> io::Result<bool> {
    match f.try_lock() {
        Ok(()) => Ok(true),
        Err(TryLockError::WouldBlock) => Ok(false),
        Err(TryLockError::Error(e)) => Err(e),
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Kind {
    Check,
    Audit,
    Build,
    Mixed,
    Leaf,
}
impl Kind {
    fn name(self) -> &'static str {
        match self {
            Self::Check => "check",
            Self::Audit => "audit",
            Self::Build => "build",
            Self::Mixed => "mixed",
            Self::Leaf => "leaf",
        }
    }
}

struct Job {
    id: u64,
    kind: Kind,
    agent: String,
    active: bool,
}

fn jobs(home: &Path) -> io::Result<Vec<Job>> {
    let mut jobs = Vec::new();
    for item in fs::read_dir(home)? {
        let e = item?;
        let name = e.file_name();
        let name = name.to_string_lossy();
        let Some(rest) = name.strip_prefix("job.") else {
            continue;
        };
        let invalid = || Error::other("malformed queue record");
        let mut fields = rest.splitn(4, '.');
        let id = fields
            .next()
            .ok_or_else(invalid)?
            .parse()
            .map_err(|_| invalid())?;
        let active = match fields.next() {
            Some("run") => true,
            Some("wait") => false,
            _ => return Err(invalid()),
        };
        let kind = match fields.next() {
            Some("check") => Kind::Check,
            Some("audit") => Kind::Audit,
            Some("build") => Kind::Build,
            Some("mixed") => Kind::Mixed,
            Some("leaf") => Kind::Leaf,
            _ => return Err(invalid()),
        };
        let agent = fields.next().ok_or_else(invalid)?.to_string();
        let f = File::open(e.path())?;
        if try_take(&f)? {
            if active {
                return Err(Error::other(
                    "interrupted execution, check child processes and outputs before running 'megalurbo recover'",
                ));
            }
            fs::remove_file(e.path())?;
        } else {
            jobs.push(Job {
                id,
                active,
                kind,
                agent,
            });
        }
    }
    Ok(jobs)
}

// A mixed Lake driver holds a root lock but uses no seat. Its compiler
// processes must be able to finish even if a later exclusive build queues.
// One slow audit at most. Among eligible requests prefer the agent with
// fewer active checks, then the oldest ticket.
fn next(jobs: &[Job], capacity: usize, latest: u64) -> Option<u64> {
    let mixed = jobs.iter().any(|x| x.active && x.kind == Kind::Mixed);
    let running: Vec<_> = jobs
        .iter()
        .filter(|x| x.active && x.kind != Kind::Mixed)
        .collect();
    if running.len() >= capacity || running.iter().any(|x| x.kind == Kind::Build) {
        return None;
    }
    let barrier = jobs
        .iter()
        .filter(|x| !x.active && x.kind == Kind::Build)
        .map(|x| x.id)
        .min()
        .unwrap_or(u64::MAX);
    let audit = running.iter().any(|x| x.kind == Kind::Audit);
    let pending = jobs.iter().filter(|x| {
        !x.active
            && (x.id < barrier || (mixed && x.kind == Kind::Leaf))
            && !(mixed && x.kind == Kind::Mixed)
    });
    if !mixed && pending.clone().next().is_none() && barrier != u64::MAX && running.is_empty() {
        return Some(barrier);
    }
    // A saturated build cannot yield a running Lean process. Keep a seat
    // available for other work in mixed mode, except on a one-seat machine.
    let leaves = running.iter().filter(|x| x.kind == Kind::Leaf).count();
    let eligible = pending.filter(|x| match x.kind {
        Kind::Audit => !audit,
        Kind::Leaf => mixed && leaves < (capacity - 1).max(1),
        _ => true,
    });
    let oldest = eligible.clone().map(|j| j.id).min()?;
    if latest.saturating_sub(oldest) >= capacity as u64 {
        return Some(oldest);
    }
    eligible
        .min_by_key(|x| (running.iter().filter(|r| r.agent == x.agent).count(), x.id))
        .map(|x| x.id)
}

// Keep the arrival sequence on the existing mutex file. Deriving the next ID
// from live jobs alone would let an endless stream reuse one recently freed ID.
fn latest(guard: &File) -> io::Result<u64> {
    let mut buf = [0; 8];
    guard.read_exact_at(&mut buf, 0)?;
    Ok(u64::from_le_bytes(buf))
}

pub struct Lease {
    path: PathBuf,
    _owner: File,
    start: Instant,
    wait: Duration,
}
impl Lease {
    pub fn enter(kind: Kind) -> io::Result<Self> {
        Self::acquire(kind, false)?.ok_or_else(|| Error::other("missing lease"))
    }

    // A batch already holds one seat. Never queue another behind work that
    // might itself require the first seat to be released.
    pub fn try_extra() -> io::Result<Option<Self>> {
        Self::acquire(Kind::Check, true)
    }

    fn acquire(kind: Kind, extra: bool) -> io::Result<Option<Self>> {
        let start = Instant::now();
        let home = state()?;
        let agent = env::var("MEGALURBO_AGENT").unwrap_or_else(|_| "local".into());
        if agent.len() > 64
            || agent.is_empty()
            || !agent
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b"_-".contains(&b))
        {
            return Err(Error::other(
                "expected a short alphanumeric MEGALURBO_AGENT, '-' and '_' allowed",
            ));
        }
        // Serialize the short ledger update. A simultaneous arrival at
        // the mutex is not evidence that all compiler seats are occupied.
        let guard = mutex(&home.join("queue"))?;
        let capacity = match fs::read_to_string(home.join("slots")) {
            Ok(s) => crate::number(&s)?,
            Err(e) if e.kind() == io::ErrorKind::NotFound => 3,
            Err(e) => return Err(e),
        };
        let mut list = jobs(&home)?;
        if kind == Kind::Leaf && !list.iter().any(|j| j.active && j.kind == Kind::Mixed) {
            return Err(Error::other("missing mixed build owner"));
        }
        if extra
            && (list.len() >= capacity
                || list
                    .iter()
                    .any(|j| !j.active || matches!(j.kind, Kind::Build | Kind::Mixed)))
        {
            return Ok(None);
        }
        let id = if list.is_empty() {
            1
        } else {
            latest(&guard)? + 1
        };
        guard.write_all_at(&id.to_le_bytes(), 0)?;
        let path = home.join(format!("job.{id}.wait.{}.{agent}", kind.name()));
        let f = File::create_new(&path)?;
        f.lock()?;
        let run = home.join(format!("job.{id}.run.{}.{agent}", kind.name()));
        list.push(Job {
            id,
            agent,
            kind,
            active: false,
        });
        let mut guard = guard;
        while !extra && next(&list, capacity, latest(&guard)?) != Some(id) {
            drop(guard);
            sleep(Duration::from_millis(10));
            guard = mutex(&home.join("queue"))?;
            list = jobs(&home)?;
        }
        fs::rename(path, &run)?;
        Ok(Some(Self {
            path: run,
            _owner: f,
            start: Instant::now(),
            wait: start.elapsed(),
        }))
    }
}

impl Drop for Lease {
    fn drop(&mut self) {
        if env::var_os("MEGALURBO_TIMING").is_some() {
            eprintln!(
                "megalurbo wait_us={} active_us={}",
                self.wait.as_micros(),
                self.start.elapsed().as_micros()
            );
        }
        if let Some(home) = self.path.parent()
            && let Ok(_guard) = mutex(&home.join("queue"))
        {
            let _ = fs::remove_file(&self.path);
        }
    }
}

pub fn configure(slots: Option<usize>) -> io::Result<()> {
    let home = state()?;
    let _guard = mutex(&home.join("queue"))?;
    if let Some(slots) = slots {
        if !(1..=64).contains(&slots) {
            return Err(Error::other("slots must be 1..64"));
        }
        if !jobs(&home)?.is_empty() {
            return Err(Error::other("queue is busy"));
        }
        fs::write(home.join("slots.new"), slots.to_string())?;
        fs::rename(home.join("slots.new"), home.join("slots"))?;
    } else {
        let mut abandoned = vec![];
        for entry in fs::read_dir(&home)? {
            let e = entry?;
            if e.file_name().as_encoded_bytes().starts_with(b"job.") {
                if !try_take(&File::open(e.path())?)? {
                    return Err(Error::other("active clients still present"));
                }
                abandoned.push(e.path());
            }
        }
        for p in abandoned {
            fs::remove_file(p)?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod test {
    use super::*;
    use Kind::*;
    fn job(id: u64, kind: Kind, agent: &str, active: bool) -> Job {
        Job {
            id,
            kind,
            agent: agent.into(),
            active,
        }
    }
    #[test]
    fn distinct_agents_then_bounded_bypass() {
        let q = vec![
            job(1, Check, "a", true),
            job(2, Check, "a", false),
            job(3, Check, "b", false),
        ];
        assert_eq!(next(&q, 2, 3), Some(3));
        // Ticket 4 may already have finished when the gate is polled again.
        assert_eq!(next(&q, 2, 4), Some(2));
    }
    #[test]
    fn drain_and_limit_audits() {
        let mut q = vec![
            job(1, Audit, "a", true),
            job(2, Audit, "b", false),
            job(3, Check, "c", false),
        ];
        assert_eq!(next(&q, 3, 3), Some(3));
        q[1].kind = Build;
        assert_eq!(next(&q, 3, 3), None);
        q[0].active = false;
        q.remove(0);
        assert_eq!(next(&q, 3, 3), Some(2));
        q[0].active = true;
        assert_eq!(next(&q, 3, 3), None);
    }
    #[test]
    fn mixed_driver_leaves_one_slot_for_its_children() {
        let mut jobs = vec![
            job(1, Mixed, "m", true),
            job(2, Mixed, "other", false),
            job(3, Build, "b", false),
            job(4, Check, "c", false),
            job(5, Leaf, "m", false),
        ];
        assert_eq!(next(&jobs, 1, 5), Some(5));
        jobs[4].active = true;
        assert_eq!(next(&jobs, 1, 5), None);
        assert_eq!(next(&jobs, 2, 5), None);
        jobs.pop();
        assert_eq!(next(&jobs, 1, 5), None);
        jobs.remove(0);
        assert_eq!(next(&jobs, 1, 5), Some(2));
        jobs.remove(0);
        assert_eq!(next(&jobs, 1, 5), Some(3));
    }
    #[test]
    fn compiler_burst_reserves_one_seat_for_feedback() {
        let jobs = vec![
            job(1, Mixed, "m", true),
            job(2, Leaf, "m", true),
            job(3, Leaf, "m", true),
            job(4, Leaf, "m", false),
            job(5, Check, "client", false),
        ];
        assert_eq!(next(&jobs[..4], 3, 4), None);
        assert_eq!(next(&jobs, 3, 5), Some(5));
        assert_eq!(next(&jobs[..4], 4, 4), Some(4));
    }
}
