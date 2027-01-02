// Small, synchronous interface to the system SQLite. No extension loading.
use std::ffi::{c_char, c_int, c_void, CStr, CString};
use std::ptr::{null, null_mut};

type Ptr = *mut c_void;
#[link(name = "sqlite3")]
extern "C" {
    fn sqlite3_open_v2(
        path: *const c_char,
        db: *mut Ptr,
        flags: c_int,
        vfs: *const c_char,
    ) -> c_int;
    fn sqlite3_close(db: Ptr) -> c_int;
    fn sqlite3_errmsg(db: Ptr) -> *const c_char;
    fn sqlite3_busy_timeout(db: Ptr, ms: c_int) -> c_int;
    fn sqlite3_prepare_v2(
        db: Ptr,
        sql: *const c_char,
        len: c_int,
        stmt: *mut Ptr,
        tail: *mut *const c_char,
    ) -> c_int;
    fn sqlite3_finalize(s: Ptr) -> c_int;
    fn sqlite3_reset(s: Ptr) -> c_int;
    fn sqlite3_clear_bindings(s: Ptr) -> c_int;
    fn sqlite3_bind_text(
        s: Ptr,
        i: c_int,
        text: *const c_char,
        n: c_int,
        destroy: Option<unsafe extern "C" fn(Ptr)>,
    ) -> c_int;
    fn sqlite3_step(s: Ptr) -> c_int;
    fn sqlite3_column_count(s: Ptr) -> c_int;
    fn sqlite3_column_text(s: Ptr, i: c_int) -> *const u8;
}

pub type Result<T> = std::result::Result<T, String>;
pub type Rows = Vec<Vec<String>>;
pub struct Db(Ptr);
pub struct Stmt<'a>(Ptr, &'a Db);
impl Drop for Db {
    fn drop(&mut self) {
        unsafe {
            sqlite3_close(self.0);
        }
    }
}
impl Drop for Stmt<'_> {
    fn drop(&mut self) {
        unsafe {
            sqlite3_finalize(self.0);
        }
    }
}

impl Db {
    pub fn open(path: &str, write: bool) -> Result<Self> {
        let path = CString::new(path).map_err(|_| "invalid path")?;
        let mut db = Db(null_mut());
        unsafe {
            let rc = sqlite3_open_v2(
                path.as_ptr(),
                &mut db.0,
                if write { 2 | 4 } else { 1 },
                null(),
            );
            if rc != 0 {
                return Err(format!("{path:?}: {}", db.error()));
            }
            sqlite3_busy_timeout(db.0, 5000);
        }
        Ok(db)
    }
    fn error(&self) -> String {
        unsafe {
            CStr::from_ptr(sqlite3_errmsg(self.0))
                .to_string_lossy()
                .into_owned()
        }
    }
    pub fn prepare(&self, sql: &str) -> Result<Stmt<'_>> {
        let mut stmt = null_mut();
        unsafe {
            if sqlite3_prepare_v2(
                self.0,
                sql.as_ptr().cast(),
                sql.len().try_into().unwrap(),
                &mut stmt,
                null_mut(),
            ) != 0
            {
                return Err(format!("{} ({sql})", self.error()));
            }
        }
        if stmt.is_null() {
            return Err("empty SQL".into());
        }
        Ok(Stmt(stmt, self))
    }
    pub fn q(&self, sql: &str, args: &[&str]) -> Result<Rows> {
        self.prepare(sql)?.q(args)
    }
    pub fn exec(&self, sql: &str) -> Result<()> {
        for s in sql.split(';').map(str::trim).filter(|s| !s.is_empty()) {
            self.q(s, &[])?;
        }
        Ok(())
    }
}

impl Stmt<'_> {
    pub fn q(&mut self, args: &[&str]) -> Result<Rows> {
        // SQLITE_STATIC borrows each argument only until this guard clears the
        // bindings. Copy result text before the next step invalidates it.
        struct Reset(Ptr);
        impl Drop for Reset {
            fn drop(&mut self) {
                unsafe {
                    sqlite3_reset(self.0);
                    sqlite3_clear_bindings(self.0);
                }
            }
        }
        let _reset = Reset(self.0);
        let mut out = vec![];
        unsafe {
            for (i, s) in args.iter().enumerate() {
                let len = s.len().try_into().map_err(|_| "value too large")?;
                if sqlite3_bind_text(self.0, i as i32 + 1, s.as_ptr().cast(), len, None) != 0 {
                    return Err(self.1.error());
                }
            }
            loop {
                match sqlite3_step(self.0) {
                    101 => return Ok(out), // DONE
                    100 => out.push(
                        (0..sqlite3_column_count(self.0))
                            .map(|i| {
                                let p = sqlite3_column_text(self.0, i);
                                if p.is_null() {
                                    String::new()
                                } else {
                                    CStr::from_ptr(p.cast()).to_string_lossy().into_owned()
                                }
                            })
                            .collect(),
                    ),
                    _ => return Err(self.1.error()),
                }
            }
        }
    }
}
