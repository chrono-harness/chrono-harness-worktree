#![allow(unexpected_cfgs)]
use vstd::prelude::*;

verus! {
pub open spec fn clean_byte(b:u8) -> bool {
    b!=0 && b!=10 && b!=13 && b!=92
}

pub fn relative_input<F>(value:&[u8],normal:F) -> (ok:bool)
    where F:FnOnce()->bool,
    requires normal.requires(()),
    ensures if value.len()>0 && (forall|j:int| 0<=j<value.len() ==> clean_byte(value@[j])) {
        normal.ensures((),ok)
    } else { !ok },
{
    if value.len()==0 { return false; }
    let mut i=0usize;
    while i<value.len()
        invariant i<=value.len(),forall|j:int| 0<=j<i ==> clean_byte(value@[j]),
        decreases value.len()-i,
    {
        let b=value[i];
        if b==0 || b==10 || b==13 || b==92 {
            assert(!clean_byte(value@[i as int]));
            return false;
        }
        i+=1;
    }
    normal()
}

pub fn checked_component<F>(read:Result<bool,(bool,String)>,rejected:F)
    -> (out:Result<(),String>)
    where F:FnOnce()->String,
    requires rejected.requires(()),
    ensures match read {
        Ok(true)=>out.is_err() && rejected.ensures((),out->Err_0),
        Ok(false)=>out==Ok(()),
        Err((missing,e))=>if missing { out==Ok(()) } else { out==Err(e) },
    },
{
    match read {
        Ok(true)=>Err(rejected()),
        Err((false,e))=>Err(e),
        _=>Ok(()),
    }
}

pub fn path_segment<T,E,L,F,B>(current:T,resolved:Result<T,(bool,E)>,depth:usize,
    link:L,follow:F,limit:B) -> (out:Result<T,E>)
    where L:FnOnce(&T)->bool,F:FnOnce(T,usize)->Result<T,E>,B:FnOnce()->E,
    requires link.requires((&current,)),depth<40 ==> follow.requires((current,(depth+1) as usize)),limit.requires(()),
    ensures match resolved {
        Ok(path)=>out==Ok(path),
        Err((false,e))=>out==Err(e),
        Err((true,_))=>(link.ensures((&current,),false) && out==Ok(current)) ||
            (link.ensures((&current,),true) && if depth>=40 {
                out.is_err() && limit.ensures((),out->Err_0)
            } else { follow.ensures((current,(depth+1) as usize),out) }),
    },
{
    match resolved {
        Ok(path)=>Ok(path),
        Err((false,e))=>Err(e),
        Err((true,_))=>{
            if !link(&current) { return Ok(current); }
            if depth>=40 { return Err(limit()); }
            follow(current,depth+1)
        },
    }
}

/// Count exactly the bytes written to the output and incorporated into SHA-256.
pub fn add_stream_bytes(total: u64, read: u64) -> (next: Option<u64>)
    ensures match next {
        Some(n) => n as int == total as int + read,
        None => total as int + read > u64::MAX,
    },
{
    if read <= u64::MAX - total { Some(total + read) } else { None }
}
}

#[cfg(not(verus_keep_ghost))]
use serde::Serialize;
#[cfg(not(verus_keep_ghost))]
use sha2::{Digest, Sha256};

#[cfg(not(verus_keep_ghost))]
pub(crate) fn sha256(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}

/// Canonical JSON is part of the on-disk worktree registration and receipt identity.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn digest<T: Serialize>(value: &T) -> Result<String, String> {
    serde_jcs::to_vec(value)
        .map(|bytes| sha256(&bytes))
        .map_err(|e| e.to_string())
}

#[cfg(not(verus_keep_ghost))]
use serde::{
    Deserialize, Deserializer,
    de::{DeserializeOwned, Error},
};
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use std::{
    fs,
    io::{self, Read, Write},
    os::unix::fs::MetadataExt,
    path::{Component, Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
pub(crate) fn strict_json_value<'de, D: Deserializer<'de>>(d: D) -> Result<Value, D::Error> {
    let strict = serde_yaml_ng::Value::deserialize(d).map_err(|error| {
        let message = error.to_string();
        if let Some((quoted, location)) = message
            .strip_prefix("duplicate entry with key ")
            .and_then(|tail| tail.rsplit_once(" at line "))
        {
            if let Ok(key) = litrs::StringLit::parse(quoted) {
                return D::Error::custom(format!(
                    "duplicate JSON member {} at line {location}",
                    key.value()
                ));
            }
        }
        error
    })?;
    serde_json::to_value(strict).map_err(D::Error::custom)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn json(bytes: &[u8]) -> Result<Value, String> {
    let mut input = serde_json::Deserializer::from_slice(bytes);
    let value = strict_json_value(&mut input).map_err(|error| error.to_string())?;
    input.end().map_err(|error| error.to_string())?;
    Ok(value)
}
#[cfg(not(verus_keep_ghost))]
pub(crate) fn decode<T: DeserializeOwned>(bytes: &[u8]) -> Result<T, String> {
    serde_json::from_value(json(bytes)?).map_err(|error| error.to_string())
}
#[cfg(not(verus_keep_ghost))]
pub(crate) fn valid_digest(text: &str) -> bool {
    crate::verified_owner_publication::valid_stage_digest(text.as_bytes())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary e9685faa6dd4273fc5a16faa50c1f656042bb44514403278c6935d2a29258da5 Supply bytes and native component classification to relative_input, formatting the rejected path with Rust debug escaping.
pub(crate) fn relative_path(value: &str) -> Result<(), String> {
    if !relative_input(value.as_bytes(), || {
        Path::new(value)
            .components()
            .all(|part| matches!(part, Component::Normal(_)))
    }) {
        return Err(format!("invalid relative path: {value:?}"));
    }
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
// realpath semantics also apply to an absent leaf after a previous removal.
// verus-boundary c2c1ed10a20db14748f23029ddb2af569a0dcdf0a2d42ce77b1266306f42b7b9 Bind the process working directory and original path to resolve_from at depth zero.
pub(crate) fn physical_path(path: &Path) -> io::Result<PathBuf> {
    resolve_from(std::env::current_dir()?, path, 0)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary fb441f9d1fe8ec1b097befbad5ddc4e462827fab695fc4aa9566ba9e5b44fc87 Bind platform path components, canonicalization and symbolic link reads to path_segment and its bounded depth checks.
fn resolve_from(mut current: PathBuf, path: &Path, depth: usize) -> io::Result<PathBuf> {
    if let Ok(physical) = current.join(path).canonicalize() {
        return Ok(physical);
    }
    for item in path.components() {
        use std::path::Component::*;
        match item {
            RootDir => current = PathBuf::from("/"),
            CurDir => (),
            ParentDir => {
                current.pop();
            }
            Normal(part) => {
                current.push(part);
                let resolved = current.canonicalize().map_err(|e| {
                    (
                        matches!(
                            e.kind(),
                            io::ErrorKind::NotFound | io::ErrorKind::NotADirectory
                        ),
                        e,
                    )
                });
                current = path_segment(
                    current,
                    resolved,
                    depth,
                    |p| p.is_symlink(),
                    |mut link, next| {
                        let target = fs::read_link(&link)?;
                        link.pop();
                        resolve_from(link, &target, next)
                    },
                    || io::Error::other("too many symbolic links"),
                )?;
            }
            Prefix(_) => return Err(io::Error::other("unsupported path prefix")),
        }
    }
    Ok(current)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 217768d2eb7a5ff8a1f4dc359236ffe446cae22bb6d442ee8bebcb790c3607b6 Bind native path traversal and symlink_metadata results to relative_path and checked_component.
pub(crate) fn no_symlink_parents(root: &Path, relative: &str) -> Result<PathBuf, String> {
    relative_path(relative)?;
    let mut current = root.to_owned();
    for part in Path::new(relative).components() {
        current.push(part);
        checked_component(
            fs::symlink_metadata(&current)
                .map(|meta| meta.is_symlink())
                .map_err(|e| (e.kind() == io::ErrorKind::NotFound, e.to_string())),
            || format!("symlink path is not allowed: {}", current.display()),
        )?;
    }
    Ok(current)
}
#[cfg(not(verus_keep_ghost))]
pub(crate) fn copy_hashed(
    mut input: impl Read,
    mut output: impl Write,
) -> Result<(String, u64), String> {
    let mut digest = Sha256::new();
    let mut length = 0u64;
    let mut buffer = [0u8; 65536];
    loop {
        let n = match input.read(&mut buffer) {
            Ok(0) => break,
            Ok(n) => n,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(e.to_string()),
        };
        output.write_all(&buffer[..n]).map_err(|e| e.to_string())?;
        digest.update(&buffer[..n]);
        length = add_stream_bytes(length, n as u64).ok_or("file length overflow")?;
    }
    Ok((hex::encode(digest.finalize()), length))
}
#[cfg(not(verus_keep_ghost))]
pub(crate) fn file_identity(path: &Path) -> Result<(String, u64), String> {
    let metadata = fs::metadata(path).map_err(|e| format!("{}: {e}", path.display()))?;
    if !metadata.is_file() {
        return Err(format!("not a regular input file: {}", path.display()));
    }
    let file = fs::File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let opened = file.metadata().map_err(|e| e.to_string())?;
    if !opened.is_file() || (metadata.dev(), metadata.ino()) != (opened.dev(), opened.ino()) {
        return Err(format!(
            "input file changed before open: {}",
            path.display()
        ));
    }
    let result = copy_hashed(file, io::sink())?;
    #[cfg(feature = "remote-observation-test")]
    IDENTITY_READS.with(|reads| reads.borrow_mut().push((path.to_owned(), result.1)));
    Ok(result)
}

#[cfg(all(not(verus_keep_ghost), feature = "remote-observation-test"))]
::std::thread_local! {
    pub(crate) static IDENTITY_READS: std::cell::RefCell<Vec<(PathBuf, u64)>> = const { std::cell::RefCell::new(Vec::new()) };
}
