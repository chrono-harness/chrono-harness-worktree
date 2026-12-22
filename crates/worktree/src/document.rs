#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use super::{replay_entries, visited_prefix};
#[cfg(not(verus_keep_ghost))]
use crate::verified_lifecycle::replay_entries;
use vstd::prelude::*;

verus! {

pub(crate) fn consume_value<T,U,E,F>(parsed:Result<T,E>, consume:F) -> (out:Result<U,E>)
    where F:FnOnce(T)->Result<U,E>,
    requires parsed.is_ok() ==> consume.requires((parsed->Ok_0,)),
    ensures match parsed { Err(e)=>out==Err::<U,E>(e), Ok(v)=>consume.ensures((v,),out) },
{
    match parsed { Err(e)=>Err(e), Ok(v)=>consume(v) }
}

pub(crate) fn duplicate_diagnostic<T,E,F>(error:E, fields:Option<T>, render:F) -> (out:E)
    where F:FnOnce(T)->Option<E>,
    requires fields.is_some() ==> render.requires((fields->Some_0,)),
    ensures match fields {
        None=>out==error,
        Some(pair)=>render.ensures((pair,),Some(out)) || (render.ensures((pair,),None) && out==error),
    },
{
    if let Some(pair)=fields {
        if let Some(message)=render(pair) { return message; }
    }
    error
}

pub(crate) fn single_value<T,E,F>(parsed:Result<T,E>, end:F) -> (out:Result<T,E>)
    where F:FnOnce()->Result<(),E>,
    requires parsed.is_ok() ==> end.requires(()),
    ensures match parsed {
        Err(e)=>out==Err::<T,E>(e),
        Ok(v)=> (out==Ok::<T,E>(v) && end.ensures((),Ok(()))) ||
            (out.is_err() && end.ensures((),Err(out->Err_0))),
    },
{
    let value=parsed?;
    end()?;
    Ok(value)
}

pub fn bound_file<T,F,N,C>(regular:bool, device:u64, inode:u64, open:F, invalid:N, changed:C)
    -> (out:Result<T,String>)
    where F:FnOnce()->Result<(T,bool,u64,u64),String>, N:FnOnce()->String, C:FnOnce()->String,
    requires regular ==> open.requires(()), !regular ==> invalid.requires(()), regular ==> changed.requires(()),
    ensures if !regular { out.is_err() && invalid.ensures((),out->Err_0) }
        else {
            (out.is_err() && open.ensures((),Err(out->Err_0))) ||
            (exists|file:T, valid:bool, dev:u64, ino:u64| #[trigger] open.ensures((),Ok((file,valid,dev,ino))) &&
                if valid && device==dev && inode==ino { out==Ok::<T,String>(file) }
                else { out.is_err() && changed.ensures((),out->Err_0) })
        },
{
    if !regular { return Err(invalid()); }
    let (file, valid, dev, ino)=open()?;
    if !valid || device!=dev || inode!=ino { return Err(changed()); }
    Ok(file)
}


pub(crate) fn read_event<E>(read: Result<usize,E>, interrupted: bool)
    -> (event: Option<Result<usize,E>>)
    ensures event == if read.is_err() && interrupted { None } else { Some(read) },
{
    if read.is_err() && interrupted { None } else { Some(read) }
}

/// A prefix contains only positive reads, each fully written before the same
/// number of bytes is fed to the digest. S carries the buffer and all handles.
#[verifier::prophetic]
pub(crate) open spec fn copied<S,R,W,H>(start:S, state:S, total:u64, read:R, write:W, hash:H) -> bool
    where R:Fn(S)->Result<(S,usize),String>, W:Fn(S,usize)->Result<S,String>, H:Fn(S,usize)->S,
    decreases total,
{
    if total == 0 { start == state } else {
        exists|prev:S, block:S, n:usize, written:S|
            0 < n <= total &&
            #[trigger] read.ensures((prev,), Ok((block,n))) &&
            #[trigger] write.ensures((block,n), Ok(written)) &&
            #[trigger] hash.ensures((written,n),state) &&
            copied(start,prev,(total-n) as u64,read,write,hash)
    }
}

pub(crate) fn copy_blocks<S,R,W,H>(initial:S, read:R, write:W, hash:H)
    -> (out:Result<(S,u64),String>)
    where R:Fn(S)->Result<(S,usize),String>, W:Fn(S,usize)->Result<S,String>, H:Fn(S,usize)->S,
    requires forall|s:S| read.requires((s,)),
        forall|s:S,n:usize| n>0 ==> write.requires((s,n)),
        forall|s:S,n:usize| n>0 ==> hash.requires((s,n)),
    ensures exists|s:S, total:u64| #[trigger] copied(initial,s,total,read,write,hash) &&
        match out {
            Ok((last,len))=>len==total && read.ensures((s,),Ok((last,0usize))),
            Err(e)=>read.ensures((s,),Err(e)) ||
                exists|block:S,n:usize| n>0 && #[trigger] read.ensures((s,),Ok((block,n))) &&
                    (write.ensures((block,n),Err(e)) ||
                        (total + n > u64::MAX && e@ == "file length overflow"@ &&
                         exists|w:S| write.ensures((block,n),Ok(w)))),
        },
{
    let mut state=initial;
    let mut total=0u64;
    loop
        invariant
            copied(initial,state,total,read,write,hash),
            forall|s:S| read.requires((s,)),
            forall|s:S,n:usize| n>0 ==> write.requires((s,n)),
            forall|s:S,n:usize| n>0 ==> hash.requires((s,n)),
        decreases u64::MAX - total,
    {
        let (block,n) = read(state)?;
        if n==0 { return Ok((block,total)); }
        let written = write(block,n)?;
        let next = hash(written,n);
        let Some(len) = add_stream_bytes(total,n as u64) else {
            return Err("file length overflow".to_string());
        };
        assert(copied(initial,next,len,read,write,hash)) by {
            reveal_with_fuel(copied, 2);
            assert(total < len && total + n == len);
            assert(read.ensures((state,), Ok((block,n))));
            assert(write.ensures((block,n), Ok(written)));
            assert(hash.ensures((written,n),next));
        }
        state=next;
        total=len;
    }
}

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

/// Both physical checkout resolution and literal Git pointers use the same
/// component order, with different root, parent and name operations.
pub(crate) enum PathPart { Root, Here, Parent, Name, Prefix }

pub(crate) fn component_step<S,E,R,P,N,X>(state:S, part:PathPart,
    root:R, parent:P, name:N, prefix:X) -> (out:Result<S,E>)
    where R:FnOnce(S)->Result<S,E>, P:FnOnce(S)->Result<S,E>,
        N:FnOnce(S)->Result<S,E>, X:FnOnce(S)->Result<S,E>,
    requires part is Root ==> root.requires((state,)),
        part is Parent ==> parent.requires((state,)),
        part is Name ==> name.requires((state,)),
        part is Prefix ==> prefix.requires((state,)),
    ensures match part {
        PathPart::Root => root.ensures((state,),out),
        PathPart::Here => out == Ok::<S,E>(state),
        PathPart::Parent => parent.ensures((state,),out),
        PathPart::Name => name.ensures((state,),out),
        PathPart::Prefix => prefix.ensures((state,),out),
    },
{
    match part {
        PathPart::Root => root(state),
        PathPart::Here => Ok(state),
        PathPart::Parent => parent(state),
        PathPart::Name => name(state),
        PathPart::Prefix => prefix(state),
    }
}

/// An existing path needs no component scan. On fallback each observation
/// receives the preceding path and remaining iterator, stopping on first error.
pub(crate) fn resolve_components<T,I,E,C,F>(canonical:Option<T>, start:T, parts:I, count:C, visit:F)
    -> (out:Result<T,E>)
    where C:FnOnce(&I)->usize, F:Fn((T,I),usize)->Result<(T,I),E>,
    requires count.requires((&parts,)), forall|s:(T,I),i:usize| visit.requires((s,i)),
    ensures match canonical {
        Some(path) => out == Ok::<T,E>(path),
        None => exists|n:usize| #[trigger] count.ensures((&parts,),n) && match out {
            Ok(path) => exists|states:Seq<(T,I)>|
                #[trigger] visited_prefix((start,parts),visit,states,n) && states[n as int].0 == path,
            Err(e) => exists|states:Seq<(T,I)>,i:usize| i < n &&
                #[trigger] visited_prefix((start,parts),visit,states,i) &&
                visit.ensures((states[i as int],i),Err(e)),
        },
    },
{
    if let Some(path) = canonical { return Ok(path); }
    let n = count(&parts);
    assert(count.ensures((&parts,),n));
    let (path,_) = replay_entries((start,parts),n,visit)?;
    Ok(path)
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
// verus-boundary 5fc664e9923fc04df0b487c9dbd603d4f295389ce30693b36150c2611cf7d618 Use the native SHA-256 implementation and lowercase hex encoder on the original bytes.
pub(crate) fn sha256(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}

/// Canonical JSON is part of the on-disk worktree registration and receipt identity.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 39d4dfec8e780d3e7c068df618701da1606c254750f4e57076e3ea57f216c699 Pass native JCS serialization and its error to consume_value before hashing canonical bytes.
pub fn digest<T: Serialize>(value: &T) -> Result<String, String> {
    consume_value(
        serde_jcs::to_vec(value).map_err(|e| e.to_string()),
        |bytes| Ok(sha256(&bytes)),
    )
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
// verus-boundary ade6b6cdd358b273326ae4e92991b8a4f62e3b22998453136e3140a8793b74dd Bind the strict deserializer, key literal parser and JSON conversion to duplicate_diagnostic and consume_value.
pub(crate) fn strict_json_value<'de, D: Deserializer<'de>>(d: D) -> Result<Value, D::Error> {
    let parsed = serde_yaml_ng::Value::deserialize(d).map_err(|error| {
        let message = error.to_string();
        let fields = message
            .strip_prefix("duplicate entry with key ")
            .and_then(|tail| tail.rsplit_once(" at line "));
        duplicate_diagnostic(error, fields, |(quoted, location)| {
            let key = litrs::StringLit::parse(quoted).ok()?;
            Some(D::Error::custom(format!(
                "duplicate JSON member {} at line {location}",
                key.value()
            )))
        })
    });
    consume_value(parsed, |strict| {
        serde_json::to_value(strict).map_err(D::Error::custom)
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1fe3d6b01789e685f20f31226eb3782e7782cf4189f8def50f46ca1d0902536c Bind the borrowed JSON parser and end-of-input check to single_value.
pub(crate) fn json(bytes: &[u8]) -> Result<Value, String> {
    let mut input = serde_json::Deserializer::from_slice(bytes);
    single_value(
        strict_json_value(&mut input).map_err(|error| error.to_string()),
        || input.end().map_err(|error| error.to_string()),
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 66299f00e10e1891cca4df2f2b1410732d145bd174e947bad01a14682f2e0b2e Feed a complete JSON document to consume_value before native typed deserialization.
pub fn decode<T: DeserializeOwned>(bytes: &[u8]) -> Result<T, String> {
    consume_value(json(bytes), |value| {
        serde_json::from_value(value).map_err(|error| error.to_string())
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 5e4227557d7b941ef62e36d0ad6fa33d0b2c27ae4cc967e70ae426a680387e39 Pass the original UTF-8 bytes to valid_stage_digest.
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
// verus-boundary ebf78ba0c1aaea8785acb4c09f4dc7cc3346dfe6b85ab4c8c33b5978f0d4454a Bind the process working directory and original path to resolve_from at depth zero.
pub fn physical_path(path: &Path) -> io::Result<PathBuf> {
    resolve_from(std::env::current_dir()?, path, 0)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1caf9b9d8967f04175fbd276582f2c1dcab625af99039666a85bfc37fdef7d07 Translate each native std::path::Component into its corresponding PathPart without consuming or changing its bytes.
pub(crate) fn path_part(item: Component<'_>) -> PathPart {
    match item {
        Component::RootDir => PathPart::Root,
        Component::CurDir => PathPart::Here,
        Component::ParentDir => PathPart::Parent,
        Component::Normal(_) => PathPart::Name,
        Component::Prefix(_) => PathPart::Prefix,
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary fd6142a7266644b604abadf464ac8da3ba4c9ccd773dc7e2d0dcff2c83ee47b9 Bind canonicalization and native components to resolve_components and component_step. Supply path_segment with OS errors, symlink observations and recursive reads at the granted depth.
fn resolve_from(current: PathBuf, path: &Path, depth: usize) -> io::Result<PathBuf> {
    resolve_components(
        current.join(path).canonicalize().ok(),
        current,
        path.components(),
        |parts| parts.clone().count(),
        |(current, mut parts), _| {
            let item = parts.next().expect("fixed component count");
            let next = component_step(
                current,
                path_part(item),
                |_| Ok(PathBuf::from("/")),
                |mut path| {
                    path.pop();
                    Ok(path)
                },
                |mut path| {
                    path.push(item.as_os_str());
                    let resolved = path.canonicalize().map_err(|e| {
                        (
                            matches!(
                                e.kind(),
                                io::ErrorKind::NotFound | io::ErrorKind::NotADirectory
                            ),
                            e,
                        )
                    });
                    path_segment(
                        path,
                        resolved,
                        depth,
                        |p| p.is_symlink(),
                        |mut link, next| {
                            let target = fs::read_link(&link)?;
                            link.pop();
                            resolve_from(link, &target, next)
                        },
                        || io::Error::other("too many symbolic links"),
                    )
                },
                |_| Err(io::Error::other("unsupported path prefix")),
            )?;
            Ok((next, parts))
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ab5990abdb50e3dcc5d0f58cfd8d9bcc35465161b03dba4371bdf07c525ecf3e Bind every component including the leaf to replay_entries and checked_component.
pub fn no_symlink_parents(root: &Path, relative: &str) -> Result<PathBuf, String> {
    relative_path(relative)?;
    let parts = Path::new(relative).components();
    let count = parts.clone().count();
    let (current, _) = crate::verified_lifecycle::replay_entries(
        (root.to_owned(), parts),
        count,
        |(mut current, mut parts), _| {
            current.push(parts.next().ok_or("missing path component")?);
            checked_component(
                fs::symlink_metadata(&current)
                    .map(|meta| meta.is_symlink())
                    .map_err(|e| (e.kind() == io::ErrorKind::NotFound, e.to_string())),
                || format!("symlink path is not allowed: {}", current.display()),
            )?;
            Ok::<_, String>((current, parts))
        },
    )?;
    Ok(current)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 9a0f03913ed7b43d189262eb14936c8023f4666c36d31ebb6729870149b7d5d4 Bind one native Read result to read_event and first_reply, preserving the first non-interrupted error.
pub(crate) fn read_block(input: &mut impl Read, buffer: &mut [u8]) -> Result<usize, String> {
    crate::verified_lifecycle::first_reply(&mut crate::NativeAttempts(|()| {
        let read = input.read(buffer);
        let interrupted = matches!(&read, Err(e) if e.kind() == io::ErrorKind::Interrupted);
        read_event(read, interrupted)
    }))
    .map_err(|e| e.to_string())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary b1a57df8939a2780d3dbf6b15b75cb23b119ac7adb7e6da0589886130ecbdff0 Supply copy_blocks with read_block, the shared buffer, write_all sink and native SHA-256 state.
pub fn copy_hashed(mut input: impl Read, mut output: impl Write) -> Result<(String, u64), String> {
    let mut digest = Sha256::new();
    let mut buffer = [0u8; 65536];
    let (_, length) = copy_blocks(
        (&mut input, &mut output, &mut digest, &mut buffer),
        |state| {
            let n = read_block(state.0, state.3)?;
            Ok((state, n))
        },
        |state, n| {
            state
                .1
                .write_all(&state.3[..n])
                .map_err(|e| e.to_string())?;
            Ok(state)
        },
        |state, n| {
            state.2.update(&state.3[..n]);
            state
        },
    )?;
    Ok((hex::encode(digest.finalize()), length))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 452e17293978c8312efad445bc2a26985b8afcbba38c3c473f0d0c25dd016044 General callers follow links for both the metadata observation and open.
pub fn file_identity(path: &Path) -> Result<(String, u64), String> {
    let metadata = fs::metadata(path).map_err(|e| format!("{}: {e}", path.display()))?;
    observed_file_identity(path, &metadata, || fs::File::open(path))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e2a5a1ffac2c5d59196ad3c9342435c700b07d51b1144f22df523bd6cab50065 Bind the caller's original metadata to the opened handle via bound_file and stream that handle to copy_hashed.
pub(crate) fn observed_file_identity(
    path: &Path,
    metadata: &fs::Metadata,
    open: impl FnOnce() -> io::Result<fs::File>,
) -> Result<(String, u64), String> {
    let file = bound_file(
        metadata.is_file(),
        metadata.dev(),
        metadata.ino(),
        || {
            let file = open().map_err(|e| format!("{}: {e}", path.display()))?;
            let opened = file.metadata().map_err(|e| e.to_string())?;
            Ok((file, opened.is_file(), opened.dev(), opened.ino()))
        },
        || format!("not a regular input file: {}", path.display()),
        || format!("input file changed before open: {}", path.display()),
    )?;
    let result = copy_hashed(file, io::sink())?;
    #[cfg(feature = "remote-observation-test")]
    IDENTITY_READS.with(|reads| reads.borrow_mut().push((path.to_owned(), result.1)));
    Ok(result)
}

#[cfg(all(not(verus_keep_ghost), feature = "remote-observation-test"))]
::std::thread_local! {
    pub(crate) static IDENTITY_READS: std::cell::RefCell<Vec<(PathBuf, u64)>> = const { std::cell::RefCell::new(Vec::new()) };
}
