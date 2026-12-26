//! One machine lease, explicit physical roots, and independent single-owner rounds.
use vstd::prelude::*;

verus! {
pub fn authorized_owner(in_scope: bool, entry: bool, identity: bool, inputs: bool, fresh: bool) -> (accepted: bool)
    ensures accepted == ((in_scope || entry) && identity && inputs && fresh),
{
    (in_scope || entry) && identity && inputs && fresh
}

pub fn owner_completed(started: bool, joined: bool, maintained: bool, inventory: bool) -> (complete: bool)
    ensures complete == (started && joined && maintained && inventory),
{
    started && joined && maintained && inventory
}

pub fn physical_path(absolute:bool, parent:bool, components:bool) -> (valid:bool)
    ensures valid == (absolute && parent && components),
{
    absolute && parent && components
}

pub fn bounded_input<F:FnOnce(u64)->Result<Vec<u8>,String>>(regular:bool, limit:u64, read:F)
    -> (out:Result<Vec<u8>,String>)
    requires forall|n:u64| read.requires((n,)),
    ensures if !regular { out.is_err() && (out->Err_0)@ == "expected physical file"@ }
        else if limit == u64::MAX { out.is_err() && (out->Err_0)@ == "scope input exceeds limit"@ }
        else { match out {
            Ok(v) => v.len() <= limit && read.ensures(((limit+1) as u64,),Ok(v)),
            Err(e) => read.ensures(((limit+1) as u64,),Err(e)) ||
                (e@ == "scope input exceeds limit"@ && exists|v:Vec<u8>|
                    #[trigger] read.ensures(((limit+1) as u64,),Ok(v)) && v.len() > limit),
        } },
{
    if !regular { return Err("expected physical file".to_string()); }
    if limit == u64::MAX { return Err("scope input exceeds limit".to_string()); }
    let data = read(limit+1)?;
    if data.len() as u64 > limit { return Err("scope input exceeds limit".to_string()); }
    Ok(data)
}

pub fn pinned_scope<T,F:FnOnce()->Result<T,String>>(pin:Option<&str>, digest:&str, decode:F)
    -> (out:Result<T,String>)
    requires decode.requires(()),
    ensures if match pin { Some(s) => s@ != digest@, None => false } {
        out.is_err() && (out->Err_0)@ == "maintenance scope digest changed; reinstall the service"@
    } else { decode.ensures((),out) },
{
    if let Some(s) = pin {
        if s != digest { return Err("maintenance scope digest changed; reinstall the service".to_string()); }
    }
    decode()
}

pub fn scope_roots(schema:&str, count:usize, physical:bool) -> (valid:bool)
    ensures valid == (schema@ == "chrono-worktree-scope/v1"@ && count > 0 && physical),
{
    schema == "chrono-worktree-scope/v1" && count != 0 && physical
}

pub fn history_address(literal:bool, exact:bool, digest:bool, unique:bool, separate:bool)
    -> (out:Result<(),String>)
    ensures out.is_ok() == (literal && exact && digest && unique && separate),
        out.is_err() ==> (out->Err_0)@ == "invalid, overlapping or repeated historical address"@,
{
    if literal && exact && digest && unique && separate { Ok(()) }
    else { Err("invalid, overlapping or repeated historical address".to_string()) }
}

pub fn owner_slot(relative:Result<(),String>, state:bool, check:bool, unique:bool)
    -> (out:Result<(),String>)
    ensures match relative {
        Err(error) => out == Err(error),
        Ok(()) => if state && check && unique { out == Ok(()) }
            else { out.is_err() && (out->Err_0)@ == "invalid or repeated local check slot"@ },
    },
{
    relative?;
    if !state || !check || !unique { return Err("invalid or repeated local check slot".to_string()); }
    Ok(())
}

pub fn scope_owner<F:FnOnce()->Result<(),String>>(physical:bool, unique:bool, validate:F)
    -> (out:Result<(),String>)
    requires validate.requires(()),
    ensures if physical && unique { validate.ensures((),out) }
        else { out.is_err() && (out->Err_0)@ == "invalid or repeated owner"@ },
{
    if !physical || !unique { return Err("invalid or repeated owner".to_string()); }
    validate()
}

pub struct Retention<'a> {
    pub slots: &'a [String],
    pub baselines: bool,
    pub linked: bool,
}

pub fn retention_target<'a>(local:&'a [String], linked:&'a [String], baselines:bool, companion:bool)
    -> (target:Retention<'a>)
    ensures target.linked == companion, target.baselines == (!companion && baselines),
        target.slots == if companion { linked } else { local },
{
    Retention {
        slots: if companion { linked } else { local },
        baselines: !companion && baselines,
        linked: companion,
    }
}

pub fn requested_retention<T>(slots:T, count:usize, baselines:bool) -> (fields:(Option<T>,Option<bool>))
    ensures fields.0 == (if count > 0 { Some(slots) } else { None }) && fields.1 == if baselines { Some(true) } else { None },
{
    (if count > 0 { Some(slots) } else { None },if baselines { Some(true) } else { None })
}

pub fn slot_result(status:Option<&str>) -> (complete:bool)
    ensures complete == match status {
        None => false,
        Some(s) => s@ != ""@ && s@ != "not-established"@ && s@ != "failed"@,
    },
{
    match status { None => false, Some(s) => s != "" && s != "not-established" && s != "failed" }
}

pub fn selected_slot_result(linked:bool, status:Option<&str>) -> (complete:bool)
    ensures complete == match status {
        None => false,
        Some(s) => if linked { s@ == "released"@ || s@ == "retained"@ || s@ == "unoccupied"@ }
            else { s@ != ""@ && s@ != "not-established"@ && s@ != "failed"@ },
    },
{
    if !linked { return slot_result(status); }
    match status { None => false, Some(s) => s == "released" || s == "retained" || s == "unoccupied" }
}

pub fn baseline_result(requested:bool, failed:Option<u64>, removed:Option<u64>, retained:Option<u64>)
    -> (complete:bool)
    ensures complete == (!requested || (failed == Some(0) && removed.is_some() && retained.is_some())),
{
    !requested || (failed == Some(0) && removed.is_some() && retained.is_some())
}

/// Every owner gets one observation, even if discovery or an earlier owner
/// failed. A later success cannot clear an earlier incomplete result.
pub fn owner_rounds<S,T,F:Fn(S,usize)->(S,T,bool)>(initial:S, clean:bool, count:usize, visit:F)
    -> (out:(S,Vec<T>,bool))
    requires forall|s:S,i:usize| i < count ==> visit.requires((s,i)),
    ensures out.1.len() == count,
        exists|states:Seq<S>, oks:Seq<bool>| states.len() == count+1 && oks.len() == count
            && states[0] == initial && states[count as int] == out.0
            && (forall|i:usize| i < count ==> #[trigger] visit.ensures((states[i as int],i),
                (states[i as int+1],out.1@[i as int],oks[i as int])))
            && out.2 == (clean && forall|i:int| 0 <= i < count ==> oks[i]),
{
    let mut state = initial;
    let mut actions = Vec::new();
    let mut complete = clean;
    let ghost mut states = seq![initial];
    let ghost mut oks = Seq::<bool>::empty();
    let mut i = 0;
    while i < count
        invariant i <= count, states.len() == i+1, oks.len() == i, actions.len() == i,
            states[0] == initial, states[i as int] == state,
            complete == (clean && forall|j:int| 0 <= j < i ==> oks[j]),
            forall|s:S,j:usize| j < count ==> visit.requires((s,j)),
            forall|j:usize| j < i ==> #[trigger] visit.ensures((states[j as int],j),
                (states[j as int+1],actions@[j as int],oks[j as int])),
        decreases count-i,
    {
        let (next,action,ok) = visit(state,i);
        let ghost prior = actions@;
        actions.push(action);
        proof {
            let prev = states;
            let results = oks;
            states = states.push(next);
            oks = oks.push(ok);
            assert forall|j:usize| j <= i implies #[trigger] visit.ensures((states[j as int],j),
                (states[j as int+1],actions@[j as int],oks[j as int])) by {
                if j < i {
                    assert(visit.ensures((prev[j as int],j),(prev[j as int+1],prior[j as int],results[j as int])));
                }
            }
            assert(oks[i as int] == ok);
            if complete && ok {
                assert forall|j:int| 0 <= j <= i implies oks[j] by {
                    if j < i { assert(results[j]); }
                }
            }
            if clean && !complete {
                let k = choose|k:int| 0 <= k < i && !results[k];
                assert(!oks[k]);
            }
            assert((complete && ok) == (clean && forall|j:int| 0 <= j <= i ==> oks[j]));
        }
        complete = complete && ok;
        state = next;
        i += 1;
    }
    (state,actions,complete)
}

pub fn run_admitted<T,U,E,M:FnOnce(),R:FnOnce(T)->Result<U,E>>(checked:Result<T,E>, mark:M, run:R)
    -> (out:Result<U,E>)
    requires mark.requires(()), forall|t:T| run.requires((t,)),
    ensures match checked {
        Err(e) => out == Err(e),
        Ok(t) => mark.ensures((),()) && run.ensures((t,),out),
    },
{
    let config = checked?;
    mark();
    run(config)
}

pub fn audited_round(started:bool, joined:bool, status:&str, published:bool, inventory:&str)
    -> (complete:bool)
    ensures complete == (started && joined && status@ == "maintained"@ && published && inventory@ == "observed"@),
{
    owner_completed(started,joined,status=="maintained",published && inventory=="observed")
}

pub fn final_scan<T,F:FnOnce()->(T,bool)>(visited:usize, complete:bool, scan:F) -> (out:(Option<T>,bool))
    requires scan.requires(()),
    ensures if visited == 0 { out == (None,complete) }
        else { exists|s:T,ok:bool| #[trigger] scan.ensures((),(s,ok)) && out == (Some(s),complete && ok) },
{
    if visited == 0 { return (None,complete); }
    let (s,ok) = scan();
    (Some(s),complete && ok)
}

pub fn add_entry(owner:bool, covered:bool) -> (add:bool)
    ensures add == (owner && !covered),
{
    owner && !covered
}

pub fn report_original<'a,T,F:FnOnce(&'a str)->Result<(T,bool),String>>(path:Option<&'a str>, read:F)
    -> (out:Result<(&'a str,T),String>)
    requires forall|p:&'a str| read.requires((p,)),
    ensures match path {
        None => out.is_err() && (out->Err_0)@ == "missing owner report path"@,
        Some(p) => match out {
            Ok((name,t)) => name == p && read.ensures((p,),Ok((t,true))),
            Err(e) => read.ensures((p,),Err(e)) || (e@ == "owner report changed"@ &&
                exists|t:T| #[trigger] read.ensures((p,),Ok((t,false)))),
        },
    },
{
    let Some(p) = path else { return Err("missing owner report path".to_string()); };
    let (original,same) = read(p)?;
    if !same { return Err("owner report changed".to_string()); }
    Ok((p,original))
}

pub fn scope_status(complete:Option<bool>) -> (out:Result<(),&'static str>)
    ensures out == if complete == Some(true) { Ok(()) } else { Err("scoped maintenance incomplete") },
{
    if complete == Some(true) { Ok(()) } else { Err("scoped maintenance incomplete") }
}

pub fn companion_mode(requested:bool, pinned:bool) -> (active:bool)
    ensures active == (requested && pinned),
{
    requested && pinned
}

/// Admission permits an absent checkout for recovery. Coexistence requires a live pair.
pub fn companion_link(linked:bool, forward:bool, reverse:bool, same_owner:bool) -> (bound:bool)
    ensures bound == (linked && forward && reverse && same_owner),
{
    linked && forward && reverse && same_owner
}

pub fn stable_companion(linked:bool, owner:bool, root:bool, marker:bool, metadata:bool) -> (stable:bool)
    ensures stable == (linked && owner && root && marker && metadata),
{
    linked && owner && root && marker && metadata
}

pub fn unowned_attachment(absent:bool, prunable:bool, bound:bool, marker:bool, metadata:bool) -> (ok:bool)
    ensures ok == (absent && !prunable && bound && marker && metadata),
{
    absent && !prunable && bound && marker && metadata
}

pub fn managed_owner(complete:bool, started:bool, joined:bool, status:&str, published:bool,
    inventory:&str, gaps:usize, verified:bool) -> (ok:bool)
    ensures ok == (complete || (started && joined && status@ == "maintained"@ && published
        && inventory@ == "incomplete"@ && gaps > 0 && verified)),
{
    complete || owner_completed(started, joined, status == "maintained",
        published && inventory == "incomplete" && gaps > 0 && verified)
}

pub fn managed_scope(complete:bool, enabled:bool, before:bool, after:bool,
    owners:usize, successful:bool) -> (ok:bool)
    ensures ok == (complete || (enabled && before && after && owners > 0 && successful)),
{
    complete || (enabled && before && after && owners > 0 && successful)
}

pub fn owner_observation(inside:bool, entry:bool, row:Option<(bool,bool,bool)>) -> (error:Option<&'static str>)
    ensures error == if !inside && !entry { Some("owner outside scope") }
        else if row.is_none() { Some("owner was not observed") }
        else if row != Some((true,true,true)) { Some("owner identity differs from registration") }
        else { None },
{
    if !inside && !entry { return Some("owner outside scope"); }
    match row {
        None => Some("owner was not observed"),
        Some((true,true,true)) => None,
        _ => Some("owner identity differs from registration"),
    }
}

pub fn same_owner<E,F:FnOnce()->Result<bool,E>>(root:Result<bool,E>, common:F) -> (out:Result<bool,E>)
    requires common.requires(()),
    ensures if root is Ok && root->Ok_0 { common.ensures((),out) } else { out == root },
{
    if !root? { return Ok(false); }
    common()
}

pub fn managed_primary(config:Option<&str>, schema:&str, coordinator:&str) -> (valid:bool)
    ensures valid == ((match config { Some(c) => c@ == ".chrono-harness/cleanup.json"@, None => false })
        && schema@ == "chrono-worktree-automatic-cleanup/v2"@ && coordinator@ == "git-main-worktree"@),
{
    matches!(config,Some(c) if c == ".chrono-harness/cleanup.json") &&
        schema == "chrono-worktree-automatic-cleanup/v2" && coordinator == "git-main-worktree"
}

pub fn registered_link(anchored:bool, inside:bool, matching:Option<bool>, missing:Option<bool>)
    -> (accepted:bool)
    ensures accepted == (!anchored || (inside && matching != Some(false) && missing != Some(false))),
{
    !anchored || (inside && matching != Some(false) && missing != Some(false))
}

pub enum Admission { Outside, Root, Verify, Unverified, Absent }
pub fn address_admission(inside:bool, root:bool, coordinator:Option<bool>) -> (step:Admission)
    ensures step == if !inside { Admission::Outside } else if root { Admission::Root }
        else { match coordinator {
            None => Admission::Absent, Some(true) => Admission::Verify, Some(false) => Admission::Unverified,
        } },
{
    if !inside { return Admission::Outside; }
    if root { return Admission::Root; }
    match coordinator {
        None => Admission::Absent, Some(true) => Admission::Verify, Some(false) => Admission::Unverified,
    }
}

pub fn absent_address<T,E,F:FnOnce()->Result<bool,E>>(absolute:Result<T,E>, present:F) -> (out:Result<bool,E>)
    requires present.requires(()),
    ensures match absolute {
        Err(e) => out == Err(e),
        Ok(_) => match out { Err(e) => present.ensures((),Err(e)), Ok(absent) => present.ensures((),Ok(!absent)) },
    },
{
    absolute?;
    Ok(!present()?)
}

pub fn observed_link(matched:bool, inside:bool, measured:bool) -> (kind:Option<&'static str>)
    ensures kind == if matched { None } else if !inside { Some("outside") }
        else if measured { Some("drift") } else { Some("missing") },
{
    if matched { None } else if !inside { Some("outside") }
    else if measured { Some("drift") } else { Some("missing") }
}

pub fn directory_seen(physical:bool, matched:bool) -> (inside:bool)
    ensures inside == (physical && matched),
{
    physical && matched
}

pub fn enter_directory<F:FnOnce()->bool>(device:u64, expected:u64, depth:usize, insert:F)
    -> (out:Result<bool,&'static str>)
    requires insert.requires(()),
    ensures if device != expected { out == Err("cross-volume boundary") }
        else if depth > 256 { out == Err("directory depth exceeded") }
        else { out.is_ok() && insert.ensures((),out->Ok_0) },
{
    if device != expected { return Err("cross-volume boundary"); }
    if depth > 256 { return Err("directory depth exceeded"); }
    Ok(insert())
}

pub fn directory_kind(requested:bool, depth:usize) -> (kind:Option<&'static str>)
    ensures kind == if requested { Some("root") } else if depth == 1 { Some("loose") } else { None },
{
    if requested { Some("root") } else if depth == 1 { Some("loose") } else { None }
}

pub fn measured_entry(device:bool, inode:bool, kind:bool) -> (valid:bool)
    ensures valid == (device && inode && kind),
{
    device && inode && kind
}

pub fn registration_target<F:FnOnce()->Result<bool,String>>(gitfile:bool, common:F) -> (out:Result<(),String>)
    requires common.requires(()),
    ensures match out {
        Ok(()) => gitfile && common.ensures((),Ok(true)),
        Err(e) => (gitfile && common.ensures((),Err(e))) ||
            (e@ == "invalid worktree registration"@ && (!gitfile || common.ensures((),Ok(false)))),
    },
{
    if !gitfile || !common()? { return Err("invalid worktree registration".to_string()); }
    Ok(())
}

/// Top-level loose files get their own inventory rows. Do not double count
/// those bytes in the root row.
pub fn file_charge(depth:usize, marker:bool, link:bool, bytes:u64) -> (out:(Option<&'static str>,u64))
    ensures out == if depth == 0 && !marker { (Some(if link { "link" } else { "loose" }),0u64) }
        else { (None,bytes) },
{
    if depth == 0 && !marker { (Some(if link { "link" } else { "loose" }),0) }
    else { (None,bytes) }
}

pub fn account_entry<E,F:FnOnce(E)>(size:u64, entry:Result<u64,E>, record:F) -> (out:Result<u64,&'static str>)
    requires forall|e:E| record.requires((e,)),
    ensures match entry {
        Err(e) => record.ensures((e,),()) && out == Ok(size),
        Ok(bytes) => if size + bytes > u64::MAX { out == Err("byte count overflow") }
            else { out == Ok((size+bytes) as u64) },
    },
{
    match entry {
        Err(e) => { record(e); Ok(size) },
        Ok(bytes) => match size.checked_add(bytes) {
            Some(total) => Ok(total), None => Err("byte count overflow"),
        },
    }
}

pub fn registered_root<E,F:FnOnce()->bool>(walked:Result<u64,E>, present:F)
    -> (out:Result<bool,E>)
    requires present.requires(()),
    ensures match walked { Err(e) => out == Err(e), Ok(_) => out.is_ok() && present.ensures((),out->Ok_0) },
{
    walked?;
    Ok(present())
}

pub fn pointer_step<P,F:FnOnce(P)->Option<P>,G:FnOnce(P)->P>(path:P, parent:bool, current:bool, pop:F, push:G)
    -> (out:Result<P,&'static str>)
    requires pop.requires((path,)), push.requires((path,)),
    ensures if parent { match out {
        Err(e) => e == "invalid Git pointer parent" && pop.ensures((path,),None),
        Ok(next) => pop.ensures((path,),Some(next)),
    } } else if current { out == Ok(path) }
        else { out.is_ok() && push.ensures((path,),out->Ok_0) },
{
    if parent {
        match pop(path) { None => Err("invalid Git pointer parent"), Some(p) => Ok(p) }
    } else if current { Ok(path) } else { Ok(push(path)) }
}

pub fn visible_name(dot:bool, parent:bool) -> (include:bool)
    ensures include == (!dot && !parent),
{
    !dot && !parent
}

pub enum GitMarker { Primary, Linked, Invalid }
pub fn git_marker(directory:bool, regular:bool) -> (marker:GitMarker)
    ensures marker == if directory { GitMarker::Primary } else if regular { GitMarker::Linked } else { GitMarker::Invalid },
{
    if directory { GitMarker::Primary } else if regular { GitMarker::Linked } else { GitMarker::Invalid }
}

pub fn checked_subtree<E,F:FnOnce()->Result<(),E>>(walk:Result<u64,E>, stable:F)
    -> (out:Result<u64,E>)
    requires stable.requires(()),
    ensures match walk {
        Err(e) => out == Err(e),
        Ok(size) => match out {
            Err(e) => stable.ensures((),Err(e)),
            Ok(n) => n == size && stable.ensures((),Ok(())),
        },
    },
{
    let count = walk?;
    stable()?;
    Ok(count)
}

pub fn root_accepted<E,F:FnOnce()->Result<bool,E>>(requested:bool, same:F)
    -> (out:Result<bool,E>)
    requires same.requires(()),
    ensures if requested { same.ensures((),out) } else { out == Ok(true) },
{
    if requested { same() } else { Ok(true) }
}

pub fn unbound_link(reverse:Option<bool>) -> (unknown:bool)
    ensures unknown == (reverse != Some(true)),
{
    reverse != Some(true)
}

pub fn observed_identity<E,F:FnOnce()->E>(matches:Option<bool>, changed:F) -> (out:Result<(),E>)
    requires changed.requires(()),
    ensures if matches == Some(true) { out == Ok::<(),E>(()) }
        else { out.is_err() && changed.ensures((),out->Err_0) },
{
    if matches == Some(true) { Ok(()) } else { Err(changed()) }
}
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::*;
#[cfg(all(not(verus_keep_ghost), feature = "producer-birth-test"))]
pub use native::{Owner, Scan, exercise_scope};
#[cfg(not(verus_keep_ghost))]
mod native {
    use super::*;
    use crate::automatic::{inventory, service};
    use crate::document::{decode, relative_path, sha256};
    use crate::verified_lifecycle::{all_recovery_rows, replay_entries};
    use rustix::fs::{AtFlags, CWD, Dir, FileType, Mode, OFlags, openat, statat};
    use serde::Deserialize;
    use serde_json::{Value, json};
    use std::{
        collections::{BTreeMap, BTreeSet},
        ffi::OsStr,
        fs::File,
        io::Read,
        os::unix::{ffi::OsStrExt, fs::MetadataExt},
        path::{Component, Path, PathBuf},
    };

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    pub(crate) struct Scope {
        schema: String,
        roots: Vec<PathBuf>,
        owners: Vec<Owner>,
        #[serde(default)]
        read_only_companions: bool,
    }
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct Owner {
        root: PathBuf,
        root_id: String,
        common_id: String,
        config_sha256: String,
        cleanup_sha256: String,
        #[serde(default)]
        pub(crate) historical_absences: Vec<HistoricalAbsence>,
        #[serde(default)]
        expire_local_check_slots: Vec<String>,
        #[serde(default)]
        pub(crate) expire_linked_check_slots: Vec<String>,
        #[serde(default)]
        expire_collection_baselines: bool,
    }
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    pub(crate) struct HistoricalAbsence {
        pub(crate) path: PathBuf,
        pub(crate) ledger_sha256: String,
        #[serde(default)]
        pub(crate) retire_registration: bool,
    }

    // verus-boundary c2e32af78b189aea6e20da1b04426e8fec1b3a754c73a79a71bfedfdb9d25953 Observe native Path components for physical_path.
    fn literal(path: &Path) -> bool {
        physical_path(
            path.is_absolute(),
            path.parent().is_some(),
            path.components()
                .all(|c| matches!(c, Component::RootDir | Component::Normal(_))),
        )
    }
    // verus-boundary be56579a30ebcf84d31f5afaddb0d564f8e8422e31e0ab4c90df12d7cc7d929d Open physical root and each fixed component in replay_entries.
    fn directory(path: &Path) -> Result<File, String> {
        if !literal(path) {
            return Err(format!(
                "expected absolute physical directory {}",
                path.display()
            ));
        }
        let dir = File::from(
            openat(CWD, "/", OFlags::RDONLY | OFlags::DIRECTORY, Mode::empty())
                .map_err(|e| e.to_string())?,
        );
        let parts = path.components().skip(1);
        let (dir, _) = replay_entries(
            (dir, parts.clone()),
            parts.count(),
            |(dir, mut parts), _| {
                let part = parts.next().expect("fixed physical path");
                Ok::<_, String>((child_dir(&dir, part.as_os_str())?, parts))
            },
        )?;
        Ok(dir)
    }
    // verus-boundary d9e2b868e34bfc85536057c86c90a2c677e6116e6a8e6cb92d21a8caf1b8255f Open a child descriptor with DIRECTORY and NOFOLLOW.
    fn child_dir(dir: &File, name: &OsStr) -> Result<File, String> {
        openat(
            dir,
            name,
            OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW,
            Mode::empty(),
        )
        .map(File::from)
        .map_err(|e| e.to_string())
    }
    // verus-boundary 957d8ac6ff9e915049647d1e5a67e620dfa1b414f1842ad33c074916c35e52ee Read a descriptor with NOFOLLOW and NONBLOCK under bounded_input.
    fn bytes(dir: &File, name: &OsStr, limit: u64) -> Result<Vec<u8>, String> {
        let file = File::from(
            openat(
                dir,
                name,
                OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK,
                Mode::empty(),
            )
            .map_err(|e| e.to_string())?,
        );
        bounded_input(
            file.metadata().map_err(|e| e.to_string())?.is_file(),
            limit,
            |take| {
                let mut data = Vec::new();
                file.take(take)
                    .read_to_end(&mut data)
                    .map_err(|e| e.to_string())?;
                Ok(data)
            },
        )
    }
    // verus-boundary d7498f2bed18ec46b6218cc96b59d79c1bb07404ae05e89c458e2ea366e34ede Decode pinned_scope and supply paths and set membership for replay_entries and scope_owner.
    pub(crate) fn read(path: &Path, pin: Option<&str>) -> Result<(Scope, String), String> {
        let dir = directory(path.parent().ok_or("missing scope parent")?)?;
        let data = bytes(
            &dir,
            path.file_name().ok_or("missing scope filename")?,
            1024 * 1024,
        )?;
        let digest = sha256(&data);
        let mut scope: Scope = pinned_scope(pin, &digest, || decode(&data))?;
        scope.read_only_companions = companion_mode(scope.read_only_companions, pin.is_some());
        if !scope_roots(
            &scope.schema,
            scope.roots.len(),
            all_recovery_rows(scope.roots.len(), |i| literal(&scope.roots[i])),
        ) {
            return Err("invalid maintenance scope or root".into());
        }
        replay_entries(BTreeSet::new(), scope.owners.len(), |mut names, i| {
            let owner = &scope.owners[i];
            scope_owner(literal(&owner.root), names.insert(&owner.root), || {
                replay_entries(
                    BTreeSet::new(),
                    owner.historical_absences.len(),
                    |mut addresses, j| {
                        let h = &owner.historical_absences[j];
                        history_address(
                            literal(&h.path),
                            h.path.components().collect::<PathBuf>().as_os_str()
                                == h.path.as_os_str(),
                            crate::document::valid_digest(&h.ledger_sha256),
                            addresses.insert(&h.path),
                            h.path != owner.root
                                && all_recovery_rows(scope.roots.len(), |k| {
                                    !h.path.starts_with(&scope.roots[k])
                                        && !scope.roots[k].starts_with(&h.path)
                                }),
                        )?;
                        Ok::<_, String>(addresses)
                    },
                )?;
                let validate = |selected: &[String]| {
                    replay_entries(BTreeSet::new(), selected.len(), |mut slots, j| {
                        let path = &selected[j];
                        owner_slot(
                            relative_path(path),
                            path.starts_with(".chrono-harness/state/"),
                            path.ends_with("/check.json"),
                            slots.insert(path),
                        )?;
                        Ok::<_, String>(slots)
                    })?;
                    Ok::<_, String>(())
                };
                validate(&owner.expire_local_check_slots)?;
                validate(&owner.expire_linked_check_slots)
            })?;
            Ok::<_, String>(names)
        })?;
        Ok((scope, digest))
    }

    impl Owner {
        // verus-boundary 83a710133388f3873a74b43450e6c15ba4875350d31234312e13ee6e8dd53825 Bind the two independently decoded lists and primary baseline flag to retention_target.
        pub fn retention(&self, linked: bool) -> Retention<'_> {
            retention_target(
                &self.expire_local_check_slots,
                &self.expire_linked_check_slots,
                self.expire_collection_baselines,
                linked,
            )
        }
    }

    impl Retention<'_> {
        // verus-boundary 3e66764eb1b2f04fbc3128fdac624e7a80829f2cbfc88a3e78608c4b5970c738 Serialize requested_retention into the owner request.
        pub fn request(&self) -> Value {
            let mut request = json!({"operation":"observe-maintenance"});
            let (slots, baselines) =
                requested_retention(self.slots, self.slots.len(), self.baselines);
            if let Some(slots) = slots {
                request["expire_local_check_slots"] = json!(slots);
            }
            if let Some(flag) = baselines {
                request["expire_collection_baselines"] = json!(flag);
            }
            request
        }
        // verus-boundary bbff5e37ed99369f917cf3a2e1c716cb1d4fb0ba294e9e24560282074f26e6dc Read local slot and baseline JSON for replay_entries, slot_result and baseline_result.
        pub fn validate(&self, result: &Value) -> Result<(), String> {
            replay_entries((), self.slots.len(), |(), i| {
                let slot = &self.slots[i];
                if !selected_slot_result(
                    self.linked,
                    result["local_check_slots"][slot]["status"].as_str(),
                ) {
                    return Err(format!("local check slot incomplete: {slot}"));
                }
                Ok(())
            })?;
            let summary = &result["collection_baselines"];
            if !baseline_result(
                self.baselines,
                summary["failed"].as_u64(),
                summary["removed"].as_u64(),
                summary["retained"].as_u64(),
            ) {
                return Err("collection baselines incomplete".into());
            }
            Ok(())
        }
    }

    #[derive(Default)]
    pub struct Scan {
        pub(crate) read_only_companions: bool,
        seen: BTreeSet<(u64, u64)>,
        requested: BTreeSet<PathBuf>,
        roots: BTreeSet<PathBuf>,
        rows: BTreeMap<PathBuf, Value>,
        // Git pointers are data. Join them only to names actually seen by this walk.
        links: BTreeMap<PathBuf, PathBuf>,
        registrations: BTreeMap<PathBuf, (PathBuf, PathBuf)>,
        // Reuse lstat from each scan. A replacement can carry the same pointer text.
        attachment_ids: BTreeMap<PathBuf, String>,
        errors: Vec<Value>,
        entries: u64,
    }

    // verus-boundary 9fdcfa83b1696369a848c054082d880e05e929d21017e9817b04512f9089f560 Observe the OS directory stream in order and apply visible_name.
    fn names(dir: &File) -> Result<Vec<std::ffi::OsString>, String> {
        let mut names = Vec::new();
        for item in Dir::read_from(dir).map_err(|e| e.to_string())? {
            let item = item.map_err(|e| e.to_string())?;
            let name = OsStr::from_bytes(item.file_name().to_bytes());
            if visible_name(name == ".", name == "..") {
                names.push(name.to_owned());
            }
        }
        Ok(names)
    }
    // verus-boundary 0431dfd149b22490ac52dcd9457d084943dd8cc510f5c34bf32cc117b3ba1abb Decode Git pointer text and supply platform components to pointer_step in replay_entries.
    fn pointer(dir: &File, file: &str, base: &Path, prefix: &str) -> Result<PathBuf, String> {
        let data = bytes(dir, OsStr::new(file), 65536)?;
        let text = std::str::from_utf8(&data)
            .map_err(|e| e.to_string())?
            .trim_end_matches('\n')
            .strip_prefix(prefix)
            .filter(|s| !s.is_empty())
            .ok_or("invalid Git pointer")?;
        let joined = base.join(text);
        let parts = joined.components();
        let (path, _) = replay_entries(
            (PathBuf::new(), parts.clone()),
            parts.count(),
            |(path, mut parts), _| {
                let part = parts.next().expect("fixed pointer components");
                let path = pointer_step(
                    path,
                    part == Component::ParentDir,
                    part == Component::CurDir,
                    |mut p| p.pop().then_some(p),
                    |mut p| {
                        p.push(part);
                        p
                    },
                )?;
                Ok::<_, String>((path, parts))
            },
        )?;
        Ok(path)
    }
    // verus-boundary 1632ccdadd6bc43c19afd3fc9d392915284de10c8af999d48144b976d54f5870 Observe device and inode from the open descriptor.
    fn identity(dir: &File) -> Result<(u64, u64), String> {
        let m = dir.metadata().map_err(|e| e.to_string())?;
        Ok((m.dev(), m.ino()))
    }
    impl Scan {
        // verus-boundary a5698ffcdfddd5a655625d271dcf50fa1445da8a969c13a99ff1a0ba6cd83439 Bind companion_link to both physical Git pointer maps and the measured directory row.
        pub(crate) fn companion(&self, root: &Path, path: &Path, metadata: &Path) -> bool {
            let row = self.rows.get(path);
            companion_link(
                row.is_some_and(|r| r["kind"] == "linked"),
                self.links.get(path).is_some_and(|m| m == metadata),
                self.registrations
                    .get(metadata)
                    .is_some_and(|(p, x)| p == root && x == path),
                row.is_some_and(|r| r["coordinator"] == json!(root)),
            )
        }

        // verus-boundary bf0d2123eae6efc350f80e1342bce20aacb8737241aa53378a81ddcd5fd57be5 Supply unowned_attachment with current gitfile and metadata identities from the initial physical scan.
        pub(crate) fn unowned(
            &self,
            root: &Path,
            path: &Path,
            a: &crate::automatic::Attachment,
            absent: bool,
            prunable: bool,
        ) -> bool {
            unowned_attachment(
                absent,
                prunable,
                self.companion(root, path, &a.metadata),
                self.attachment_ids.get(&path.join(".git")) == Some(&a.gitfile_id),
                self.attachment_ids.get(&a.metadata) == Some(&a.metadata_id),
            )
        }

        // verus-boundary 1be68ebb11a2aa0e95cbea47e2bea97d5d4028e0e6f7088230da30732ca037ad Bind stable_companion to both scans and preserve each changed address in the final scan diagnostics.
        fn recheck_companions(&mut self, before: &Scan, owner: &Owner, inventory: &Value) {
            let Some(paths) = inventory["read_only_companions"].as_array() else {
                return;
            };
            inventory::inventory_pass(self, paths.len(), |last, i| {
                let path = Path::new(paths[i].as_str().unwrap_or_default());
                let same = |key: &Path| {
                    before
                        .attachment_ids
                        .get(key)
                        .is_some_and(|id| last.attachment_ids.get(key) == Some(id))
                };
                let stable = before.links.get(path).is_some_and(|metadata| {
                    stable_companion(
                        last.companion(&owner.root, path, metadata),
                        last.rows.get(&owner.root).is_some_and(|r| {
                            r["id"] == owner.root_id && r["common_id"] == owner.common_id
                        }),
                        before.rows.get(path).is_some_and(|old| {
                            last.rows.get(path).is_some_and(|r| r["id"] == old["id"])
                        }),
                        same(&path.join(".git")),
                        same(metadata),
                    )
                });
                if !stable {
                    last.error(path, "read-only companion changed or could not be verified");
                }
                last
            });
        }

        // verus-boundary 586deb58703a1ea8cd7d21a42d04bbf31e1dcc6fae448d853c42b31c104590b6 Bind address_admission, absent_address and observed_identity to JSON and physical path identity.
        pub(crate) fn admit(&self, root: &Path, path: &Path) -> Result<(), String> {
            let row = self.rows.get(path);
            match address_admission(
                self.contains(path),
                path == root,
                row.map(|r| r["coordinator"] == json!(root)),
            ) {
                Admission::Outside => Err(format!(
                    "address outside maintenance scope: {}",
                    path.display()
                )),
                Admission::Root => Ok(()),
                Admission::Absent => {
                    if absent_address(crate::automatic::absolute(path, true), || {
                        path.try_exists().map_err(|e| e.to_string())
                    })? {
                        Ok(())
                    } else {
                        Err(format!("unobserved path: {}", path.display()))
                    }
                }
                Admission::Verify => {
                    let current = crate::automatic::directory_id(path)?;
                    observed_identity(row.map(|r| r["id"] == current), || {
                        format!("unverified attachment: {}", path.display())
                    })
                }
                Admission::Unverified => Err(format!("unverified attachment: {}", path.display())),
            }
        }
        // verus-boundary 34588202e09ead3dd5975ac8a27f751d2b11455320d4eafa873a4c2c66a5604e Record the preserved path and original OS error as JSON.
        fn error(&mut self, path: &Path, error: impl ToString) {
            self.errors.push(json!({"path":path.to_string_lossy(),"error":error.to_string(),"action":"preserved"}));
        }
        // verus-boundary c9b3d5951b5f6ec13ada62033f59e653b0f33da50d18e485deefcba31f32daf1 Supply lstat, descriptor and recursive child observations to replay_entries, checked_subtree and account_entry.
        fn walk(&mut self, path: &Path, dir: File, dev: u64, depth: usize) -> Result<u64, String> {
            let id = identity(&dir)?;
            if !enter_directory(id.0, dev, depth, || self.seen.insert(id))? {
                return Ok(0);
            }
            let initial = dir.metadata().map_err(|e| e.to_string())?.blocks() * 512;
            let requested = self.requested.contains(path);
            let listing = names(&dir)?;
            let (_, size, kind, common_id) = replay_entries(
                (&mut *self, initial, directory_kind(requested, depth), None),
                listing.len(),
                |(scan, size, mut kind, mut common_id), i| {
                    let name = &listing[i];
                    scan.entries += 1;
                    let child = path.join(name);
                    let entry = (|| -> Result<u64, String> {
                        if name.to_str().is_none() {
                            return Err("non-UTF8 path".into());
                        }
                        let stat = statat(&dir, name, AtFlags::SYMLINK_NOFOLLOW)
                            .map_err(|e| e.to_string())?;
                        if stat.st_dev as u64 != dev {
                            return Err("cross-volume boundary".into());
                        }
                        let file_type = FileType::from_raw_mode(stat.st_mode);
                        service::observe_boundary("scope-entry", &child);
                        let stable = || -> Result<(), String> {
                            let now = statat(&dir, name, AtFlags::SYMLINK_NOFOLLOW)
                                .map_err(|e| e.to_string())?;
                            if !measured_entry(
                                stat.st_dev == now.st_dev,
                                stat.st_ino == now.st_ino,
                                file_type == FileType::from_raw_mode(now.st_mode),
                            ) {
                                return Err("entry identity changed during measurement".into());
                            }
                            Ok(())
                        };
                        if name == ".git" {
                            kind = Some("unknown-checkout");
                            match git_marker(
                                file_type == FileType::Directory,
                                file_type == FileType::RegularFile,
                            ) {
                                GitMarker::Primary => {
                                    let git = child_dir(&dir, name)?;
                                    let (d, i) = identity(&git)?;
                                    common_id = Some(format!("{d}:{i}"));
                                    kind = Some("primary");
                                }
                                GitMarker::Linked => {
                                    let metadata = pointer(&dir, ".git", path, "gitdir: ")?;
                                    if scan.read_only_companions {
                                        scan.attachment_ids.insert(
                                            child.clone(),
                                            format!("{dev}:{}", stat.st_ino),
                                        );
                                    }
                                    scan.links.insert(path.to_owned(), metadata);
                                    kind = Some("linked");
                                }
                                GitMarker::Invalid => return Err("nonphysical Git marker".into()),
                            }
                        }
                        if file_type == FileType::Directory {
                            let sub = child_dir(&dir, name)?;
                            if identity(&sub)? != (dev, stat.st_ino as u64) {
                                return Err("directory identity changed".into());
                            }
                            if path.ends_with(".git/worktrees") {
                                let gitfile = pointer(&sub, "gitdir", &child, "")?;
                                registration_target(gitfile.ends_with(".git"), || {
                                    Ok(pointer(&sub, "commondir", &child, "")?
                                        == path.parent().unwrap())
                                })?;
                                let primary = path.parent().unwrap().parent().unwrap();
                                if scan.read_only_companions {
                                    scan.attachment_ids
                                        .insert(child.clone(), format!("{dev}:{}", stat.st_ino));
                                }
                                scan.registrations.insert(
                                    child.clone(),
                                    (primary.to_owned(), gitfile.parent().unwrap().to_owned()),
                                );
                            }
                            return checked_subtree(scan.walk(&child, sub, dev, depth + 1), stable);
                        }
                        stable()?;
                        let bytes = stat.st_blocks as u64 * 512;
                        let (label, count) = file_charge(
                            depth,
                            name == ".git",
                            file_type == FileType::Symlink,
                            bytes,
                        );
                        if let Some(label) = label {
                            scan.rows.insert(child.clone(),json!({"path":child,"kind":label,"allocated_bytes":bytes,"action":"preserved","reason":"no owner authority"}));
                        }
                        Ok(count)
                    })();
                    let size = account_entry(size, entry, |e| scan.error(&child, e))?;
                    Ok::<_, String>((scan, size, kind, common_id))
                },
            )?;
            if !root_accepted(requested, || {
                Ok::<_, String>(identity(&directory(path)?)? == id)
            })? {
                return Err("scope root identity changed".into());
            }
            if requested {
                self.roots.insert(path.to_owned());
            }
            if let Some(kind) = kind {
                self.rows.insert(path.to_owned(),json!({"path":path,"kind":kind,"id":format!("{}:{}",id.0,id.1),"common_id":common_id,"allocated_bytes":size,"action":"preserved","reason":"discovery only"}));
                Ok(0)
            } else {
                Ok(size)
            }
        }
        // verus-boundary 6741898c0156b3c6eb3191bfff3420e6e45dcbf9d1a70c5a15d8a1dba3ea1b25 Supply ordered native maps and physical observations to inventory_pass and observed_link.
        fn collect(scope: &Scope) -> Self {
            let mut scan = Self {
                read_only_companions: scope.read_only_companions,
                requested: scope.roots.iter().cloned().collect(),
                ..Self::default()
            };
            let roots = scan.requested.clone();
            let count = roots.len();
            let _ = inventory::inventory_pass(
                (&mut scan, roots.into_iter()),
                count,
                |(scan, mut it), _| {
                    let path = it.next().expect("fixed root set");
                    if scan.roots.contains(&path) {
                        return (scan, it);
                    }
                    let result = directory(&path).and_then(|dir| {
                        let dev = identity(&dir)?.0;
                        if !registered_root(scan.walk(&path, dir, dev, 0), || {
                            scan.roots.contains(&path)
                        })? {
                            return Err("root aliases an already measured directory".into());
                        }
                        Ok::<_, String>(())
                    });
                    if let Err(error) = result {
                        scan.error(&path, error);
                    }
                    (scan, it)
                },
            );
            let _ = inventory::inventory_pass(
                (&mut scan.rows, scan.registrations.iter()),
                scan.registrations.len(),
                |(rows, mut it), _| {
                    let (metadata, (primary, path)) = it.next().expect("fixed registrations");
                    let matched = scan.links.get(path) == Some(metadata);
                    if let Some(kind) = observed_link(
                        matched,
                        !matched
                            && directory_seen(
                                literal(path),
                                scan.roots.iter().any(|r| path.starts_with(r)),
                            ),
                        rows.contains_key(path),
                    ) {
                        rows.insert(metadata.clone(),json!({"path":path,"metadata":metadata,"coordinator":primary,"kind":kind,"action":"preserved","reason":"registration has no matching physical checkout"}));
                    } else if let Some(row) = rows.get_mut(path) {
                        row["coordinator"] = json!(primary);
                        row["reason"] = json!("Git attachment alone grants no disposal authority");
                    }
                    (rows, it)
                },
            );
            let _ = inventory::inventory_pass(
                (&mut scan.rows, scan.links.iter()),
                scan.links.len(),
                |(rows, mut it), _| {
                    let (path, metadata) = it.next().expect("fixed links");
                    if unbound_link(scan.registrations.get(metadata).map(|(_, p)| p == path)) {
                        if let Some(row) = rows.get_mut(path) {
                            row["reason"] = json!("unverified Git attachment");
                            row["kind"] = json!("unknown-checkout");
                        }
                    }
                    (rows, it)
                },
            );
            scan
        }
        // verus-boundary 5ecccd789280c0e03874a4fec9a949eb4b893ce621d200493670e20e96a91daa Observe path prefixes under the measured roots for directory_seen.
        pub(crate) fn contains(&self, path: &Path) -> bool {
            directory_seen(
                literal(path),
                self.roots.iter().any(|r| path.starts_with(r)),
            )
        }
    }

    const CONFIG: &str = ".chrono-harness/worktree.json";
    impl Owner {
        // verus-boundary 43fa79f6df7b64fda07ff16454205ba05e211100b8511d49df9b71a32d38d5f0 Bind owner_observation, same_owner, managed_primary and registered_link to files and registration maps.
        pub(crate) fn check(
            &self,
            scan: &Scan,
            entry: &Path,
            fresh: bool,
        ) -> Result<Vec<u8>, String> {
            let inside = scan.contains(&self.root);
            if let Some(error) = owner_observation(
                inside,
                self.root == entry,
                scan.rows.get(&self.root).map(|row| {
                    (
                        row["kind"] == "primary",
                        row["id"] == self.root_id,
                        row["common_id"] == self.common_id,
                    )
                }),
            ) {
                return Err(error.into());
            }
            let root = directory(&self.root)?;
            let git = child_dir(&root, OsStr::new(".git"))?;
            let id = |dir: &File| identity(dir).map(|(d, i)| format!("{d}:{i}"));
            let same = same_owner(id(&root).map(|value| value == self.root_id), || {
                id(&git).map(|value| value == self.common_id)
            })?;
            if !same {
                return Err("owner replaced".into());
            }
            let harness = child_dir(&root, OsStr::new(".chrono-harness"))?;
            let config = bytes(&harness, OsStr::new("worktree.json"), 1024 * 1024)?;
            let policy = bytes(&harness, OsStr::new("cleanup.json"), 1024 * 1024)?;
            let bound =
                sha256(&config) == self.config_sha256 && sha256(&policy) == self.cleanup_sha256;
            if !authorized_owner(inside, self.root == entry, same, bound, fresh) {
                return Err("owner already visited or policy changed".into());
            }
            let cfg: crate::Config = decode(&config)?;
            let p: Value = decode(&policy)?;
            if !managed_primary(
                cfg.automatic_cleanup.as_deref(),
                p["schema"].as_str().unwrap_or_default(),
                p["coordinator_root"].as_str().unwrap_or_default(),
            ) {
                return Err("owner requires a managed Git primary".into());
            }
            let _ = replay_entries(
                scan.registrations.iter(),
                scan.registrations.len(),
                |mut rows, _| {
                    let (metadata, (anchor, target)) = rows.next().expect("fixed registrations");
                    if !registered_link(
                        anchor == &self.root,
                        scan.contains(target),
                        scan.links.get(target).map(|m| m == metadata),
                        scan.rows.get(metadata).map(|r| r["kind"] == "missing"),
                    ) {
                        return Err(format!(
                            "unverified or out-of-scope Git attachment {}",
                            target.display()
                        ));
                    }
                    Ok(rows)
                },
            )?;
            if !all_recovery_rows(scan.errors.len(), |i| {
                !scan.errors[i]["path"]
                    .as_str()
                    .is_some_and(|p| Path::new(p).starts_with(&self.root))
            }) {
                return Err("incomplete owner discovery".into());
            }
            Ok(config)
        }
    }

    // verus-boundary 3d521a9a5a3b2532fae8dc57979eefef0faf0b33d9da47f26d95914a7d17e6f8 Run owner_rounds with native scans, owner callbacks and JSON output for final_scan.
    fn execute(
        entry: &Path,
        scope: &Scope,
        mut run: impl FnMut(&Owner, Vec<u8>, &Scan) -> Result<Value, String>,
    ) -> Result<Value, String> {
        let begin = inventory::timestamp()?;
        let scan = Scan::collect(scope);
        let clean = scan.errors.is_empty();
        let ((scan, visited, _), actions, complete) = owner_rounds(
            (scan, BTreeSet::new(), &mut run),
            clean,
            scope.owners.len(),
            |(mut scan, mut visited, run), i| {
                let owner = &scope.owners[i];
                let root = &owner.root;
                let result = run_admitted(
                    owner.check(&scan, entry, !visited.contains(&owner.common_id)),
                    || {
                        visited.insert(owner.common_id.clone());
                    },
                    |bytes| run(owner, bytes, &scan),
                );
                let (action, ok) = match result {
                    Err(error) => (
                        json!({"root":root,"status":"failed","error":error,"action":"not-established"}),
                        false,
                    ),
                    Ok(report) => {
                        let ok = audited_round(
                            report["round_started"] == true,
                            report["owned_work_joined"] == true,
                            report["status"].as_str().unwrap_or_default(),
                            report["complete_inventory"]["publication_complete"] == true,
                            report["complete_inventory"]["status"]
                                .as_str()
                                .unwrap_or_default(),
                        );
                        (
                            json!({"root":root,"status":report["status"],"complete":ok,"error":report["error"],"receipt":report["receipt"],"inventory":report["complete_inventory"],"round_started":report["round_started"],"owned_work_joined":report["owned_work_joined"],"cleanup_failures":report["cleanup_failures"]}),
                            ok,
                        )
                    }
                };
                if let Some(row) = scan.rows.get_mut(root) {
                    row["action"] = json!("see owner result");
                    row["reason"] = action["error"].clone();
                }
                ((scan, visited, run), action, ok)
            },
        );
        let (after, complete) = final_scan(visited.len(), complete, || {
            let mut last = Scan::collect(scope);
            if scope.read_only_companions {
                inventory::inventory_pass(&mut last, actions.len(), |last, i| {
                    last.recheck_companions(&scan, &scope.owners[i], &actions[i]["inventory"]);
                    last
                });
            }
            let clean = last.errors.is_empty();
            (last, clean)
        });
        let managed = managed_scope(
            complete,
            scope.read_only_companions,
            clean,
            after.as_ref().is_some_and(|last| last.errors.is_empty()),
            actions.len(),
            all_recovery_rows(actions.len(), |i| {
                let action = &actions[i];
                let inventory = &action["inventory"];
                let gaps = inventory["read_only_companions"]
                    .as_array()
                    .map(Vec::as_slice)
                    .unwrap_or_default();
                managed_owner(
                    action["complete"] == true,
                    action["round_started"] == true,
                    action["owned_work_joined"] == true,
                    action["status"].as_str().unwrap_or_default(),
                    inventory["publication_complete"] == true,
                    inventory["status"].as_str().unwrap_or_default(),
                    gaps.len(),
                    inventory["errors"].as_array().is_some_and(Vec::is_empty)
                        && action["cleanup_failures"]
                            .as_array()
                            .is_some_and(Vec::is_empty)
                        && action["error"].is_null(),
                )
            }),
        );
        Ok(
            json!({"schema":"chrono-worktree-scope-report/v1","complete":complete,
        "read_only_companions":scope.read_only_companions,"managed_success":managed,
        "window_started_unix_millis":begin,"window_finished_unix_millis":inventory::timestamp()?,
        "roots":scope.roots,"members":scan.rows.into_values().collect::<Vec<_>>(),"errors":scan.errors,
        "owners":actions,"entries_examined":scan.entries,"method":"lstat-blocks-times-512-disjoint-paths-hard-links-per-path","physical_release_bytes":null,
        "remaining":after.map(|s|json!({"members":s.rows.into_values().collect::<Vec<_>>(),"errors":s.errors,"entries_examined":s.entries}))}),
        )
    }

    // verus-boundary c065548e783146ba6f2520c56b76bf8800b0ec0cfe77248331b308938eca61f9 Bind the registered entry, scoped service, durable report_original and scope_status to the report publisher.
    pub(crate) fn dispatch(
        entry: &Path,
        config_path: &str,
        path: &Path,
        pin: Option<&str>,
        consumer: Option<&str>,
    ) -> Result<Value, String> {
        let (mut scope, digest) = read(path, pin)?;
        if add_entry(
            scope.owners.iter().any(|o| o.root == entry),
            scope.roots.iter().any(|p| entry.starts_with(p)),
        ) {
            scope.roots.push(entry.to_owned());
        }
        let (config, bytes) = crate::configuration(entry, config_path)?;
        let result = execute(entry, &scope, |owner, config, scan| {
            let mut report = service::scoped_round(&owner.root, CONFIG, config, owner, scan)?;
            let (path, original) = report_original(report["report_path"].as_str(), |p| {
                let original = crate::recovery::state_bytes(&owner.root, p)?;
                let same = decode::<Value>(&original)? == report;
                Ok((original, same))
            })?;
            report["receipt"] = json!({"path":path,"sha256":sha256(&original)});
            Ok(report)
        })?;
        crate::start::with_report_for_consumer(
            entry,
            config_path,
            config,
            &bytes,
            "maintain",
            "maintained",
            consumer,
            |_, _| Ok((entry.to_owned(), ())),
            |_, _, report, ()| {
                report["round_started"] = json!(true);
                report["maintenance_scope"] = result;
                report["maintenance_scope"]["sha256"] = json!(digest);
                report["maintenance_scope"]["path"] = json!(path);
                report["owned_work_joined"] = json!(true);
                scope_status(report["maintenance_scope"]["managed_success"].as_bool())
                    .map_err(String::from)
            },
        )
    }

    #[cfg(feature = "producer-birth-test")]
    // verus-boundary 3ccbd59c67200b5e142da01c54eb7e45c5bab075fd7720177d1ec2c5de5bb304 Native test callback for the production reader, owner retention and execute path.
    pub fn exercise_scope(
        path: &Path,
        pin: Option<&str>,
        entry: &Path,
        mut run: impl FnMut(&Path, Value) -> Result<Value, String>,
    ) -> Result<Value, String> {
        let (scope, _) = read(path, pin)?;
        execute(entry, &scope, |owner, _, _| {
            let primary = owner.retention(false);
            let result = run(&owner.root, primary.request())?;
            primary.validate(&result["output_retention"])?;
            Ok(result)
        })
    }
}
