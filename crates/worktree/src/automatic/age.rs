//! Creation and idle windows belong to the addressed lifecycle owner.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
#[cfg_attr(not(verus_keep_ghost),derive(Clone,serde::Deserialize,serde::Serialize))]
#[cfg_attr(not(verus_keep_ghost),serde(untagged,deny_unknown_fields))]
pub enum AgePolicy {
    Idle { idle_after_seconds:u64, preserved_branch_prefix:String },
    Created { reuse_after_seconds:u64, delete_after_seconds:u64, preserved_branch_prefix:String },
}

impl AgePolicy {
    pub fn prefix(&self) -> (out:&str)
        ensures out@==match self {
            Self::Idle{preserved_branch_prefix,..}=>preserved_branch_prefix@,
            Self::Created{preserved_branch_prefix,..}=>preserved_branch_prefix@,
        },
    {
        match self {
            Self::Idle{preserved_branch_prefix,..}=>preserved_branch_prefix.as_str(),
            Self::Created{preserved_branch_prefix,..}=>preserved_branch_prefix.as_str(),
        }
    }
}

fn clear_marker<F:FnOnce()->String>(absent:Result<bool,String>,busy:F) -> (out:Result<(),String>)
    requires busy.requires(()),
    ensures match absent {
        Err(e)=>out==Err::<(),String>(e),
        Ok(true)=>out.is_ok(),
        Ok(false)=>out.is_err() && busy.ensures((),out->Err_0),
    },
{
    if absent? {Ok(())} else {Err(busy())}
}

pub fn age_decision<M,I,C>(policy:Option<&AgePolicy>,candidate:bool,deleting:bool,markers:M,idle:I,created:C)
    -> (out:Result<bool,String>)
    where M:FnOnce()->Result<(),String>, I:FnOnce(u64)->Result<bool,String>, C:FnOnce()->Result<u128,String>,
    requires markers.requires(()), forall|s:u64| idle.requires((s,)), created.requires(()),
    ensures if !candidate || policy.is_none() {out==Ok::<bool,String>(false)}
        else {(out.is_err() && markers.ensures((),Err(out->Err_0))) ||
            (markers.ensures((),Ok(())) && match policy.unwrap() {
                AgePolicy::Idle{idle_after_seconds,..}=>idle.ensures((*idle_after_seconds,),out),
                AgePolicy::Created{reuse_after_seconds,delete_after_seconds,..}=>match out {
                    Err(e)=>created.ensures((),Err(e)),
                    Ok(ready)=>exists|elapsed:u128| #[trigger] created.ensures((),Ok(elapsed))
                        && ready==(elapsed as int > 1_000_000_000 *
                            (if deleting {*delete_after_seconds as int} else {*reuse_after_seconds as int})),
                },
            })},
{
    let Some(policy)=policy else {return Ok(false);};
    if !candidate {return Ok(false);}
    markers()?;
    match policy {
        AgePolicy::Idle{idle_after_seconds,..}=>idle(*idle_after_seconds),
        AgePolicy::Created{reuse_after_seconds,delete_after_seconds,..}=>Ok(age_window_passed(
            created()?,*reuse_after_seconds,*delete_after_seconds,deleting)),
    }
}

/// ASCII slash delimiting a Git branch namespace.
pub const BRANCH_SEPARATOR: u8 = 47;

pub fn idle_due(now: u64, since: Option<u64>, last: u64, seconds: u64) -> (due: bool)
    ensures due <==> (seconds > 0 && since.is_some()
        && since.unwrap() as int + seconds as int * 1_000_000_000 <= now as int
        && last as int + seconds as int * 1_000_000_000 <= now as int),
{
    let window = u128::from(seconds) * 1_000_000_000;
    match since {
        Some(first) => seconds > 0 && u128::from(first) + window <= u128::from(now)
            && u128::from(last) + window <= u128::from(now),
        None => false,
    }
}

/// An age policy must establish an ordered, nonzero window and a namespace for saved branches.
pub fn admits_age_policy(kernel: bool, reuse_seconds: u64, delete_seconds: u64,
    prefix: &[u8]) -> (admitted: bool)
    ensures admitted <==> (kernel && 0 < reuse_seconds < delete_seconds
        && prefix@.len() > 0 && prefix@.last() == BRANCH_SEPARATOR),
{
    kernel && reuse_seconds > 0 && reuse_seconds < delete_seconds
        && !prefix.is_empty() && prefix[prefix.len() - 1] == BRANCH_SEPARATOR
}

/// Compare the physical checkout age with the configured whole-second window.
pub fn age_window_passed(elapsed_nanos: u128, reuse_seconds: u64, delete_seconds: u64,
    deleting: bool) -> (passed: bool)
    ensures passed <==> elapsed_nanos as int > 1_000_000_000 *
        (if deleting { delete_seconds as int } else { reuse_seconds as int }),
{
    let window = if deleting { delete_seconds } else { reuse_seconds };
    elapsed_nanos > u128::from(window) * 1_000_000_000
}

pub fn age_preservation_required(disposable_present: bool, retained_file_present: bool)
    -> (required: bool)
    ensures required == (disposable_present || !retained_file_present),
{
    disposable_present || !retained_file_present
}

pub fn reusable_release(terminal_handoff: bool, expired_source_preserved: bool, generation: u64,
    requested_generation: Option<u64>) -> (release: bool)
    ensures release <==> (terminal_handoff || expired_source_preserved || (requested_generation.is_some()
        && requested_generation.unwrap() == generation)),
{
    terminal_handoff || expired_source_preserved || match requested_generation {
        Some(requested) => requested == generation,
        None => false,
    }
}

/// Keep both the file modification time and the checkout's metadata change time.
pub fn activity_timestamp(ns: u128) -> (out: Result<u64, &'static str>)
    ensures if ns > u64::MAX { out == Err("activity timestamp overflow") }
        else { out == Ok(ns as u64) },
{
    if ns > u64::MAX as u128 { return Err("activity timestamp overflow"); }
    Ok(ns as u64)
}

pub fn checkout_change_nanos(seconds: i64, nanos: i64) -> (out: Result<u64, &'static str>)
    ensures ({
        let raw = seconds as int * 1_000_000_000 + nanos as int;
        if 0 <= raw <= u64::MAX { out == Ok(raw as u64) }
        else { out == Err("invalid checkout change time") }
    }),
{
    let raw = seconds as i128 * 1_000_000_000 + nanos as i128;
    if raw < 0 || raw > u64::MAX as i128 { return Err("invalid checkout change time"); }
    Ok(raw as u64)
}

pub fn update_activity<F: FnOnce() -> Result<u64, String>>(last: u64, directory: bool,
    parent: bool, changed: u64, modified: F) -> (out: Result<u64, String>)
    requires modified.requires(()),
    ensures if directory && parent { out == Ok(last) } else {
        match out {
            Err(e) => modified.ensures((), Err(e)),
            Ok(v) => exists|m: u64| #[trigger] modified.ensures((), Ok(m)) &&
                v >= last && v >= changed && v >= m && (v == last || v == changed || v == m),
        }
    },
{
    if directory && parent { return Ok(last); }
    let m = modified()?;
    let newer = if changed > last { changed } else { last };
    Ok(if m > newer { m } else { newer })
}

/// An observed write covers this entry alone, only after an exact recheck.
fn current_activity<F: FnOnce() -> Result<u64,String>>(last: u64,
    observation: Option<Result<(),String>>, measure: F) -> (out: Result<u64,String>)
    requires observation.is_none() ==> measure.requires(()),
    ensures match observation {
        None => measure.ensures((),out),
        Some(Ok(())) => out == Ok(last),
        Some(Err(e)) => out == Err(e),
    },
{
    match observation {
        Some(check) => { check?; Ok(last) },
        None => measure(),
    }
}

pub fn idle_policy(kernel: bool, seconds: u64, prefix: &[u8]) -> (valid: bool)
    ensures valid == (kernel && seconds > 0 && prefix@.len() > 0 &&
        prefix@.last() == BRANCH_SEPARATOR),
{
    kernel && seconds > 0 && !prefix.is_empty() && prefix[prefix.len()-1] == BRANCH_SEPARATOR
}

pub fn clear_observation<F: FnOnce() -> Result<(), String>>(missing: bool, clear: F)
    -> (out: Result<(), String>)
    requires clear.requires(()),
    ensures if missing { out == Ok(()) } else { clear.ensures((), out) },
{
    if missing { Ok(()) } else { clear() }
}

#[verifier::prophetic]
pub open spec fn inspected_roots<F: Fn(usize) -> Result<Option<bool>, String>>(
    observe: F, end: usize,
) -> bool {
    forall|k: usize| k < end ==> #[trigger] observe.ensures((k,), Ok(Some(false))) ||
        observe.ensures((k,), Ok(Some(true)))
}

/// None is a disposable root. Some(true) is an observed retained file.
/// Reaching the end with no retained file cannot suppress preservation.
pub fn no_age_effect<F: Fn(usize) -> Result<Option<bool>, String>>(pending: bool,
    count: usize, observe: F) -> (out: Result<bool, String>)
    requires forall|i: usize| i < count ==> observe.requires((i,)),
    ensures if pending { out == Ok(false) } else {
        match out {
            Err(e) => exists|i: usize| i < count && #[trigger] inspected_roots(observe, i)
                && observe.ensures((i,), Err(e)),
            Ok(found) => if found {
                inspected_roots(observe, count) &&
                (exists|i: usize| i < count && #[trigger] observe.ensures((i,), Ok(Some(true))))
            } else {
                (forall|i: usize| i < count ==> #[trigger] observe.ensures((i,), Ok(Some(false)))) ||
                (exists|i: usize| i < count && #[trigger] inspected_roots(observe, i) &&
                    observe.ensures((i,), Ok(None)))
            },
        }
    },
{
    if pending { return Ok(false); }
    let mut retained = false;
    let mut i = 0usize;
    while i < count
        invariant
            !pending, i <= count,
            inspected_roots(observe, i),
            forall|k: usize| k < count ==> observe.requires((k,)),
            forall|k: usize| k < i ==> #[trigger] observe.ensures((k,), Ok(Some(false))) ||
                observe.ensures((k,), Ok(Some(true))),
            retained ==> exists|k: usize| k < i && #[trigger] observe.ensures((k,), Ok(Some(true))),
            !retained ==> forall|k: usize| k < i ==> #[trigger] observe.ensures((k,), Ok(Some(false))),
        decreases count - i,
    {
        match observe(i) {
            Err(e) => {
                assert(observe.ensures((i,), Err(e)));
                assert(exists|k: usize| k < count && #[trigger] observe.ensures((k,), Err(e))
                    && inspected_roots(observe, k));
                return Err(e);
            }
            Ok(None) => {
                assert(observe.ensures((i,), Ok(None)));
                return Ok(!age_preservation_required(true, retained));
            }
            Ok(Some(found)) => { retained = retained || found; }
        }
        assert(inspected_roots(observe, (i+1) as usize));
        i += 1;
    }
    Ok(!age_preservation_required(false, retained))
}

pub fn confirm_settled<S, F: FnOnce(S) -> Result<(S, bool), String>, C: FnOnce(S) -> Result<(), String>>(
    candidate: bool, state: S, observe: F, confirm: C,
) -> (out: Result<bool, String>)
    requires observe.requires((state,)), forall|s: S| confirm.requires((s,)),
    ensures if !candidate { out == Ok(false) } else {
        (out.is_err() && observe.ensures((state,), Err(out->Err_0))) ||
        (exists|s: S| #[trigger] observe.ensures((state,), Ok((s, false))) && out == Ok(false)) ||
        (exists|s: S| #[trigger] observe.ensures((state,), Ok((s, true))) &&
            ((out == Ok(true) && confirm.ensures((s,), Ok(()))) ||
             (out.is_err() && confirm.ensures((s,), Err(out->Err_0)))))
    },
{
    if !candidate { return Ok(false); }
    let (next, clean) = observe(state)?;
    if !clean { return Ok(false); }
    confirm(next)?;
    Ok(true)
}

pub fn recheck_idle<F: FnOnce() -> Result<u64, String>>(now: u64, since: Option<u64>,
    seconds: u64, read: F) -> (out: Result<bool, String>)
    requires read.requires(()),
    ensures if seconds == 0 || since.is_none() ||
        since.unwrap() as int + seconds as int * 1_000_000_000 > now as int {
        out == Ok(false)
    } else {
        match out {
            Err(e) => read.ensures((), Err(e)),
            Ok(due) => exists|last: u64| #[trigger] read.ensures((), Ok(last)) &&
                due == (last as int + seconds as int * 1_000_000_000 <= now as int),
        }
    },
{
    if !idle_due(now, since, 0, seconds) { return Ok(false); }
    let last = read()?;
    Ok(idle_due(now, since, last, seconds))
}

pub fn git_activity<F: FnOnce() -> Result<u64, String>, E: FnOnce() -> String>(
    last: u64, name: &str, file: bool, missing: bool, read: F, unknown: E,
) -> (out: Result<u64, String>)
    requires read.requires(()), unknown.requires(()),
    ensures if file { match out {
        Err(e) => read.ensures((), Err(e)),
        Ok(v) => exists|m: u64| #[trigger] read.ensures((), Ok(m)) &&
            v == if m > last { m } else { last },
    }} else if missing && name@ != "HEAD"@ { out == Ok(last) }
        else { out.is_err() && unknown.ensures((), out->Err_0) },
{
    if file {
        let current = read()?;
        Ok(if current > last { current } else { last })
    } else if missing && name != "HEAD" { Ok(last) }
    else { Err(unknown()) }
}

fn ignored_file(declared: &str, name: &str, is_tracked: Option<bool>) -> (valid: bool)
    ensures valid == (declared@ == name@ && is_tracked == Some(false)),
{
    declared == name && is_tracked == Some(false)
}

fn ignored_kind(link:bool, symlink:bool, regular:bool, links:u64) -> (ok:bool)
    ensures ok == (links == 1 && if link { symlink && !regular } else { regular && !symlink }),
{
    links == 1 && if link { symlink && !regular } else { regular && !symlink }
}

fn ignored_inventory(present:bool, listed:bool, visible:bool, staged:bool) -> (ok:bool)
    ensures ok == (present == listed && !visible && !staged),
{
    present == listed && !visible && !staged
}

pub fn index_record<F: FnOnce() -> bool>(stage: &str, mode: &str, insert: F) -> (valid: bool)
    requires insert.requires(()),
    ensures if stage@ == "0"@ && (mode@ == "100644"@ || mode@ == "100755"@ ||
        mode@ == "120000"@) { insert.ensures((), valid) } else { !valid },
{
    stage == "0" && (mode == "100644" || mode == "100755" || mode == "120000") && insert()
}

pub fn store_snapshot<S, F, G>(state: S, unchanged: bool, existing: F, new_tree: G)
    -> (out: Result<String, String>)
    where F: FnOnce(S) -> Result<String, String>, G: FnOnce(S) -> Result<String, String>
    requires existing.requires((state,)), new_tree.requires((state,)),
    ensures if unchanged { existing.ensures((state,), out) } else { new_tree.ensures((state,), out) },
{
    if unchanged { existing(state) } else { new_tree(state) }
}

pub fn blob_output<F: FnOnce() -> String>(code: i32, bytes: Vec<u8>, error: F)
    -> (out: Result<Vec<u8>, String>)
    requires error.requires(()),
    ensures if code == 0 { out == Ok(bytes) } else { out.is_err() && error.ensures((), out->Err_0) },
{
    if code == 0 { Ok(bytes) } else { Err(error()) }
}

pub fn source_metadata<M, E>(read: Result<M, (bool, E)>, staged: bool)
    -> (out: Result<Option<M>, E>)
    ensures out == match read {
        Ok(m) => Ok(Some(m)),
        Err((missing, e)) => if missing && staged { Ok(None) } else { Err(e) },
    },
{
    match read {
        Ok(m) => Ok(Some(m)),
        Err((missing, e)) => if missing && staged { Ok(None) } else { Err(e) },
    }
}

pub fn working_mode(link: bool, file: bool, executable: bool)
    -> (out: Result<&'static str, &'static str>)
    ensures out == if link { Ok("120000") }
        else if !file { Err("non-source object requires original checkout") }
        else if executable { Ok("100755") } else { Ok("100644") },
{
    if link { Ok("120000") }
    else if !file { Err("non-source object requires original checkout") }
    else if executable { Ok("100755") } else { Ok("100644") }
}

pub fn same_open_file(file: bool, dev: u64, ino: u64, opened_dev: u64, opened_ino: u64)
    -> (same: bool)
    ensures same == (file && dev == opened_dev && ino == opened_ino),
{
    file && dev == opened_dev && ino == opened_ino
}

// A file outside the index has no established source identity. In particular,
// an untracked archive must not gain a new route into a recovery commit.
fn unpack_tracked_blob(staged: bool, regular: bool, length: usize, limit: usize) -> (unpack: bool)
    ensures unpack == (staged && regular && length > limit),
{
    staged && regular && length > limit
}

fn unpacked_member(prefix: bool, suffix: bool, files: usize, owner: bool, present: bool)
    -> (valid: bool)
    ensures valid == (prefix && suffix && files == 2 && owner && present),
{
    prefix && suffix && files == 2 && owner && present
}

fn complete_readback<F: FnOnce(bool) -> Result<bool, String>>(
    result: Result<(), String>, finish: F,
) -> (out: Result<(), String>)
    requires finish.requires((result.is_ok(),)),
    ensures match result {
        Err(error) => out == Err::<(), String>(error),
        Ok(()) => match out {
            Ok(()) => finish.ensures((true,), Ok(true)),
            Err(e) => finish.ensures((true,), Err(e)) ||
                (finish.ensures((true,), Ok(false)) && e@ == "working blob workspace not reclaimed"@),
        },
    },
{
    let released = finish(result.is_ok());
    result?;
    if !released? { return Err("working blob workspace not reclaimed".to_string()); }
    Ok(())
}

pub fn working_oid<F: FnOnce() -> String, W: FnOnce() -> Result<String, String>>(
    matched: Option<String>, preserved: bool, changed: F, write: W,
) -> (out: Result<String, String>)
    requires changed.requires(()), write.requires(()),
    ensures match matched {
        Some(oid) => out == Ok(oid),
        None => if preserved { out.is_err() && changed.ensures((), out->Err_0) }
            else { write.ensures((), out) },
    },
{
    if let Some(oid) = matched { return Ok(oid); }
    if preserved { return Err(changed()); }
    write()
}

pub fn verify_snapshot<F: FnOnce() -> Result<bool, String>>(same_index: bool, working: F)
    -> (out: Result<(), String>)
    requires working.requires(()),
    ensures if !same_index { out.is_err() && out->Err_0@ == "original index changed after preservation"@ }
        else { match out {
            Ok(()) => working.ensures((), Ok(true)),
            Err(e) => working.ensures((), Err(e)) || (working.ensures((), Ok(false)) &&
                e@ == "working source changed after preservation"@),
        }},
{
    if !same_index { return Err("original index changed after preservation".to_string()); }
    if !working()? { return Err("working source changed after preservation".to_string()); }
    Ok(())
}

/// The lookup only authorizes compare-and-create for an absent direct ref.
pub fn branch_lookup<F: FnOnce() -> Result<i32, String>, E: FnOnce(i32) -> String>(
    symbolic_exit: i32, lookup: F, error: E,
) -> (out: Result<bool, String>)
    requires lookup.requires(()), forall|n: i32| error.requires((n,)),
    ensures if symbolic_exit != 1 { out.is_err() && out->Err_0@ ==
        "source custody requires a direct retained branch"@ }
        else { match out {
            Ok(create) => lookup.ensures((), Ok(if create { 1i32 } else { 0i32 })),
            Err(e) => lookup.ensures((), Err(e)) || (exists|n: i32| n != 0 && n != 1 &&
                #[trigger] lookup.ensures((), Ok(n)) && error.ensures((n,), e)),
        }},
{
    if symbolic_exit != 1 { return Err("source custody requires a direct retained branch".to_string()); }
    match lookup()? { 1 => Ok(true), 0 => Ok(false), n => Err(error(n)) }
}

pub fn direct_commit<F: FnOnce() -> Result<bool, String>>(code: i32, matches: F)
    -> (out: Result<bool, String>)
    requires matches.requires(()),
    ensures if code == 1 { matches.ensures((), out) } else { out == Ok(false) },
{
    if code == 1 { matches() } else { Ok(false) }
}

pub fn retained_identity(expected: &str, observed: &str) -> (same: bool)
    ensures same == (expected@ == observed@),
{
    expected == observed
}

/// Reflog-only commits need their own direct refs. A symbolic ref is never custody.
pub fn retained_history(symbolic: &str, observed: &str, expected: &str)
    -> (out: Result<(), &'static str>)
    ensures out == if symbolic@ != ""@ { Err("source custody requires a direct retained branch") }
        else if observed@ != expected@ { Err("retained source branch changed") } else { Ok(()) },
{
    if symbolic != "" { return Err("source custody requires a direct retained branch"); }
    if !retained_identity(observed, expected) { return Err("retained source branch changed"); }
    Ok(())
}

/// Prefer HEAD even when both saved trees coincide.
pub enum SourceCommit { Head, Index, Create }

pub fn source_commit(tree: &str, head: &str, index: Option<&str>) -> (choice: SourceCommit)
    ensures
        (choice is Head) == (tree@ == head@),
        (choice is Index) == (tree@ != head@ && index.is_some() && tree@ == index.unwrap()@),
        (choice is Create) == (tree@ != head@ && (index.is_none() || tree@ != index.unwrap()@)),
{
    if tree == head { return SourceCommit::Head; }
    match index {
        Some(saved) if tree == saved => SourceCommit::Index,
        _ => SourceCommit::Create,
    }
}

pub fn created_commit<F: FnOnce() -> Result<String,String>, E: FnOnce() -> String>(
    exit: i32, validate: F, failure: E,
) -> (out: Result<String,String>)
    requires validate.requires(()), failure.requires(()),
    ensures if exit == 0 { validate.ensures((), out) }
        else { out.is_err() && failure.ensures((), out->Err_0) },
{
    if exit != 0 { return Err(failure()); }
    validate()
}

pub fn cache_generation(old: u64) -> (out: Result<u64,&'static str>)
    ensures if old == u64::MAX { out == Err("age cache generation overflow") }
        else { out.is_ok() && out->Ok_0 as int == old as int + 1 },
{
    if old == u64::MAX { return Err("age cache generation overflow"); }
    Ok(old + 1)
}

/// Only a fresh selection can omit a protected root. Never reinterpret a
/// pending publication or an interrupted removal as a new selection.
pub fn needs_cache_recovery(handoff: bool, cleanup: bool, cache: bool, in_progress: bool)
    -> (resume: bool)
    ensures resume == (handoff || cleanup || cache || in_progress),
{
    handoff || cleanup || cache || in_progress
}

/// A completed subset has its own receipt. The ownership obligation stays open.
pub fn cache_subset(cleaned: bool, cache: bool, held: usize) -> (partial: bool)
    ensures partial == (cleaned && cache && held > 0),
{
    cleaned && cache && held > 0
}

/// An existing intent must have a bound, known result. A failed operation
/// can have reached only a prefix. An uncertain effect still needs recovery.
pub fn cache_selection_ready(bound: bool, generation: u64, current: u64, status: &str,
    completed: bool, effects_known: bool) -> (ready: bool)
    ensures ready == (bound && generation <= current && effects_known &&
        (if completed { status@ == "cleaned"@ } else { status@ == "failed"@ })),
{
    bound && generation <= current && effects_known &&
        if completed { status == "cleaned" } else { status == "failed" }
}

/// A stopped pass may have published just the prefix preceding a refusal.
/// Uncertain effects cannot be skipped. A completed pass must cover its intent.
pub fn known_cache_effect(status: &str, error: bool, completed: bool) -> (known: bool)
    ensures known == (status@ == "verified-absent"@ || status@ == "already-absent"@
        || (!completed && status@ == "preserved"@ && error)),
{
    status == "verified-absent" || status == "already-absent"
        || (!completed && status == "preserved" && error)
}

/// A removal guard may create retained metadata in the checkout. Release its
/// caches first. Once there are no roots to dispose, do not request a new guard.
pub fn guarded_retirement<G,P>(source: Result<(),String>, idle: bool, guarded: G, present: P)
    -> (out: Result<Result<(),String>,String>)
    where G: FnOnce() -> Result<bool,String>, P: FnOnce() -> Result<bool,String>,
    requires guarded.requires(()), present.requires(()),
    ensures if source.is_err() || !idle { out == Ok(source) } else {
        match out {
            Err(e) => guarded.ensures((),Err(e)) ||
                (guarded.ensures((),Ok(true)) && present.ensures((),Err(e))),
            Ok(Ok(_)) => guarded.ensures((),Ok(false)) ||
                (guarded.ensures((),Ok(true)) && present.ensures((),Ok(false))),
            Ok(Err(e)) => guarded.ensures((),Ok(true)) && present.ensures((),Ok(true))
                && e@ == "release guarded outputs before retiring the checkout"@,
        }
    },
{
    if source.is_err() || !idle { return Ok(source); }
    if guarded()? && present()? {
        return Ok(Err("release guarded outputs before retiring the checkout".to_string()));
    }
    Ok(Ok(()))
}

/// Deletion failure defers only retirement. A failed source check must never
/// authorize deletion, and a failed intent publication must never run cleanup.
pub enum AgeAction { Reuse, Defer(String), Retire }

pub fn age_action<F: FnOnce() -> Result<Result<(),String>,String>>(expired: bool, in_place:bool, verify: F)
    -> (out: Result<AgeAction,String>)
    requires verify.requires(()),
    ensures match out {
        Err(e) => expired && !in_place && verify.ensures((), Err(e)),
        Ok(AgeAction::Reuse) => !expired,
        Ok(AgeAction::Retire) => expired && !in_place && verify.ensures((), Ok(Ok(()))),
        Ok(AgeAction::Defer(e)) => expired && if in_place {
            e@ == "registered ignored files require their original checkout"@
        } else { verify.ensures((), Ok(Err(e))) },
    },
{
    if !expired { return Ok(AgeAction::Reuse); }
    if in_place {
        return Ok(AgeAction::Defer("registered ignored files require their original checkout".to_string()));
    }
    let checked = verify()?;
    assert(verify.ensures((), Ok(checked)));
    match checked {
        Ok(_unit) => {
            assert(_unit == ());
            assert(checked == Ok::<(),String>(()));
            assert(verify.ensures((), Ok(Ok(()))));
            return Ok(AgeAction::Retire);
        },
        Err(e) => return Ok(AgeAction::Defer(e)),
    }
}

fn retirement_lineage(direct: Option<bool>, handoff: bool, retired: bool, current: bool,
    previous: bool) -> (accepted: bool)
    ensures accepted == match direct {
        Some(matches) => matches && !handoff,
        None => handoff && retired && current && previous,
    },
{
    match direct {
        Some(matches) => matches && !handoff,
        None => handoff && retired && current && previous,
    }
}

pub fn retirement_identity(schema: Option<&str>, binding: bool, head: &str, receipt: &str,
    terminal: Option<(&str,&str)>) -> (valid: bool)
    ensures valid == (schema.is_some() && schema.unwrap()@ == "chrono-worktree-age-retirement/v1"@
        && binding && terminal.is_some() && terminal.unwrap().0@ == head@
        && terminal.unwrap().1@ == receipt@),
{
    match (schema, terminal) {
        (Some(kind), Some((saved, path))) => kind == "chrono-worktree-age-retirement/v1"
            && binding && saved == head && path == receipt,
        _ => false,
    }
}

pub fn age_lock_matches(lock: Option<&str>, token: &str, allow_free: bool) -> (matches: bool)
    ensures matches == match lock { None => allow_free, Some(owner) => owner@ == token@ },
{
    match lock { None => allow_free, Some(owner) => owner == token }
}

pub fn retirement_check<S, A, C>(state: S, present: Result<bool,String>, age: A, verify: C)
    -> (out: Result<(),String>)
    where A: FnOnce() -> Result<bool,String>, C: FnOnce(S) -> Result<(),String>,
    requires age.requires(()), verify.requires((state,)),
    ensures match present {
        Err(e) => out == Err(e),
        Ok(exists) => if !exists { out == Ok(()) }
            else { (out.is_err() && (age.ensures((), Err(out->Err_0)) ||
                (age.ensures((), Ok(false)) && out->Err_0@ ==
                    "checkout no longer has verified deletion age"@))) ||
                (age.ensures((), Ok(true)) && verify.ensures((state,), out)) },
    },
{
    if !present? { return Ok(()); }
    if !age()? { return Err("checkout no longer has verified deletion age".to_string()); }
    verify(state)
}

pub fn preserve_or_settle<S,T,N,P>(state: S, clean: Result<bool,String>, settle: N, preserve: P)
    -> (out: Result<Option<T>, String>)
    where N: FnOnce(S) -> Result<(),String>, P: FnOnce(S) -> Result<T,String>,
    requires settle.requires((state,)), preserve.requires((state,)),
    ensures match clean {
        Err(e) => out == Err(e),
        Ok(done) => if done {
            match out {
                Ok(value) => value.is_none() && settle.ensures((state,),Ok(())),
                Err(e) => settle.ensures((state,),Err(e)),
            }
        } else {
            match out {
                Ok(value) => value.is_some() && preserve.ensures((state,),Ok(value.unwrap())),
                Err(e) => preserve.ensures((state,),Err(e)),
            }
        },
    },
{
    if clean? {
        settle(state)?;
        return Ok(None);
    }
    Ok(Some(preserve(state)?))
}

pub fn require_reuse_age(eligible: Result<bool,String>) -> (out: Result<(),String>)
    ensures match eligible {
        Err(e) => out == Err(e),
        Ok(ready) => if ready { out == Ok(()) }
            else { out.is_err() && out->Err_0@ == "checkout has not passed its reuse age"@ },
    },
{
    if !eligible? { return Err("checkout has not passed its reuse age".to_string()); }
    Ok(())
}
}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use std::time::{SystemTime, UNIX_EPOCH};

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1af13896f940779fa6921d101ee07925aaad71733eb8a3c2c94da21a0a906bf1 Convert the native SystemTime duration through activity_timestamp with checked narrowing.
fn nanos(time: SystemTime) -> Result<u64, String> {
    activity_timestamp(
        time.duration_since(UNIX_EPOCH)
            .map_err(|e| e.to_string())?
            .as_nanos(),
    )
    .map_err(String::from)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 8b5308ba17bf135b0993f801a03e048071a7cdcebebebef50aba621b33b61dc4 Enter activity with no suppressed disposal parents.
pub fn last_write(root: &Path) -> Result<u64, String> {
    activity(root, &BTreeSet::new())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a237c0f10fdd9b67f82275b314a4b06357198d3fd3aba306b57fef26a266517b Enter activity_after_writes without any guard observations.
pub fn activity(root: &Path, disposal_parents: &BTreeSet<PathBuf>) -> Result<u64, String> {
    activity_after_writes(root, disposal_parents, None)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3c244f1d3d07cfa0a3d5f01b7c88c1fa35fb85d801d6e22a38942d0c298744ec Supply lstat and read_dir observations to current_activity and update_activity in scan_tree, requiring a match for each write before returning.
pub fn activity_after_writes(
    root: &Path,
    disposal_parents: &BTreeSet<PathBuf>,
    writes: Option<&crate::removal::GuardWrites>,
) -> Result<u64, String> {
    use super::producer::rolling::scan_tree;
    use super::retirement::{Entries, walk_directory};
    use crate::artifact_disposal::Batches;
    use std::os::unix::fs::MetadataExt;
    let writes = writes.map(|w| w.0.borrow());
    let (last, matched) = scan_tree(
        Batches(vec![vec![root.to_owned()]]),
        (0u64, BTreeSet::new()),
        |(last, mut matched), path| {
            let m =
                fs::symlink_metadata(&path).map_err(|err| format!("{}: {err}", path.display()))?;
            let changed = checkout_change_nanos(m.ctime(), m.ctime_nsec())?;
            let recorded = writes.as_ref().and_then(|entries| entries.get(&path));
            let last = current_activity(
                last,
                recorded.map(|entry| {
                    matched.insert(path.clone());
                    entry.verify(&m)
                }),
                || {
                    update_activity(
                        last,
                        m.is_dir(),
                        m.is_dir() && disposal_parents.contains(&path),
                        changed,
                        || nanos(m.modified().map_err(|e| e.to_string())?),
                    )
                },
            )?;
            // Excluding a removed output's parent timestamp must not hide its remaining children.
            let children = if m.is_dir() {
                let entries = fs::read_dir(&path).map_err(|e| e.to_string())?;
                Some(walk_directory(
                    Entries(entries),
                    Vec::new(),
                    |mut paths, entry| {
                        paths.push(entry.map_err(|e| e.to_string())?.path());
                        Ok(paths)
                    },
                )?)
            } else {
                None
            };
            Ok::<_, String>(Some(((last, matched), children)))
        },
    )?
    .ok_or_else(|| "activity scan interrupted".to_string())?;
    crate::verified_lifecycle::require_match(
        matched.len() == writes.as_ref().map_or(0, |entries| entries.len()),
        "removal metadata disappeared; preserve checkout".to_string(),
    )?;
    Ok(last)
}

#[cfg(not(verus_keep_ghost))]
impl AgePolicy {
    // verus-boundary 9d1de7ef4bc2ac5f3d09ccd939728757bab175b9e7cee14ccd8a9573011a06a0 Decode the native AgePolicy, apply idle_policy or admits_age_policy and validate the registered relative path.
    pub fn validate(&self, kernel: bool) -> Result<(), String> {
        let prefix = self.prefix();
        let valid = match self {
            Self::Idle {
                idle_after_seconds, ..
            } => idle_policy(kernel, *idle_after_seconds, prefix.as_bytes()),
            Self::Created {
                reuse_after_seconds,
                delete_after_seconds,
                ..
            } => admits_age_policy(
                kernel,
                *reuse_after_seconds,
                *delete_after_seconds,
                prefix.as_bytes(),
            ),
        };
        if !valid {
            return Err(
                "age policy requires kernel ownership, positive idle or 0 < reuse < delete and a branch prefix"
                    .into(),
            );
        }
        relative_path(prefix.trim_end_matches('/'))
    }
}
#[cfg(not(verus_keep_ghost))]
pub struct AgeRows<I>(pub I);
#[cfg(not(verus_keep_ghost))]
impl<T, I: Iterator<Item = T>> super::retirement::DirectoryRows<T> for AgeRows<I> {
    // verus-boundary 1d882615c480c5db5f28ea7ae1ed633e303f74f9e173257d1f53d2ec01887946 Pull one ordered row from a native Git or map iterator for walk_directory.
    fn next_row(&mut self) -> Option<T> {
        self.0.next()
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9d9756763c803885f3878d5b7b67d05a817a75854b1a94024d612c2a4966cd54 Use walk_directory and index_record with parsed Git fields, full_oid and actual duplicate detection.
pub fn read_index(raw: &[u8]) -> Result<facts::Tree, String> {
    super::retirement::walk_directory(
        AgeRows(facts::records(raw)?.split_terminator('\0')),
        facts::Tree::new(),
        |mut tree, row| {
            let ([mode, oid, stage], name) = facts::fields(row, "index")?;
            facts::full_oid(oid)?;
            let accepted = index_record(stage, mode, || {
                tree.insert(
                    name.into(),
                    facts::Entry {
                        mode: mode.into(),
                        kind: "blob".into(),
                        oid: oid.into(),
                    },
                )
                .is_none()
            });
            facts::unique_entry(
                accepted,
                "unresolved or unsupported index; preserve original checkout",
            )?;
            Ok(tree)
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary de0d4724c86425cae169b640f7d03dd7f4944b508d3d686a03a956c8ef89a817 Compare native trees and use store_snapshot and walk_directory for object reuse or writing.
fn store_tree(
    r: &mut Runner,
    root: &Path,
    files: &facts::Tree,
    head: &str,
) -> Result<String, String> {
    let unchanged = r.tree(root, head)?.as_ref() == files;
    store_snapshot(
        r,
        unchanged,
        |r| r.oid(root, &format!("{head}^{{tree}}")),
        |r| {
            let tree = super::retirement::walk_directory(
                AgeRows(files.iter()),
                crate::host_cleanup::Directory::default(),
                |mut tree, (name, entry)| {
                    tree.insert(name, &entry.mode, &entry.oid)?;
                    Ok(tree)
                },
            )?;
            tree.store(r, root)
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9a8842b833ca30d7b5ebaff1e2f01c37eddb23a37e207ce69f11fba6a0fcfe00 Bind the leased input workspace, Git basename and native file observations to unpacked_member, same_open_file, equal_bytes and complete_readback.
fn unpack_blob(
    coordinator: &Path,
    common: &Path,
    oid: &str,
    bytes: &[u8],
    git: impl FnOnce(&Path, &[&str]) -> Result<Vec<u8>, String>,
) -> Result<(), String> {
    use crate::verified_lifecycle::require_match;
    use std::io::Read;
    use std::os::unix::fs::{MetadataExt, OpenOptionsExt};

    let common = common.to_str().ok_or("Git common directory is not UTF-8")?;
    require_match(
        facts::matches_blob(oid, bytes.len() as u64, bytes)?,
        "working blob identity differs".to_string(),
    )?;
    let stage = crate::check_inputs::local_pair::InputWorkspace::allocate(coordinator)?;
    let result = (|| {
        let root = stage.path();
        let identity = directory_id(root)?;
        // Git's normal repository discovery can chdir to the checkout root.
        // Bind the verified object store and keep the new file inside the lease.
        let output = git(
            root,
            &[
                &format!("--git-dir={common}"),
                "--work-tree=.",
                "unpack-file",
                oid,
            ],
        )?;
        require_match(
            directory_id(root)? == identity,
            "working blob workspace changed".to_string(),
        )?;
        let name = std::str::from_utf8(&output)
            .ok()
            .and_then(|s| s.strip_suffix('\n'))
            .ok_or("invalid Git unpack-file output")?;
        let suffix = name.strip_prefix(".merge_file_");
        let members = super::retirement::names(root)?;
        require_match(
            unpacked_member(
                suffix.is_some(),
                suffix
                    .is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_alphanumeric())),
                members.len(),
                members.contains("owner"),
                members.contains(name),
            ),
            "invalid Git unpack-file member".to_string(),
        )?;
        let path = no_symlink_parents(root, name)?;
        let before = fs::symlink_metadata(&path).map_err(|e| e.to_string())?;
        let file = fs::OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
            .open(&path)
            .map_err(|e| e.to_string())?;
        let opened = file.metadata().map_err(|e| e.to_string())?;
        require_match(
            same_open_file(
                opened.is_file(),
                before.dev(),
                before.ino(),
                opened.dev(),
                opened.ino(),
            ) && opened.nlink() == 1
                && opened.len() == bytes.len() as u64,
            "working blob file changed".to_string(),
        )?;
        let mut block = [0; 65536];
        let (mut file, block) = super::retirement::walk_directory(
            AgeRows(bytes.chunks(block.len())),
            (file, &mut block),
            |(mut file, block), chunk| {
                let buf = &mut block[..chunk.len()];
                file.read_exact(buf).map_err(|e| e.to_string())?;
                require_match(
                    facts::equal_bytes(buf, chunk),
                    "working blob readback differs".to_string(),
                )?;
                Ok((file, block))
            },
        )?;
        require_match(
            file.read(&mut block[..1]).map_err(|e| e.to_string())? == 0,
            "working blob readback differs".to_string(),
        )?;
        let after = fs::symlink_metadata(&path).map_err(|e| e.to_string())?;
        require_match(
            same_open_file(
                after.is_file(),
                opened.dev(),
                opened.ino(),
                after.dev(),
                after.ino(),
            ) && after.len() == opened.len()
                && after.nlink() == 1,
            "working blob file changed".to_string(),
        )
    })();
    complete_readback(result, |success| stage.finish(success))
}

/// Keep exact leaves separate from one another and from registered outputs.
#[cfg(not(verus_keep_ghost))]
// verus-boundary b0b0bb72d178118995c5a92199f6e0ffe906de21fc244b9bf1891dbc35ce9495 Apply replay_entries, output_overlap and require_match to native literal path components and registered outputs.
pub(crate) fn validate_ignored(
    entries: &[crate::IgnoredPath],
    outputs: &[&str],
) -> Result<(), String> {
    use crate::verified_lifecycle::{replay_entries, require_match};
    replay_entries((), entries.len(), |(), i| {
        let name = entries[i].path.as_str();
        relative_path(name)?;
        let overlaps = |other: &str| {
            super::producer::output_overlap(
                Path::new(name).starts_with(other),
                Path::new(other).starts_with(name),
            )
        };
        require_match(
            name.split('/')
                .all(|part| !part.is_empty() && part != "." && !part.eq_ignore_ascii_case(".git"))
                && !entries[..i].iter().any(|item| overlaps(&item.path))
                && !outputs.iter().any(|other| overlaps(other)),
            format!("invalid or overlapping preserve_ignored_in_place path: {name:?}"),
        )
    })
}

/// lstat each leaf, including missing optional files. Never open the file or
/// resolve the link. Link text is local data so only its digest enters a receipt.
#[cfg(not(verus_keep_ghost))]
// verus-boundary bc2a32d9e559b5550842f7fd96b98112d7a5bdf9b5074e19e7668220e6494948 Feed no-follow metadata to source_metadata and ignored_kind. Accumulate the raw identity and readlink digest with replay_entries.
fn observe_ignored(root: &Path, entries: &[crate::IgnoredPath]) -> Result<Value, String> {
    use crate::verified_lifecycle::{replay_entries, require_match};
    use std::os::unix::{ffi::OsStrExt, fs::MetadataExt};
    replay_entries(Value::Null, entries.len(), |mut out, i| {
        let entry = &entries[i];
        let name = entry.path.as_str();
        if let Some((parent, _)) = name.rsplit_once('/') {
            no_symlink_parents(root, parent)?;
        }
        let path = root.join(name);
        let read = fs::symlink_metadata(&path)
            .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string()));
        let Some(meta) = source_metadata(read, true)? else {
            return Ok(out);
        };
        require_match(
            ignored_kind(
                entry.kind == crate::IgnoredKind::Symlink,
                meta.is_symlink(),
                meta.is_file(),
                meta.nlink(),
            ),
            format!("ignored path type or link count changed: {name:?}"),
        )?;
        out[name] = value!({"kind":entry.kind, "dev":meta.dev(), "ino":meta.ino(),
            "mode":meta.mode(), "bytes":meta.len(), "ctime":[meta.ctime(),meta.ctime_nsec()],
            "mtime":[meta.mtime(),meta.mtime_nsec()]});
        if meta.is_symlink() {
            let link = fs::read_link(&path).map_err(|e| e.to_string())?;
            out[name]["link_sha256"] = value!(sha256(link.as_os_str().as_bytes()));
        }
        Ok(out)
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ef920cd19e88b80154b60be7a51d9f9a10715ea6af1b3552933516c3b4ad27b4 Reobserve preserved paths at effect boundaries. Supply receipt equality and physical ancestor identities to require_match and walk_directory.
pub fn verify_ignored(
    root: &Path,
    entries: &[crate::IgnoredPath],
    expected: &Value,
    outputs: &[PathBuf],
) -> Result<(), String> {
    use super::retirement::walk_directory;
    use crate::verified_lifecycle::require_match;
    require_match(
        observe_ignored(root, entries)? == *expected,
        "ignored paths changed after preservation".to_string(),
    )?;
    // Literal names can alias one another on case-insensitive volumes.
    let identities = walk_directory(AgeRows(outputs.iter()), BTreeSet::new(), |mut set, path| {
        if !super::retirement::absent(path)? {
            set.insert(artifact_disposal::identity(path)?);
        }
        Ok(set)
    })?;
    if identities.is_empty() {
        return Ok(());
    }
    let retained = entries
        .iter()
        .filter(|entry| expected.get(&entry.path).is_some());
    walk_directory(AgeRows(retained), (), |(), entry| {
        let parents = Path::new(&entry.path).ancestors().skip(1);
        walk_directory(AgeRows(parents), (), |(), parent| {
            require_match(
                !identities.contains(&artifact_disposal::identity(&root.join(parent))?),
                "disposal directory aliases a preserved parent".to_string(),
            )
        })
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 8dda8b33d31cd32d26603df92c0b1c48647f504c229b9d269610f7ac6db3eb04 Route Git requests for snapshot, checking command status with blob_output.
fn working_tree(
    r: &mut Runner,
    root: &Path,
    config: &Value,
    staged: &facts::Tree,
    expected: Option<&facts::Tree>,
    store: Option<(&Path, &Path)>,
    in_place: Option<(&[crate::IgnoredPath], &mut Value)>,
) -> Result<facts::Tree, String> {
    let readback = store.map(|(owner, common)| (owner, common, r.config.output_limit_bytes));
    snapshot(
        root,
        config,
        staged,
        expected,
        readback,
        in_place,
        |cwd, args, input| {
            if let Some(bytes) = input {
                let output = r.input(cwd, args, bytes)?;
                blob_output(output.exit_code, output.stdout_bytes, || {
                    format!("working blob write failed: {}", output.stderr)
                })
            } else {
                r.literal_inventory(cwd, args)
            }
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 77ea200cde8a382188bb3701ad3df8022cf85c65f4bba2d5b4b9eea14ee8a556 Bind walk_directory, ignored_inventory, loaded_index and ignored_file to complete Git inventories, committed declarations and physical files.
fn snapshot_paths(
    root: &Path,
    config: &Value,
    staged: &facts::Tree,
    entries: &[crate::IgnoredPath],
    mut inventory: impl FnMut(&[&str]) -> Result<Vec<u8>, String>,
) -> Result<(BTreeSet<String>, Value), String> {
    let artifacts = facts::artifact_directories(config)?;
    let exclusions = facts::artifact_exclusions(&artifacts);
    let mut args = vec!["ls-files", "--others", "-z", "--", "."];
    args.extend(exclusions.iter().map(String::as_str));
    let all = start::paths(inventory(&args)?)?;
    args.insert(2, "--exclude-standard");
    let paths = start::paths(inventory(&args)?)?;
    if !paths.is_subset(&all) {
        return Err("unregistered ignored files require their original checkout".into());
    }
    validate_ignored(entries, &artifacts)?;
    let observed = observe_ignored(root, entries)?;
    crate::verified_lifecycle::replay_entries((), entries.len(), |(), i| {
        let name = &entries[i].path;
        crate::verified_lifecycle::require_match(
            ignored_inventory(
                observed.get(name).is_some(),
                all.contains(name),
                paths.contains(name),
                staged.contains_key(name),
            ),
            format!("preserved path is not an exact ignored entry: {name:?}"),
        )
    })?;
    // Git pathspecs for individual files would also hide a replacement directory.
    // Retirement repeats this check with only the disposable declarations.
    super::retirement::walk_directory(AgeRows(all.difference(&paths)), (), |(), name| {
        if observed.get(name).is_some() {
            return Ok(());
        }
        let declared = super::producer::loaded_index(artifacts.len(), |i| {
            ignored_file(
                artifacts[i],
                name,
                config["artifacts"][i]["tracked"].as_bool(),
            )
        });
        if declared.is_none()
            || !fs::symlink_metadata(no_symlink_parents(root, name)?)
                .map_err(|e| e.to_string())?
                .is_file()
        {
            return Err("unregistered ignored files require their original checkout".into());
        }
        Ok(())
    })?;
    Ok((paths, observed))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0f732d823e153b0242d949221cd58e3c57456d0e013bb4c911f4a01c0ab6c89a Apply snapshot_paths, walk_directory and source checks to complete Git inventories and physical files.
pub fn snapshot(
    root: &Path,
    config: &Value,
    staged: &facts::Tree,
    expected: Option<&facts::Tree>,
    readback: Option<(&Path, &Path, usize)>,
    in_place: Option<(&[crate::IgnoredPath], &mut Value)>,
    mut git: impl FnMut(&Path, &[&str], Option<&[u8]>) -> Result<Vec<u8>, String>,
) -> Result<facts::Tree, String> {
    use std::io::Read;
    use std::os::unix::{
        ffi::OsStrExt,
        fs::{MetadataExt, OpenOptionsExt},
    };
    let entries = in_place.as_ref().map_or(&[][..], |(entries, _)| *entries);
    let (mut paths, observed) =
        snapshot_paths(root, config, staged, entries, |args| git(root, args, None))?;
    paths.extend(staged.keys().cloned());
    let (tree, _) = super::retirement::walk_directory(
        AgeRows(paths.into_iter()),
        (facts::Tree::new(), &mut git),
        |(mut tree, git), name| {
            if let Some((parent, _)) = name.rsplit_once('/') {
                no_symlink_parents(root, parent)?;
            }
            let path = root.join(&name);
            let read = fs::symlink_metadata(&path)
                .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string()));
            let staged_missing = read.is_err() && staged.contains_key(&name);
            let Some(metadata) = source_metadata(read, staged_missing)? else {
                return Ok((tree, git));
            };
            let mode = working_mode(
                metadata.is_symlink(),
                metadata.is_file(),
                metadata.mode() & 0o100 != 0,
            )?;
            let existing = expected.unwrap_or(staged).get(&name);
            let matched = match existing {
                Some(entry) if facts::matches(root, &name, entry)? => Some(entry),
                _ => None,
            };
            let oid = working_oid(
                matched.map(|entry| entry.oid.clone()),
                expected.is_some(),
                || format!("working file changed after preservation at {name:?}"),
                || {
                    let mut bytes = Vec::new();
                    if metadata.is_symlink() {
                        bytes = fs::read_link(&path)
                            .map_err(|e| e.to_string())?
                            .as_os_str()
                            .as_bytes()
                            .to_vec();
                    } else {
                        let mut file = fs::OpenOptions::new()
                            .read(true)
                            .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
                            .open(&path)
                            .map_err(|e| e.to_string())?;
                        let opened = file.metadata().map_err(|e| e.to_string())?;
                        if !same_open_file(
                            opened.is_file(),
                            metadata.dev(),
                            metadata.ino(),
                            opened.dev(),
                            opened.ino(),
                        ) {
                            return Err("working file replaced during preservation".into());
                        }
                        file.read_to_end(&mut bytes).map_err(|e| e.to_string())?;
                    }
                    let output = git(
                        root,
                        &["hash-object", "-w", "--no-filters", "--stdin"],
                        Some(&bytes),
                    )?;
                    let oid = String::from_utf8(output)
                        .map_err(|e| e.to_string())?
                        .trim()
                        .to_owned();
                    facts::full_oid(&oid)?;
                    if let Some((owner, common, _)) = readback.filter(|(_, _, limit)| {
                        unpack_tracked_blob(
                            staged
                                .get(&name)
                                .is_some_and(|entry| facts::regular_blob(&entry.kind, &entry.mode)),
                            metadata.is_file(),
                            bytes.len(),
                            *limit,
                        )
                    }) {
                        unpack_blob(owner, common, &oid, &bytes, |cwd, args| {
                            git(cwd, args, None)
                        })?;
                    } else if !facts::equal_bytes(
                        &git(root, &["cat-file", "blob", &oid], None)?,
                        &bytes,
                    ) {
                        return Err("working blob readback differs".into());
                    }
                    Ok(oid)
                },
            )?;
            tree.insert(
                name,
                facts::Entry {
                    kind: "blob".into(),
                    mode: mode.into(),
                    oid,
                },
            );
            Ok((tree, git))
        },
    )?;
    if let Some((_, receipt)) = in_place {
        *receipt = observed;
    }
    Ok(tree)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3f9f3a3cdbab6390218dfdb1afe439c9d867dd0c4a4ee36fde0f520944330df8 Use verify_snapshot to require the retained index before reading the working source and comparing its native tree.
fn verify_source(
    r: &mut Runner,
    target: &Path,
    config: &Value,
    saved: &Value,
    entries: &[crate::IgnoredPath],
) -> Result<(), String> {
    let index = read_index(&r.git(target, &["ls-files", "--stage", "-z"])?)?;
    let read = |r: &mut Runner, field: &str| {
        let id = saved[field].as_str().ok_or("missing recovery commit")?;
        facts::full_oid(id)?;
        facts::parse_tree(&r.git(target, &["ls-tree", "-r", "-z", id])?)
    };
    verify_snapshot(index == read(r, "index_commit")?, || {
        let source = read(r, "head")?;
        let mut observed = Value::Null;
        let current = working_tree(
            r,
            target,
            config,
            &index,
            Some(&source),
            None,
            Some((entries, &mut observed)),
        )?;
        Ok(current == source && observed == saved["preserved_ignored"])
    })
}

/// Some(false) means absent, Some(true) means an exact member is enrolled.
/// None supplies no evidence of custody and never authorizes removal.
#[cfg(not(verus_keep_ghost))]
// verus-boundary eb2675190abc9f26689323d7af47ff75a71e76c13febab6fa40dea22e314385c Supply no_age_effect with symlink-safe physical observations and an exact enrolled-path answer from the custodian.
fn cache_root_observation(
    root: &Path,
    name: &str,
    inventory: &crate::retention::Inventory,
    probe: bool,
) -> Result<Option<bool>, String> {
    let path = no_symlink_parents(root, name.trim_end_matches('/'))?;
    match fs::symlink_metadata(&path) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(Some(false)),
        Err(e) => return Err(e.to_string()),
        Ok(meta) if !meta.is_dir() || !probe => return Ok(None),
        Ok(_) => (),
    }
    let first = fs::read_dir(&path)
        .map_err(|e| e.to_string())?
        .next()
        .transpose()
        .map_err(|e| e.to_string())?;
    let Some(member) = first else { return Ok(None) };
    if !member.file_type().map_err(|e| e.to_string())?.is_file() {
        return Ok(None);
    }
    let Some(file) = member.file_name().to_str().map(str::to_owned) else {
        return Ok(None);
    };
    Ok(inventory
        .enrolled(&format!("{name}{file}"))?
        .then_some(true))
}

/// A new selection cannot stand in for recovery. Observe each selected root
/// once so a held root cannot hide independent work in either order.
#[cfg(not(verus_keep_ghost))]
// verus-boundary d539598a07e0456683536d4561aa3a8657060fd4c7f612746f957908905fa2bb Collect native inventory replies once with replay_entries and project no_age_effect and action_indices onto the declared paths.
pub fn idle_cache_plan(
    root: &Path,
    names: &[String],
    recovering: bool,
) -> Result<(Vec<String>, bool), String> {
    if recovering || names.is_empty() {
        return Ok((Vec::new(), false));
    }
    let Some(inventory) = crate::retention::Inventory::adopted(root)? else {
        return Ok((Vec::new(), false));
    };
    let facts = crate::verified_lifecycle::replay_entries(
        Vec::with_capacity(names.len()),
        names.len(),
        |mut facts, i| {
            facts.push(cache_root_observation(root, &names[i], &inventory, true)?);
            Ok::<_, String>(facts)
        },
    )?;
    let defer = no_age_effect(recovering, facts.len(), |i| Ok(facts[i]))?;
    let held = super::inventory::action_indices(facts.len(), |i| facts[i] == Some(true));
    Ok((held.into_iter().map(|i| names[i].clone()).collect(), defer))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2b9d2c74d34a1a6409bc6d252d6a82d3cbe1ba038720bacfd51565f0854a7672 Project action_indices in declaration order, comparing exact names against the observed holds.
pub fn cache_targets(names: &[String], held: &[String]) -> Vec<String> {
    super::inventory::action_indices(names.len(), |i| !held.contains(&names[i]))
        .into_iter()
        .map(|i| names[i].clone())
        .collect()
}

/// A single enrolled original prevents removal of its containing directory.
/// A miss proves nothing. Let the ordinary guarded path decide in that case.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 53732411edc744b81390305bf8ca86378292718b8972415354a2e9a7e4d8ab61 Supply no_age_effect with physical root observations, the previous preserved effect and one exact inventory fact per remaining root.
pub fn held_cache_roots(root: &Path, names: &[String], effects: &[Value]) -> Result<bool, String> {
    if effects.len() != names.len()
        || !crate::verified_lifecycle::all_recovery_rows(names.len(), |i| {
            effects[i]["path"] == names[i]
                && known_cache_effect(
                    effects[i]["status"].as_str().unwrap_or(""),
                    effects[i]["error"].is_string(),
                    false,
                )
        })
    {
        return Ok(false);
    }
    let Some(inventory) = crate::retention::Inventory::adopted(root)? else {
        return Ok(false);
    };
    no_age_effect(false, names.len(), |i| {
        cache_root_observation(
            root,
            &names[i],
            &inventory,
            effects[i]["status"] == "preserved",
        )
    })
}

#[cfg(not(verus_keep_ghost))]
impl LifecycleOriginals<'_> {
    /// The enrollment keeps both originals through rotation. Transfer the
    /// verified identities without making a new reader of expired outputs.
    // verus-boundary 0000000000000000000000000000000000000000000000000000000000000000 Check the enrolled path with require_match, read the original through lifecycle_bytes and serialize its provenance after verification.
    pub fn age_retry(
        &self,
        report: &mut Value,
        intent: &Receipt,
        prior_path: &str,
        prior: &Receipt,
    ) -> Result<Vec<u8>, String> {
        crate::verified_lifecycle::require_match(
            prior.path == prior_path,
            "original lifecycle result path changed".to_string(),
        )?;
        let bytes = self.receipt(prior)?;
        report["age_retirement_handoff"] = value!({"intent":intent,"prior":prior});
        Ok(bytes)
    }
}

#[cfg(not(verus_keep_ghost))]
impl Entry {
    // verus-boundary 0000000000000000000000000000000000000000000000000000000000000000 Supply retirement_lineage with the actual report and its adjacent enrolled attempts. Rotation still reads the original terminal bytes under the enrollment.
    pub fn terminal_source_matches(&self, report: &Value, receipt: &Receipt) -> bool {
        let direct = report
            .get("terminal_receipt")
            .map(|r| *r == value!(receipt));
        let handoff = report.get("age_retirement_handoff");
        let mut attempts = self.attempts.iter().rev();
        let current = attempts.next();
        let previous = attempts.next();
        retirement_lineage(
            direct,
            handoff.is_some(),
            self.enrollment["age_retirement"] == value!(receipt),
            current.is_some_and(|a| report["report_path"] == a.path),
            previous.is_some_and(|a| {
                a.receipt.as_ref().is_some_and(|prior| {
                    prior.path == a.path
                        && handoff == Some(&value!({"intent":receipt,"prior":prior}))
                })
            }),
        )
    }

    // verus-boundary 7e6014c067a9f42e380e5fe809e44255d4defacaa31b849582dfdacde8427a74 Project the terminal handoff and current lease into prompt_artifacts.
    pub(super) fn bound_artifacts(&self, exclusive: bool) -> bool {
        self.terminal.as_ref().is_some_and(|t| {
            crate::verified_lifecycle::prompt_artifacts(
                &self.status,
                t.artifacts_only,
                t.dispose_evidence,
                t.established.is_some() && t.artifact_generations.is_some(),
                exclusive,
            )
        })
    }

    // verus-boundary c08b5f64db1def73b623a9c9c465d496845f9190111eb9282824f325a59bdfb0 Use original_idle_lock only for retirement. A bound terminal needs the complete failed original before checking its actual Git lock.
    pub fn check_idle_attachment(
        &self,
        head: &str,
        coordinator: &Path,
        config: &str,
        mut check: impl FnMut(Option<&str>) -> Result<(), String>,
        read: impl FnOnce(&Receipt) -> Result<Vec<u8>, String>,
    ) -> Result<bool, String> {
        if self.enrollment["age_retirement"].is_null() && self.bound_artifacts(true) {
            return self.retry_terminal_attachment(head, coordinator, config, true, check, read);
        }
        let lock = self
            .attempts
            .last()
            .filter(|_| !self.enrollment["age_retirement"].is_null())
            .and_then(|a| {
                let raw = fs::read(self.attachment.metadata.join("locked")).ok()?;
                crate::verified_lifecycle::original_idle_lock(&raw, a.token.as_bytes())
                    .then_some(a.token.as_str())
            });
        check(lock)?;
        Ok(false)
    }

    // verus-boundary c31258883c21ba53b747722f1b6fbc9a992632ec4a8238d4b2cffdb99e9bc16b Bind the current attempts, transfer state and progress to needs_cache_recovery.
    pub(super) fn pending_recovery(&self) -> bool {
        needs_cache_recovery(
            self.report_handoff_pending(),
            self.attempts.last().is_some_and(|a| a.receipt.is_none()),
            self.cache_attempts
                .last()
                .is_some_and(|a| a.receipt.is_none()),
            self.cleanup.as_ref().is_some_and(|p| {
                matches!(p.stage, crate::verified_lifecycle::CleanupStage::InProgress)
            }),
        )
    }

    // verus-boundary cbfb9177473b527819be6bf1ae0cba4dd868d3e3ce5bf498d6555cc5464b73a3 Project only declared handed roots into idle_cache_plan and bind live custody and the confirmed lock to artifact_action.
    pub fn terminal_selection(
        &self,
        policy: &Policy,
        locked: bool,
    ) -> Result<(Vec<String>, crate::verified_lifecycle::ArtifactAction), String> {
        use crate::verified_lifecycle::{ArtifactAction, artifact_action};
        if !self.enrollment["age_retirement"].is_null() || !self.bound_artifacts(true) {
            return Ok((Vec::new(), ArtifactAction::Proceed));
        }
        self.terminal_handoff()?.ok_or("missing terminal handoff")?;
        let generations = self
            .terminal
            .as_ref()
            .and_then(|t| t.artifact_generations.as_ref())
            .ok_or("missing artifact generations")?;
        let names = policy
            .artifacts
            .iter()
            .filter(|a| {
                select_artifact(&a.disposition, true, false) && generations.contains_key(&a.path)
            })
            .map(|a| a.path.clone())
            .collect::<Vec<_>>();
        let (held, defer) = idle_cache_plan(&self.path, &names, self.pending_recovery())?;
        let action = artifact_action(held.len(), defer, locked);
        Ok((held, action))
    }
}

#[cfg(not(verus_keep_ghost))]
impl Manager {
    // verus-boundary 2b3873fccd81b625c0165aff79e8410a0a13aced85ea64c5853475c7b40a7b5f Replay required refs and trees with direct_commit and retained_identity over observed Git values.
    fn verify_age_refs(&self, r: &mut Runner, saved: &Value) -> Result<(), String> {
        let root = &self.inputs.policy.coordinator_root;
        let refs = saved["reflog_refs"]
            .as_object()
            .ok_or("missing retained history")?
            .clone();
        let required = [
            ("original_ref", "original_head"),
            ("index_ref", "index_commit"),
            ("retained_ref", "head"),
        ];
        let refs =
            crate::verified_lifecycle::replay_entries(refs, required.len(), |mut refs, i| {
                let (reference, commit) = required[i];
                let name = saved[reference].as_str().ok_or("missing recovery ref")?;
                refs.insert(name.into(), saved[commit].clone());
                Ok::<_, String>(refs)
            })?;
        let r =
            super::retirement::walk_directory(AgeRows(refs.into_iter()), r, |r, (name, oid)| {
                let code = r
                    .command(root, &["symbolic-ref", "--quiet", &name])?
                    .exit_code;
                if !direct_commit(code, || {
                    let observed = r.oid(root, &name)?;
                    Ok(retained_identity(
                        oid.as_str().ok_or("missing recovery commit")?,
                        &observed,
                    ))
                })? {
                    return Err("retained branch changed before retirement".into());
                }
                Ok(r)
            })?;
        let trees = [("index_commit", "index_tree"), ("head", "working_tree")];
        crate::verified_lifecycle::recover_entries(r, trees.len(), |r, i| {
            let (commit, tree) = trees[i];
            let id = saved[commit].as_str().ok_or("missing recovery commit")?;
            let observed = r.oid(root, &format!("{id}^{{tree}}"))?;
            if !retained_identity(
                saved[tree].as_str().ok_or("missing recovery tree")?,
                &observed,
            ) {
                return Err("retained commit tree mismatch".into());
            }
            Ok(r)
        })
    }

    // verus-boundary 2b54edcfa329ce9d8f86b7a65dedad6cb883f8d248684bc0920a41acdd182634 Feed actual ownership, coordinator, clock and status fields to observe_idle_mode.
    pub(super) fn idle_mode(&self, e: &Entry) -> bool {
        crate::verified_lifecycle::observe_idle_mode(
            e.cache_only,
            e.path == self.inputs.policy.coordinator_root,
            matches!(self.inputs.policy.age_policy, Some(AgePolicy::Idle { .. })),
            &e.status,
        )
    }

    // verus-boundary 1ad85347d265d8aa23afd42de865730b53424feba2eaa25bf6ce9b78c1b149be Use clear_observation to persist only an existing idle observation reset.
    pub(super) fn reset_idle(&mut self, i: usize) -> Result<(), String> {
        clear_observation(
            self.ledger.entries[i].enrollment["idle_observation"].is_null(),
            || {
                self.ledger.entries[i].enrollment["idle_observation"] = Value::Null;
                self.save()
            },
        )
    }

    // verus-boundary 287e9e22ee211f3ecb9a8d25a8673dd46d80c2674aa38504338118100aec1750 Under the stable lease, check the attachment and defer age for terminal lock recovery. Otherwise persist or recheck the idle_observation.
    pub(super) fn observe_idle(
        &mut self,
        r: &mut Runner,
        i: usize,
        lease: &Lease,
    ) -> Result<Option<bool>, String> {
        let e = &self.ledger.entries[i];
        lease.stable()?;
        let head = r.oid(&e.path, "HEAD")?;
        if e.check_idle_attachment(
            &head,
            &self.inputs.policy.coordinator_root,
            &self.inputs.config_path,
            |lock| self.check_entry(r, e, &head, lock),
            |receipt| self.originals().receipt(receipt),
        )? {
            // Reconcile the terminal lock before taking any age-based action.
            return Ok(None);
        }
        let observation = &e.enrollment["idle_observation"];
        let attached = observation["attachment"] == value!(e.attachment);
        let previous = observation["head"].as_str().map(str::to_owned);
        let since = observation["since_ns"].as_u64();
        crate::verified_lifecycle::idle_observation(
            self,
            attached,
            previous.as_deref(),
            &head,
            since,
            |manager| {
                let entry = &mut manager.ledger.entries[i];
                entry.enrollment["idle_observation"] = value!({
                    "attachment":entry.attachment, "head":head, "since_ns":nanos(SystemTime::now())?
                });
                manager.save()
            },
            |manager| manager.age_eligible(&manager.ledger.entries[i], false),
        )
        .map(Some)
    }

    // Sufficient evidence that this attempt has no physical effect. Probe only
    // declared roots and one immediate retained entry per root; other layouts
    // continue through the original preservation and retirement implementation.
    // verus-boundary 8ba126ef54eb918e2977997be4a9dfb6c5d400339cb5e9cf1d63a4c55d0b858f Supply each declared artifact and its first physical entry to no_age_effect, including missing paths and read failures.
    fn age_has_no_effect(&self, e: &Entry) -> Result<bool, String> {
        let artifacts = &self.inputs.policy.artifacts;
        let pending = e.cache_attempts.last().is_some_and(|a| a.receipt.is_none());
        no_age_effect(pending, artifacts.len(), |i| {
            let artifact = &artifacts[i];
            let path = no_symlink_parents(&e.path, artifact.path.trim_end_matches('/'))?;
            let metadata = match fs::symlink_metadata(&path) {
                Ok(metadata) => metadata,
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                    return Ok(Some(false));
                }
                Err(error) => return Err(error.to_string()),
            };
            if select_artifact(&artifact.disposition, true, false) {
                return Ok(None);
            }
            if !metadata.is_dir() || metadata.file_type().is_symlink() {
                return Err(
                    "retained age artifact is not a physical directory; preserve it".into(),
                );
            }
            let first = fs::read_dir(&path)
                .map_err(|e| e.to_string())?
                .next()
                .transpose()
                .map_err(|e| e.to_string())?;
            let file = first
                .map(|entry| entry.file_type())
                .transpose()
                .map_err(|e| e.to_string())?
                .is_some_and(|kind| kind.is_file());
            Ok(Some(file))
        })
    }

    // A previous clean pass does not cover a later change to the checkout.
    // Recheck current roots and the same attachment under its enrollment lease.
    // verus-boundary b35f0155298b6c07efdb9ff2cf2361dfb5c09b37dda5bd625e3301a6562c8105 Supply attempts and ownership to settled_age_candidate and run confirm_settled with birth, Git and lease rechecks.
    pub(super) fn observe_settled_age(
        &mut self,
        r: &mut Runner,
        i: usize,
        lease: &Lease,
    ) -> Result<bool, String> {
        let e = &self.ledger.entries[i];
        let candidate = crate::verified_lifecycle::settled_age_candidate(
            &e.status,
            e.ownership.as_ref().map(|owner| owner.cache_pending),
            e.cleanup.as_ref().map(|progress| &progress.stage),
            super::producer::loaded_index(e.attempts.len(), |j| e.attempts[j].receipt.is_none())
                .is_some(),
        );
        confirm_settled(
            candidate,
            (self, r),
            |(manager, r)| {
                let e = &manager.ledger.entries[i];
                let clean = manager.age_has_no_effect(e)? || manager.ignored_only(r, e)?;
                Ok(((manager, r), clean))
            },
            |(manager, r)| {
                manager.reconcile_birth(r, i, lease)?;
                let e = &manager.ledger.entries[i];
                let head = r.oid(&e.path, "HEAD")?;
                manager.check_entry(r, e, &head, None)?;
                lease.stable()
            },
        )
    }

    /// A successful cache pass can leave only protected local leaves. Recheck
    /// them under the lease instead of publishing another empty generation.
    // verus-boundary e25f344dfcd2c09413a2628512736e54901933a30837957e8c21ad512e431222 Use action_indices, existing_outputs and snapshot_paths with live anchor, target, index and physical observations. Never settle an interrupted attempt.
    fn ignored_only(&self, r: &mut Runner, e: &Entry) -> Result<bool, String> {
        let entries = &self.inputs.anchor_ignored;
        if entries.is_empty() || e.pending_recovery() {
            return Ok(false);
        }
        let artifacts = &self.inputs.policy.artifacts;
        let names: Vec<_> = super::inventory::action_indices(artifacts.len(), |j| {
            select_artifact(&artifacts[j].disposition, true, false)
        })
        .into_iter()
        .map(|j| artifacts[j].path.clone())
        .collect();
        if !existing_outputs(&e.path, &names)?.is_empty() {
            return Ok(false);
        }
        self.inputs.anchor_stable(r)?;
        let head = r.oid(&e.path, "HEAD")?;
        self.check_entry(r, e, &head, None)?;
        let (regs, _) = start::registrations(r, &e.path, &head, &r.config.host_config.clone())?;
        let index = read_index(&r.git(&e.path, &["ls-files", "--stage", "-z"])?)?;
        let (_, observed) = snapshot_paths(&e.path, regs.config(), &index, entries, |args| {
            r.literal_inventory(&e.path, args)
        })?;
        verify_ignored(&e.path, entries, &observed, &[])?;
        Ok(!age_preservation_required(
            !existing_outputs(&e.path, &names)?.is_empty(),
            !observed.is_null(),
        ))
    }

    /// Retry eligibility is distinct from successful cleanup. Never settle this generation.
    // verus-boundary 5e8fc96e4b14f4107ab2faab53c02d5ad25c98dd1105d67227fcea0d7019d2ba Verify native receipts and apply custody_retry, no_age_effect and confirm_settled with current Git, source and lease checks.
    pub(super) fn held_cache_retry(
        &mut self,
        r: &mut Runner,
        i: usize,
        lease: &Lease,
    ) -> Result<Option<Receipt>, String> {
        let e = &self.ledger.entries[i];
        let (Some(owner), Some(attempt), Some(progress)) =
            (&e.ownership, e.cache_attempts.last(), &e.cleanup)
        else {
            return Ok(None);
        };
        if !owner.cache_pending
            || attempt.receipt.is_none()
            || attempt.completed_at.is_some()
            || !matches!(
                progress.stage,
                crate::verified_lifecycle::CleanupStage::Failed
            )
            || attempt.generation != owner.generation
            || progress.report_path.as_ref() != Some(&attempt.path)
        {
            return Ok(None);
        }
        let previous = attempt.receipt.clone();
        let (binding, prior, _) = self.cache_records(e, owner, attempt)?;
        let saved = &prior["source_preservation"];
        let head = r.oid(&e.path, "HEAD")?;
        let candidate = crate::verified_lifecycle::custody_retry(
            &binding,
            prior["status"].as_str().unwrap_or(""),
            owner.cache_pending,
            attempt.generation,
            owner.generation,
            prior["report_path"] == attempt.path,
            prior["head"] == head && saved["original_head"] == head,
            prior["cache_release"]["expired_source_preserved"] == true
                && prior["worktree_removal"] == "preserved",
        );
        let held = confirm_settled(
            candidate,
            (&mut *self, r),
            |(manager, r)| {
                let e = &manager.ledger.entries[i];
                let names: Vec<_> = manager
                    .inputs
                    .policy
                    .artifacts
                    .iter()
                    .filter(|a| select_artifact(&a.disposition, true, false))
                    .map(|a| a.path.clone())
                    .collect();
                let effects = prior["artifact_disposals"]
                    .as_array()
                    .ok_or("cache effects missing")?;
                let held = held_cache_roots(&e.path, &names, effects)?;
                if held {
                    let (regs, _) =
                        start::registrations(r, &e.path, &head, &r.config.host_config.clone())?;
                    artifact_disposal::registered(
                        &names,
                        &[manager.inputs.registrations.config(), regs.config()],
                    )?;
                    artifact_disposal::paths(r, &e.path, &head, &names)?;
                    manager.verify_age_refs(r, saved)?;
                    verify_source(
                        r,
                        &e.path,
                        regs.config(),
                        saved,
                        &manager.inputs.anchor_ignored,
                    )?;
                }
                Ok(((manager, r), held))
            },
            |(manager, r)| {
                manager.reconcile_birth(r, i, lease)?;
                manager.check_entry(r, &manager.ledger.entries[i], &head, None)?;
                lease.stable()
            },
        )?;
        Ok(if held { previous } else { None })
    }

    /// This is an admission decision for new work, not evidence of a previous
    /// result. Keep the original progress untouched on a custody-only visit.
    // verus-boundary 2950a7dd391b7aaea7b3c06f5faba7f20ed3edfd450f86d6680e66c43e578296 Apply needs_cache_recovery and idle_cache_plan under the enrollment lease. Supply both registries, live Git paths, source and lease observations before deferral.
    pub(super) fn idle_selection(
        &mut self,
        r: &mut Runner,
        i: usize,
        lease: &Lease,
    ) -> Result<(Vec<String>, Option<Value>), String> {
        let e = &self.ledger.entries[i];
        let recovering = e.pending_recovery();
        let names: Vec<_> = self
            .inputs
            .policy
            .artifacts
            .iter()
            .filter(|a| select_artifact(&a.disposition, true, false))
            .map(|a| a.path.clone())
            .collect();
        let (held, defer) = idle_cache_plan(&e.path, &names, recovering)?;
        if held.is_empty() {
            return Ok((held, None));
        }
        if let (Some(owner), Some(attempt)) = (&e.ownership, e.cache_attempts.last()) {
            let (binding, prior, intent) = self.cache_records(e, owner, attempt)?;
            let completed = attempt.completed_at.is_some();
            let known = prior["artifact_disposals"]
                .as_array()
                .zip(intent["binding"]["artifacts"].as_array())
                .is_some_and(|(rows, selected)| {
                    rows.len() <= selected.len()
                        && (!completed || rows.len() == selected.len())
                        && crate::verified_lifecycle::all_recovery_rows(rows.len(), |j| {
                            selected[j].is_string()
                                && rows[j]["path"] == selected[j]
                                && known_cache_effect(
                                    rows[j]["status"].as_str().unwrap_or(""),
                                    rows[j]["error"].is_string(),
                                    completed,
                                )
                        })
                });
            if !cache_selection_ready(
                crate::verified_lifecycle::cache_records_match(&binding)
                    && prior["report_path"] == attempt.path,
                attempt.generation,
                owner.generation,
                prior["status"].as_str().unwrap_or(""),
                completed,
                known,
            ) {
                return Ok((Vec::new(), None));
            }
        }
        if !defer {
            // execute_age checks both registries and source before any effect.
            return Ok((held, None));
        }
        self.reconcile_birth(r, i, lease)?;
        let e = &self.ledger.entries[i];
        let head = r.oid(&e.path, "HEAD")?;
        self.check_entry(r, e, &head, None)?;
        let (regs, _) = start::registrations(r, &e.path, &head, &r.config.host_config.clone())?;
        artifact_disposal::registered(
            &names,
            &[self.inputs.registrations.config(), regs.config()],
        )?;
        artifact_disposal::paths(r, &e.path, &head, &names)?;
        self.cache_release_generation(e)?;
        lease.stable()?;
        self.originals().birth_ready(e)?;
        require_reuse_age(self.age_eligible(e, true))?;
        let mut row = value!({"path":e.path,"head":head,"status":"preserved",
            "held_cache_roots":held,"worktree_removal":"preserved",
            "preserved_reason":"registered originals block all remaining cache roots before disposal"});
        if let Some(a) = e.cache_attempts.last().filter(|a| a.completed_at.is_none()) {
            row["previous_failure"] = value!(a.receipt);
        }
        self.preserve_age_source(r, e, &mut row)?;
        self.check_entry(r, e, &head, None)?;
        lease.stable()?;
        Ok((held, Some(row)))
    }

    // verus-boundary 6730daa03bc58c012f6136ff8e87bff0cd44d3f524bf9ee28ada5083ed2b8463 Invoke age_after_disposals before any output has been removed.
    pub fn age_eligible(&self, e: &Entry, deleting: bool) -> Result<bool, String> {
        self.age_after_disposals(e, deleting, &[], None)
    }

    // verus-boundary 77a6b85386663dd06bd31b79f639a9b66afd5f90bd3d87642eb9ae056c3c5261 Supply checked markers, idle activity and native creation time to age_decision, clear_marker, recheck_idle and git_activity.
    pub fn age_after_disposals(
        &self,
        e: &Entry,
        deleting: bool,
        initial: &[PathBuf],
        writes: Option<&crate::removal::GuardWrites>,
    ) -> Result<bool, String> {
        use crate::verified_lifecycle::replay_entries;
        let markers = [
            "MERGE_HEAD",
            "CHERRY_PICK_HEAD",
            "REVERT_HEAD",
            "rebase-merge",
            "rebase-apply",
            "BISECT_START",
            "sequencer",
            "index.lock",
        ];
        age_decision(
            self.inputs.policy.age_policy.as_ref(),
            crate::verified_lifecycle::age_candidate(
                e.cache_only,
                e.path == self.inputs.policy.coordinator_root,
            ),
            deleting,
            || {
                replay_entries((), markers.len(), |(), i| {
                    let marker = markers[i];
                    clear_marker(
                        super::retirement::absent(&e.attachment.metadata.join(marker)),
                        || format!("unfinished Git operation: {marker}"),
                    )
                })
            },
            |idle_after_seconds| {
                let since = e.enrollment["idle_observation"]["since_ns"].as_u64();
                let now = nanos(SystemTime::now())?;
                recheck_idle(now, since, idle_after_seconds, || {
                    let parents =
                        replay_entries(BTreeSet::new(), initial.len(), |mut parents, i| {
                            let path = &initial[i];
                            if super::retirement::absent(path)? {
                                parents.insert(
                                    path.parent().ok_or("missing output parent")?.to_owned(),
                                );
                            }
                            Ok::<_, String>(parents)
                        })?;
                    let last = activity_after_writes(&e.path, &parents, writes)?;
                    let names = ["HEAD", "index", "logs/HEAD"];
                    replay_entries(last, names.len(), |last, i| {
                        let name = names[i];
                        let path = e.attachment.metadata.join(name);
                        let meta = fs::symlink_metadata(&path);
                        git_activity(
                            last,
                            name,
                            meta.as_ref().is_ok_and(|m| m.is_file()),
                            meta.is_err_and(|e| e.kind() == std::io::ErrorKind::NotFound),
                            || last_write(&path),
                            || format!("unknown Git activity at {name}"),
                        )
                    })
                })
            },
            || {
                let created = fs::symlink_metadata(&e.path)
                    .map_err(|e| e.to_string())?
                    .created()
                    .map_err(|e| format!("checkout creation age unknown: {e}"))?;
                let age = SystemTime::now()
                    .duration_since(created)
                    .map_err(|_| "checkout creation time is in the future; preserve it")?;
                Ok(age.as_nanos())
            },
        )
    }

    // verus-boundary 15f131828b1e30dc2d5feb3a9474cfabcaa1de61e84a35c8fd7df9cafd51f2b7 Use branch_lookup and retained_identity for direct-ref admission, Git compare-and-create and final readback.
    fn retained_branch(&self, r: &mut Runner, reference: &str, commit: &str) -> Result<(), String> {
        let root = &self.inputs.policy.coordinator_root;
        r.git(root, &["check-ref-format", reference])?;
        // Never overwrite another owner's branch or follow a symbolic ref.
        let symbolic = r
            .command(root, &["symbolic-ref", "--quiet", reference])?
            .exit_code;
        if branch_lookup(
            symbolic,
            || {
                Ok(
                    r.command(root, &["show-ref", "--verify", "--quiet", reference])?
                        .exit_code,
                )
            },
            |n| format!("source branch lookup exited {n}"),
        )? {
            r.git(
                root,
                &[
                    "update-ref",
                    "--no-deref",
                    reference,
                    commit,
                    &"0".repeat(commit.len()),
                ],
            )?;
        }
        if !retained_identity(commit, &r.oid(root, reference)?) {
            return Err("retained source branch changed".into());
        }
        Ok(())
    }

    /// Preserve HEAD, the original index tree and current source bytes as actual
    /// branch commits. Generated directories never enter the source commit.
    // verus-boundary 4de6a8f5a01874827ca0e93facb4bbbf2f4d1cd98a0f7af22bb21639eff4a763 Drive walk_directory over native reflog batches and bind retained_history, source_commit and created_commit to Git, then recheck actual refs and bytes.
    fn preserve_age_source(
        &self,
        r: &mut Runner,
        e: &Entry,
        report: &mut Value,
    ) -> Result<(String, String), String> {
        let head = r.oid(&e.path, "HEAD")?;
        self.check_entry(r, e, &head, None)?;
        let policy = self
            .inputs
            .policy
            .age_policy
            .as_ref()
            .ok_or("age policy missing")?;
        let prefix = format!(
            "refs/heads/{}{}/",
            policy.prefix(),
            sha256(
                e.ownership
                    .as_ref()
                    .ok_or("age cleanup requires kernel ownership")?
                    .id
                    .as_bytes()
            )
        );
        let original_ref = format!("{prefix}head-{head}");
        self.retained_branch(r, &original_ref, &head)?;
        let reflog = r.text(&e.path, &["reflog", "show", "--format=%H", "HEAD"])?;
        let commits: Vec<_> = reflog
            .lines()
            .collect::<BTreeSet<_>>()
            .into_iter()
            .filter(|commit| !retained_identity(commit, &head))
            .collect();
        use super::retirement::walk_directory;
        walk_directory(AgeRows(commits.iter()), (), |(), commit| {
            facts::full_oid(commit)
        })?;
        // Keep argv below 9 KiB even for SHA-256 OIDs.
        let (reflog_refs, r) = walk_directory(
            AgeRows(commits.chunks(128)),
            (BTreeMap::new(), r),
            |(refs, r), batch| {
                let mut args = vec!["merge-base", "--independent", &head];
                args.extend_from_slice(batch);
                let independent = r.text(&e.path, &args)?;
                let refs =
                    walk_directory(AgeRows(independent.lines()), refs, |mut refs, commit| {
                        facts::full_oid(commit)?;
                        if !retained_identity(commit, &head) {
                            refs.insert(format!("{prefix}reflog-{commit}"), commit.to_owned());
                        }
                        Ok(refs)
                    })?;
                Ok((refs, r))
            },
        )?;
        if !reflog_refs.is_empty() {
            let retained = r.text(
                &self.inputs.policy.coordinator_root,
                &[
                    "for-each-ref",
                    "--format=%(refname) %(objectname) %(symref)",
                    &prefix,
                ],
            )?;
            let observed = walk_directory(
                AgeRows(retained.lines()),
                BTreeSet::new(),
                |mut observed, line| {
                    let (reference, identity) = line
                        .split_once(' ')
                        .ok_or("invalid retained branch inventory")?;
                    let Some(commit) = reflog_refs.get(reference) else {
                        return Ok(observed);
                    };
                    let (oid, symbolic) = identity
                        .split_once(' ')
                        .ok_or("invalid retained branch identity")?;
                    retained_history(symbolic, oid, commit)?;
                    observed.insert(reference);
                    Ok(observed)
                },
            )?;
            // Missing rows can still be dangling symbolic refs.
            walk_directory(
                AgeRows(reflog_refs.iter()),
                &mut *r,
                |r, (reference, commit)| {
                    if !observed.contains(reference.as_str()) {
                        self.retained_branch(r, reference, commit)?;
                    }
                    Ok(r)
                },
            )?;
        }
        let host_config = r.config.host_config.clone();
        let (regs, _) = start::registrations(r, &e.path, &head, &host_config)?;
        let staged = read_index(&r.git(&e.path, &["ls-files", "--stage", "-z"])?)?;
        let index = store_tree(r, &e.path, &staged, &head)?;
        let commit_tree =
            |r: &mut Runner, tree: &str, parent: &str, message: &[u8]| -> Result<String, String> {
                let result = r.input(&e.path, &["commit-tree", tree, "-p", parent], message)?;
                created_commit(
                    result.exit_code,
                    || {
                        let commit = result.stdout.trim().to_owned();
                        facts::full_oid(&commit)?;
                        Ok(commit)
                    },
                    || format!("source preservation commit failed: {}", result.stderr),
                )
            };
        let head_tree = r.oid(&e.path, &format!("{head}^{{tree}}"))?;
        let (index_commit, index_ref) =
            if matches!(source_commit(&index, &head_tree, None), SourceCommit::Head) {
                (head.clone(), original_ref.clone())
            } else {
                let commit = commit_tree(
                    r,
                    &index,
                    &head,
                    b"Preserve lifecycle index before age reuse\n",
                )?;
                let reference = format!("{prefix}index-{commit}");
                self.retained_branch(r, &reference, &commit)?;
                (commit, reference)
            };
        let mut observed = Value::Null;
        let working = working_tree(
            r,
            &e.path,
            regs.config(),
            &staged,
            None,
            Some((&self.inputs.policy.coordinator_root, &self.inputs.common)),
            Some((&self.inputs.anchor_ignored, &mut observed)),
        )?;
        let tree = store_snapshot(
            &mut *r,
            working == staged,
            |_| Ok(index.clone()),
            |r| store_tree(r, &e.path, &working, &head),
        )?;
        let (saved, reference) = match source_commit(&tree, &head_tree, Some(&index)) {
            SourceCommit::Head => (head.clone(), original_ref.clone()),
            SourceCommit::Index => (index_commit.clone(), index_ref.clone()),
            SourceCommit::Create => {
                let commit = commit_tree(
                    r,
                    &tree,
                    &head,
                    b"Preserve source before automatic worktree age reuse\n",
                )?;
                let reference = format!("{prefix}source-{commit}");
                self.retained_branch(r, &reference, &commit)?;
                (commit, reference)
            }
        };
        self.check_entry(r, e, &head, None)?;
        report["source_preservation"] = value!({"original_head":head,"original_ref":original_ref,"reflog_refs":reflog_refs,
            "index_tree":index,"index_ref":index_ref,"index_commit":index_commit,
            "head":saved,"retained_ref":reference,"working_tree":tree,"working_source":"committed","original_index":"retained-as-commit"});
        if !observed.is_null() {
            report["source_preservation"]["preserved_ignored"] = observed;
        }
        self.verify_age_refs(r, &report["source_preservation"])?;
        verify_source(
            r,
            &e.path,
            regs.config(),
            &report["source_preservation"],
            &self.inputs.anchor_ignored,
        )?;
        Ok((head, original_ref))
    }

    // verus-boundary 0f9d9694f71a9fbed5d1d00203bf20ce0dc32954ae2f9c1269f3105097462d0a Apply preserve_or_settle, age_action, record_recovery and cache_generation to the observed registration, persisted ledger and selected cleanup.
    pub(super) fn execute_age(
        &mut self,
        r: &mut Runner,
        i: usize,
        token: &str,
        report: &mut Value,
        held: &[String],
    ) -> Result<(), String> {
        let e = self.ledger.entries[i].clone();
        require_reuse_age(self.age_eligible(&e, false))?;
        self.originals().birth_ready(&e)?;
        report["age_policy"] = value!(self.inputs.policy.age_policy);
        report["age_policy"]["clock"] = value!(if self.idle_mode(&e) {
            "continuous-idle"
        } else {
            "physical-checkout-creation"
        });
        report["age_policy"]["task_completion"] = value!("not-claimed");
        let clean = self
            .age_has_no_effect(&e)
            .map(|clean| clean && held.is_empty());
        let Some((head, reference)) = preserve_or_settle(
            (&mut *self, &mut *r, &mut *report),
            clean,
            |(manager, r, report)| {
                let head = r.oid(&e.path, "HEAD")?;
                manager.check_entry(r, &e, &head, None)?;
                report["source_preservation"] = value!({"status":"not-needed",
                    "reason":"all disposable roots absent; retained file prevents checkout retirement"});
                report["age_outcome"] = value!("no-disposable-output-retained-checkout");
                if let Some(owner) = &mut manager.ledger.entries[i].ownership {
                    owner.cache_pending = false;
                }
                manager.save()
            },
            |(manager, r, report)| manager.preserve_age_source(r, &e, report),
        )?
        else {
            return Ok(());
        };
        let expired_source_preserved = self.age_eligible(&e, true)?;
        let in_place = !report["source_preservation"]["preserved_ignored"].is_null();
        let action = age_action(expired_source_preserved, in_place, || {
            let artifacts = &self.inputs.policy.artifacts;
            let selected = super::inventory::action_indices(artifacts.len(), |j| {
                select_artifact(&artifacts[j].disposition, true, false)
            });
            let names: Vec<_> = selected
                .into_iter()
                .map(|j| artifacts[j].path.clone())
                .collect();
            let host_config = r.config.host_config.clone();
            let (regs, _) = start::registrations(r, &e.path, &head, &host_config)?;
            let mut disposal = regs.config().clone();
            disposal["artifacts"].as_array_mut().unwrap().retain(|a| {
                super::producer::loaded_index(names.len(), |j| a["path"] == names[j]).is_some()
            });
            guarded_retirement(
                verify_source(r, &e.path, &disposal, &report["source_preservation"], &[]),
                self.idle_mode(&e) && held.is_empty(),
                || crate::removal::Guard::required(&e.path),
                || Ok(!existing_outputs(&e.path, &names)?.is_empty()),
            )
        })?;
        match action {
            AgeAction::Reuse => (),
            AgeAction::Defer(error) => report["age_deletion_deferred"] = value!(error),
            AgeAction::Retire if !held.is_empty() => {
                report["age_deletion_deferred"] =
                    value!("registered originals require this checkout");
            }
            AgeAction::Retire => {
                let mut record = value!({
                    "schema":"chrono-worktree-age-retirement/v1","binding":e.birth_binding(),
                    "path":e.path,"attachment":e.attachment,
                    "head":head,"retained_ref":reference,"source_preservation":report["source_preservation"],
                    "task_completion":"not-claimed","age_policy":report["age_policy"],"prior_terminal":e.terminal
                });
                if let Some(t) = &e.terminal {
                    if let Some(handoff) = e.terminal_handoff()? {
                        record["prior_terminal_handoff"] = handoff;
                    } else {
                        record["prior_terminal_input"] = self.originals().retained_input(
                            &t.receipt.path,
                            &self.originals().receipt(&t.receipt)?,
                            "receipt",
                        );
                    }
                }
                let intent = self
                    .originals()
                    .immutable(&format!("age-retirement-{token}.json"), &record)?;
                return crate::verified_lifecycle::record_recovery(
                    self,
                    intent,
                    |manager, intent| {
                        let entry = &mut manager.ledger.entries[i];
                        entry.enrollment["age_retirement"] = value!(intent);
                        entry.terminal = Some(Terminal {
                            head: head.clone(),
                            retained_commit: head,
                            dispose_evidence: false,
                            artifacts_only: false,
                            artifact_generations: None,
                            receipt: intent,
                            established: None,
                        });
                        entry.status = "terminal".into();
                        Ok(manager)
                    },
                    |manager| {
                        manager.save()?;
                        Ok(manager)
                    },
                    |manager| {
                        manager.execute_age_retirement(r, i, token, report)?;
                        Ok(manager)
                    },
                )
                .map(|_| ());
            }
        }
        let owner = self.ledger.entries[i]
            .ownership
            .as_mut()
            .ok_or("age reuse ownership missing")?;
        owner.generation = cache_generation(owner.generation)?;
        owner.cache_pending = true;
        self.save()?;
        self.execute_cache(r, i, token, report, expired_source_preserved, held)?;
        report["age_outcome"] = value!("reusable-source-preserved");
        Ok(())
    }

    // verus-boundary f0ede0c551ded664fe53f398478a76d51016583f80373819011468a001e4cac4 Bind retirement_identity, age_lock_matches, ledger_snapshot and retirement_check to raw receipts, observed leases and deletion callbacks.
    pub(super) fn execute_age_retirement(
        &mut self,
        r: &mut Runner,
        i: usize,
        token: &str,
        report: &mut Value,
    ) -> Result<(), String> {
        let e = self.ledger.entries[i].clone();
        let receipt: Receipt = serde_json::from_value(e.enrollment["age_retirement"].clone())
            .map_err(|e| e.to_string())?;
        let bytes = self.originals().receipt(&receipt)?;
        let intent = json(&bytes)?;
        let head = intent["head"].as_str().ok_or("age head missing")?;
        let reference = intent["retained_ref"]
            .as_str()
            .ok_or("age retained branch missing")?;
        if !intent["source_preservation"]["preserved_ignored"].is_null()
            || !retirement_identity(
                intent["schema"].as_str(),
                intent["binding"] == e.birth_binding(),
                head,
                &receipt.path,
                e.terminal
                    .as_ref()
                    .map(|t| (t.head.as_str(), t.receipt.path.as_str())),
            )
        {
            return Err("age retirement identity changed".into());
        }
        self.verify_age_refs(r, &intent["source_preservation"])?;
        report["source_preservation"] = intent["source_preservation"].clone();
        report["age_policy"] = intent["age_policy"].clone();
        let sealed = e
            .attempts
            .last()
            .and_then(|a| a.receipt.as_ref().map(|r| (a, r)));
        let previous = if let Some((prior, original)) = sealed {
            Some(
                self.originals()
                    .age_retry(report, &receipt, &prior.path, original)?,
            )
        } else {
            report["terminal_receipt"] = value!(receipt);
            report["age_retirement_input"] =
                self.originals()
                    .retained_input(&receipt.path, &bytes, "receipt");
            None
        };
        if let Some(prior) = e.attempts.last() {
            if previous.is_none() {
                report["prior_age_result"] = self.originals().result_input(&prior.path, None)?;
            }
            if e.path.exists() {
                let rows = r.inventory(&self.inputs.policy.coordinator_root)?;
                let lock = super::producer::loaded_index(rows.len(), |j| {
                    rows[j]
                        .get("worktree")
                        .is_some_and(|p| Path::new(p) == e.path)
                })
                .and_then(|j| rows[j].get("locked"));
                if age_lock_matches(lock.map(String::as_str), &prior.token, false) {
                    let raw = match previous {
                        Some(raw) => raw,
                        None => crate::recovery::retained_bytes(
                            &self.inputs.policy.coordinator_root,
                            report["prior_age_result"]
                                .get("input")
                                .ok_or("interrupted age lock needs its original report")?,
                        )?,
                    };
                    let tree = r.oid(&e.path, &format!("{head}^{{tree}}"))?;
                    maintenance::release_reconciled(
                        r,
                        &self.inputs.policy.coordinator_root,
                        report,
                        &json(&raw)?,
                        head,
                        &tree,
                        || {
                            if let Some((_, original)) = sealed {
                                self.originals().receipt(original)?;
                            }
                            self.originals().receipt(&receipt).map(|_| ())
                        },
                    )?;
                }
            }
        }
        self.ledger.entries[i].attempts.push(Attempt {
            path: report["report_path"]
                .as_str()
                .ok_or("age report path")?
                .into(),
            token: token.into(),
            receipt: None,
        });
        self.save()?;
        let artifacts = &self.inputs.policy.artifacts;
        let selected = super::inventory::action_indices(artifacts.len(), |j| {
            select_artifact(&artifacts[j].disposition, true, false)
        });
        let names: Vec<_> = selected
            .into_iter()
            .map(|j| artifacts[j].path.clone())
            .collect();
        let initial = if self.idle_mode(&e) && e.path.try_exists().map_err(|err| err.to_string())? {
            existing_outputs(&e.path, &names)?
        } else {
            Vec::new()
        };
        let writes = (!initial.is_empty()).then(crate::removal::GuardWrites::default);
        Cleanup {
            path: e.path.clone(),
            branch: e.current_branch().into(),
            head: head.into(),
            retained_ref: reference.into(),
            retained_commit: head.into(),
            retention: Retention::Ancestor,
            allow_retained_ref_advance: false,
            discard_artifacts: names,
            remove_branch: false,
            allow_absent_worktree: !e.attempts.is_empty(),
        }
        .execute_with_source(
            r,
            &self.inputs.policy.coordinator_root,
            &self.inputs.registrations,
            token,
            report,
            e.enrollment["kind"].as_str().unwrap_or(""),
            writes.as_ref(),
            |r| {
                self.stable(r)?;
                self.git_locks(&e, None)?;
                crate::verified_lifecycle::ledger_snapshot(
                    self.originals().receipt(&receipt),
                    &bytes,
                    "age intent changed".to_string(),
                )?;
                self.verify_age_refs(r, &intent["source_preservation"])?;
                maintenance::saved_commit(
                    |args| r.git(&self.inputs.policy.coordinator_root, args),
                    head,
                    reference,
                    head,
                    &Retention::Ancestor,
                )?;
                retirement_check(
                    r,
                    e.path.try_exists().map_err(|err| err.to_string()),
                    || self.age_after_disposals(&e, true, &initial, writes.as_ref()),
                    |r| {
                        let rows = r.inventory(&self.inputs.policy.coordinator_root)?;
                        let lock = super::producer::loaded_index(rows.len(), |j| {
                            rows[j]
                                .get("worktree")
                                .is_some_and(|p| Path::new(p) == e.path)
                        })
                        .and_then(|j| rows[j].get("locked"))
                        .map(String::as_str);
                        if !age_lock_matches(lock, token, true) {
                            return Err("unrecognized worktree lock during retirement".into());
                        }
                        self.check_entry(r, &e, head, lock)?;
                        verify_source(
                            r,
                            &e.path,
                            self.inputs.registrations.config(),
                            &intent["source_preservation"],
                            &[],
                        )
                    },
                )
            },
            |r, target, disposal| {
                verify_source(r, target, disposal, &intent["source_preservation"], &[])
            },
        )?;
        report["age_outcome"] = value!("expired-checkout-verified-absent-source-branches-retained");
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 81420bf185172749a4eee02a1c22e5972bb6e99e7bd1e8607afa1d54c15c5e15 Use replay_entries over symlink-safe paths with actual retirement absence probes.
pub(super) fn existing_outputs(root: &Path, names: &[String]) -> Result<Vec<PathBuf>, String> {
    crate::verified_lifecycle::replay_entries(Vec::new(), names.len(), |mut outputs, i| {
        let path = no_symlink_parents(root, names[i].trim_end_matches('/'))?;
        if !super::retirement::absent(&path)? {
            outputs.push(path);
        }
        Ok(outputs)
    })
}
