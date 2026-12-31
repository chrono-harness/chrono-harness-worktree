//! 已声明的临时目录按整个分配回收；目录内的测试输入与捕获共用寿命。
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use super::super::super::facts::equal_bytes;
#[cfg(not(verus_keep_ghost))]
use crate::facts::equal_bytes;
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// Maintenance needs both an elapsed retention interval and six hours of inactivity.
pub fn temporary_idle(elapsed: Option<u64>, keep: u64) -> (ready: bool)
    ensures ready == match elapsed {
        None => false,
        Some(age) => age >= 21600 && age >= keep,
    },
{
    match elapsed {
        None => false,
        Some(age) => age >= 21600 && age >= keep,
    }
}

pub fn rolling_disposal(owned: bool, expired: bool, released: bool, exclusive: bool) -> (allowed: bool)
    ensures allowed <==> (owned && expired && released && exclusive),
{
    owned && expired && released && exclusive
}

pub fn rolling_keep(finished: bool, failed: bool, diagnostics: bool,
    success: u64, failure: u64, interrupted: u64) -> (seconds: u64)
    ensures
        !finished ==> seconds == interrupted,
        finished && (failed || diagnostics) ==> seconds == failure,
        finished && !failed && !diagnostics ==> seconds == success,
{
    if !finished { interrupted } else if failed || diagnostics { failure } else { success }
}

pub fn clamp_rolling_deadline(since: u64, keep: u64, cap: u64) -> (deadline: u64)
    ensures
        deadline <= cap,
        (since as int + keep as int) >= (cap as int) ==> deadline == cap,
        (since as int + keep as int) < (cap as int) ==> deadline as int == since as int + keep as int,
{
    if since >= cap || keep >= cap - since { cap } else { since + keep }
}
pub fn rolling_deadline(since:u64, keep:u64, cap:Option<u64>, overflow:&'static str)
    -> (out:Result<u64,&'static str>)
    ensures match cap {
        None => if since as int + keep as int > u64::MAX as int { out == Err(overflow) }
            else { out.is_ok() && out->Ok_0 as int == since as int + keep as int },
        Some(c) => out.is_ok() && out->Ok_0 <= c &&
            if since as int + keep as int >= c as int { out->Ok_0 == c }
            else { out->Ok_0 as int == since as int + keep as int },
    },
{
    if let Some(c) = cap { return Ok(clamp_rolling_deadline(since,keep,c)); }
    if keep > u64::MAX - since { return Err(overflow); }
    Ok(since+keep)
}

pub open spec fn physical_deadline(born:u64, terminal:Option<(u64,bool)>, diagnostics:bool,
    success:u64, failure:u64, interrupted:u64) -> int
{
    let since = match terminal { Some((time,_)) => time, None => born };
    let window = match terminal {
        None => interrupted,
        Some((_,failed)) => if failed || diagnostics { failure } else { success },
    };
    since as int + if window < 21600 {21600int} else {window as int}
}

pub fn physical_expiry(born:u64, terminal:Option<(u64,bool)>, diagnostics:bool,
    success:u64, failure:u64, interrupted:u64) -> (out:Result<u64,&'static str>)
    ensures ({
        let deadline = physical_deadline(born,terminal,diagnostics,success,failure,interrupted);
        if deadline > u64::MAX as int { out == Err::<u64,&str>("temporary expiry overflow") }
        else { out.is_ok() && out->Ok_0 as int == deadline }
    }),
{
    let (since,failed) = match terminal { Some(t) => t, None => (born,false) };
    let keep = rolling_keep(terminal.is_some(),failed,diagnostics,success,failure,interrupted);
    rolling_deadline(since,if keep < 21600 {21600} else {keep},None,"temporary expiry overflow")
}

pub fn reached_deadline(clock:Result<u64,String>,expires:u64) -> (out:Result<bool,String>)
    ensures match clock {
        Ok(now) => out == Ok::<bool,String>(now >= expires),
        Err(e) => out == Err::<bool,String>(e),
    },
{
    Ok(clock? >= expires)
}

pub fn allocation_report<T>(allocated:bool,error:Option<&str>,host:Option<T>)
    -> (out:Result<T,String>)
    ensures if !allocated {
        out.is_err() && out->Err_0@ == match error { Some(e) => e@, None => "temporary allocation failed"@ }
    } else { match host {
        None => out.is_err() && out->Err_0@ == "temporary allocation was not published"@,
        Some(t) => out == Ok(t),
    } },
{
    if !allocated {
        return Err(match error { Some(e) => e.to_string(), None => "temporary allocation failed".to_string() });
    }
    match host { Some(t) => Ok(t), None => Err("temporary allocation was not published".to_string()) }
}

pub fn terminal_once<T,F:FnOnce()->Result<T,String>>(slot:&mut Option<T>, read:F)
    -> (out:Result<(),String>)
    requires read.requires(()),
    ensures if old(slot).is_some() { *final(slot) == *old(slot) && out.is_err()
        && out->Err_0@ == "temporary directory already has a terminal handoff"@ }
        else { match out {
            Ok(()) => final(slot).is_some() && read.ensures((),Ok(final(slot)->Some_0)),
            Err(e) => final(slot).is_none() && read.ensures((),Err(e)),
        } },
{
    if slot.is_some() { return Err("temporary directory already has a terminal handoff".to_string()); }
    let terminal = read()?;
    *slot=Some(terminal);
    Ok(())
}

/// Keep the allocation lease until the store is saved and closed.
pub fn publish_terminal<S,L,E,F:FnOnce(S)->Result<(),E>>(store:S,lease:&mut Option<L>,save:F)
    -> (out:Result<(),E>)
    requires save.requires((store,)),
    ensures save.ensures((store,),out),
        *final(lease) == if out.is_ok() { None } else { *old(lease) },
{
    save(store)?;
    *lease=None;
    Ok(())
}

pub fn staged_binding(schema:&str, owner:bool, address:bool) -> (out:Result<(),&'static str>)
    ensures out == if schema@ == "chrono-retained-producer-object/v1"@ && owner && address { Ok(()) }
        else { Err("staged metadata retirement binding differs") },
{
    if schema != "chrono-retained-producer-object/v1" || !owner || !address {
        return Err("staged metadata retirement binding differs");
    }
    Ok(())
}

pub fn staged_rights<L,G,E,F:FnOnce()->Result<Option<G>,E>>(lease:Result<Option<L>,E>, gate:F)
    -> (out:Result<Option<(L,G)>,E>)
    requires gate.requires(()),
    ensures match lease {
        Err(e) => out == Err(e), Ok(None) => out == Ok(None),
        Ok(Some(l)) => match out {
            Err(e) => gate.ensures((),Err(e)), Ok(None) => gate.ensures((),Ok(None)),
            Ok(Some((held,g))) => l == held && gate.ensures((),Ok(Some(g))),
        },
    },
{
    let Some(held)=lease? else { return Ok(None); };
    let Some(g)=gate()? else { return Ok(None); };
    Ok(Some((held,g)))
}

/// The filesystem supplies finite observations in depth-first order.
/// A missing row ends only the current directory, not the whole scan.
pub trait DirectoryStack<T,D> {
    spec fn pending(&self)->Seq<Option<T>>;
    spec fn depth(&self)->nat;
    fn open(&self)->(yes:bool)
        ensures yes == (self.depth()>0);
    fn read(&mut self)->(row:Option<T>)
        requires old(self).depth()>0,
        ensures old(self).pending().len()>0, row == old(self).pending()[0],
            final(self).pending()==old(self).pending().drop_first(), final(self).depth()==old(self).depth();
    fn descend(&mut self,dir:D)
        ensures final(self).depth()==old(self).depth()+1, final(self).pending()==old(self).pending();
    fn ascend(&mut self)
        requires old(self).depth()>0,
        ensures final(self).depth()+1==old(self).depth(), final(self).pending()==old(self).pending();
}

#[verifier::prophetic]
pub open spec fn walked<S,T,D,E,F:Fn(S,T)->Result<Option<(S,Option<D>)>,E>>(
    rows:Seq<Option<T>>, start:S, depth:nat, states:Seq<(S,nat)>, visit:F) -> bool {
    0 < states.len() <= rows.len()+1 && states[0]==(start,depth) &&
    forall|i:int| 0<=i<states.len()-1 ==> {
        let (s,n)=states[i];
        let (t,m)=#[trigger] states[i+1];
        n>0 && match rows[i] {
            None => s==t && m+1==n,
            Some(row) => (m==n && visit.ensures((s,row),Ok(Some((t,None))))) ||
                (m==n+1 && exists|dir:D| #[trigger] visit.ensures((s,row),Ok(Some((t,Some(dir)))))),
        }
    }
}

pub fn scan_tree<S,T,D,E,I:DirectoryStack<T,D>,F:Fn(S,T)->Result<Option<(S,Option<D>)>,E>>(
    stack:I,start:S,visit:F) -> (out:Result<Option<S>,E>)
    requires forall|s:S,t:T| visit.requires((s,t)),
    ensures exists|states:Seq<(S,nat)>| #[trigger] walked(stack.pending(),start,stack.depth(),states,visit)
        && match out {
            Ok(Some(s)) => states.last()==(s,0nat),
            _ => states.last().1>0 && states.len()<=stack.pending().len()
                && match stack.pending()[states.len()-1] {
                    None => false,
                    Some(t) => visit.ensures((states.last().0,t),
                        match out { Err(e)=>Err(e), _=>Ok(None) }),
                },
        },
{
    let ghost rows=stack.pending();
    let ghost mut states=seq![(start,stack.depth())];
    let mut io=stack;
    let mut state=start;
    assert(rows.skip(0) =~= rows);
    while io.open()
        invariant rows==stack.pending(), walked(rows,start,stack.depth(),states,visit),
            states.last()==(state,io.depth()), io.pending()==rows.skip(states.len() as int - 1),
            forall|s:S,t:T| visit.requires((s,t)),
        decreases io.pending().len(),
    {
        let ghost i=states.len() as int-1;
        let ghost old_depth=io.depth();
        let ghost previous=state;
        let row=io.read();
        assert(row==rows[i]);
        match row {
            None => io.ascend(),
            Some(t) => match visit(state,t) {
                Err(e) => { assert(visit.ensures((previous,t),Err(e))); return Err(e); },
                Ok(None) => { assert(visit.ensures((previous,t),Ok(None))); return Ok(None); },
                Ok(Some((next,child))) => {
                    assert(visit.ensures((previous,t),Ok(Some((next,child)))));
                    state=next;
                    if let Some(dir)=child {
                        assert(visit.ensures((previous,t),Ok(Some((next,Some(dir))))));
                        io.descend(dir);
                        assert(exists|d:D| #[trigger] visit.ensures((previous,t),Ok(Some((next,Some(d))))));
                    }
                },
            },
        }
        proof {
            assert(states[i]==(previous,old_depth));
            assert(old_depth>0);
            assert(match rows[i] {
                None=>state==previous && io.depth()+1==old_depth,
                Some(t)=>(io.depth()==old_depth && visit.ensures((previous,t),Ok(Some((state,None))))) ||
                    (io.depth()==old_depth+1 && exists|d:D| #[trigger] visit.ensures((previous,t),Ok(Some((state,Some(d)))))),
            });
            let prev=states;
            states=states.push((state,io.depth()));
            assert forall|j:int| 0<=j<=i implies {
                let (s,n)=states[j];
                let (u,m)=#[trigger] states[j+1];
                n>0 && match rows[j] {
                    None=>s==u && m+1==n,
                    Some(t)=>(m==n && visit.ensures((s,t),Ok(Some((u,None))))) ||
                        (m==n+1 && exists|dir:D| #[trigger] visit.ensures((s,t),Ok(Some((u,Some(dir)))))),
                }
            } by {
                if j<i { assert(prev[j+1]==states[j+1]); }
            }
            assert(io.pending() =~= rows.skip(i+1));
        }
    }
    Ok(Some(state))
}
pub fn idle_member(volume:bool,git:bool) -> (allowed:bool)
    ensures allowed == (volume && !git),
{
    volume && !git
}

pub fn idle_child<D,E,F:FnOnce()->Result<D,E>>(directory:bool,file:bool,link:bool,read:F)
    -> (out:Result<Option<Option<D>>,E>)
    requires read.requires(()),
    ensures if directory { match out {
        Ok(Some(Some(d)))=>read.ensures((),Ok(d)), Err(e)=>read.ensures((),Err(e)), _=>false,
    } } else {out == if file || link { Ok(Some(None)) } else { Ok(None) }},
{
    if directory { return Ok(Some(Some(read()?))); }
    if file || link { Ok(Some(None)) } else { Ok(None) }
}

pub fn disposal_intent(digest:bool,schema:&str,path:bool,identity:bool,birth:bool,terminal:bool)
    -> (valid:bool)
    ensures valid == (digest && schema@ == "chrono-rolling-directory-disposal/v1"@ &&
        path && identity && birth && terminal),
{
    digest && schema == "chrono-rolling-directory-disposal/v1" && path && identity && birth && terminal
}

pub fn physical_allocation<F:FnOnce()->Result<bool,String>>(missing_after_intent:bool,disposed:bool,same:F)
    -> (out:Result<(),String>)
    requires same.requires(()),
    ensures if missing_after_intent { out == Ok(()) }
        else if disposed {out.is_err() && out->Err_0@ == "disposed rolling directory has reappeared"@}
        else { match out {
            Ok(())=> same.ensures((),Ok(true)),
            Err(e)=>same.ensures((),Err(e)) || (same.ensures((),Ok(false)) &&
                e@ == "producer artifact identity changed; preserve object"@),
        }},
{
    if missing_after_intent { return Ok(()); }
    if disposed { return Err("disposed rolling directory has reappeared".to_string()); }
    if !same()? { return Err("producer artifact identity changed; preserve object".to_string()); }
    Ok(())
}

pub fn diagnostic_lease<L,F:FnOnce(&L)->Result<(),String>>(held:Option<L>,stable:F)
    -> (out:Result<L,String>)
    requires forall|l:&L| stable.requires((l,)),
    ensures match held {
        None=>out.is_err() && out->Err_0@ == "allocation is being recovered"@,
        Some(l)=> (out==Ok(l) && stable.ensures((&l,),Ok(()))) ||
            (out.is_err() && stable.ensures((&l,),Err(out->Err_0))),
    },
{
    let Some(lease)=held else { return Err("allocation is being recovered".to_string()); };
    stable(&lease)?;
    Ok(lease)
}

pub fn allow_missing<F:FnOnce()->bool>(not_found:bool,intent:bool,err:String,recheck:F)
    -> (out:Result<bool,String>)
    requires recheck.requires(()),
    ensures if not_found && intent {out.is_ok() && recheck.ensures((),out->Ok_0)} else {out==Err(err)},
{
    if not_found && intent { Ok(recheck()) } else { Err(err) }
}

pub fn before_unlink<S:FnOnce()->Result<(),String>,I:FnOnce()->Result<bool,String>>(
    same_record:bool,source:S,idle:I) -> (out:Result<(),String>)
    requires source.requires(()),idle.requires(()),
    ensures if !same_record {out.is_err() && out->Err_0@ == "rolling allocation references changed before deletion"@}
        else {(out.is_err() && source.ensures((),out)) ||
            (source.ensures((),Ok(())) && match out {
                Ok(())=>idle.ensures((),Ok(true)),
                Err(e)=>idle.ensures((),Err(e)) || (idle.ensures((),Ok(false)) &&
                    e@ == "temporary allocation changed during disposal"@),
            })},
{
    if !same_record { return Err("rolling allocation references changed before deletion".to_string()); }
    source()?;
    if !idle()? { return Err("temporary allocation changed during disposal".to_string()); }
    Ok(())
}

pub fn trash_owner<W:FnOnce()->Result<(),String>,R:FnOnce()->Result<Vec<u8>,String>,
    V:FnOnce(&Vec<u8>)->Result<bool,String>>(fresh:bool,write:W,read:R,verify:V)
    -> (out:Result<Vec<u8>,String>)
    requires write.requires(()),read.requires(()),forall|b:&Vec<u8>|verify.requires((b,)),
    ensures (fresh && out.is_err() && write.ensures((),Err(out->Err_0))) ||
        ((!fresh || write.ensures((),Ok(()))) && ((out.is_err() && read.ensures((),out)) ||
            (exists|bytes:Vec<u8>| #[trigger] read.ensures((),Ok(bytes)) && match out {
                Ok(b)=>b==bytes && verify.ensures((&bytes,),Ok(true)),
                Err(e)=>verify.ensures((&bytes,),Err(e)) || (verify.ensures((&bytes,),Ok(false)) &&
                    e@ == "metadata disposal namespace differs"@),
            }))),
{
    if fresh { write()?; }
    let bytes=read()?;
    if !verify(&bytes)? { return Err("metadata disposal namespace differs".to_string()); }
    Ok(bytes)
}

pub fn trash_entry(directory:bool,file:bool,symlink:bool) -> (out:Result<bool,&'static str>)
    ensures out == if directory { Ok(true) } else if file || symlink { Ok(false) }
        else { Err("special file in metadata disposal namespace") },
{
    if directory { return Ok(true); }
    if file || symlink { Ok(false) } else { Err("special file in metadata disposal namespace") }
}

pub fn retirement_ready<F:FnOnce()->bool>(disposed:bool,released:bool,present:F) -> (ok:bool)
    requires present.requires(()),
    ensures if disposed && released {present.ensures((),!ok)} else {!ok},
{
    disposed && released && !present()
}

pub fn stage_retirement<R:FnOnce()->Result<bool,String>,W:FnOnce()->Result<(),String>,A:FnOnce()->bool>(
    staged:bool,record:R,publish:W,active:A) -> (out:Result<(),String>)
    requires record.requires(()),publish.requires(()),active.requires(()),
    ensures if staged { match out {
        Ok(())=>active.ensures((),false),
        Err(e)=>active.ensures((),true) && e@ == "retired allocation has an active declaration"@,
    }} else {
        (out.is_err() && record.ensures((),Err(out->Err_0))) ||
        (record.ensures((),Ok(false)) && out.is_err() && out->Err_0@ == "allocation record changed before metadata retirement"@) ||
        (record.ensures((),Ok(true)) && publish.ensures((),out))
    },
{
    if staged {
        if active() { return Err("retired allocation has an active declaration".to_string()); }
        return Ok(());
    }
    if !record()? { return Err("allocation record changed before metadata retirement".to_string()); }
    publish()
}

pub fn publish_retired<P:FnOnce()->Result<(),String>,I:FnOnce()->Result<bool,String>>(
    current:Result<Vec<u8>,String>, expected:&[u8], publish:P, identity:I)
    -> (out:Result<bool,String>)
    requires publish.requires(()), identity.requires(()),
    ensures match current {
        Err(e)=>out==Err(e),
        Ok(bytes)=>if bytes@!=expected@ {
            out.is_err() && out->Err_0@=="metadata disposal owner changed"@
        } else {
            (out.is_err() && publish.ensures((),Err(out->Err_0))) ||
                (publish.ensures((),Ok(())) && identity.ensures((),out))
        },
    },
{
    if !equal_bytes(current?.as_slice(),expected) { return Err("metadata disposal owner changed".to_string()); }
    publish()?;
    identity()
}

pub fn finish_retirement<G,W:FnOnce()->Result<(),String>,A:FnOnce()->bool>(
    same:bool,guard:&mut Option<G>,remove:W,absent:A) -> (out:Result<(),String>)
    requires remove.requires(()), absent.requires(()),
    ensures if !same { *final(guard)==*old(guard) && out.is_err() && out->Err_0@ == "retired metadata identity changed"@ }
        else {final(guard).is_none() && ((out.is_err() && remove.ensures((),out)) ||
            (remove.ensures((),Ok(())) && match out {
                Ok(())=>absent.ensures((),true),
                Err(e)=>absent.ensures((),false) && e@ == "metadata disposal absence not established"@,
            }))},
{
    if !same { return Err("retired metadata identity changed".to_string()); }
    *guard=None;
    remove()?;
    if !absent() { return Err("metadata disposal absence not established".to_string()); }
    Ok(())
}

enum RetirementOutcome {
    RetainedUntil(u64),
    DisposalBusy,
    Disposed,
}

impl RetirementOutcome {
    fn recovery_increment(self) -> (count: usize)
        ensures count == if self == RetirementOutcome::Disposed { 1usize } else { 0usize },
    {
        match self {
            Self::Disposed => 1,
            Self::RetainedUntil(_) | Self::DisposalBusy => 0,
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
use super::*;

#[cfg(not(verus_keep_ghost))]
struct Levels(Vec<fs::ReadDir>);

#[cfg(not(verus_keep_ghost))]
impl DirectoryStack<std::io::Result<fs::DirEntry>, fs::ReadDir> for Levels {
    // verus-boundary 97dfeb0a79ec8f422df3d5806a520b9f84d44f8227dcdcbdd4733c332bc7e91d Observe whether the native directory stack has a current level.
    fn open(&self) -> bool {
        !self.0.is_empty()
    }
    // verus-boundary b9a7c44964d9e8f5b67ffe026a6bc02fd458f67d2765cb6031edb3efef6b7611 Read one entry or end marker from the top native ReadDir.
    fn read(&mut self) -> Option<std::io::Result<fs::DirEntry>> {
        self.0.last_mut().unwrap().next()
    }
    // verus-boundary 77c30478bf7c138cc8180bbc9fc306adb56267f36add56fcf58180dc8df8bf31 Push the opened child iterator requested by scan_tree.
    fn descend(&mut self, dir: fs::ReadDir) {
        self.0.push(dir);
    }
    // verus-boundary b7201c1defc02b68a0446ca453fb9fc03990b2416224f914548f4c752e72307d Pop the exhausted directory requested by scan_tree.
    fn ascend(&mut self) {
        self.0.pop();
    }
}

/// Caller holds the producer's exclusive lease. Keep one iterator per level,
/// never follow links or take custody of a nested checkout or another volume.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 6f48ebe63eb43f2ce65efc5ecaf693e6ff1b119b652dba7c2e981b9038cda821 Provide filesystem and clock observations to scan_tree, idle_member and idle_child without following links.
pub fn idle_seconds(path: &Path) -> std::io::Result<Option<u64>> {
    use std::os::unix::fs::MetadataExt;
    let root = fs::symlink_metadata(path)?;
    if !root.is_dir() {
        return Ok(None);
    }
    let latest = root.modified()?;
    let observed = scan_tree(
        Levels(vec![fs::read_dir(path)?]),
        latest,
        |latest, entry| {
            let entry = entry?;
            let meta = entry.metadata()?;
            if !idle_member(
                meta.dev() == root.dev(),
                entry
                    .file_name()
                    .eq_ignore_ascii_case(std::ffi::OsStr::new(".git")),
            ) {
                return Ok::<_, std::io::Error>(None);
            }
            let latest = latest.max(meta.modified()?);
            Ok(
                idle_child(meta.is_dir(), meta.is_file(), meta.is_symlink(), || {
                    fs::read_dir(entry.path())
                })?
                .map(|child| (latest, child)),
            )
        },
    )?;
    Ok(observed
        .and_then(|latest| latest.elapsed().ok())
        .map(|age| age.as_secs()))
}

verus! {
#[cfg_attr(not(verus_keep_ghost), derive(Clone, serde::Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub struct Policy {
    success_keep_seconds: u64,
    failure_keep_seconds: u64,
    interrupted_keep_seconds: u64,
    metadata_keep_seconds: u64,
}

impl Policy {
    // Physical retention starts at the terminal observation when present.
    // The birth cap only applies to metadata retirement.
    fn admit_disposal<L,I:super::Releases,C:FnOnce()->Result<u64,String>>(
        &self, born:u64, terminal:Option<(u64,bool)>, diagnostics:bool,
        consumers:I, held:Option<L>, clock:C,
    ) -> (out:Result<Option<(u64,L)>,String>)
        requires physical_deadline(born,terminal,diagnostics,self.success_keep_seconds,
            self.failure_keep_seconds,self.interrupted_keep_seconds) <= u64::MAX as int
            ==> clock.requires(()),
        ensures ({
            let deadline = physical_deadline(born,terminal,diagnostics,self.success_keep_seconds,
                self.failure_keep_seconds,self.interrupted_keep_seconds);
            if deadline > u64::MAX as int {
                out.is_err() && out->Err_0@ == "temporary expiry overflow"@
            } else {
                match out {
                    Err(e) => clock.ensures((),Err(e)),
                    Ok(admitted) => exists|time:u64| #[trigger] clock.ensures((),Ok(time))
                        && admitted == if time as int >= deadline && !consumers.remaining().contains(false) {
                            match held { Some(lease) => Some((deadline as u64,lease)), None => None }
                        } else { None },
                }
            }
        }),
    {
        let expires = match physical_expiry(born,terminal,diagnostics,self.success_keep_seconds,
            self.failure_keep_seconds,self.interrupted_keep_seconds) {
            Ok(time) => time,
            Err(error) => return Err(error.to_string()),
        };
        let released = super::all_released(consumers);
        let expired = reached_deadline(clock(),expires)?;
        if !rolling_disposal(true,expired,released,held.is_some()) { return Ok(None); }
        Ok(Some((expires,held.unwrap())))
    }
}
}

#[cfg(not(verus_keep_ghost))]
impl Policy {
    // verus-boundary 1997275ec6e919602f563c73a2e5ba5f0bcdca73d54ac34135ffd9dfd3ea17f5 Feed the wall clock and interruption policy to rolling_deadline without a cap.
    pub fn birth_window(&self) -> Result<(u64, u64), String> {
        let born_at = now()?;
        let deadline = rolling_deadline(
            born_at,
            self.interrupted_keep_seconds,
            None,
            "rolling birth deadline overflow",
        )?;
        Ok((born_at, deadline))
    }
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub(super) struct Terminal {
    observed_at: u64,
    failed: bool,
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub(super) struct Directory {
    pub(super) metadata: String,
    pub(super) metadata_identity: String,
    pub(super) born_at: u64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(super) deadline: Option<u64>,
    pub(super) diagnostics: bool,
    pub(super) terminal: Option<Terminal>,
    pub(super) disposal_intent: Option<Receipt>,
    pub(super) disposed: bool,
    pub(super) disposed_at: Option<u64>,
}

#[cfg(not(verus_keep_ghost))]
impl Directory {
    // verus-boundary d801570a1bbf37486eaa40f25cc4330efa86aac686a90b9253d49c7fb0c02c2c Bind rolling_deadline to the recorded optional birth cap.
    fn expires(&self, since: u64, keep: u64) -> Result<u64, String> {
        rolling_deadline(since, keep, self.deadline, "rolling expiry overflow")
            .map_err(String::from)
    }
}

#[derive(Clone)]
#[cfg(not(verus_keep_ghost))]
pub(super) struct Owner {
    root: PathBuf,
    config_path: String,
    producer: String,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2e73c5a413db48282710ffde40a09cdd08e2406f17069ea61910d4df607ffa61 Read native UNIX seconds and propagate clock errors.
pub(super) fn now() -> Result<u64, String> {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs())
        .map_err(|e| e.to_string())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d241ae160a14c013ce3e6d00b99ee9a99c39d1162a47cc06ce309b2b8be27738 Use disposal_intent and physical_allocation with native metadata addresses, receipt bytes and filesystem identities.
pub(super) fn physical_stable(directory: &Path, object: &Object) -> Result<(), String> {
    let path = no_symlink_parents(directory, &object.path)?;
    let mut missing = false;
    if let Some(rolling) = &object.rolling {
        if rolling.metadata != format!("rolling-metadata/{}", sha256(object.path.as_bytes()))
            || directory_id(&no_symlink_parents(directory, &rolling.metadata)?)?
                != rolling.metadata_identity
        {
            return Err("rolling directory metadata differs; preserve allocation".into());
        }
        if let Some(receipt) = &rolling.disposal_intent {
            let bytes = fs::read(no_symlink_parents(directory, &receipt.path)?)
                .map_err(|e| e.to_string())?;
            let intent = json(&bytes)?;
            if !disposal_intent(
                sha256(&bytes) == receipt.sha256,
                intent["schema"].as_str().unwrap_or_default(),
                intent["path"] == object.path,
                intent["identity"] == object.identity,
                intent["birth"] == value!(object.intent),
                intent["terminal"] == value!(rolling.terminal),
            ) {
                return Err("rolling directory disposal binding changed".into());
            }
            missing = matches!(fs::symlink_metadata(&path),Err(e) if e.kind()==std::io::ErrorKind::NotFound);
        }
    }
    physical_allocation(
        missing,
        object.rolling.as_ref().is_some_and(|d| d.disposed),
        || Ok(directory_id(&path)? == object.identity),
    )
}

#[cfg(not(verus_keep_ghost))]
impl TemporaryHost {
    /// Resolve one committed owner snapshot after the original test child joins,
    /// then inspect every requested store under its own existing exclusion.
    #[cfg(feature = "producer-birth-test")]
    #[doc(hidden)]
    // verus-boundary 7b197368782160620866b51b0bb63af106185f9f5a3406e9dc2d9e9558e4cee6 Resolve registered stores and visit_producer_stores under each native store exclusion.
    pub fn retired_registered_fixture_stores(
        host_root: &Path,
        config_path: &str,
        producers: &[&str],
    ) -> Result<bool, String> {
        let stores = RetainedArtifact::resolve_stores(host_root, config_path, producers, true)?;
        super::visit_producer_stores((), &stores, &|(), index, (directory, _, _)| {
            ((), Self::retired_fixture_store(directory, producers[index]))
        })
        .1
    }

    /// Read the existing producer's retirement state for its private test owner.
    /// The caller must first join all allocators. This neither retires an object
    /// nor grants deletion rights over a shared store or any enclosing checkout.
    #[cfg(feature = "producer-birth-test")]
    #[doc(hidden)]
    // verus-boundary d63bdd33ccb155f6746702de19e34a2abc5bd85a9b602c5cc87d3ec0ddea6bfe Feed private fixture entries and types to scan_tree, producer_namespace_member, walk_directory and producer_namespace_retired.
    pub fn retired_fixture_store(directory: &Path, producer: &str) -> Result<bool, String> {
        match fs::symlink_metadata(directory) {
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(true),
            Err(error) => return Err(error.to_string()),
            Ok(kind) if !kind.is_dir() || kind.file_type().is_symlink() => {
                return Err("fixture producer namespace is not a physical directory".into());
            }
            Ok(_) => (),
        }
        let Some(gate) = DirectoryGate::available(directory)? else {
            return Ok(false);
        };
        let store = Store::open(directory, producer, false)?;
        let (objects, errors) = store.records()?;
        if !errors.is_empty() {
            return Err("fixture producer registrations are unknown".into());
        }
        let levels = Levels(vec![fs::read_dir(directory).map_err(|e| e.to_string())?]);
        let Some((metadata_empty, members_known)) = scan_tree(
            levels,
            (true, true),
            |(mut metadata_empty, mut members_known), entry| {
                let entry = entry.map_err(|e| e.to_string())?;
                let kind = entry.file_type().map_err(|e| e.to_string())?;
                use crate::verified_lifecycle::{
                    ProducerNamespaceMember, producer_namespace_member,
                };
                let name = entry.file_name();
                let member = name
                    .to_str()
                    .map(producer_namespace_member)
                    .unwrap_or(ProducerNamespaceMember::Unknown);
                match member {
                    ProducerNamespaceMember::Owner => members_known &= kind.is_file(),
                    ProducerNamespaceMember::Records => members_known &= kind.is_dir(),
                    ProducerNamespaceMember::Metadata => {
                        if !kind.is_dir() {
                            return Ok::<_, String>(None);
                        }
                        metadata_empty &= fs::read_dir(entry.path())
                            .map_err(|e| e.to_string())?
                            .next()
                            .transpose()
                            .map_err(|e| e.to_string())?
                            .is_none();
                    }
                    ProducerNamespaceMember::Disposals if kind.is_dir() => {
                        let (trash, _) = trash(&store)?;
                        let entries = fs::read_dir(trash).map_err(|e| e.to_string())?;
                        metadata_empty = super::super::retirement::walk_directory(
                            super::super::retirement::Entries(entries),
                            metadata_empty,
                            |empty, pending| {
                                let pending = pending.map_err(|e| e.to_string())?;
                                Ok(empty & (pending.file_name() == "owner.json"))
                            },
                        )?;
                    }
                    _ => members_known = false,
                }
                Ok(Some(((metadata_empty, members_known), None)))
            },
        )?
        else {
            return Ok(false);
        };
        gate.stable()?;
        store.owner_stable()?;
        Ok(crate::verified_lifecycle::producer_namespace_retired(
            objects.is_empty(),
            metadata_empty,
            members_known,
        ))
    }

    /// 由现役宿主政策取得整个临时目录的所有权，不接管已有分配。
    // verus-boundary 2d4cb96142f99b3a840dcd8aa72dd3c24e58ac12dad53bf0f318bfa84d0006ab Bind loaded_index, allocate_owned and allocation_report to the adopted producer, stable inputs and native publication result.
    pub fn registered_allocate(
        host_root: &Path,
        config_path: &str,
        producer: &str,
        prefix: &str,
    ) -> Result<Self, String> {
        let root = fs::canonicalize(host_root).map_err(|e| e.to_string())?;
        let (config, bytes) = crate::configuration(&root, config_path)?;
        let mut allocated = None;
        let report = start::with_report(
            &root,
            config_path,
            config,
            &bytes,
            "producer-allocation",
            "allocated",
            |r, _, report| {
                let inputs = PolicyInputs::load(r, &root, config_path, &bytes)?
                    .ok_or("temporary allocation owner is not adopted")?;
                let producers = &inputs.policy.retained_producers;
                let index = loaded_index(producers.len(), |i| {
                    let p = &producers[i];
                    p.id == producer && p.temporary
                })
                .ok_or("whole temporary directory ownership is not adopted")?;
                let declaration = &producers[index];
                inputs.stable(r)?;
                let allocation = Self::allocate_owned(
                    &declaration.directory(&inputs.policy.coordinator_root)?,
                    producer,
                    &declaration.generated_outputs,
                    prefix,
                    Some((
                        Owner {
                            root: inputs.policy.coordinator_root.clone(),
                            config_path: inputs.config_path.clone(),
                            producer: producer.into(),
                        },
                        declaration
                            .rolling_directory
                            .as_ref()
                            .ok_or("whole temporary directory ownership is not adopted")?,
                    )),
                )?;
                report["allocation"] = value!(allocation.path());
                allocated = Some(allocation);
                inputs.stable(r)
            },
        )?;
        allocation_report(
            report["status"] == "allocated",
            report["error"].as_str(),
            allocated,
        )
    }

    /// 调用方已加入自身任务并结束原件消费；失败现场按宿主期限保留。
    /// 不改变工作树任务的终态，也不据句柄消失推断测试成功。
    // verus-boundary b675f5f249c2974c24f2e57faa5be9c043f92f440d6ab3c2d0998b3416ab2861 Use loaded_index, stable_allocation, terminal_once and publish_terminal before the native maintenance request.
    pub fn finish(&mut self, failed: bool) -> Result<Value, String> {
        let owner = self
            .owner
            .clone()
            .ok_or("allocation has no whole-directory ownership")?;
        let path = self
            .path
            .file_name()
            .and_then(|s| s.to_str())
            .ok_or("allocation name UTF8")?
            .to_owned();
        let (config, bytes) = crate::configuration(&owner.root, &owner.config_path)?;
        start::with_report(
            &owner.root,
            &owner.config_path,
            config,
            &bytes,
            "producer-finish",
            "finished",
            |r, _, report| {
                let inputs = PolicyInputs::load(r, &owner.root, &owner.config_path, &bytes)?
                    .ok_or("temporary allocation owner is not adopted")?;
                let producers = &inputs.policy.retained_producers;
                let index = loaded_index(producers.len(), |i| {
                    let p = &producers[i];
                    p.id == owner.producer && p.rolling_directory.is_some()
                })
                .ok_or("rolling directory policy is no longer adopted")?;
                let declaration = &producers[index];
                let directory = declaration.directory(&inputs.policy.coordinator_root)?;
                let mut store = Store::open(&directory, &owner.producer, false)?;
                let i = store.load(&path)?;
                store.stable(&store.state.objects[i])?;
                stable_allocation(self.lease.as_ref(), Lease::stable)?;
                inputs.stable(r)?;
                let record = Arc::make_mut(&mut store.state.objects[i]);
                let rolling = record
                    .rolling
                    .as_mut()
                    .ok_or("whole-directory birth missing")?;
                terminal_once(&mut rolling.terminal, || {
                    Ok(Terminal {
                        observed_at: now()?,
                        failed,
                    })
                })?;
                publish_terminal(store, &mut self.lease, |mut store| store.save(i))?;
                report["producer_objects"] = value!([]);
                report["maintenance_request"] =
                    super::super::service::handoff(&inputs, "producer-finish");
                report["disposal"] = value!("not-attempted");
                Ok(())
            },
        )
    }

    /// 生产者声明有限诊断用途，不建立需要人工释放的永久引用。
    // verus-boundary 9f89db26b37b48a2c4130e380ef709bc1980034cdea70f61b6d7cf94620fb8bc Forward the owned allocation to registered retention after stable_allocation.
    pub fn retain_diagnostic(&self) -> Result<(), String> {
        let owner = self
            .owner
            .as_ref()
            .ok_or("finite diagnostic retention requires whole-directory ownership")?;
        let directory = self.path.parent().ok_or("allocation parent")?;
        stable_allocation(self.lease.as_ref(), Lease::stable)?;
        Self::retain_registered_diagnostic(directory, &owner.producer, &self.path)
    }

    // verus-boundary 5da865980e6cde8fe0f6814173ec78abfaa99962019bd902029d808a2d0c2bf9 Use diagnostic_lease before marking and saving the bound rolling registration.
    pub fn retain_registered_diagnostic(
        directory: &Path,
        producer: &str,
        allocation: &Path,
    ) -> Result<(), String> {
        let relative = allocation
            .strip_prefix(directory)
            .map_err(|e| e.to_string())?;
        let name = relative.to_str().ok_or("allocation UTF8")?;
        let mut store = Store::open(directory, producer, false)?;
        let i = store.load(name)?;
        store.stable(&store.state.objects[i])?;
        let binding = store.state.objects[i]
            .cache_lease
            .as_ref()
            .ok_or("allocation lease missing")?;
        let _held = diagnostic_lease(
            Lease::acquire(
                &no_symlink_parents(directory, &binding.path)?,
                Some(&binding.id),
                false,
                false,
                None,
            )?,
            Lease::stable,
        )?;
        Arc::make_mut(&mut store.state.objects[i])
            .rolling
            .as_mut()
            .ok_or("whole directory ownership missing")?
            .diagnostics = true;
        store.save(i)
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 7c01330556f57f81f8ea857d05967de0dc941d4f944a3aacd28b5d755c6be1d5 Supply the recorded terminal, diagnostic flag, consumers, lease and clock to Policy::admit_disposal before reopening the store and checking source and staged receipts.
pub(super) fn drain(
    policy: &ProducerPolicy,
    inputs: &PolicyInputs,
    r: &mut Runner,
    directory: &Path,
    object: &Object,
    held: Option<&Lease>,
) -> Result<Value, String> {
    let rolling = object
        .rolling
        .as_ref()
        .ok_or("rolling directory birth missing")?;
    let protected = |reason: &str| value!({"status":"protected","reason":reason});
    let Some(retention) = policy.rolling_directory.as_ref() else {
        return Ok(protected("whole-directory policy is no longer adopted"));
    };
    let Some((expires, held)) = retention.admit_disposal(
        rolling.born_at,
        rolling.terminal.as_ref().map(|t| (t.observed_at, t.failed)),
        rolling.diagnostics,
        object.consumers.values(),
        held,
        now,
    )?
    else {
        return Ok(protected(
            "retention window, live capability or unreleased actual consumer",
        ));
    };
    let mut store = Store::open(directory, &policy.id, false)?;
    let i = store.load(&object.path)?;
    store.stable(&store.state.objects[i])?;
    if value!(store.state.objects[i]) != value!(object) {
        return Err("rolling allocation changed before disposal".into());
    }
    if rolling.disposed {
        return Ok(
            value!({"status":"already-disposed","physical_absence":"verified",
            "metadata":retire(policy, inputs, r, &mut store, object, held, false)?.into_report()}),
        );
    }
    let allocation = directory.join(&object.path);
    let idle = || match idle_seconds(&allocation) {
        Ok(age) => Ok(temporary_idle(age, 0)),
        Err(e) => allow_missing(
            e.kind() == std::io::ErrorKind::NotFound,
            rolling.disposal_intent.is_some(),
            e.to_string(),
            || matches!(fs::symlink_metadata(&allocation),Err(missing) if missing.kind()==std::io::ErrorKind::NotFound),
        ),
    };
    if !idle()? {
        return Ok(protected("recent directory activity or unsafe member"));
    }
    if rolling.disposal_intent.is_none() {
        let intent = Store::receipt_in(
            directory,
            &format!("{}/disposal-intent", rolling.metadata),
            &value!({"schema":"chrono-rolling-directory-disposal/v1","path":object.path,
                "identity":object.identity,"birth":object.intent,"terminal":rolling.terminal,
                "policy_sha256":sha256(&inputs.policy_bytes)}),
        )?;
        Arc::make_mut(&mut store.state.objects[i])
            .rolling
            .as_mut()
            .unwrap()
            .disposal_intent = Some(intent);
        store.save(i)?;
    }
    let current = store.state.objects[i].clone();
    let record_path = no_symlink_parents(directory, &Store::record_name(&object.path)?)?;
    let record = fs::read(&record_path).map_err(|e| e.to_string())?;
    let name = allocation
        .strip_prefix(&inputs.policy.coordinator_root)
        .map_err(|e| e.to_string())?
        .to_str()
        .ok_or("rolling path UTF8")?
        .to_owned();
    let mut result = value!({"automatic_cleanup":true,"artifact_disposals":[],
        "status":"failed","unit":"owned-directory","expires":expires});
    let effect = artifact_disposal::dispose(
        &inputs.policy.coordinator_root,
        &[name.clone()],
        std::slice::from_ref(&allocation),
        &mut result,
        || {
            inputs.stable(r)?;
            held.stable()?;
            store.stable(&current)?;
            before_unlink(
                fs::read(&record_path).map_err(|e| e.to_string())? == record,
                || crate::artifact_disposal::source_safe(r, &inputs.policy.coordinator_root, &name),
                idle,
            )?;
            held.stable()?;
            store.stable(&current)
        },
    );
    match effect {
        Ok(()) => {
            let completed = Arc::make_mut(&mut store.state.objects[i])
                .rolling
                .as_mut()
                .unwrap();
            completed.disposed = true;
            completed.disposed_at = Some(now()?);
            store.save(i)?;
            result["status"] = value!("disposed");
            let completed = store.state.objects[i].clone();
            result["metadata"] =
                retire(policy, inputs, r, &mut store, &completed, held, false)?.into_report();
        }
        Err(error) => result["error"] = value!(error),
    }
    Ok(result)
}

// A constant owner declaration gives this staging directory one narrow purpose:
// complete removal of already retired producer metadata. No per-file catalogue.
#[cfg(not(verus_keep_ghost))]
// verus-boundary a5e51b9eedef0ed3bfaf72c360bae91a80a1460c087ad0bd286b227dd0a6d12b Use trash_owner with create_dir outcomes, exclusive owner publication and byte readback.
fn trash(store: &Store) -> Result<(PathBuf, Vec<u8>), String> {
    let path = no_symlink_parents(&store.directory, "rolling-disposals")?;
    let fresh = match fs::create_dir(&path) {
        Ok(()) => true,
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => false,
        Err(e) => return Err(e.to_string()),
    };
    let expected = value!({"schema":"chrono-producer-metadata-disposal/v1",
        "identity":directory_id(&path)?,"owner_sha256":sha256(&store.owner_bytes),
        "children":"exclusively-retired-metadata"});
    let declaration = path.join("owner.json");
    let bytes = trash_owner(
        fresh,
        || write_json(&declaration, &expected, true).map(drop),
        || fs::read(&declaration).map_err(|e| e.to_string()),
        |bytes| Ok(json(bytes)? == expected),
    )?;
    Ok((path, bytes))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f8c7ec5eeb2d52a87ad23090629db6fe2ef3c2667a81b409717c8536bd2c5189 Use walk_directory and trash_entry under the native gate with ownership checks before each removal.
fn empty_trash(store: &Store, inputs: &PolicyInputs, r: &mut Runner) -> Result<usize, String> {
    let (path, owner) = trash(store)?;
    let Some(gate) = DirectoryGate::available(&path)? else {
        return Ok(0);
    };
    let relative = path
        .strip_prefix(&inputs.policy.coordinator_root)
        .map_err(|e| e.to_string())?
        .to_str()
        .ok_or("metadata path UTF8")?;
    crate::artifact_disposal::source_safe(r, &inputs.policy.coordinator_root, relative)?;
    let entries = fs::read_dir(&path).map_err(|e| e.to_string())?;
    let (count, _) = super::super::retirement::walk_directory(
        super::super::retirement::Entries(entries),
        (0usize, r),
        |(count, r), entry| {
            let entry = entry.map_err(|e| e.to_string())?;
            if entry.file_name() == "owner.json" {
                return Ok((count, r));
            }
            inputs.stable(r)?;
            store.owner_stable()?;
            gate.stable()?;
            if fs::read(path.join("owner.json")).map_err(|e| e.to_string())? != owner {
                return Err("metadata disposal owner changed".into());
            }
            let kind = entry.file_type().map_err(|e| e.to_string())?;
            if trash_entry(kind.is_dir(), kind.is_file(), kind.is_symlink())? {
                fs::remove_dir_all(entry.path())
            } else {
                fs::remove_file(entry.path())
            }
            .map_err(|e| e.to_string())?;
            Ok((count + 1, r))
        },
    )?;
    Ok(count)
}

#[cfg(not(verus_keep_ghost))]
impl RetirementOutcome {
    // verus-boundary 892b028c02b86a604fd9f04ed5c088c0816232ada05e7f0c2f820a21c6971a80 Render the typed retirement outcome as the existing metadata report.
    fn into_report(self) -> Value {
        match self {
            Self::RetainedUntil(expires) => value!({"status":"retained","expires":expires}),
            Self::DisposalBusy => value!({"status":"retained","reason":"metadata disposal busy"}),
            Self::Disposed => value!({"status":"disposed","physical_absence":"verified"}),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 69843e05616ca14a1035f203a3a3fca24877b6e7300782e20c72935527d96c29 Use reached_deadline, retirement_ready, stage_retirement, publish_retired and finish_retirement with the recorded deadline, lease, atomic rename and final absence observation.
fn retire(
    policy: &ProducerPolicy,
    inputs: &PolicyInputs,
    r: &mut Runner,
    store: &mut Store,
    object: &Object,
    held: &Lease,
    staged: bool,
) -> Result<RetirementOutcome, String> {
    let rolling = object.rolling.as_ref().ok_or("rolling ownership missing")?;
    let retention = policy
        .rolling_directory
        .as_ref()
        .ok_or("rolling policy missing")?;
    let expires = rolling.expires(
        rolling
            .disposed_at
            .ok_or("physical disposal time missing")?,
        retention.metadata_keep_seconds,
    )?;
    if !reached_deadline(now(), expires)? {
        return Ok(RetirementOutcome::RetainedUntil(expires));
    }
    if !retirement_ready(
        rolling.disposed,
        all_released(object.consumers.values()),
        || fs::symlink_metadata(store.directory.join(&object.path)).is_ok(),
    ) {
        return Err(
            "metadata retirement requires released consumers and verified physical absence".into(),
        );
    }
    inputs.stable(r)?;
    held.stable()?;
    store.stable(object)?;
    let (trash, owner) = trash(store)?;
    let Some(gate) = DirectoryGate::available(&trash)? else {
        return Ok(RetirementOutcome::DisposalBusy);
    };
    let metadata = no_symlink_parents(&store.directory, &rolling.metadata)?;
    let archived = metadata.join("retired-record.json");
    let active = no_symlink_parents(&store.directory, &Store::record_name(&object.path)?)?;
    stage_retirement(
        staged,
        || {
            let bytes = fs::read(&active).map_err(|e| e.to_string())?;
            let declaration = json(&bytes)?;
            Ok(declaration["object"] == value!(object)
                && declaration["owner_sha256"] == sha256(&store.owner_bytes))
        },
        || crate::artifact_disposal::publish_entry(&active, &archived),
        || active.exists(),
    )?;
    inputs.stable(r)?;
    held.stable()?;
    store.stable(object)?;
    gate.stable()?;
    let destination = trash.join(sha256(object.path.as_bytes()));
    // This atomic handoff moves every receipt and the held allocation lease.
    // Interrupted physical removal is recovered by the constant namespace owner.
    let same = publish_retired(
        fs::read(trash.join("owner.json")).map_err(|e| e.to_string()),
        &owner,
        || crate::artifact_disposal::publish_entry(&metadata, &destination),
        || Ok(directory_id(&destination)? == rolling.metadata_identity),
    )?;
    finish_retirement(
        same,
        &mut store.object_guard,
        || fs::remove_dir_all(&destination).map_err(|e| e.to_string()),
        || matches!(fs::symlink_metadata(&destination),Err(e) if e.kind()==std::io::ErrorKind::NotFound),
    )?;
    Ok(RetirementOutcome::Disposed)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ff548ae73b1679f961a40183d047cc3f77838bdd6112f466e08b24cf4325f315 Walk physical metadata under both staged rights and count only completed retirement via recovery_increment.
pub(super) fn recover(
    policy: &ProducerPolicy,
    inputs: &PolicyInputs,
    r: &mut Runner,
    directory: &Path,
    report: &mut Value,
) -> Result<(), String> {
    if policy.rolling_directory.is_none() {
        return Ok(());
    }
    let mut store = Store::open(directory, &policy.id, false)?;
    let removed = empty_trash(&store, inputs, r)?;
    let metadata = no_symlink_parents(directory, "rolling-metadata")?;
    let mut recovered = 0;
    if metadata.exists() {
        let entries = fs::read_dir(metadata).map_err(|e| e.to_string())?;
        recovered = super::super::retirement::walk_directory(
            super::super::retirement::Entries(entries),
            (0usize, &mut store, r),
            |(n, store, r), entry| {
                let entry = entry.map_err(|e| e.to_string())?;
                let record = entry.path().join("retired-record.json");
                if !record.exists() {
                    return Ok((n, store, r));
                }
                let declaration = json(&fs::read(&record).map_err(|e| e.to_string())?)?;
                let object: Object = serde_json::from_value(declaration["object"].clone())
                    .map_err(|e| e.to_string())?;
                staged_binding(
                    declaration["schema"].as_str().unwrap_or_default(),
                    declaration["owner_sha256"] == sha256(&store.owner_bytes),
                    object
                        .rolling
                        .as_ref()
                        .is_some_and(|d| directory.join(&d.metadata) == entry.path()),
                )?;
                let binding = object
                    .cache_lease
                    .as_ref()
                    .ok_or("staged allocation lease missing")?;
                let Some((held, gate)) = staged_rights(
                    Lease::acquire(
                        &no_symlink_parents(directory, &binding.path)?,
                        Some(&binding.id),
                        false,
                        true,
                        None,
                    ),
                    || DirectoryGate::available(&entry.path()),
                )?
                else {
                    return Ok((n, store, r));
                };
                store.object_guard = Some(gate);
                let outcome = retire(policy, inputs, r, store, &object, &held, true)?;
                drop(store.object_guard.take());
                Ok((n + outcome.recovery_increment(), store, r))
            },
        )?
        .0;
    }
    report["rolling_metadata"] =
        value!({"retired_namespaces_removed":removed,"interrupted_handoffs_recovered":recovered});
    Ok(())
}
