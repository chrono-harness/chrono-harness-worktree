//! Explicit per-object producer registrations; no shared mutable catalogue.
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use super::super::facts::equal_bytes;
#[cfg(not(verus_keep_ghost))]
use crate::facts::equal_bytes;
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "producer/rolling.rs"]
#[rustfmt::skip]
pub(crate) mod rolling;

#[cfg(verus_keep_ghost)]
use super::super::WaitSource;
#[cfg(not(verus_keep_ghost))]
use crate::verified_lifecycle::WaitSource;

verus! {
pub enum ProducerNamespaceMember { Owner, Records, Metadata, Disposals, Unknown }

pub fn producer_namespace_member(name: &str) -> (member: ProducerNamespaceMember)
    ensures match member {
        ProducerNamespaceMember::Owner => name@ == "objects.json"@,
        ProducerNamespaceMember::Records => name@ == "producer-records"@,
        ProducerNamespaceMember::Metadata => name@ == "rolling-metadata"@,
        ProducerNamespaceMember::Disposals => name@ == "rolling-disposals"@,
        ProducerNamespaceMember::Unknown => name@ != "objects.json"@
            && name@ != "producer-records"@ && name@ != "rolling-metadata"@
            && name@ != "rolling-disposals"@,
    },
{
    if name == "objects.json" { ProducerNamespaceMember::Owner }
    else if name == "producer-records" { ProducerNamespaceMember::Records }
    else if name == "rolling-metadata" { ProducerNamespaceMember::Metadata }
    else if name == "rolling-disposals" { ProducerNamespaceMember::Disposals }
    else { ProducerNamespaceMember::Unknown }
}

/// An enclosing fixture may retire only after the producer has retired every
/// object and metadata handoff, with no unowned member in its namespace.
pub fn producer_namespace_retired(objects_empty: bool, metadata_empty: bool,
    members_known: bool) -> (retired: bool)
    ensures retired == (objects_empty && metadata_empty && members_known),
{
    objects_empty && metadata_empty && members_known
}

/// Observe the original declarations without copying their policy or fields.
pub trait ProducerDeclarations {
    spec fn count(&self) -> nat;
    spec fn name_at(&self, index: int) -> Seq<char>;
    spec fn temporary_at(&self, index: int) -> bool;

    fn len(&self) -> (out: usize)
        ensures out == self.count();
    fn name(&self, index: usize) -> (out: &str)
        requires index < self.count(),
        ensures out@ == self.name_at(index as int);
    fn temporary(&self, index: usize) -> (out: bool)
        requires index < self.count(),
        ensures out == self.temporary_at(index as int);
}

pub enum ProducerLookupError { Missing, NotTemporary(usize) }

impl ProducerLookupError {
    pub fn message(&self) -> (out: &'static str)
        ensures out@ == match self {
            Self::Missing => "retained producer store is not declared by its owner"@,
            Self::NotTemporary(_) => "temporary producer is not prospectively adopted"@,
        },
    {
        match self {
            Self::Missing => "retained producer store is not declared by its owner",
            Self::NotTemporary(_) => "temporary producer is not prospectively adopted",
        }
    }
}

/// Preserve the first exact declaration and the existing admission error order.
pub fn find_producer_declaration<R: ProducerDeclarations>(rows: &R, producer: &str,
    temporary: bool) -> (out: Result<usize, ProducerLookupError>)
    ensures match out {
        Ok(index) => index < rows.count()
            && rows.name_at(index as int) == producer@
            && (!temporary || rows.temporary_at(index as int))
            && forall|j: int| 0 <= j < index ==> rows.name_at(j) != producer@,
        Err(ProducerLookupError::Missing) =>
            forall|j: int| 0 <= j < rows.count() ==> rows.name_at(j) != producer@
        ,
        Err(ProducerLookupError::NotTemporary(index)) => temporary && index < rows.count()
            && rows.name_at(index as int) == producer@ && !rows.temporary_at(index as int)
            && forall|j: int| 0 <= j < index ==> rows.name_at(j) != producer@,
    },
{
    let count = rows.len();
    let mut index = 0usize;
    while index < count
        invariant index <= count, count == rows.count(),
            forall|j: int| 0 <= j < index ==> rows.name_at(j) != producer@,
        decreases count - index,
    {
        if rows.name(index) == producer {
            if temporary && !rows.temporary(index) {
                return Err(ProducerLookupError::NotTemporary(index));
            }
            return Ok(index);
        }
        index += 1;
    }
    Err(ProducerLookupError::Missing)
}

#[verifier::prophetic]
pub open spec fn producer_visit_prefix<S, T, E, F>(rows: Seq<T>, states: Seq<S>,
    initial: S, visit: &F) -> bool
    where F: Fn(S, usize, &T) -> (S, Result<bool, E>),
{
    states.len() > 0 && states.len() <= rows.len() + 1 && states[0] == initial
        && forall|j: int| 0 <= j < states.len() - 1 ==> #[trigger]
            visit.ensures((states[j], j as usize, &rows[j]),
                (states[j + 1], Ok::<bool, E>(true)))
}

/// Visit every requested store in order, stopping at the first false or error.
pub fn visit_producer_stores<S, T, E, F>(state: S, rows: &[T], visit: &F)
    -> (out: (S, Result<bool, E>))
    where F: Fn(S, usize, &T) -> (S, Result<bool, E>),
    requires forall|state: S, index: usize, row: &T| visit.requires((state, index, row)),
    ensures exists|states: Seq<S>| producer_visit_prefix(rows@, states, state, visit)
        && match out.1 {
            Ok(true) => states.len() == rows.len() + 1 && out.0 == states.last(),
            _ => states.len() <= rows.len() && visit.ensures(
                (states.last(), (states.len() - 1) as usize, &rows@[states.len() - 1]), out),
        },
{
    let ghost initial = state;
    let ghost states = seq![initial];
    let mut current = state;
    let mut index = 0usize;
    while index < rows.len()
        invariant initial == state, index <= rows.len(), states.len() == index + 1,
            states.last() == current,
            producer_visit_prefix(rows@, states, initial, visit),
            forall|state: S, index: usize, row: &T| visit.requires((state, index, row)),
        decreases rows.len() - index,
    {
        let ghost before = current;
        let (next, result) = visit(current, index, &rows[index]);
        assert(visit.ensures((before, index, &rows@[index as int]), (next, result)));
        match result {
            Ok(true) => {
                proof {
                    let previous = states;
                    states = states.push(next);
                    assert forall|j: int| 0 <= j < states.len() - 1 implies #[trigger]
                        visit.ensures((states[j], j as usize, &rows@[j]),
                            (states[j + 1], Ok::<bool, E>(true))) by {
                        if j < previous.len() - 1 {
                            assert(visit.ensures((previous[j], j as usize, &rows@[j]),
                                (previous[j + 1], Ok::<bool, E>(true))));
                        }
                    }
                }
                current = next;
            },
            Ok(false) => {
                let out = (next, Ok::<bool, E>(false));
                assert(states.len() <= rows.len());
                assert(visit.ensures((states.last(), (states.len() - 1) as usize,
                    &rows@[states.len() - 1]), out));
                return out;
            },
            Err(error) => {
                let out = (next, Err::<bool, E>(error));
                assert(states.len() <= rows.len());
                assert(visit.ensures((states.last(), (states.len() - 1) as usize,
                    &rows@[states.len() - 1]), out));
                return out;
            },
        }
        index += 1;
    }
    (current, Ok(true))
}

pub fn take_resolved_store<T>(mut stores: Vec<T>) -> (out: Result<T, &'static str>)
    ensures match out {
        Ok(store) => stores@.len() > 0 && store == stores@.last(),
        Err(error) => stores@.len() == 0
            && error@ == "retained producer store was not resolved"@,
    },
{
    match stores.pop() {
        Some(store) => Ok(store),
        None => Err("retained producer store was not resolved"),
    }
}

pub enum GateEvent<G> { Held(G), Busy(u128), Failed(String) }

fn directory_event<G, F: FnOnce() -> u128>(attempt: Result<Option<G>, String>, busy: F)
    -> (event: GateEvent<G>)
    requires busy.requires(()),
    ensures match attempt {
        Ok(Some(g)) => event == GateEvent::Held(g),
        Err(e) => event == GateEvent::<G>::Failed(e),
        Ok(None) => event is Busy && busy.ensures((), event->Busy_0),
    },
{
    match attempt {
        Ok(Some(g)) => GateEvent::Held(g),
        Err(e) => GateEvent::Failed(e),
        Ok(None) => GateEvent::Busy(busy()),
    }
}

pub open spec fn gate_retry<G>(event:GateEvent<G>, limit:u128) -> bool {
    match event { GateEvent::Busy(n) => n < limit, _ => false }
}

/// The OS supplies a terminating observation. Only a busy attempt before
/// the deadline sleeps. Acquisition still wins on the last attempt.
pub fn acquire_directory<G,I:WaitSource<GateEvent<G>,u64>>(io:&mut I, limit:u128)
    -> (out:Result<Option<G>,String>)
    requires exists|i:int| old(io).cursor() <= i < old(io).events().len()
        && !#[trigger] gate_retry(old(io).events()[i],limit),
    ensures final(io).events() == old(io).events(),
        old(io).cursor() < final(io).cursor() <= old(io).events().len(),
        forall|i:int| old(io).cursor() <= i < final(io).cursor()-1 ==>
            #[trigger] gate_retry(old(io).events()[i],limit),
        final(io).effects() == old(io).effects() +
            Seq::new((final(io).cursor()-old(io).cursor()-1) as nat, |_:int| 10u64),
        match old(io).events()[final(io).cursor()-1] {
            GateEvent::Held(g) => out == Ok(Some(g)),
            GateEvent::Failed(e) => out == Err(e),
            GateEvent::Busy(n) => n >= limit && out == Ok(None),
        },
{
    let ghost events = io.events();
    let ghost start = io.cursor() as int;
    let ghost stop = choose|i:int| start <= i < events.len() && !#[trigger] gate_retry(events[i],limit);
    assert(io.effects() =~= old(io).effects() + Seq::new(0,|_:int|10u64));
    loop
        invariant io.events() == events, events == old(io).events(), start == old(io).cursor(),
            start <= io.cursor() <= stop < events.len(), !gate_retry(events[stop],limit),
            forall|i:int| start <= i < io.cursor() ==> #[trigger] gate_retry(events[i],limit),
            io.effects() == old(io).effects() + Seq::new((io.cursor()-start) as nat,|_:int|10u64),
        decreases stop-io.cursor(),
    {
        let ghost before = io.cursor() as int;
        match io.receive_event() {
            GateEvent::Held(g) => return Ok(Some(g)),
            GateEvent::Failed(e) => return Err(e),
            GateEvent::Busy(n) => if n >= limit { return Ok(None); },
        }
        assert(gate_retry(events[before],limit));
        io.apply_event(10);
        assert(io.effects() =~= old(io).effects() + Seq::new((io.cursor()-start) as nat,|_:int|10u64));
    }
}

pub fn begin_birth(exists_now:bool, create:bool) -> (needed:bool)
    ensures needed == (!exists_now && create),
{
    !exists_now && create
}

pub fn admit_birth<F:FnOnce()->Result<bool,String>>(exists_locked:bool, legacy:F)
    -> (out:Result<bool,String>)
    requires legacy.requires(()),
    ensures if exists_locked { out == Ok(false) } else { match out {
        Ok(make) => make && legacy.ensures((),Ok(false)),
        Err(e) => legacy.ensures((),Err(e)) ||
            (legacy.ensures((),Ok(true)) && e@ == "producer registry birth is unknown; preserve original lease"@),
    } },
{
    if exists_locked { return Ok(false); }
    if legacy()? { return Err("producer registry birth is unknown; preserve original lease".to_string()); }
    Ok(true)
}

pub fn open_identity<D,R>(schema:&str, producer:&str, expected:&str, directory:D, records:R)
    -> (out:Result<bool,String>)
    where D:FnOnce()->Result<bool,String>, R:FnOnce()->Result<bool,String>,
    requires directory.requires(()), records.requires(()),
    ensures if schema@ != "chrono-retained-producer/v2"@ || producer@ != expected@ { out == Ok(false) }
        else { (out.is_err() && directory.ensures((),out)) ||
            (out == Ok(false) && directory.ensures((),Ok(false))) ||
            (directory.ensures((),Ok(true)) && records.ensures((),out)) },
{
    if schema != "chrono-retained-producer/v2" || producer != expected { return Ok(false); }
    if !directory()? { return Ok(false); }
    records()
}

pub struct OwnerBinding<'a> {
    pub directory: &'a str,
    pub records: &'a str,
    pub fingerprint: &'a str,
    pub bytes: &'a [u8],
}

/// Recheck the original binding in physical order, stopping at the first
/// mismatch or failed observation.
pub fn owner_unchanged<R,F,B>(
    expected: OwnerBinding<'_>, directory: Result<String,String>, records:R, fingerprint:F, bytes:B,
) -> (out:Result<bool,String>)
    where R:FnOnce()->Result<String,String>, F:FnOnce()->Result<String,String>,
        B:FnOnce()->Result<Vec<u8>,String>,
    requires records.requires(()), fingerprint.requires(()), bytes.requires(()),
    ensures match directory {
        Err(error) => out == Err(error),
        Ok(identity) if identity@ != expected.directory@ => out == Ok(false),
        Ok(_) => exists|observed:Result<String,String>| #[trigger] records.ensures((),observed)
            && match observed {
                Err(error) => out == Err(error),
                Ok(identity) if identity@ != expected.records@ => out == Ok(false),
                Ok(_) => exists|observed:Result<String,String>| #[trigger] fingerprint.ensures((),observed)
                    && match observed {
                        Err(error) => out == Err(error),
                        Ok(identity) if identity@ != expected.fingerprint@ => out == Ok(false),
                        Ok(_) => exists|observed:Result<Vec<u8>,String>| #[trigger] bytes.ensures((),observed)
                            && match observed {
                                Err(error) => out == Err(error),
                                Ok(contents) => out == Ok(contents@ == expected.bytes@),
                            },
                    },
            },
    },
{
    if directory?.as_str() != expected.directory
        || records()?.as_str() != expected.records
        || fingerprint()?.as_str() != expected.fingerprint {
        return Ok(false);
    }
    Ok(equal_bytes(bytes()?.as_slice(), expected.bytes))
}

pub fn object_address(relative:Result<(),String>, components:usize, object:&str)
    -> (out:Result<(),String>)
    ensures match relative {
        Err(e) => out == Err(e),
        Ok(()) => if components == 1 && object@ != "producer-records"@ { out == Ok(()) }
            else { out.is_err() && (out->Err_0)@ == "producer artifact must be one exact child outside owner metadata"@ },
    },
{
    relative?;
    if components != 1 || object == "producer-records" {
        return Err("producer artifact must be one exact child outside owner metadata".to_string());
    }
    Ok(())
}

pub fn drop_binding<T,G>(objects:&mut Vec<T>, guard:&mut Option<G>)
    ensures final(objects)@.len() == 0, *final(guard) == None,
{
    objects.clear();
    *guard = None;
}

pub fn physical_record<F:FnOnce()->Result<bool,String>>(regular:Result<bool,String>, symlink:F)
    -> (out:Result<bool,String>)
    requires symlink.requires(()),
    ensures if regular != Ok(true) { out == regular } else { match out {
        Ok(ok) => symlink.ensures((),Ok(!ok)),
        Err(e) => symlink.ensures((),Err(e)),
    } },
{
    if !regular? { return Ok(false); }
    Ok(!symlink()?)
}

pub fn exact_registration<F:FnOnce()->Result<bool,String>>(schema:&str, owner:bool, address:F,
    consumers:usize, cache:bool) -> (out:Result<bool,String>)
    requires address.requires(()),
    ensures if schema@ != "chrono-retained-producer-object/v1"@ || !owner { out == Ok(false) }
        else { match out {
            Err(e) => address.ensures((),Err(e)),
            Ok(ok) => exists|matches:bool| #[trigger] address.ensures((),Ok(matches))
                && ok == (matches && (consumers > 0 || cache)),
        } },
{
    if schema != "chrono-retained-producer-object/v1" || !owner { return Ok(false); }
    Ok(address()? && (consumers != 0 || cache))
}

pub fn loaded_object(current:Option<&str>, object:&str) -> (hit:bool)
    ensures hit == match current { Some(path) => path@ == object@, None => false },
{
    match current { Some(path) => path == object, None => false }
}

/// Nonblocking lookup distinguishes contention from an invalid record.
/// The acquired handle remains in the store even if decoding fails.
pub fn load_if_held<E,F:FnOnce()->Result<usize,E>>(held:bool, load:F)
    -> (out:Result<bool,E>)
    requires held ==> load.requires(()),
    ensures if !held { out == Ok(false) } else { match out {
        Ok(b) => b && exists|i:usize| #[trigger] load.ensures((),Ok(i)),
        Err(e) => load.ensures((),Err(e)),
    } },
{
    if !held { return Ok(false); }
    load()?;
    Ok(true)
}

pub fn metadata_gate<T,M,P,F>(metadata:Option<M>, path:P, fallback:F)
    -> (out:Result<T,String>)
    where P:FnOnce(M)->Result<(T,bool),String>, F:FnOnce()->Result<T,String>,
    requires metadata matches Some(t) ==> path.requires((t,)),
        metadata is None ==> fallback.requires(()),
    ensures match metadata {
        None => fallback.ensures((),out),
        Some(t) => match out {
            Ok(g) => path.ensures((t,),Ok((g,true))),
            Err(e) => path.ensures((t,),Err(e)) || (exists|g:T| #[trigger] path.ensures((t,),Ok((g,false)))
                && e@ == "rolling directory metadata identity changed"@),
        },
    },
{
    let Some(t) = metadata else { return fallback(); };
    let (gate,ok) = path(t)?;
    if !ok { return Err("rolling directory metadata identity changed".to_string()); }
    Ok(gate)
}

pub fn accept_owned<G,O>(address:&str, object:&str, guard:G, owner:O) -> (out:Result<(),String>)
    where G:FnOnce()->Result<(),String>, O:FnOnce()->Result<(),String>,
    requires guard.requires(()), owner.requires(()),
    ensures if address@ != object@ {
        out.is_err() && (out->Err_0)@ == "producer record addresses a different allocation"@
    } else { (out.is_err() && guard.ensures((),out)) ||
        (guard.ensures((),Ok(())) && owner.ensures((),out)) },
{
    if address != object { return Err("producer record addresses a different allocation".to_string()); }
    guard()?;
    owner()
}

pub fn collect_record<T,E>(mut records:Vec<T>, mut errors:Vec<E>, item:Result<T,E>)
    -> (out:(Vec<T>,Vec<E>))
    ensures match item {
        Ok(t) => out.0@ == records@.push(t) && out.1@ == errors@,
        Err(e) => out.0@ == records@ && out.1@ == errors@.push(e),
    },
{
    match item { Ok(t) => records.push(t), Err(e) => errors.push(e) }
    (records,errors)
}

pub fn object_exclusion<G,F:FnOnce(G)->Result<(),String>>(owner:Result<(),String>, guard:Option<G>, stable:F)
    -> (out:Result<(),String>)
    requires forall|g:G| stable.requires((g,)),
    ensures match owner {
        Err(e) => out == Err(e),
        Ok(()) => match guard {
            None => out.is_err() && (out->Err_0)@ == "producer object has no metadata exclusion"@,
            Some(g) => stable.ensures((g,),out),
        },
    },
{
    owner?;
    let Some(g) = guard else { return Err("producer object has no metadata exclusion".to_string()); };
    stable(g)
}

pub fn producer_intent(digest:bool, path:bool, identity:bool, producer:bool, rolling:bool,
    window:Option<(bool,bool,u64,Option<u64>)>, cache:Option<bool>) -> (valid:bool)
    ensures valid == (digest && path && identity && producer && cache != Some(false) &&
        match window {
            None => !rolling,
            Some((birth,deadline,start,end)) => rolling && birth && deadline &&
                match end { None => true, Some(n) => n >= start },
        }),
{
    if !digest || !path || !identity || !producer || cache == Some(false) { return false; }
    match window {
        None => !rolling,
        Some((birth,deadline,start,end)) => rolling && birth && deadline &&
            match end { None => true, Some(n) => n >= start },
    }
}

/// A mismatched digest takes precedence over an invalid JSON body.
pub fn published_bytes<F:FnOnce()->Result<bool,String>>(digest:bool, decode:F)
    -> (out:Result<bool,String>)
    requires decode.requires(()),
    ensures if digest { decode.ensures((),out) } else { out == Ok(false) },
{
    if !digest { return Ok(false); }
    decode()
}

pub fn sealed_publication<T,F:FnOnce(T)->Result<bool,String>>(sealed:bool, receipt:Option<T>, read:F)
    -> (out:Result<(),String>)
    requires forall|t:T| read.requires((t,)),
    ensures if !sealed { out == Ok(()) } else { match receipt {
        None => out.is_err() && (out->Err_0)@ == "producer publication is missing"@,
        Some(t) => match out {
            Ok(()) => read.ensures((t,),Ok(true)),
            Err(e) => read.ensures((t,),Err(e)) ||
                (read.ensures((t,),Ok(false)) && e@ == "producer publication identity changed"@),
        },
    } },
{
    if !sealed { return Ok(()); }
    let Some(t) = receipt else { return Err("producer publication is missing".to_string()); };
    if !read(t)? { return Err("producer publication identity changed".to_string()); }
    Ok(())
}

pub fn consumer_publication<T,F:FnOnce(T)->Result<bool,String>>(receipt:Option<T>, released:bool, original:bool, read:F)
    -> (out:Result<(),String>)
    requires forall|t:T| read.requires((t,)),
    ensures match receipt {
        None => if released || !original {
            out.is_err() && (out->Err_0)@ == "producer consumer has no explicit reference/release publication"@
        } else { out == Ok(()) },
        Some(t) => match out {
            Ok(()) => read.ensures((t,),Ok(true)),
            Err(e) => read.ensures((t,),Err(e)) ||
                (read.ensures((t,),Ok(false)) && e@ == "producer consumer state differs from its publication"@),
        },
    },
{
    if let Some(t) = receipt {
        if !read(t)? { return Err("producer consumer state differs from its publication".to_string()); }
    } else if released || !original {
        return Err("producer consumer has no explicit reference/release publication".to_string());
    }
    Ok(())
}

pub fn save_object<T,F:FnOnce(&T)->Result<(),String>>(objects:&[T], changed:usize, write:F)
    -> (out:Result<(),String>)
    requires forall|t:&T| write.requires((t,)),
    ensures if changed == 0 && objects.len() == 1 { write.ensures((&objects@[0],),out) }
        else { out.is_err() && (out->Err_0)@ == "producer save requires one exact owned object"@ },
{
    if changed != 0 || objects.len() != 1 {
        return Err("producer save requires one exact owned object".to_string());
    }
    write(&objects[changed])
}

pub enum Partition { Current, Layout, Registry }

pub fn partition_route<F:FnOnce()->Result<bool,String>>(current:bool, layout:F)
    -> (out:Result<Partition,String>)
    requires layout.requires(()),
    ensures if current { out == Ok(Partition::Current) } else { match out {
        Ok(Partition::Layout) => layout.ensures((),Ok(true)),
        Ok(Partition::Registry) => layout.ensures((),Ok(false)),
        Err(e) => layout.ensures((),Err(e)),
        _ => false,
    } },
{
    if current { return Ok(Partition::Current); }
    if layout()? { Ok(Partition::Layout) } else { Ok(Partition::Registry) }
}

pub fn legacy_identity<F:FnOnce()->Result<bool,String>>(schema:&str, producer:&str, expected:&str, directory:F)
    -> (out:Result<bool,String>)
    requires directory.requires(()),
    ensures if schema@ == "chrono-retained-producer/v1"@ && producer@ == expected@ {
        directory.ensures((),out)
    } else { out == Ok(false) },
{
    if schema != "chrono-retained-producer/v1" || producer != expected { return Ok(false); }
    directory()
}

pub fn legacy_member(unique:bool, consumers:usize, cache:bool) -> (valid:bool)
    ensures valid == (unique && (consumers > 0 || cache)),
{
    unique && (consumers != 0 || cache)
}

pub fn namespace_birth<F:FnOnce()->Result<bool,String>>(created:bool, retained:F)
    -> (out:Result<(),String>)
    requires retained.requires(()),
    ensures if created { out == Ok(()) } else { match out {
        Ok(()) => retained.ensures((),Ok(true)),
        Err(e) => retained.ensures((),Err(e)) ||
            (retained.ensures((),Ok(false)) && e@ == "producer metadata birth binding changed"@),
    } },
{
    if !created && !retained()? { return Err("producer metadata birth binding changed".to_string()); }
    Ok(())
}

/// Existing matching sources stay in place. A resumed registration is
/// staged again even on an exact match. Unknown content is never replaced.
pub fn partition_write<F:FnOnce()->Result<(),String>>(existing:Result<Option<bool>,String>,
    registration:bool, write:F) -> (out:Result<(),String>)
    requires write.requires(()),
    ensures match existing {
        Err(e) => out == Err(e),
        Ok(Some(false)) => out.is_err() && (out->Err_0)@ == if registration {
            "producer partition cannot replace an unknown registration"@
        } else { "producer partition original collision"@ },
        Ok(Some(true)) => if registration { write.ensures((),out) } else { out == Ok(()) },
        Ok(None) => write.ensures((),out),
    },
{
    if let Some(same) = existing? {
        if !same {
            if registration { return Err("producer partition cannot replace an unknown registration".to_string()); }
            return Err("producer partition original collision".to_string());
        }
        if !registration { return Ok(()); }
    }
    write()
}

pub fn partition_source<F:FnOnce()->Result<bool,String>>(bytes:Result<bool,String>, identity:F)
    -> (out:Result<bool,String>)
    requires identity.requires(()),
    ensures if bytes == Ok(true) { identity.ensures((),out) } else { out == bytes },
{
    if !bytes? { return Ok(false); }
    identity()
}

pub fn activate_partition<G,S,W>(lease:Result<(),String>, gate:G, source:S, write:W)
    -> (out:Result<(),String>)
    where G:FnOnce()->Result<(),String>, S:FnOnce()->Result<bool,String>, W:FnOnce()->Result<(),String>,
    requires gate.requires(()), source.requires(()), write.requires(()),
    ensures match lease {
        Err(e) => out == Err(e),
        Ok(()) => (out.is_err() && gate.ensures((),out)) ||
            (gate.ensures((),Ok(())) && ((out.is_err() && source.ensures((),Err(out->Err_0))) ||
                (source.ensures((),Ok(false)) && out.is_err() &&
                    (out->Err_0)@ == "producer partition source changed before activation"@) ||
                (source.ensures((),Ok(true)) && write.ensures((),out)))),
    },
{
    lease?;
    gate()?;
    if !source()? { return Err("producer partition source changed before activation".to_string()); }
    write()
}

fn receipt_address(prefix:&str, digest:&str) -> (path:String)
    ensures path@ == prefix@ + "-"@ + digest@ + ".json"@,
{
    let mut path = prefix.to_string();
    path.push_str("-");
    path.push_str(digest);
    path.push_str(".json");
    path
}

fn reference_prefix(metadata:Option<&str>) -> (prefix:String)
    ensures prefix@ == match metadata {
        None => "producer-reference"@,
        Some(dir) => dir@ + "/producer-reference"@,
    },
{
    match metadata {
        None => "producer-reference".to_string(),
        Some(dir) => {
            let mut prefix = dir.to_string();
            prefix.push_str("/producer-reference");
            prefix
        }
    }
}

fn store_outputs<P,O>(resolved:Result<(P,O,P),String>) -> (out:Result<(P,O),String>)
    ensures match resolved {
        Ok((path,outputs,_)) => out == Ok::<(P,O),String>((path,outputs)),
        Err(e) => out == Err::<(P,O),String>(e),
    },
{
    let (path,outputs,_) = resolved?;
    Ok((path,outputs))
}

fn check_registration(registered:Result<bool,String>) -> (out:Result<(),String>)
    ensures match registered {
        Err(e) => out == Err::<(),String>(e),
        Ok(false) => out == Ok::<(),String>(()),
        Ok(true) => out.is_err() && out->Err_0@ == "producer artifact is already registered"@,
    },
{
    if registered? { return Err("producer artifact is already registered".to_string()); }
    Ok(())
}

pub fn retain_receipt<T,D,W>(existing:Result<Option<T>,String>, decode:D, write:W)
    -> (out:Result<T,String>)
    where D:FnOnce(&T)->Result<bool,String>, W:FnOnce()->Result<T,String>,
    requires forall|t:&T| decode.requires((t,)), write.requires(()),
    ensures match existing {
        Err(e) => out == Err(e),
        Ok(None) => write.ensures((),out),
        Ok(Some(t)) => match out {
            Ok(bytes) => bytes == t && decode.ensures((&t,),Ok(true)),
            Err(e) => decode.ensures((&t,),Err(e)) ||
                (decode.ensures((&t,),Ok(false)) && e@ == "producer receipt collision"@),
        },
    },
{
    let Some(bytes) = existing? else { return write(); };
    if !decode(&bytes)? { return Err("producer receipt collision".to_string()); }
    Ok(bytes)
}

pub fn partition_entry<F:FnOnce()->Option<usize>>(coordinator:bool, current:F)
    -> (out:Result<usize,&'static str>)
    requires current.requires(()),
    ensures if !coordinator { out == Err("producer partition requires the surviving coordinator") }
        else { match out {
            Ok(i) => current.ensures((),Some(i)),
            Err(e) => e == "producer partition requires current enrollment" && current.ensures((),None),
        } },
{
    if !coordinator { return Err("producer partition requires the surviving coordinator"); }
    match current() { Some(i) => Ok(i), None => Err("producer partition requires current enrollment") }
}

pub fn generated_member<R,G,P>(directory:bool, unique:bool, relative:R, git:G, overlap:P)
    -> (out:Result<(),String>)
    where R:FnOnce()->Result<(),String>, G:FnOnce()->bool, P:FnOnce()->bool,
    requires relative.requires(()), git.requires(()), overlap.requires(()),
    ensures if !directory || !unique {
        out.is_err() && (out->Err_0)@ == "generated producer outputs require unique literal directories"@
    } else {
        (out.is_err() && relative.ensures((),out)) || (relative.ensures((),Ok(())) &&
            ((git.ensures((),true) && out.is_err() && (out->Err_0)@ == "generated outputs cannot include Git identity or objects"@) ||
            (git.ensures((),false) && match out {
                Ok(()) => overlap.ensures((),false),
                Err(e) => overlap.ensures((),true) &&
                    e@ == "generated producer outputs overlap protected evidence or one another"@,
            })))
    },
{
    if !directory || !unique { return Err("generated producer outputs require unique literal directories".to_string()); }
    relative()?;
    if git() { return Err("generated outputs cannot include Git identity or objects".to_string()); }
    if overlap() { return Err("generated producer outputs overlap protected evidence or one another".to_string()); }
    Ok(())
}

pub fn output_overlap(protected_contains:bool, contains_protected:bool) -> (conflict:bool)
    ensures conflict == (protected_contains || contains_protected),
{
    protected_contains || contains_protected
}

pub fn store_resolution<T>(status:&str, error:Option<&str>, selected:Option<T>) -> (out:Result<T,String>)
    ensures if status@ != "resolved"@ {
        out.is_err() && (out->Err_0)@ == match error {
            Some(e) => e@, None => "retained producer store resolution failed"@,
        }
    } else { match selected {
        Some(t) => out == Ok(t),
        None => out.is_err() && (out->Err_0)@ == "retained producer store was not resolved"@,
    } },
{
    if status != "resolved" {
        return Err(match error {
            Some(e) => e.to_string(), None => "retained producer store resolution failed".to_string(),
        });
    }
    match selected { Some(t) => Ok(t), None => Err("retained producer store was not resolved".to_string()) }
}

pub fn bind_coordinator<T>(current:&mut Option<T>, same_directory:bool, coordinator:T)
    -> (out:Result<(),&'static str>)
    ensures if same_directory { *final(current) == Some(coordinator) && out == Ok(()) }
        else { *final(current) == *old(current) && out == Err("producer activation owner differs from physical store") },
{
    if !same_directory { return Err("producer activation owner differs from physical store"); }
    *current = Some(coordinator);
    Ok(())
}

pub fn named_consumer(consumer:&str, reason:&str) -> (valid:bool)
    ensures valid == (consumer@ != ""@ && reason@ != ""@),
{
    consumer != "" && reason != ""
}

pub fn fresh_object<F:FnOnce()->Result<bool,String>>(components:usize, registered:F)
    -> (out:Result<bool,String>)
    requires registered.requires(()),
    ensures if components != 1 { out == Ok(false) } else { match out {
        Ok(fresh) => registered.ensures((),Ok(!fresh)),
        Err(e) => registered.ensures((),Err(e)),
    } },
{
    if components != 1 { return Ok(false); }
    Ok(!registered()?)
}

pub fn sealable(sealed:bool, disposed:bool, cache:bool) -> (ok:bool)
    ensures ok == (!sealed && !disposed && !cache),
{
    !sealed && !disposed && !cache
}

pub fn generated_directory<T,F:FnOnce()->Result<T,String>>(directory:Result<Option<bool>,String>, identity:F)
    -> (out:Result<Option<T>,String>)
    requires identity.requires(()),
    ensures match directory {
        Err(e) => out == Err(e),
        Ok(None) => out == Ok(None),
        Ok(Some(false)) => out.is_err() && (out->Err_0)@ == "generated receipt output is not a physical directory"@,
        Ok(Some(true)) => match out {
            Ok(None) => false,
            Ok(Some(t)) => identity.ensures((),Ok(t)),
            Err(e) => identity.ensures((),Err(e)),
        },
    },
{
    match directory? {
        None => Ok(None),
        Some(false) => Err("generated receipt output is not a physical directory".to_string()),
        Some(true) => Ok(Some(identity()?)),
    }
}

pub fn reference_state(sealed:bool, cache:bool, disposed:bool, release:bool, known:bool)
    -> (out:Result<(),&'static str>)
    ensures out == if !(sealed || cache) || (disposed && !release) {
        Err("unsealed/disposed producer artifact cannot acquire or release consumers")
    } else if release && !known { Err("unknown consumer cannot publish released state") }
        else { Ok(()) },
{
    if (!sealed && !cache) || (!release && disposed) {
        return Err("unsealed/disposed producer artifact cannot acquire or release consumers");
    }
    if release && !known { return Err("unknown consumer cannot publish released state"); }
    Ok(())
}

pub fn reference_signal<T,F:FnOnce(T)>(release:bool, root:Option<T>, announce:F) -> (sent:bool)
    requires forall|t:T| announce.requires((t,)),
    ensures sent == (release && root.is_some()),
        sent ==> announce.ensures((root->Some_0,),()),
{
    if release {
        if let Some(t) = root { announce(t); return true; }
    }
    false
}

pub fn commit_reference<R,T,S,F>(receipt:Result<R,String>, save:S, release:bool,
    root:Option<T>, announce:F) -> (out:Result<(),String>)
    where S:FnOnce(R)->Result<(),String>, F:FnOnce(T),
    requires forall|r:R| save.requires((r,)), forall|t:T| announce.requires((t,)),
    ensures match receipt {
        Err(e) => out == Err::<(),String>(e),
        Ok(r) => save.ensures((r,),out) &&
            (out.is_ok() && release && root.is_some() ==> announce.ensures((root->Some_0,),())),
    },
{
    save(receipt?)?;
    reference_signal(release,root,announce);
    Ok(())
}

pub fn loaded_index<F:Fn(usize)->bool>(count:usize, matches:F) -> (out:Option<usize>)
    requires forall|i:usize| i < count ==> matches.requires((i,)),
    ensures match out {
        None => forall|i:usize| i < count ==> matches.ensures((i,),false),
        Some(i) => i < count && matches.ensures((i,),true)
            && forall|j:usize| j < i ==> matches.ensures((j,),false),
    },
{
    let mut i = 0;
    while i < count
        invariant i <= count, forall|j:usize| j < count ==> matches.requires((j,)),
            forall|j:usize| j < i ==> matches.ensures((j,),false),
        decreases count-i,
    {
        if matches(i) { return Some(i); }
        i += 1;
    }
    None
}

/// MapAccess supplies a finite stream. Reading a key does not decode its value.
pub trait Members<E> {
    spec fn remaining(&self) -> nat;
    spec fn keys(&self) -> Set<String>;
    spec fn consumed(&self) -> nat;
    spec fn error(&self) -> Option<E>;
    spec fn current(&self) -> Option<String>;
    fn key(&mut self) -> (out:Result<Option<String>,E>)
        ensures final(self).keys() == old(self).keys(), final(self).consumed() == old(self).consumed(),
            out.is_ok() && out->Ok_0.is_some() ==> final(self).remaining() + 1 == old(self).remaining(),
            out == Ok(None) ==> old(self).remaining() == 0 && final(self).remaining() == 0,
            out.is_ok() ==> final(self).current() == out->Ok_0,
            out.is_err() ==> final(self).error() == Some(out->Err_0);
    fn known(&self, key:&String) -> (present:bool)
        ensures present == self.keys().contains(*key);
    fn read_value(&mut self, key:String) -> (out:Result<(),E>)
        requires !old(self).keys().contains(key), old(self).current() == Some(key),
        ensures final(self).remaining() == old(self).remaining(),
            final(self).consumed() == old(self).consumed() + if out.is_ok() { 1int } else { 0int },
            out.is_err() ==> final(self).error() == Some(out->Err_0),
            final(self).keys() == if out.is_ok() { old(self).keys().insert(key) } else { old(self).keys() };
}

pub fn decode_members<E,M:Members<E>>(map:&mut M) -> (out:Result<Option<String>,E>)
    ensures old(map).keys().subset_of(final(map).keys()),
        match out {
            Ok(Some(key)) => final(map).keys().contains(key) && final(map).current() == Some(key),
            Ok(None) => final(map).remaining() == 0 && final(map).current().is_none()
                && final(map).consumed() == old(map).consumed() + old(map).remaining(),
            Err(e) => final(map).error() == Some(e),
        },
{
    loop
        invariant old(map).keys().subset_of(map.keys()),
            map.consumed() + map.remaining() == old(map).consumed() + old(map).remaining(),
        decreases map.remaining(),
    {
        let Some(key) = map.key()? else { return Ok(None); };
        if map.known(&key) { return Ok(Some(key)); }
        map.read_value(key)?;
    }
}

pub fn allocation_prefix(invalid:bool) -> (out:Result<(),&'static str>)
    ensures out == if invalid { Err("temporary allocation prefix must be one literal name") } else { Ok(()) },
{
    if invalid { Err("temporary allocation prefix must be one literal name") } else { Ok(()) }
}

pub fn allocation_binding<S,T,R,B>(store:S, window:Option<(u64,u64)>, rolling:R, bind:B)
    -> (out:Result<Option<T>,String>)
    where R:FnOnce(S,u64,u64)->Result<T,String>, B:FnOnce(S)->Result<(),String>,
    requires forall|a:u64,b:u64| rolling.requires((store,a,b)), bind.requires((store,)),
    ensures match window {
        Some((a,b)) => match out {
            Ok(Some(t)) => rolling.ensures((store,a,b),Ok(t)), Err(e) => rolling.ensures((store,a,b),Err(e)), _ => false,
        },
        None => match out {
            Ok(None) => bind.ensures((store,),Ok(())), Err(e) => bind.ensures((store,),Err(e)), _ => false,
        },
    },
{
    match window {
        Some((a,b)) => Ok(Some(rolling(store,a,b)?)),
        None => { bind(store)?; Ok(None) },
    }
}

pub fn stable_allocation<'a,L,F:FnOnce(&'a L)->Result<(),String>>(lease:Option<&'a L>, check:F)
    -> (out:Result<&'a L,String>)
    requires forall|l:&'a L| check.requires((l,)),
    ensures match lease {
        None => out.is_err() && out->Err_0@ == "temporary allocation was handed off"@,
        Some(l) => (out == Ok(l) && check.ensures((l,),Ok(()))) ||
            (out.is_err() && check.ensures((l,),Err(out->Err_0))),
    },
{
    let Some(l) = lease else { return Err("temporary allocation was handed off".to_string()); };
    check(l)?;
    Ok(l)
}

fn bound_capture<T,E,F:FnOnce()->Result<T,E>>(bound:Result<(),E>, capture:F)
    -> (out:Result<T,E>)
    requires capture.requires(()),
    ensures match bound {
        Err(e) => out == Err::<T,E>(e),
        Ok(()) => capture.ensures((),out),
    },
{
    bound?;
    capture()
}

pub fn capture_streams<T,E,F,G>(stdout:F,stderr:G) -> (out:Result<(T,T),E>)
    where F:FnOnce()->Result<T,E>, G:FnOnce()->Result<T,E>,
    requires stdout.requires(()), stderr.requires(()),
    ensures match out {
        Ok((a,b)) => stdout.ensures((),Ok(a)) && stderr.ensures((),Ok(b)),
        Err(e) => stdout.ensures((),Err(e)) ||
            (exists|a:T| #[trigger] stdout.ensures((),Ok(a)) && stderr.ensures((),Err(e))),
    },
{
    let out = stdout()?;
    Ok((out,stderr()?))
}

pub fn capture_stdin<T,E,F:FnOnce(&[u8])->Result<T,E>,N:FnOnce()->T>(
    bytes:Option<&[u8]>, write:F, null:N) -> (out:Result<T,E>)
    requires forall|b:&[u8]| write.requires((b,)), null.requires(()),
    ensures match bytes {
        Some(b) => write.ensures((b,),out),
        None => out.is_ok() && null.ensures((),out->Ok_0),
    },
{
    match bytes { Some(b) => write(b), None => Ok(null()) }
}

/// Even if recording the PID failed, wait first. A wait failure takes precedence.
pub fn join_capture<S,T,E,W:FnOnce()->Result<T,E>>(started:Result<S,E>, wait:W)
    -> (out:Result<T,E>)
    requires wait.requires(()),
    ensures (out.is_err() && wait.ensures((),out)) ||
        (exists|status:T| #[trigger] wait.ensures((),Ok(status)) &&
            out == match started { Ok(_) => Ok(status), Err(e) => Err(e) }),
{
    let status = wait()?;
    started?;
    Ok(status)
}

pub fn producer_ownership(rolling:bool, temporary:bool, operations:bool)
    -> (out:Result<(),&'static str>)
    ensures out == if rolling && !temporary { Err("rolling directory requires prospective temporary ownership") }
        else if operations && !rolling { Err("operation artifact directories require rolling ownership") }
        else { Ok(()) },
{
    if rolling && !temporary { return Err("rolling directory requires prospective temporary ownership"); }
    if operations && !rolling { return Err("operation artifact directories require rolling ownership"); }
    Ok(())
}

/// The current operation must have exactly one declaring producer.
pub fn unique_operation<F:Fn(usize)->bool>(named:bool, fresh:bool, count:usize, owns:F) -> (ok:bool)
    requires forall|i:usize| i < count ==> owns.requires((i,)),
    ensures ok ==> named && fresh && exists|i:usize| i < count && #[trigger] owns.ensures((i,),true)
        && forall|j:usize| j < count && i != j ==> #[trigger] owns.ensures((j,),false),
        !ok && named && fresh ==> (forall|i:usize| i < count ==> #[trigger] owns.ensures((i,),false))
            || (exists|i:usize,j:usize| i < j < count && #[trigger] owns.ensures((i,),true) && #[trigger] owns.ensures((j,),true)),
{
    if !named || !fresh { return false; }
    let mut seen:Option<usize> = None;
    let mut i = 0usize;
    while i < count
        invariant i <= count, forall|j:usize| j < count ==> owns.requires((j,)),
            match seen { Some(k) => k < i && owns.ensures((k,),true), None => true },
            forall|j:usize| j < i && seen != Some(j) ==> #[trigger] owns.ensures((j,),false),
        decreases count-i,
    {
        if owns(i) {
            if let Some(_k) = seen {
                assert(owns.ensures((_k,),true) && owns.ensures((i,),true));
                return false;
            }
            seen = Some(i);
        }
        i += 1;
    }
    seen.is_some()
}

pub fn retained_directory(named:bool, literal:bool, state:bool, base:bool,
    inside:bool, contains_state:bool, evidence:bool) -> (ok:bool)
    ensures ok == (named && literal && state && !base && !inside && !contains_state && evidence),
{
    named && literal && state && !base && !inside && !contains_state && evidence
}

pub fn source_declaration<F:FnOnce()->Result<(),String>>(top:bool, literal:bool, relative:F, fresh:bool)
    -> (out:Result<(),String>)
    requires relative.requires(()),
    ensures (!top && out.is_err() && relative.ensures((),out)) ||
        ((top || relative.ensures((),Ok(()))) &&
            if !top && !literal { out.is_err() && out->Err_0@ == "producer source root requires a literal directory"@ }
            else if !fresh { out.is_err() && out->Err_0@ == "duplicate producer source root"@ }
            else { out == Ok(()) }),
{
    if !top {
        relative()?;
        if !literal { return Err("producer source root requires a literal directory".to_string()); }
    }
    if !fresh { return Err("duplicate producer source root".to_string()); }
    Ok(())
}

pub fn source_identity<E,F:FnOnce()->Result<bool,E>>(present:bool, observe:F, missing:E, changed:E)
    -> (out:Result<(),E>)
    requires observe.requires(()),
    ensures if !present { out == Err(missing) } else { match out {
        Ok(()) => observe.ensures((),Ok(true)),
        Err(e) => observe.ensures((),Err(e)) || (e == changed && observe.ensures((),Ok(false))),
    } },
{
    if !present { return Err(missing); }
    if !observe()? { return Err(changed); }
    Ok(())
}

pub fn registered_namespace<F:FnOnce()->Result<bool,String>>(exists:bool, objects:F)
    -> (out:Result<bool,String>)
    requires objects.requires(()),
    ensures if exists { objects.ensures((),out) } else { out == Ok(false) },
{
    if exists { objects() } else { Ok(false) }
}

pub fn drain_records<S,T,E,F,G>(state:S,selected:Option<&str>,one:F,all:G)
    -> (out:Result<T,E>)
    where F:FnOnce(S,&str)->Result<T,E>, G:FnOnce(S)->Result<T,E>,
    requires forall|s:S, path:&str| one.requires((s,path)),
        all.requires((state,)),
    ensures match selected {
        Some(path) => one.ensures((state,path),out),
        None => all.ensures((state,),out),
    },
{
    match selected { Some(path) => one(state,path), None => all(state) }
}

pub fn recover_before_open<F:FnOnce()->Result<(),String>>(selected:Option<&str>,recover:F)
    -> (out:Result<(),String>)
    requires recover.requires(()),
    ensures if selected.is_some() { out == Ok(()) } else { recover.ensures((),out) },
{
    if selected.is_some() { Ok(()) } else { recover() }
}

pub fn drain_reads_current(disposed:bool, bound:bool, held:bool) -> (read:bool)
    ensures read == (!disposed && (!bound || held)),
{
    !disposed && (!bound || held)
}

pub enum SnapshotAdmission { Busy, Loaded, Failed(String) }
pub fn admit_snapshot(loaded:Result<bool,String>) -> (out:SnapshotAdmission)
    ensures out == match loaded {
        Ok(false) => SnapshotAdmission::Busy, Ok(true) => SnapshotAdmission::Loaded, Err(e) => SnapshotAdmission::Failed(e),
    },
{
    match loaded { Ok(false) => SnapshotAdmission::Busy, Ok(true) => SnapshotAdmission::Loaded, Err(e) => SnapshotAdmission::Failed(e) }
}

pub fn snapshot_matches(identity:bool,intent:bool,lease:bool) -> (out:Result<(),&'static str>)
    ensures out == if identity && intent && lease { Ok(()) }
        else { Err("producer allocation binding changed; preserve originals") },
{
    if identity && intent && lease { Ok(()) }
    else { Err("producer allocation binding changed; preserve originals") }
}

pub enum DrainRoute { Rolling, Protected, Disposed, Cleanup }
pub fn drain_route(rolling:bool,sealed:bool,bound:bool,held:bool,released:bool,disposed:bool)
    -> (route:DrainRoute)
    ensures route == if rolling { DrainRoute::Rolling }
        else if (!sealed && !bound) || !released || (bound && !held) { DrainRoute::Protected }
        else if disposed { DrainRoute::Disposed } else { DrainRoute::Cleanup },
{
    if rolling { return DrainRoute::Rolling; }
    if (!sealed && !bound) || !released || (bound && !held) { return DrainRoute::Protected; }
    if disposed { DrainRoute::Disposed } else { DrainRoute::Cleanup }
}

pub fn body_exclusion<'a,L>(lease:Option<&'a L>, released:bool) -> (out:Option<&'a L>)
    ensures out == if released { lease } else { None },
{
    if released { lease } else { None }
}

pub fn temporary_outputs<T,F:FnOnce()->Result<T,String>>(adopted:bool,read:F) -> (out:Result<T,String>)
    requires read.requires(()),
    ensures if adopted { read.ensures((),out) }
        else { out.is_err() && out->Err_0@ == "temporary producer is no longer adopted; preserve outputs"@ },
{
    if !adopted { return Err("temporary producer is no longer adopted; preserve outputs".to_string()); }
    read()
}

/// Observe every path even after finding an existing one. A later IO error matters.
pub fn outputs_absent<E,F:Fn(usize)->Result<bool,E>>(count:usize,present:F) -> (out:Result<bool,E>)
    requires forall|i:usize| i < count ==> present.requires((i,)),
    ensures match out {
        Err(e) => exists|i:usize| i < count && #[trigger] present.ensures((i,),Err(e))
            && forall|j:usize| j < i ==> (#[trigger] present.ensures((j,),Ok(false)) || #[trigger] present.ensures((j,),Ok(true))),
        Ok(absent) => (forall|j:usize| j < count ==> (#[trigger] present.ensures((j,),Ok(false)) || #[trigger] present.ensures((j,),Ok(true)))) &&
            if absent { forall|j:usize| j < count ==> #[trigger] present.ensures((j,),Ok(false)) }
            else { exists|j:usize| j < count && #[trigger] present.ensures((j,),Ok(true)) },
    },
{
    let mut i=0usize;
    let mut absent=true;
    while i<count
        invariant i <= count, forall|j:usize| j < count ==> present.requires((j,)),
            forall|j:usize| j < i ==> (#[trigger] present.ensures((j,),Ok(false)) || #[trigger] present.ensures((j,),Ok(true))),
            absent ==> forall|j:usize| j < i ==> #[trigger] present.ensures((j,),Ok(false)),
            !absent ==> exists|j:usize| j < i && #[trigger] present.ensures((j,),Ok(true)),
        decreases count-i,
    {
        let seen=present(i)?;
        assert(present.ensures((i,),Ok(seen)));
        if seen { absent=false; }
        i+=1;
    }
    Ok(absent)
}

pub fn generated_identity<F:FnOnce()->Result<bool,String>>(present:Result<bool,String>, same:F)
    -> (out:Result<(),String>)
    requires same.requires(()),
    ensures match present {
        Err(e) => out == Err(e), Ok(false) => out == Ok(()),
        Ok(true) => (out.is_err() && same.ensures((),Err(out->Err_0))) ||
            (out == Ok(()) && same.ensures((),Ok(true))) ||
            (out.is_err() && out->Err_0@ == "generated producer artifact identity changed"@ && same.ensures((),Ok(false))),
    },
{
    if present? && !same()? { return Err("generated producer artifact identity changed".to_string()); }
    Ok(())
}

pub fn accept_attempt(same_registration:bool, cleaned:bool) -> (out:Result<bool,&'static str>)
    ensures out == if same_registration { Ok(cleaned) }
        else { Err("producer registration changed during recovery; preserve originals") },
{
    if !same_registration { return Err("producer registration changed during recovery; preserve originals"); }
    Ok(cleaned)
}

pub fn drain_result<F:FnOnce()->String>(failures:usize, join:F) -> (out:Result<(),String>)
    requires join.requires(()),
    ensures if failures == 0 { out == Ok(()) } else { out.is_err() && join.ensures((),out->Err_0) },
{
    if failures == 0 { Ok(()) } else { Err(join()) }
}

pub trait Releases {
    spec fn remaining(&self) -> Seq<bool>;
    fn next_release(&mut self) -> (out:Option<bool>)
        ensures match out {
            None => old(self).remaining().len() == 0,
            Some(b) => old(self).remaining().len() > 0 && b == old(self).remaining()[0]
                && final(self).remaining() == old(self).remaining().drop_first(),
        };
}

pub fn ordinary_released<I:Releases>(rolling:bool, values:I) -> (released:bool)
    ensures released == (!rolling && !values.remaining().contains(false)),
{
    !rolling && all_released(values)
}

pub fn all_released<I:Releases>(values:I) -> (released:bool)
    ensures released == !values.remaining().contains(false),
{
    let mut iter=values;
    loop
        invariant values.remaining().contains(false) == iter.remaining().contains(false),
        decreases iter.remaining().len(),
    {
        let ghost before=iter.remaining();
        let Some(b)=iter.next_release() else { return true; };
        assert(before =~= seq![b] + iter.remaining());
        if !b { return false; }
        assert(before.contains(false) == iter.remaining().contains(false)) by {
            if before.contains(false) {
                let i=before.index_of(false);
                assert(iter.remaining()[i-1] == false);
            }
            if iter.remaining().contains(false) {
                let i=iter.remaining().index_of(false);
                assert(before[i+1] == false);
            }
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use std::sync::Arc;
#[cfg(not(verus_keep_ghost))]
mod body;
#[cfg(not(verus_keep_ghost))]
pub(crate) mod layout_migration;
#[cfg(not(verus_keep_ghost))]
pub(crate) mod rolling;
#[cfg(not(verus_keep_ghost))]
use body::fingerprint;

verus! {
#[cfg_attr(not(verus_keep_ghost), derive(Clone, serde::Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub struct ProducerPolicy {
    pub(super) id: String,
    pub(super) directory: String,
    pub(super) generated_outputs: Vec<String>,
    #[cfg_attr(not(verus_keep_ghost), serde(default))]
    pub(super) temporary: bool,
    /// Exact Git roots within each allocation; no nested repository discovery.
    #[cfg_attr(not(verus_keep_ghost), serde(default))]
    pub(super) source_roots: Vec<String>,
    /// Exact copied input members are enrolled by the producer, never discovered.
    #[cfg_attr(not(verus_keep_ghost), serde(default))]
    pub(super) fixture_bodies: bool,
    #[cfg_attr(not(verus_keep_ghost), serde(default))]
    rolling_directory: Option<rolling::Policy>,
    /// These exact registered operations publish one whole run directory.
    #[cfg_attr(not(verus_keep_ghost), serde(default))]
    pub(super) operations: Vec<String>,
}

pub open spec fn declares(names: Seq<String>, operation: Seq<char>) -> bool {
    exists|i:int| 0 <= i < names.len() && #[trigger] names[i]@ == operation
}

pub fn declares_operation(names: &[String], operation: &str) -> (found: bool)
    ensures found == declares(names@, operation@),
{
    let mut i = 0;
    while i < names.len()
        invariant i <= names.len(),
            forall|j:int| 0 <= j < i ==> #[trigger] names@[j]@ != operation@,
        decreases names.len() - i,
    {
        if names[i].as_str() == operation {
            assert(declares(names@, operation@));
            return true;
        }
        i += 1;
    }
    false
}

pub closed spec fn operation_names(row: ProducerPolicy) -> Seq<String> { row.operations@ }

/// An operation without a registered producer needs no temporary directory.
/// Validation rejects duplicate owners before dispatch.
pub(crate) fn operation_producer<'a>(rows: &'a Vec<ProducerPolicy>, operation: &str)
    -> (owner: Option<&'a str>)
    ensures match owner {
        None => forall|i:int| 0 <= i < rows.len() ==>
            !declares(#[trigger] operation_names(rows@[i]), operation@),
        Some(id) => exists|i:int| 0 <= i < rows.len() &&
            id@ == rows.name_at(i) && declares(#[trigger] operation_names(rows@[i]), operation@)
            && forall|j:int| 0 <= j < i ==> !declares(#[trigger] operation_names(rows@[j]), operation@),
    },
{
    let owns = |i:usize| -> (ok:bool)
        requires i < rows.len(),
        ensures ok == declares(operation_names(rows@[i as int]), operation@),
    { declares_operation(&rows[i].operations, operation) };
    match loaded_index(rows.len(), owns) {
        None => {
            assert forall|i:int| 0 <= i < rows.len() implies
                !declares(#[trigger] operation_names(rows@[i]), operation@) by {
                assert(owns.ensures((i as usize,), false));
            }
            None
        }
        Some(index) => {
            assert forall|j:int| 0 <= j < index implies
                !declares(#[trigger] operation_names(rows@[j]), operation@) by {
                assert(owns.ensures((j as usize,), false));
            }
            Some(rows[index].id.as_str())
        }
    }
}

impl ProducerDeclarations for Vec<ProducerPolicy> {
    open spec fn count(&self) -> nat { self@.len() }
    closed spec fn name_at(&self, index: int) -> Seq<char> { self@[index].id@ }
    closed spec fn temporary_at(&self, index: int) -> bool { self@[index].temporary }

    fn len(&self) -> (count: usize)
        ensures count == self@.len(),
    { Vec::len(self) }

    fn name(&self, index: usize) -> (name: &str)
        ensures name@ == self.name_at(index as int),
    { self[index].id.as_str() }

    fn temporary(&self, index: usize) -> (temporary: bool)
        ensures temporary == self.temporary_at(index as int),
    { self[index].temporary }
}
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct CacheLease {
    path: String,
    id: String,
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct Reference {
    released: bool,
    reason: String,
    receipt: Option<Receipt>,
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct Object {
    path: String,
    identity: String,
    intent: Receipt,
    sealed: bool,
    publication: Option<Receipt>,
    #[serde(deserialize_with = "strict_map")]
    generated: BTreeMap<String, String>,
    #[serde(deserialize_with = "strict_evidence")]
    evidence: BTreeMap<String, Value>,
    #[serde(deserialize_with = "strict_map")]
    consumers: BTreeMap<String, Reference>,
    retention_reason: String,
    disposed: bool,
    attempts: Vec<Receipt>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    cache_lease: Option<CacheLease>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    #[serde(deserialize_with = "strict_map")]
    bodies: BTreeMap<String, body::Body>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    rolling: Option<rolling::Directory>,
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct LegacyRegistry {
    schema: String,
    producer: String,
    directory_id: String,
    lease_id: String,
    objects: Vec<Object>,
}

#[cfg(not(verus_keep_ghost))]
impl<'a> Releases for std::collections::btree_map::Values<'a, String, Reference> {
    // verus-boundary 312b5d2d1ca209f83a168dfa2f516a04e65a86b1435cd1f5f7693ee09a039c78 Read one native BTreeMap reference flag for all_released.
    fn next_release(&mut self) -> Option<bool> {
        self.next().map(|c| c.released)
    }
}

// Decode typed members directly while rejecting duplicate declarations.
#[cfg(not(verus_keep_ghost))]
// verus-boundary c478547b74089a506f060d8e332578f7de47b7f278fb0df7d9fd598473036b40 Dispatch the typed Serde visitor using decode_members.
fn strict_map<'de, D, T>(d: D) -> Result<BTreeMap<String, T>, D::Error>
where
    D: serde::Deserializer<'de>,
    T: Deserialize<'de>,
{
    struct Entries<T>(std::marker::PhantomData<T>);
    impl<'de, T: Deserialize<'de>> serde::de::Visitor<'de> for Entries<T> {
        type Value = BTreeMap<String, T>;
        // verus-boundary a0ee94e479736ec168f0001675710567e04d8b2f2aa6ba1e135329fdc7a03d0b Write the Serde map expectation to the native formatter.
        fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
            f.write_str("a map without duplicate members")
        }
        // verus-boundary 5667c6ced71b7beb2422b5f26fb8d7b068c48155cb728b31b694cbc7d6f19fd8 Pass native MapAccess to decode_members and render the offending duplicate key.
        fn visit_map<A: serde::de::MapAccess<'de>>(self, map: A) -> Result<Self::Value, A::Error> {
            struct Input<'de, A, T>(A, BTreeMap<String, T>, std::marker::PhantomData<&'de ()>);
            impl<'de, A: serde::de::MapAccess<'de>, T: Deserialize<'de>> Members<A::Error>
                for Input<'de, A, T>
            {
                // verus-boundary ef28c9be988421b0f4563151abbb0ed6004a1c1721372b15b1aa0d107f26a8eb Read only the next Serde key and propagate its decoder error.
                fn key(&mut self) -> Result<Option<String>, A::Error> {
                    self.0.next_key()
                }
                // verus-boundary a5fca154a3b74bad94223d15ecc18cc607b62b6972cf75cddbfe03e17a1091dc Observe membership of the exact key in the decoded BTreeMap.
                fn known(&self, key: &String) -> bool {
                    self.1.contains_key(key)
                }
                // verus-boundary 2da3bc23f4bc7c15fc5d316079a4291ca9bb85565daf2fd64b1fc0c0fbea569e Decode one typed value and insert it into the native map on success.
                fn read_value(&mut self, key: String) -> Result<(), A::Error> {
                    self.1.insert(key, self.0.next_value::<T>()?);
                    Ok(())
                }
            }
            let mut input = Input(map, BTreeMap::new(), std::marker::PhantomData);
            if let Some(key) = decode_members(&mut input)? {
                return Err(serde::de::Error::custom(format!(
                    "duplicate JSON member {key}"
                )));
            }
            Ok(input.1)
        }
    }
    d.deserialize_map(Entries(std::marker::PhantomData))
}

// Opaque evidence still needs recursive duplicate detection inside its values.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 2e1d6d2d572354a4f04dc7cf27c41cedc2f150f8688157a76a9d1ff3615dafd2 Use the recursive strict JSON decoder and convert its native typed map error.
fn strict_evidence<'de, D>(d: D) -> Result<BTreeMap<String, Value>, D::Error>
where
    D: serde::Deserializer<'de>,
{
    serde_json::from_value(crate::document::strict_json_value(d)?).map_err(serde::de::Error::custom)
}

// Immutable namespace identity. Membership and mutable state live only in the
// producer-written object registrations, never in a shared mutable catalogue.
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct Owner {
    schema: String,
    producer: String,
    directory_id: String,
    records_id: String,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct ObjectRecord<T = Object> {
    schema: String,
    owner_sha256: String,
    object: T,
}

#[cfg(not(verus_keep_ghost))]
struct Loaded {
    producer: String,
    directory_id: String,
    owner_id: String,
    objects: Vec<Arc<Object>>,
}

#[cfg(not(verus_keep_ghost))]
pub struct Store {
    directory: PathBuf,
    owner: Owner,
    owner_bytes: Vec<u8>,
    state: Loaded,
    object_guard: Option<DirectoryGate>,
    began: std::time::Instant,
}

// The physical store already exists. Lock it before examining birth state, so
// publishing the named lease cannot expose an unlocked, unexplained birth to
// another ordinary publisher. This gate never creates or adopts an owner file.
#[cfg(not(verus_keep_ghost))]
pub struct DirectoryGate(crate::ownership::DirectoryLease);

#[cfg(not(verus_keep_ghost))]
pub struct DirectoryAttempts<'a, F, S> {
    pub directory: &'a Path,
    pub began: std::time::Instant,
    pub observer: &'a mut F,
    pub sleep: S,
}
#[cfg(not(verus_keep_ghost))]
impl<F: FnMut(&str), S: FnMut(std::time::Duration)> WaitSource<GateEvent<DirectoryGate>, u64>
    for DirectoryAttempts<'_, F, S>
{
    // verus-boundary 0098ab8ecabd20d26ca4f5464dd897734f109d39367e2853220afb1e7df61a01 Feed one kernel attempt to directory_event and observe monotonic time only on contention. Eventual acquisition, error or clock expiry is assumed.
    fn receive_event(&mut self) -> GateEvent<DirectoryGate> {
        directory_event(DirectoryGate::available(self.directory), || {
            (self.observer)("birth-gate-busy");
            self.began.elapsed().as_nanos()
        })
    }
    // verus-boundary 09049985a3653522817833025fbb281af037ee01f84d4782b29673aa1c045bf0 Pass the millisecond duration to the sleeper bound by DirectoryGate::acquire.
    fn apply_event(&mut self, millis: u64) {
        (self.sleep)(std::time::Duration::from_millis(millis));
    }
}

#[cfg(not(verus_keep_ghost))]
impl DirectoryGate {
    // verus-boundary 1e7be51a628f19384b73992bda7f024bc5740a573cc687bc6f4060e1b4a9e55b Bind acquire_directory to the native directory, clock, observer and timeout message.
    pub fn acquire(
        directory: &Path,
        began: std::time::Instant,
        bound: std::time::Duration,
        observer: &mut impl FnMut(&str),
    ) -> Result<Self, String> {
        let mut io = DirectoryAttempts {
            directory,
            began,
            observer,
            sleep: std::thread::sleep,
        };
        acquire_directory(&mut io,bound.as_nanos())?.ok_or_else(||format!(
            "producer directory admission remains busy; preserve objects: directory={} elapsed_millis={} bound_millis={}",
            directory.display(),began.elapsed().as_millis(),bound.as_millis()))
    }

    // verus-boundary 6b1bbfb6e12d74fee39201b3646e25e2764df0cda39ae015b30c34cca7ba647b Request nonblocking exclusive ownership from DirectoryLease.
    pub fn available(directory: &Path) -> Result<Option<Self>, String> {
        crate::ownership::DirectoryLease::acquire(directory, true, None)
            .map(|lease| lease.map(Self))
    }
    // verus-boundary 4cee8b0d678731fe410080047f3043cdc72ebadeac5ecb8ea11d451793aae26b Ask the kernel lease to recheck its physical identity.
    pub fn stable(&self) -> Result<(), String> {
        self.0.stable()
    }
}

#[cfg(not(verus_keep_ghost))]
impl Store {
    // verus-boundary 9fbc9e10eb4f8be9c7ed23b28867c1046057737d97884224397cc772135e2b1c Invoke the explicit partition adapter without interruption injection.
    pub fn partition(directory: &Path, producer: &str, candidate: &str) -> Result<Value, String> {
        Self::partition_observed(directory, producer, candidate, |_| Ok(()))
    }

    // verus-boundary 1a3fc62d974c1187ef2de36a793dfa05621de88153bab13e596add64ae34d58b Supply legacy bytes, file identities, leases and staged IO to partition_route, replay_entries, partition_write and activate_partition.
    fn partition_observed(
        directory: &Path,
        producer: &str,
        candidate: &str,
        mut observer: impl FnMut(&str) -> Result<(), String>,
    ) -> Result<Value, String> {
        let path = no_symlink_parents(directory, "objects.json")?;
        let bytes = fs::read(&path).map_err(|e| e.to_string())?;
        match partition_route(serde_json::from_slice::<Owner>(&bytes).is_ok(), || {
            Ok(json(&bytes)?.get("record_layout").is_some())
        })? {
            Partition::Current => {
                Self::open(directory, producer, false)?;
                return Ok(value!({"status":"already-current","producer":producer,
                    "disposal":"not-performed","historical_outcomes":"unchanged"}));
            }
            Partition::Layout => {
                return layout_migration::partition(
                    directory, producer, candidate, &bytes, observer,
                );
            }
            Partition::Registry => (),
        }
        // Only this explicit current-owner operation reads the superseded data.
        // Ordinary publication has no v1 decoder or fallback.
        let previous: LegacyRegistry = serde_json::from_slice(&bytes).map_err(|e| e.to_string())?;
        let original_identity = fingerprint(&path)?;
        let began = std::time::Instant::now();
        let bound = std::time::Duration::from_secs(30);
        if !legacy_identity(&previous.schema, &previous.producer, producer, || {
            Ok(previous.directory_id == directory_id(directory)?)
        })? {
            return Err("producer partition input identity differs; preserve originals".into());
        }
        let lease = Lease::acquire(
            &no_symlink_parents(directory, "registry.lease")?,
            Some(&previous.lease_id),
            false,
            true,
            Some(bound),
        )?
        .ok_or("producer partition has live v1 writers")?;
        let birth = DirectoryGate::acquire(directory, began, bound, &mut |_| {})?;
        let unchanged = || {
            partition_source(
                fs::read(&path)
                    .map(|data| data == bytes)
                    .map_err(|e| e.to_string()),
                || Ok(fingerprint(&path)? == original_identity),
            )
        };
        if !unchanged()? {
            return Err("producer partition input changed during exclusion".into());
        }
        crate::verified_lifecycle::replay_entries(
            BTreeSet::new(),
            previous.objects.len(),
            |mut seen, i| {
                let object = &previous.objects[i];
                Self::record_name(&object.path)?;
                if !legacy_member(
                    seen.insert(&object.path),
                    object.consumers.len(),
                    object.cache_lease.is_some(),
                ) {
                    return Err("invalid exact producer object registration".to_string());
                }
                Ok(seen)
            },
        )?;
        let records = no_symlink_parents(directory, "producer-records")?;
        let created = match fs::create_dir(&records) {
            Ok(()) => true,
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => false,
            Err(error) => return Err(error.to_string()),
        };
        let owner = Owner {
            schema: "chrono-retained-producer/v2".into(),
            producer: producer.into(),
            directory_id: previous.directory_id.clone(),
            records_id: directory_id(&records)?,
        };
        let namespace = value!({"schema":"chrono-producer-partition-namespace/v1",
            "owner":owner,"source_sha256":sha256(&bytes),"source_length":bytes.len(),
            "original_identity":original_identity,"task_completion":"not-claimed"});
        let namespace_name = format!(
            "producer-partition-namespace-{}.json",
            sha256(&serde_json::to_vec(&namespace).map_err(|e| e.to_string())?)
        );
        namespace_birth(created, || {
            let retained = fs::read(no_symlink_parents(directory, &namespace_name)?)
                .map_err(|e| format!("unknown producer metadata namespace; preserve it: {e}"))?;
            Ok(json(&retained)? == namespace)
        })?;
        let namespace = Self::receipt_in(directory, "producer-partition-namespace", &namespace)?;
        let source_name = format!("producer-partition-source-{}.json", sha256(&bytes));
        let source_path = no_symlink_parents(directory, &source_name)?;
        let retained = |path: &Path, expected: &[u8]| match fs::read(path) {
            Ok(data) => Ok(Some(data == expected)),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
            Err(e) => Err(e.to_string()),
        };
        partition_write(retained(&source_path, &bytes), false, || {
            write_bytes(&source_path, &bytes, true)
        })?;
        let mut owner_bytes = serde_json::to_vec_pretty(&owner).map_err(|e| e.to_string())?;
        owner_bytes.push(b'\n');
        let declarations = crate::verified_lifecycle::replay_entries(
            Vec::new(),
            previous.objects.len(),
            |mut declarations, i| {
                let object = &previous.objects[i];
                let name = Self::record_name(&object.path)?;
                let destination = no_symlink_parents(directory, &name)?;
                let next = ObjectRecord {
                    schema: "chrono-retained-producer-object/v1".into(),
                    owner_sha256: sha256(&owner_bytes),
                    object,
                };
                let next_bytes = serde_json::to_vec(&next).map_err(|e| e.to_string())?;
                partition_write(retained(&destination, &next_bytes), true, || {
                    write_bytes_staged(&destination, &next_bytes, false, directory)
                })?;
                declarations.push(value!({"path":name,"sha256":sha256(&next_bytes)}));
                Ok::<_, String>(declarations)
            },
        )?;
        observer("partition-records-published")?;
        let record = value!({"schema":"chrono-producer-partition/v1","producer":producer,
            "candidate":candidate,"source":{"path":source_name,"sha256":sha256(&bytes),
            "length":bytes.len(),"original_identity":original_identity},"namespace":namespace,
            "registrations":declarations,"owner_sha256":sha256(&owner_bytes),
            "historical_outcomes":"unchanged","disposal":"not-performed",
            "task_completion":"not-claimed"});
        let receipt = Self::receipt_in(directory, "producer-partition", &record)?;
        // Excluded v1 writers reject the new strict owner after activation.
        activate_partition(
            lease.stable(),
            || birth.stable(),
            unchanged,
            || write_bytes(&path, &owner_bytes, false),
        )?;
        Ok(
            value!({"status":"partitioned","producer":producer,"receipt":receipt,
            "objects":previous.objects.len(),"disposal":"not-performed",
            "historical_outcomes":"unchanged"}),
        )
    }

    // verus-boundary 5ee0ad95fa6a149c4f63d18d31cd69cc3779e5936651f90ac21c71bbf0b30a4c Invoke the physical store opener without the scheduling observer.
    fn open(directory: &Path, producer: &str, create: bool) -> Result<Self, String> {
        Self::open_observed(directory, producer, create, |_| {})
    }

    // verus-boundary eef620788462303591bb0e1c06efc167c773f26888613e1efce2dac977a64ba1 Bind begin_birth, admit_birth and open_identity to directory exclusion and the original owner document.
    fn open_observed(
        directory: &Path,
        producer: &str,
        create: bool,
        mut observer: impl FnMut(&str),
    ) -> Result<Self, String> {
        observer("store-open-entered");
        absolute(directory, false)?;
        if producer.is_empty() {
            return Err("producer identity is required".into());
        }
        let began = std::time::Instant::now();
        let path = no_symlink_parents(directory, "objects.json")?;
        if begin_birth(path.exists(), create) {
            observer("birth-gate-entered");
            let birth = DirectoryGate::acquire(
                directory,
                began,
                std::time::Duration::from_secs(30),
                &mut observer,
            )?;
            observer("birth-gate-acquired");
            // A surviving registry lease blocks a new namespace.
            if admit_birth(path.exists(), || {
                Ok(no_symlink_parents(directory, "registry.lease")?.exists())
            })? {
                let records = no_symlink_parents(directory, "producer-records")?;
                fs::create_dir(&records).map_err(|e| {
                    format!("producer record birth unavailable; preserve originals: {e}")
                })?;
                let owner = Owner {
                    schema: "chrono-retained-producer/v2".into(),
                    producer: producer.into(),
                    directory_id: directory_id(directory)?,
                    records_id: directory_id(&records)?,
                };
                birth.stable()?;
                write_json(&path, &owner, true)?;
            }
        }
        observer("registry-read-entered");
        let owner_bytes = fs::read(&path)
            .map_err(|e| format!("producer owner unavailable; preserve objects: {e}"))?;
        let owner: Owner = serde_json::from_slice(&owner_bytes)
            .map_err(|e| format!("producer owner requires current v2 format; use explicit producer partition migration for retained v1 data: {e}"))?;
        let owner_id = fingerprint(&path)?;
        if !open_identity(
            &owner.schema,
            &owner.producer,
            producer,
            || Ok(owner.directory_id == directory_id(directory)?),
            || {
                Ok(owner.records_id
                    == directory_id(&no_symlink_parents(directory, "producer-records")?)?)
            },
        )? {
            return Err("producer owner identity differs; preserve objects".into());
        }
        observer("registry-read-returned");
        let store = Self {
            directory: directory.into(),
            state: Loaded {
                producer: owner.producer.clone(),
                directory_id: owner.directory_id.clone(),
                owner_id,
                objects: vec![],
            },
            owner,
            owner_bytes,
            object_guard: None,
            began,
        };
        store.owner_stable()?;
        observer("store-open-returned");
        Ok(store)
    }

    // verus-boundary 7b53161095186d99fcc1d95e961864afa61bd8eeef6888f09003ea74860f7f57 Supply the original owner binding and native observations to owner_unchanged.
    fn owner_stable(&self) -> Result<(), String> {
        let path = no_symlink_parents(&self.directory, "objects.json")?;
        if !owner_unchanged(
            OwnerBinding {
                directory: &self.owner.directory_id,
                records: &self.owner.records_id,
                fingerprint: &self.state.owner_id,
                bytes: &self.owner_bytes,
            },
            directory_id(&self.directory),
            || directory_id(&no_symlink_parents(&self.directory, "producer-records")?),
            || fingerprint(&path),
            || fs::read(&path).map_err(|e| e.to_string()),
        )? {
            return Err("producer owner changed; preserve objects".into());
        }
        Ok(())
    }

    // verus-boundary b8d29526e44360ab48984263459c5799f7d35b18bea208dfd2556a70d5e7a039 Validate object_address and format its SHA-256 registration path.
    fn record_name(object: &str) -> Result<String, String> {
        object_address(
            relative_path(object),
            Path::new(object).components().count(),
            object,
        )?;
        Ok(format!(
            "producer-records/{}.json",
            sha256(object.as_bytes())
        ))
    }

    // verus-boundary 1c72f04a7292b0fc556a58f1b6d854eef3fc8c0e265366851f20ed95f6eca5d4 Observe the exact record_name without following symlink parents.
    fn contains(&self, object: &str) -> Result<bool, String> {
        Ok(no_symlink_parents(&self.directory, &Self::record_name(object)?)?.exists())
    }

    // verus-boundary 404bc18fc62a87137d7a7029c521b0d3c05c58a9cd1c61bf2ef9b131ebe922f1 Release the prior drop_binding state and acquire the selected physical gate between owner checks.
    fn bind(&mut self, object: &str) -> Result<(), String> {
        self.owner_stable()?;
        drop_binding(&mut self.state.objects, &mut self.object_guard);
        self.object_guard = Some(DirectoryGate::acquire(
            &self.gate_path(object)?,
            self.began,
            std::time::Duration::from_secs(30),
            &mut |_| {},
        )?);
        self.owner_stable()
    }

    // verus-boundary ac58a41da1c1eef3d0e8e69210e30e1a7109b3b8687a5629c97a6df997a5c4cc Supply file type, typed JSON and resolved addresses to physical_record and exact_registration.
    fn decode_record(&self, path: &Path) -> Result<Arc<Object>, String> {
        if !physical_record(
            fs::symlink_metadata(path)
                .map(|m| m.is_file())
                .map_err(|e| e.to_string()),
            || {
                fs::symlink_metadata(path)
                    .map(|m| m.file_type().is_symlink())
                    .map_err(|e| e.to_string())
            },
        )? {
            return Err("producer registration must be a physical regular file".into());
        }
        let bytes = fs::read(path).map_err(|e| e.to_string())?;
        let record: ObjectRecord = serde_json::from_slice(&bytes).map_err(|e| e.to_string())?;
        if !exact_registration(
            &record.schema,
            record.owner_sha256 == sha256(&self.owner_bytes),
            || {
                Ok(path
                    == no_symlink_parents(
                        &self.directory,
                        &Self::record_name(&record.object.path)?,
                    )?)
            },
            record.object.consumers.len(),
            record.object.cache_lease.is_some(),
        )? {
            return Err("invalid exact producer object registration".into());
        }
        Ok(Arc::new(record.object))
    }

    // verus-boundary 4f11da5101d72d7cbeb051c20c0e65a48d8984dce6b06abea9f5382fb29d7bf3 Use loaded_object before native binding and record retrieval.
    fn load(&mut self, object: &str) -> Result<usize, String> {
        if loaded_object(self.state.objects.first().map(|o| o.path.as_str()), object) {
            return Ok(0);
        }
        self.bind(object)?;
        self.load_owned(object)
    }

    // verus-boundary afcc583873b67a9bbac4913e05577e0ebd664aaa5c1ee9a5362076e54ce645c5 Supply lease state and nonblocking lock observations to loaded_object, drop_binding and load_if_held.
    fn load_available(&mut self, object: &str) -> Result<bool, String> {
        self.owner_stable()?;
        if loaded_object(self.state.objects.first().map(|o| o.path.as_str()), object) {
            self.object_guard
                .as_ref()
                .ok_or("loaded producer metadata has no exclusion")?
                .stable()?;
            return Ok(true);
        }
        drop_binding(&mut self.state.objects, &mut self.object_guard);
        self.object_guard = DirectoryGate::available(&self.gate_path(object)?)?;
        load_if_held(self.object_guard.is_some(), || self.load_owned(object))
    }

    // verus-boundary 65e049ba97edaa496a542e2b0bfd1080211789d8243021561ef83bd6310238c8 Resolve recorded rolling paths and physical identity under metadata_gate.
    fn gate_path(&self, object: &str) -> Result<PathBuf, String> {
        let record = no_symlink_parents(&self.directory, &Self::record_name(object)?)?;
        let snapshot = record
            .exists()
            .then(|| self.decode_record(&record))
            .transpose()?;
        metadata_gate(
            snapshot.as_ref().and_then(|s| s.rolling.as_ref()),
            |rolling| {
                let path = no_symlink_parents(&self.directory, &rolling.metadata)?;
                let same = directory_id(&path)? == rolling.metadata_identity;
                Ok((path, same))
            },
            || no_symlink_parents(&self.directory, object),
        )
    }

    // verus-boundary 66ea2fd737259798a08fa2aa9484115de89413638a7ab38646fc890b8489e2f0 Supply the object and owner leases to accept_owned before storing the decoded Arc.
    fn load_owned(&mut self, object: &str) -> Result<usize, String> {
        let path = no_symlink_parents(&self.directory, &Self::record_name(object)?)?;
        let record = self.decode_record(&path)?;
        #[cfg(feature = "producer-birth-test")]
        super::service::observe_boundary("producer-decoded", &path);
        accept_owned(
            &record.path,
            object,
            || self.object_guard.as_ref().unwrap().stable(),
            || self.owner_stable(),
        )?;
        self.state.objects.push(record);
        #[cfg(feature = "producer-birth-test")]
        super::service::observe_boundary("producer-admitted", &path);
        Ok(0)
    }

    // This directory contains only explicit producer-written registrations. The
    // consumer reads their declared ownership; it never scans artifact trees or
    // infers membership, references or deletion eligibility from a filename.
    // verus-boundary bf7c698b634082623e97a78f89b7a6a73ec382b2a5a8b85af9f4c8d46f3707ab Collect ordered read_dir observations with walk_directory and collect_record, then sort by native object path.
    fn records(&self) -> Result<(Vec<Arc<Object>>, Vec<Value>), String> {
        self.owner_stable()?;
        let directory = no_symlink_parents(&self.directory, "producer-records")?;
        let entries = fs::read_dir(directory).map_err(|e| e.to_string())?;
        let (mut records, errors) = super::retirement::walk_directory(
            super::retirement::Entries(entries),
            (Vec::new(), Vec::new()),
            |(records, errors), entry| {
                let path = entry.map_err(|e| e.to_string())?.path();
                let item = self.decode_record(&path).map_err(|error|
                    value!({"producer":self.owner.producer,"registration":path,"status":"failed","error":error,"evidence":"retained"}));
                Ok(collect_record(records, errors, item))
            },
        )?;
        records.sort_by(|a, b| a.path.cmp(&b.path));
        self.owner_stable()?;
        Ok((records, errors))
    }

    // verus-boundary 2943f968d7482594a83ab0653788965d0a8b81f61503ebfa8159f3f9021f6992 Require object_exclusion before reading original evidence.
    fn stable(&self, object: &Object) -> Result<(), String> {
        object_exclusion(
            self.owner_stable(),
            self.object_guard.as_ref(),
            DirectoryGate::stable,
        )?;
        Self::stable_in(
            &self.directory,
            &self.state.producer,
            &self.state.directory_id,
            object,
        )
    }

    // verus-boundary a7703a1ebfdc73e2dd399dfa3f72c35ad5cc729ab5c6bd65324731385f29ac21 Bind producer_intent, sealed_publication and consumer_publication to exact bytes and ordered replay_entries.
    fn stable_in(
        directory: &Path,
        producer: &str,
        directory_id_expected: &str,
        object: &Object,
    ) -> Result<(), String> {
        if directory_id(directory)? != directory_id_expected {
            return Err("producer artifact identity changed; preserve object".into());
        }
        rolling::physical_stable(directory, object)?;
        let intent = no_symlink_parents(directory, &object.intent.path)?;
        let bytes = fs::read(intent).map_err(|e| e.to_string())?;
        let intent = json(&bytes)?;
        if !producer_intent(
            sha256(&bytes) == object.intent.sha256,
            intent["path"] == object.path,
            intent["identity"] == object.identity,
            intent["producer"] == producer,
            intent["rolling_directory"].as_bool().unwrap_or(false),
            object.rolling.as_ref().map(|r| {
                (
                    intent["born_at"] == r.born_at,
                    intent["deadline"] == value!(r.deadline),
                    r.born_at,
                    r.deadline,
                )
            }),
            object
                .cache_lease
                .as_ref()
                .map(|_| intent["cache_lease"] == value!(object.cache_lease)),
        ) {
            return Err("producer intent changed; preserve object".into());
        }
        sealed_publication(object.sealed, object.publication.as_ref(), |publication| {
            let bytes = fs::read(no_symlink_parents(directory, &publication.path)?)
                .map_err(|e| e.to_string())?;
            published_bytes(sha256(&bytes) == publication.sha256, || {
                Ok(json(&bytes)?
                    == value!({
                        "schema":"chrono-retained-artifact-publication/v1","intent":object.intent,
                        "generated":object.generated,"evidence":object.evidence
                    }))
            })
        })?;
        let _ = crate::verified_lifecycle::replay_entries(
            object.consumers.iter(),
            object.consumers.len(),
            |mut it, _| {
                let (consumer, reference) = it.next().expect("fixed producer consumers");
                consumer_publication(
                    reference.receipt.as_ref(),
                    reference.released,
                    intent["consumer"] == *consumer,
                    |receipt| {
                        let bytes = fs::read(no_symlink_parents(directory, &receipt.path)?)
                            .map_err(|e| e.to_string())?;
                        published_bytes(sha256(&bytes) == receipt.sha256, || {
                            Ok(json(&bytes)?
                                == value!({
                                    "schema":"chrono-retained-artifact-reference/v1","path":object.path,
                                    "identity":object.identity,"intent":object.intent,"consumer":consumer,
                                    "released":reference.released,"reason":reference.reason
                                }))
                        })
                    },
                )?;
                Ok::<_, String>(it)
            },
        )?;
        let _ = crate::verified_lifecycle::replay_entries(
            object.evidence.iter(),
            object.evidence.len(),
            |mut it, _| {
                let (path, observed) = it.next().expect("fixed producer evidence");
                let bytes = fs::read(no_symlink_parents(&directory.join(&object.path), path)?)
                    .map_err(|e| e.to_string())?;
                if observed != &value!({"sha256":sha256(&bytes),"length":bytes.len()}) {
                    return Err("producer original evidence changed; preserve object".to_string());
                }
                Ok(it)
            },
        )?;
        Ok(())
    }

    // verus-boundary 822237d5ba863d91eb3362b40f3130bc547863d979bdbf8bdf0c07c469655351 Serialize and stage the single registration accepted by object_exclusion and save_object.
    fn save(&mut self, changed: usize) -> Result<(), String> {
        object_exclusion(
            self.owner_stable(),
            self.object_guard.as_ref(),
            DirectoryGate::stable,
        )?;
        save_object(&self.state.objects, changed, |object| {
            let path = no_symlink_parents(&self.directory, &Self::record_name(&object.path)?)?;
            let publication = ObjectRecord {
                schema: "chrono-retained-producer-object/v1".into(),
                owner_sha256: sha256(&self.owner_bytes),
                object: object.as_ref(),
            };
            let bytes = serde_json::to_vec(&publication).map_err(|e| e.to_string())?;
            write_bytes_staged(&path, &bytes, false, &self.directory)
        })
    }

    // verus-boundary 9326830d2ad71d5acc3a04188d1af01df673e49824e8ed175e7a21037cf08120 Resolve receipt publication against this physical store.
    fn receipt(&self, prefix: &str, value: &Value) -> Result<Receipt, String> {
        Self::receipt_in(&self.directory, prefix, value)
    }

    // verus-boundary 478901d64b553b9d69c7ef8829f4b5b1f88cd3bdd06f731bdda38197c4668a17 Bind receipt_address and retain_receipt to serialized bytes, hashing, native reads and immutable writes.
    fn receipt_in(directory: &Path, prefix: &str, value: &Value) -> Result<Receipt, String> {
        let name = receipt_address(
            prefix,
            &sha256(&serde_json::to_vec(value).map_err(|e| e.to_string())?),
        );
        let physical = no_symlink_parents(directory, &name)?;
        let existing = match fs::read(&physical) {
            Ok(bytes) => Ok(Some(bytes)),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
            Err(e) => Err(e.to_string()),
        };
        let bytes = retain_receipt(
            existing,
            |data| Ok(json(data)? == *value),
            || write_json(&physical, value, true),
        )?;
        Ok(Receipt {
            path: name,
            sha256: sha256(&bytes),
        })
    }
}

#[cfg(not(verus_keep_ghost))]
impl Manager {
    // verus-boundary f0c0bf3feb4b69cb5c8267ca9fa0a181059f9f5c93c5b3cf33b1d4935ff2098a Bind partition_entry and find_producer_declaration to the coordinator, enrollment lease and Git checkout.
    pub(in crate::automatic) fn partition_producer(
        &self,
        r: &mut Runner,
        target: &Path,
        producer: &str,
        report: &mut Value,
    ) -> Result<(), String> {
        let i = partition_entry(target == self.inputs.policy.coordinator_root, || {
            self.ledger.current_entry(target)
        })?;
        let entry = &self.ledger.entries[i];
        let lease = self
            .lease(entry, true)?
            .ok_or("producer partition has live coordinator consumers")?;
        self.check_entry(r, entry, &self.inputs.anchor_head, None)?;
        let policies = &self.inputs.policy.retained_producers;
        let index = find_producer_declaration(policies, producer, false)
            .map_err(|_| "producer partition is not explicitly adopted")?;
        let policy = &policies[index];
        self.stable(r)?;
        report["producer_partition"] = Store::partition(
            &policy.directory(target)?,
            producer,
            &self.inputs.anchor_head,
        )?;
        lease.stable()?;
        self.stable(r)
    }
}

/// Handle to one exact producer artifact; dropping it never publishes release.
#[cfg(not(verus_keep_ghost))]
pub struct RetainedArtifact {
    directory: PathBuf,
    producer: String,
    object: String,
    maintenance_root: Option<PathBuf>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 4b3addf18fcbfd0eda4f15bb46ea172df92619eecb6b85ceac7aba3435675415 Apply generated_member and output_overlap to literal native paths through replay_entries and all_recovery_rows.
fn generated_paths(paths: &[String]) -> Result<(), String> {
    let protected = [
        "stdout.bin",
        "stderr.bin",
        "binding.json",
        "configuration",
        ".chrono-harness/state/command-captures",
    ];
    crate::verified_lifecycle::replay_entries(BTreeSet::new(), paths.len(), |mut seen, i| {
        let path = &paths[i];
        let trimmed = path.trim_end_matches('/');
        generated_member(
            path.ends_with('/'),
            seen.insert(path),
            || relative_path(trimmed),
            || {
                Path::new(path)
                    .components()
                    .any(|part| part.as_os_str() == ".git")
            },
            || {
                !crate::verified_lifecycle::all_recovery_rows(protected.len(), |j| {
                    let p = protected[j];
                    !output_overlap(
                        Path::new(p).starts_with(trimmed),
                        Path::new(path).starts_with(p),
                    )
                }) || !crate::verified_lifecycle::all_recovery_rows(paths.len(), |j| {
                    paths[j] == *path || !path.starts_with(&paths[j])
                })
            },
        )?;
        Ok::<_, String>(seen)
    })?;
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
impl RetainedArtifact {
    /// Test-only interruption seam for the exact conversion producer. The
    /// public lifecycle entry separately verifies coordinator enrollment/policy.
    #[cfg(feature = "producer-birth-test")]
    #[doc(hidden)]
    // verus-boundary fd8586840e3ba1666e101430a6c4265548e7a1add800f6e08affef5a600e3296 Expose the real partition publisher with a test interruption callback.
    pub fn partition_with_observer(
        directory: &Path,
        producer: &str,
        candidate: &str,
        observer: impl FnMut(&str) -> Result<(), String>,
    ) -> Result<Value, String> {
        Store::partition_observed(directory, producer, candidate, observer)
    }

    /// Resolve publication through the same committed policy and coordinator as drain.
    /// This does not release consumers, drain stores, or authorize checkout disposal.
    // verus-boundary e210a478430aa3133a297f889f9d27449d63b95bc5fc794d67f04d6374aa8fa9 Supply the non-temporary resolve_store result to store_outputs.
    pub fn registered_store(
        host_root: &Path,
        config_path: &str,
        producer: &str,
    ) -> Result<(PathBuf, Vec<String>), String> {
        store_outputs(Self::resolve_store(host_root, config_path, producer, false))
    }

    // verus-boundary 6e82a83a4e2d512eb3c6e4b01aaa15e7256a56d9e6bba8f639fc9c2e077e77af Return take_resolved_store for the single requested producer.
    fn resolve_store(
        host_root: &Path,
        config_path: &str,
        producer: &str,
        temporary: bool,
    ) -> Result<(PathBuf, Vec<String>, PathBuf), String> {
        take_resolved_store(Self::resolve_stores(
            host_root,
            config_path,
            &[producer],
            temporary,
        )?)
        .map_err(String::from)
    }

    // verus-boundary a876138d159e98ce30a50518550438fe477808d3ea2aa2f5979c0a744ac2141d Bind committed policy and the resolution report to visit_producer_stores, find_producer_declaration and store_resolution.
    fn resolve_stores(
        host_root: &Path,
        config_path: &str,
        producers: &[&str],
        temporary: bool,
    ) -> Result<Vec<(PathBuf, Vec<String>, PathBuf)>, String> {
        let root = fs::canonicalize(host_root).map_err(|e| e.to_string())?;
        let (config, bytes) = crate::configuration(&root, config_path)?;
        let mut selected = None;
        let report = start::with_report(
            &root,
            config_path,
            config,
            &bytes,
            "producer-store",
            "resolved",
            |r, _token, report| {
                let inputs = PolicyInputs::load(r, &root, config_path, &bytes)?
                    .ok_or("retained producer owner is not opted in")?;
                let (stores, resolved) = visit_producer_stores(
                    Vec::with_capacity(producers.len()),
                    producers,
                    &|mut stores: Vec<(PathBuf, Vec<String>, PathBuf)>, _, producer: &&str| {
                        let result: Result<bool, String> = (|| {
                            let index = find_producer_declaration(
                                &inputs.anchor_policy.retained_producers,
                                producer,
                                temporary,
                            )
                            .map_err(|error| error.message())?;
                            let declaration = &inputs.anchor_policy.retained_producers[index];
                            stores.push((
                                declaration.directory(&inputs.policy.coordinator_root)?,
                                declaration.generated_outputs.clone(),
                                inputs.policy.coordinator_root.clone(),
                            ));
                            Ok(true)
                        })();
                        (stores, result)
                    },
                );
                resolved?;
                inputs.anchor_stable(r)?;
                report["coordinator_root"] = value!(inputs.policy.coordinator_root);
                report["producers"] = value!(producers);
                report["stores"] = value!(stores);
                selected = Some(stores);
                Ok(())
            },
        )?;
        store_resolution(
            report["status"].as_str().unwrap_or_default(),
            report["error"].as_str(),
            selected,
        )
    }

    /// Bind activation to the exact existing owner; never infer a root from directories.
    // verus-boundary 9b07c2753c367392b595b02239909bc34f46965c38e650d7faffe5d5a2713502 Apply bind_coordinator to the canonical registered directory.
    pub fn bind_maintenance_owner(
        &mut self,
        host_root: &Path,
        config_path: &str,
    ) -> Result<(), String> {
        let root = fs::canonicalize(host_root).map_err(|e| e.to_string())?;
        let (directory, _, coordinator) =
            Self::resolve_store(&root, config_path, &self.producer, false)?;
        bind_coordinator(
            &mut self.maintenance_root,
            directory == self.directory,
            coordinator,
        )
        .map_err(String::from)
    }

    // verus-boundary fa3e10d57d0816783a6b2fa02ab24fc781375a80c0831d7df6b058f73a961cc3 Enter the registered producer birth path without a scheduling observer.
    pub fn begin(
        directory: &Path,
        producer: &str,
        artifact: &Path,
        generated_outputs: &[String],
        consumer: &str,
        retention_reason: &str,
    ) -> Result<Self, String> {
        Self::begin_observed(
            directory,
            producer,
            artifact,
            generated_outputs,
            consumer,
            retention_reason,
            |_| {},
        )
    }

    /// Test-only scheduling seam; runs the same birth and registration code.
    #[cfg(feature = "producer-birth-test")]
    #[doc(hidden)]
    // verus-boundary 0d6b64e889ae9a0fce8869518b577254fccc8535de85fa50b4c835790bfbf5ae Exercise the production birth path with a test scheduling observer.
    pub fn begin_with_birth_observer(
        directory: &Path,
        producer: &str,
        artifact: &Path,
        generated_outputs: &[String],
        consumer: &str,
        retention_reason: &str,
        observer: impl FnMut(&str),
    ) -> Result<Self, String> {
        Self::begin_observed(
            directory,
            producer,
            artifact,
            generated_outputs,
            consumer,
            retention_reason,
            observer,
        )
    }

    // verus-boundary e21fe6b2360dd8a45890da83f0c4c97ee0b9ea9c48d5e6540f20b8fd8257db6a Bind named_consumer, fresh_object, check_registration and the exact record save to the physical allocation and intent.
    fn begin_observed(
        directory: &Path,
        producer: &str,
        artifact: &Path,
        generated_outputs: &[String],
        consumer: &str,
        retention_reason: &str,
        mut observer: impl FnMut(&str),
    ) -> Result<Self, String> {
        generated_paths(generated_outputs)?;
        if !named_consumer(consumer, retention_reason) {
            return Err("producer requires a consumer and retention reason".into());
        }
        let mut store = Store::open_observed(directory, producer, true, &mut observer)?;
        let object = artifact
            .strip_prefix(directory)
            .map_err(|e| e.to_string())?
            .to_str()
            .ok_or("producer path UTF-8")?
            .to_owned();
        relative_path(&object)?;
        if !fresh_object(Path::new(&object).components().count(), || {
            store.contains(&object)
        })? {
            return Err("producer artifact must be one new exact child directory".into());
        }
        let identity = directory_id(&no_symlink_parents(directory, &object)?)?;
        store.bind(&object)?;
        check_registration(store.contains(&object))?;
        observer("object-record-admitted");
        let intent = store.receipt(
            "producer-intent",
            &value!({
                "schema":"chrono-retained-artifact-intent/v1","producer":producer,
                "path":object,"identity":identity,"generated_outputs":generated_outputs,
                "consumer":consumer,"retention_reason":retention_reason,
                "evidence_disposal":"not-authorized"
            }),
        )?;
        store.state.objects.push(Arc::new(Object {
            path: object.clone(),
            identity,
            intent,
            sealed: false,
            publication: None,
            generated: BTreeMap::new(),
            evidence: BTreeMap::new(),
            consumers: BTreeMap::from([(
                consumer.into(),
                Reference {
                    released: false,
                    reason: retention_reason.into(),
                    receipt: None,
                },
            )]),
            retention_reason: retention_reason.into(),
            disposed: false,
            attempts: vec![],
            cache_lease: None,
            bodies: BTreeMap::new(),
            rolling: None,
        }));
        store.save(store.state.objects.len() - 1)?;
        Ok(Self {
            directory: directory.into(),
            producer: producer.into(),
            object,
            maintenance_root: None,
        })
    }

    // verus-boundary 59779721682530acd5a42e3f13313479bc499c1704c13569a36c53da0720b9a1 Require loaded_index and native stability checks before returning a resumed handle.
    pub fn resume(directory: &Path, producer: &str, artifact: &Path) -> Result<Self, String> {
        let mut store = Store::open(directory, producer, false)?;
        let object = artifact
            .strip_prefix(directory)
            .map_err(|e| e.to_string())?
            .to_str()
            .ok_or("producer path UTF-8")?
            .to_owned();
        store.load(&object)?;
        let index = loaded_index(store.state.objects.len(), |i| {
            store.state.objects[i].path == object
        })
        .ok_or("unknown producer artifact; preserve it")?;
        store.stable(&store.state.objects[index])?;
        Ok(Self {
            directory: directory.into(),
            producer: producer.into(),
            object,
            maintenance_root: None,
        })
    }

    /// Publish identities only after the producer has retained its original bytes.
    // verus-boundary f5adc0333ceec228a36e7d36593b933d21c74b36409905cb8f2870a695dac407 Apply sealable, generated_directory and replay_entries to exact outputs and immutable receipt IO.
    pub fn seal(&self) -> Result<(), String> {
        let mut store = Store::open(&self.directory, &self.producer, false)?;
        store.load(&self.object)?;
        let i = loaded_index(store.state.objects.len(), |i| {
            store.state.objects[i].path == self.object
        })
        .ok_or("producer object missing")?;
        let object = &store.state.objects[i];
        store.stable(object)?;
        if !sealable(object.sealed, object.disposed, object.cache_lease.is_some()) {
            return Err("producer artifact is already sealed/disposed".into());
        }
        let intent: Value =
            json(&fs::read(self.directory.join(&object.intent.path)).map_err(|e| e.to_string())?)?;
        let paths: Vec<String> = serde_json::from_value(intent["generated_outputs"].clone())
            .map_err(|e| e.to_string())?;
        let root = no_symlink_parents(&self.directory, &self.object)?;
        let paths_count = paths.len();
        let (generated, _) = crate::verified_lifecycle::replay_entries(
            (BTreeMap::new(), paths.into_iter()),
            paths_count,
            |(mut map, mut paths), _| {
                let path = paths.next().expect("fixed generated paths");
                let physical = no_symlink_parents(&root, path.trim_end_matches('/'))?;
                let observed = match fs::symlink_metadata(&physical) {
                    Ok(m) => Ok(Some(m.is_dir())),
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
                    Err(e) => Err(e.to_string()),
                };
                if let Some(id) = generated_directory(observed, || directory_id(&physical))? {
                    map.insert(path, id);
                }
                Ok::<_, String>((map, paths))
            },
        )?;
        let originals = ["stdout.bin", "stderr.bin", "binding.json"];
        let evidence = crate::verified_lifecycle::replay_entries(
            BTreeMap::new(),
            originals.len(),
            |mut map, i| {
                let name = originals[i];
                let bytes =
                    fs::read(no_symlink_parents(&root, name)?).map_err(|e| e.to_string())?;
                map.insert(
                    name.into(),
                    value!({"sha256":sha256(&bytes),"length":bytes.len()}),
                );
                Ok::<_, String>(map)
            },
        )?;
        let publication = store.receipt(
            "producer-publication",
            &value!({
                "schema":"chrono-retained-artifact-publication/v1","intent":object.intent,
                "generated":generated,"evidence":evidence
            }),
        )?;
        let object = Arc::make_mut(&mut store.state.objects[i]);
        object.publication = Some(publication);
        object.generated = generated;
        object.evidence = evidence;
        object.sealed = true;
        store.save(i)
    }

    // verus-boundary ee9facd13e11529e93e64705724ffa85c26d326f0798de444ccf349c64f9f6fc Request the acquire branch of reference_state for this consumer.
    pub fn acquire(&self, consumer: &str, reason: &str) -> Result<(), String> {
        self.reference(consumer, reason, false)
    }

    // verus-boundary 371b56c33df88feab124f89d4a53c25c65c10ea4dd61e6e893e3c2c5777b97a8 Request the release branch of reference_state for this consumer.
    pub fn release(&self, consumer: &str, reason: &str) -> Result<(), String> {
        self.reference(consumer, reason, true)
    }

    // verus-boundary f48d80bbd7916de60d3797fb0f11890efff712353d143939a791b7f4a1f4318d Bind reference_state, reference_prefix and commit_reference to the lease, receipt, save and release notification.
    fn reference(&self, consumer: &str, reason: &str, released: bool) -> Result<(), String> {
        if !named_consumer(consumer, reason) {
            return Err("consumer/release reason required".into());
        }
        let mut store = Store::open(&self.directory, &self.producer, false)?;
        store.load(&self.object)?;
        let i = loaded_index(store.state.objects.len(), |i| {
            store.state.objects[i].path == self.object
        })
        .ok_or("producer object missing")?;
        let object = &store.state.objects[i];
        store.stable(object)?;
        let _cache = object
            .cache_lease
            .as_ref()
            .map(|binding| {
                Lease::acquire(
                    &no_symlink_parents(&self.directory, &binding.path)?,
                    Some(&binding.id),
                    false,
                    false,
                    None,
                )?
                .ok_or_else(|| {
                    "temporary cache recovery is active; reference not acquired".to_string()
                })
            })
            .transpose()?;
        reference_state(
            object.sealed,
            object.cache_lease.is_some(),
            object.disposed,
            released,
            object.consumers.contains_key(consumer),
        )?;
        let prefix = reference_prefix(object.rolling.as_ref().map(|r| r.metadata.as_str()));
        let receipt = store.receipt(
            &prefix,
            &value!({"schema":"chrono-retained-artifact-reference/v1",
            "path":object.path,"identity":object.identity,"intent":object.intent,
            "consumer":consumer,"released":released,"reason":reason}),
        );
        commit_reference(
            receipt,
            |receipt| {
                Arc::make_mut(&mut store.state.objects[i]).consumers.insert(
                    consumer.into(),
                    Reference {
                        released,
                        reason: reason.into(),
                        receipt: Some(receipt),
                    },
                );
                store.save(i)?;
                drop(store);
                Ok(())
            },
            released,
            self.maintenance_root.as_ref(),
            |root| crate::maintenance_signal::announce_adopted(root, "producer-release"),
        )
    }
}

/// One prospectively enrolled temporary allocation. Source and originals stay
/// in place after Drop or interruption; only its declared outputs enter drain.
/// Native consumers use bind_command; engine consumers inherit the same Scope.
#[cfg(not(verus_keep_ghost))]
pub struct TemporaryHost {
    path: PathBuf,
    lease: Option<Lease>,
    owner: Option<rolling::Owner>,
}

#[cfg(not(verus_keep_ghost))]
impl TemporaryHost {
    // verus-boundary 5b80eee20aa89f6d963dee948755cfe6501127921fc9c2966fef38fc70c478b4 Supply the temporary resolve_store result to store_outputs.
    pub fn registered_store(
        host_root: &Path,
        config_path: &str,
        producer: &str,
    ) -> Result<(PathBuf, Vec<String>), String> {
        store_outputs(RetainedArtifact::resolve_store(
            host_root,
            config_path,
            producer,
            true,
        ))
    }

    // verus-boundary 9e0c82474e7b52f365e5cb2e54098ed3fd9829ec2d70fa5beafe513cefd22c7a Forward literal native parameters without a rolling owner to allocate_owned.
    pub fn allocate(
        directory: &Path,
        producer: &str,
        generated_outputs: &[String],
        prefix: &str,
    ) -> Result<Self, String> {
        Self::allocate_owned(directory, producer, generated_outputs, prefix, None)
    }

    // verus-boundary ef5bc05c540d27e43bddbb60bcf441d2341ab7ffebfca4ef89c47843e1348cf3 Bind allocation_prefix, allocation_binding and rolling_deadline to kept directories, identities, gate, lease and publication IO.
    fn allocate_owned(
        directory: &Path,
        producer: &str,
        generated_outputs: &[String],
        prefix: &str,
        owner: Option<(rolling::Owner, &rolling::Policy)>,
    ) -> Result<Self, String> {
        generated_paths(generated_outputs)?;
        allocation_prefix(prefix.contains(['/', '\\', '\0']))?;
        let birth_window = owner
            .as_ref()
            .map(|(_, policy)| policy.birth_window())
            .transpose()?;
        fs::create_dir_all(directory).map_err(|e| e.to_string())?;
        let mut store = Store::open(directory, producer, true)?;
        // Keep immediately: even a failed/interrupted enrollment is an unknown
        // neighbor, never an implicitly reclaimable source or evidence object.
        let path = tempfile::Builder::new()
            .prefix(prefix)
            .tempdir_in(directory)
            .map_err(|e| e.to_string())?
            .keep();
        let object = path
            .file_name()
            .and_then(|s| s.to_str())
            .ok_or("allocation UTF-8")?
            .to_owned();
        let identity = directory_id(&path)?;
        let rolling = allocation_binding(
            &mut store,
            birth_window,
            |store, born_at, deadline| {
                let metadata = format!("rolling-metadata/{}", sha256(object.as_bytes()));
                let physical = no_symlink_parents(directory, &metadata)?;
                fs::create_dir_all(physical.parent().unwrap()).map_err(|e| e.to_string())?;
                fs::create_dir(&physical).map_err(|e| e.to_string())?;
                store.object_guard = Some(DirectoryGate::acquire(
                    &physical,
                    store.began,
                    std::time::Duration::from_secs(30),
                    &mut |_| {},
                )?);
                Ok(rolling::Directory {
                    metadata,
                    metadata_identity: directory_id(&physical)?,
                    born_at,
                    deadline: Some(deadline),
                    diagnostics: false,
                    terminal: None,
                    disposal_intent: None,
                    disposed: false,
                    disposed_at: None,
                })
            },
            |store| store.bind(&object),
        )?;
        let lease_path = rolling
            .as_ref()
            .map(|r| format!("{}/allocation.lease", r.metadata))
            .unwrap_or_else(|| format!("allocation-{}.lease", sha256(object.as_bytes())));
        let lease = Lease::acquire(
            &no_symlink_parents(directory, &lease_path)?,
            None,
            true,
            false,
            None,
        )?
        .ok_or("allocation lease unavailable")?;
        let binding = CacheLease {
            path: lease_path,
            id: lease.id().into(),
        };
        let intent = store.receipt(
            &rolling.as_ref().map(|r| format!("{}/producer-intent", r.metadata))
                .unwrap_or_else(|| "producer-intent".into()),
            &value!({
                "schema":"chrono-temporary-host-intent/v1","producer":producer,
                "path":object,"identity":identity,"generated_outputs":generated_outputs,
                "cache_lease":binding,"evidence_disposal":if rolling.is_some() { "terminal-handoff-and-retention" } else { "not-authorized" },
                "rolling_directory":rolling.is_some(),
                "born_at":rolling.as_ref().map(|r| r.born_at),
                "deadline":rolling.as_ref().and_then(|r| r.deadline),
                "producer_outcome":"not-established","task_completion":"not-claimed"
            }),
        )?;
        store.state.objects.push(Arc::new(Object {
            path: object,
            identity,
            intent,
            sealed: false,
            publication: None,
            generated: BTreeMap::new(),
            evidence: BTreeMap::new(),
            consumers: BTreeMap::new(),
            retention_reason:
                "prospective temporary source and original evidence; cache-only recovery".into(),
            disposed: false,
            attempts: vec![],
            cache_lease: Some(binding),
            bodies: BTreeMap::new(),
            rolling,
        }));
        store.save(store.state.objects.len() - 1)?;
        Ok(Self {
            path,
            lease: Some(lease),
            owner: owner.map(|(owner, _)| owner),
        })
    }

    // verus-boundary c2442b047ecf365df37e16de3fa76bfdae843f7ce6e9c9719af0eacc9a3ee48c Borrow the retained allocation Path without changing ownership.
    pub fn path(&self) -> &Path {
        &self.path
    }

    /// A declared cross-thread engine consumer enters its own process_fds Scope
    /// with this owned copy. It shares the existing kernel open description.
    // verus-boundary 9f72c74d2f8ab3ebb7832dbae4cd5f756ab5e555ecc29470450e59936d367162 Duplicate the native file only after stable_allocation.
    pub fn capability(&self) -> Result<fs::File, String> {
        stable_allocation(self.lease.as_ref(), Lease::stable)?.capability()
    }

    // verus-boundary 3a04085d1bd0c40bfce6dcfc468d46712dfc4c9f6cb469c012141f20de1031d2 Use stable_allocation before setting TMPDIR and forwarding the existing native scope once.
    pub fn bind_command(&self, command: &mut std::process::Command) -> Result<(), String> {
        stable_allocation(self.lease.as_ref(), Lease::stable)?;
        // The same exact allocation also holds nested default tempfile outputs.
        // It is retained source/evidence, never a disposable mixed TMPDIR root.
        command.env("TMPDIR", &self.path);
        // Lease is !Send and already owns a scope in this thread. Forward it
        // once; adding the explicit lease here duplicates that same capability.
        let _custody = crate::retention::forward_scope()?;
        crate::process_fds::forward_command(command, &[]).map(drop)
    }

    /// Native fixture output is written before join, independently of Drop.
    /// Captures remain evidence; a missing result never establishes completion.
    // verus-boundary b02b3b43502efb4a80da003e8ba976148483ddd70580b819317f2f3a2f75a91f Use bound_capture to check the binding result before forwarding to the retained capture path.
    pub fn capture_output(
        &self,
        command: &mut std::process::Command,
    ) -> Result<std::process::Output, String> {
        bound_capture(self.bind_command(command), || {
            Self::capture_bound_output(&self.path, command)
        })
    }

    /// Capture an already bound native route in its explicit retained host.
    /// The caller supplies that host's held capabilities and environment; this
    /// adapter records IO and actual join, and establishes no lifecycle custody.
    // verus-boundary db5f150ea50d8d23b15bb5bfca2a3ce1d5b7c388905d59cd36be5b6624317f64 Request capture_native with no input stream.
    pub fn capture_bound_output(
        root: &Path,
        command: &mut std::process::Command,
    ) -> Result<std::process::Output, String> {
        Self::capture_native(root, command, None)
    }

    /// Preserve an actual native protocol request before spawn as well as its
    /// original streams. A regular input file provides the same bytes and EOF.
    // verus-boundary 665fa4d4ede761eced995f22f72108851384a6a240bffe6c102f99a2cc9b50ad Forward the exact request bytes to capture_native.
    pub fn capture_bound_input(
        root: &Path,
        command: &mut std::process::Command,
        input: &[u8],
    ) -> Result<std::process::Output, String> {
        Self::capture_native(root, command, Some(input))
    }

    // verus-boundary 3735db284a74b1f22b876b04d648fc0ef6479774ad0ee56b40ff41716a4d0a68 Bind capture_stdin, join_capture and capture_streams to synced request files, intent, spawn, PID record, actual wait and original streams.
    fn capture_native(
        root: &Path,
        command: &mut std::process::Command,
        input: Option<&[u8]>,
    ) -> Result<std::process::Output, String> {
        let directory = root.join(".chrono-harness/state/command-captures");
        fs::create_dir_all(&directory).map_err(|e| e.to_string())?;
        let capture = tempfile::Builder::new()
            .prefix("native-")
            .tempdir_in(&directory)
            .map_err(|e| e.to_string())?
            .keep();
        let stdout = capture.join("stdout.bytes");
        let stderr = capture.join("stderr.bytes");
        let out = fs::File::create_new(&stdout).map_err(|e| e.to_string())?;
        let err = fs::File::create_new(&stderr).map_err(|e| e.to_string())?;
        let stdin = capture_stdin(
            input,
            |bytes| {
                let path = capture.join("stdin.bytes");
                let mut file = fs::File::create_new(&path).map_err(|e| e.to_string())?;
                use std::io::Write;
                file.write_all(bytes).map_err(|e| e.to_string())?;
                file.sync_all().map_err(|e| e.to_string())?;
                Ok::<_, String>(std::process::Stdio::from(
                    fs::File::open(path).map_err(|e| e.to_string())?,
                ))
            },
            std::process::Stdio::null,
        )?;
        let environment: BTreeMap<_, _> = command
            .get_envs()
            .map(|(k, v)| {
                (
                    k.to_string_lossy().into_owned(),
                    v.map(|v| sha256(v.as_encoded_bytes())),
                )
            })
            .collect();
        write_json(
            &capture.join("intent.json"),
            &value!({
                "schema":"chrono-temporary-native-capture/v1", "program":command.get_program().to_string_lossy(),
                "argv":command.get_args().map(|v| v.to_string_lossy()).collect::<Vec<_>>(),
                "cwd":command.get_current_dir(),"explicit_environment_sha256":environment,
                "stdout":"stdout.bytes","stderr":"stderr.bytes","producer_outcome":"not-established",
                "stdin":input.map(|bytes| value!({"path":"stdin.bytes","sha256":sha256(bytes),"length":bytes.len()})),
                "task_completion":"not-claimed"
            }),
            true,
        )?;
        command.stdin(stdin).stdout(out).stderr(err);
        let span = tracing::info_span!("fixture.native", capture = %capture.display(),
            program = %command.get_program().to_string_lossy(),
            argv = %value!(command.get_args().map(|v| v.to_string_lossy()).collect::<Vec<_>>()),
            launcher_pid = std::process::id(), child_pid = tracing::field::Empty);
        let _entered = span.enter();
        tracing::info!(
            event_id = "fixture.native_spawn",
            "original intent and streams created"
        );
        let mut child = command.spawn().map_err(|e| e.to_string())?;
        span.record("child_pid", child.id());
        let started = write_json(
            &capture.join("started.json"),
            &value!({"child_pid":child.id()}),
            true,
        );
        tracing::info!(
            event_id = "fixture.native_wait",
            "joining actual native child"
        );
        let status = join_capture(started, || {
            let status = child.wait().map_err(|e| e.to_string())?;
            tracing::info!(event_id = "fixture.native_joined", status = %status, "native child joined");
            Ok(status)
        })?;
        write_json(
            &capture.join("result.json"),
            &value!({"child_pid":child.id(),
            "status":status.to_string(),"exit_code":status.code(),"joined":true,
            "task_completion":"not-claimed"}),
            true,
        )?;
        let (stdout, stderr) = capture_streams(
            || fs::read(stdout).map_err(|e| e.to_string()),
            || fs::read(stderr).map_err(|e| e.to_string()),
        )?;
        let result = std::process::Output {
            status,
            stdout,
            stderr,
        };
        tracing::info!(
            event_id = "fixture.native_return",
            "original result and streams available"
        );
        Ok(result)
    }
}

#[cfg(not(verus_keep_ghost))]
impl ProducerPolicy {
    // verus-boundary e3342339639fe88b60257c45a32b65eb6b6e914a72ff6921b4c528fb20374de9 Resolve the declared directory with the native parent symlink check.
    pub(super) fn directory(&self, coordinator_root: &Path) -> Result<PathBuf, String> {
        no_symlink_parents(coordinator_root, self.directory.trim_end_matches('/'))
    }

    // verus-boundary b2e25b9a6916e20fc3e7b0262f1e2ec7a3f8bcea43375c05555c0c977e866980 Supply registered names and native path relations to producer_ownership, replay_entries, unique_operation with declares_operation, retained_directory and source_declaration.
    pub(super) fn validate(&self, policy: &Policy) -> Result<(), String> {
        use crate::verified_lifecycle::replay_entries;
        producer_ownership(
            self.rolling_directory.is_some(),
            self.temporary,
            !self.operations.is_empty(),
        )?;
        replay_entries(
            BTreeSet::new(),
            self.operations.len(),
            |mut operations, i| {
                let operation = &self.operations[i];
                if !unique_operation(
                    !operation.trim().is_empty(),
                    operations.insert(operation),
                    policy.retained_producers.len(),
                    |j| declares_operation(&policy.retained_producers[j].operations, operation),
                ) {
                    return Err("artifact operation requires one exact producer".to_string());
                }
                Ok(operations)
            },
        )?;
        relative_path(self.directory.trim_end_matches('/'))?;
        if !retained_directory(
            !self.id.is_empty(),
            self.directory.ends_with('/'),
            self.directory.starts_with(".chrono-harness/state/"),
            self.directory == ".chrono-harness/state/",
            Path::new(&self.directory).starts_with(&policy.state_directory),
            Path::new(&policy.state_directory).starts_with(&self.directory),
            loaded_index(policy.artifacts.len(), |i| {
                let a = &policy.artifacts[i];
                a.disposition == Disposition::EvidenceRetain && self.directory.starts_with(&a.path)
            })
            .is_some(),
        ) {
            return Err("producer requires a distinct explicit retained evidence directory".into());
        }
        generated_paths(&self.generated_outputs)?;
        replay_entries(BTreeSet::new(), self.source_roots.len(), |mut roots, i| {
            let root = &self.source_roots[i];
            source_declaration(
                root == ".",
                root.ends_with('/'),
                || relative_path(root.trim_end_matches('/')),
                roots.insert(root),
            )?;
            Ok::<_, String>(roots)
        })?;
        Ok(())
    }

    // verus-boundary e615299429913bb1494bddf56ea5086fd7e2a1304ad2c837a589834a00bf4605 Bind replay_entries, inventory_pass and source_identity to native prefix, existence, Git and physical root observations.
    fn protect_sources(
        &self,
        r: &mut Runner,
        allocation: &Path,
        outputs: &[String],
    ) -> Result<(), String> {
        crate::verified_lifecycle::replay_entries(r, self.source_roots.len(), |r, i| {
            let declared = &self.source_roots[i];
            let names =
                super::inventory::inventory_pass(Vec::new(), outputs.len(), |mut names, j| {
                    let p = &outputs[j];
                    let (dir, relative) = if declared == "." {
                        ("", Some(p.as_str()))
                    } else {
                        (declared.as_str(), p.strip_prefix(declared))
                    };
                    if let Some(name) = relative {
                        if allocation.join(dir).join(name).exists() {
                            names.push(name.to_owned());
                        }
                    }
                    names
                });
            if names.is_empty() {
                return Ok::<_, String>(r);
            }
            let root = if declared == "." {
                allocation.to_owned()
            } else {
                no_symlink_parents(allocation, declared.trim_end_matches('/'))?
            };
            // A missing nested repository must not fall through to a parent Git
            // root. Only the explicit native consumer's root supplies source facts.
            source_identity(
                root.join(".git").exists(),
                || {
                    let observed = PathBuf::from(
                        String::from_utf8(r.git(&root, &["rev-parse", "--show-toplevel"])?)
                            .map_err(|e| e.to_string())?
                            .trim(),
                    );
                    Ok(fs::canonicalize(&observed).map_err(|e| e.to_string())?
                        == fs::canonicalize(&root).map_err(|e| e.to_string())?)
                },
                format!("declared producer source root is unavailable: {declared}"),
                "producer source root identity differs".to_string(),
            )?;
            let head = r.oid(&root, "HEAD")?;
            artifact_disposal::paths(r, &root, &head, &names)?;
            Ok(r)
        })?;
        Ok(())
    }

    /// Read the producer's own declarations for the explicit maintenance report.
    /// This does not import directories, acquire deletion rights or change state.
    // verus-boundary b3d4a908b9db87cb2554129c4d2a04a318afd17dbcba96954f38a665f694df53 Use registered_namespace and inventory_pass with measured allocations, sorted member union and native report writes.
    pub(super) fn observe_inventory(
        &self,
        inputs: &PolicyInputs,
        inventory: &mut super::inventory::Report,
    ) {
        inventory.record(value!({"kind":"producer-policy","producer":self.id,
            "owner_root":inputs.policy.coordinator_root,"directory":self.directory,
            "policy_sha256":sha256(&inputs.anchor_policy_bytes),
            "generated_outputs":self.generated_outputs,"source_roots":self.source_roots,
            "temporary":self.temporary,"fixture_bodies":self.fixture_bodies}));
        let observed = (|| {
            let directory = self.directory(&inputs.policy.coordinator_root)?;
            if !registered_namespace(directory.exists(), || {
                Ok(directory.join("objects.json").exists())
            })? {
                inventory.unknown(&self.id, "no explicit producer registry");
                inventory.record(value!({"kind":"producer-namespace","producer":self.id,
                    "path":directory,"members":"unknown","action":"not-executed",
                    "reason":"no explicit producer registry; historical objects remain untouched"}));
                return Ok::<(), String>(());
            }
            let store = Store::open(&directory, &self.id, false)?;
            let (objects, errors) = store.records()?;
            use super::inventory::inventory_pass;
            let _ = inventory_pass(&mut *inventory, errors.len(), |inv, i| {
                inv.error(&self.id, &errors[i]);
                inv
            });
            // Release the namespace handle before potentially long footprint IO.
            drop(store);
            let _ = inventory_pass(&mut *inventory, objects.len(), |inventory, i| {
                let object = &objects[i];
                let path = directory.join(&object.path);
                let measurement = inventory.measure(&path);
                inventory.record(value!({"kind":"producer-allocation","producer":self.id,
                    "path":path,"identity":object.identity,"intent":object.intent,
                    "publication":object.publication,"sealed":object.sealed,
                    "consumers":object.consumers,"retention_reason":object.retention_reason,
                    "disposed":object.disposed,"cache_lease":object.cache_lease,
                    "generated":object.generated,"bodies":object.bodies,"rolling":object.rolling,
                    "measurement":measurement,"action":"see producer-result original"}));
                let members: BTreeSet<_> = object
                    .generated
                    .keys()
                    .chain(object.bodies.keys())
                    .collect();
                let members = members.into_iter();
                let count = members.len();
                inventory_pass(
                    (inventory, members),
                    count,
                    |(inventory, mut members), _| {
                        let member = members.next().unwrap();
                        let physical = path.join(member.trim_end_matches('/'));
                        let measurement = inventory.measure(&physical);
                        inventory.record(value!({"kind":"producer-artifact","producer":self.id,
                        "allocation":path,"member":member,"path":physical,
                        "measurement":measurement,"action":"see producer-result original"}));
                        (inventory, members)
                    },
                )
                .0
            });
            Ok(())
        })();
        if let Err(error) = observed {
            inventory.error(&self.id, error);
        }
    }

    // verus-boundary 6123298aba0de879d4f18555d693439722402d6a5fbad23d744cf626ebad042c Forward broad maintenance to drain_selected with no selected address.
    pub fn drain(
        &self,
        inputs: &PolicyInputs,
        r: &mut Runner,
        report: &mut Value,
    ) -> Result<(), String> {
        self.drain_selected(inputs, r, report, None)
    }

    // verus-boundary ea649489ff630521193b19b23d22644d09440a2e56f09ae718298345de7f9888 Bind drain_records, replay_entries, admit_snapshot, snapshot_matches, ordinary_released, drain_route, outputs_absent, generated_identity and accept_attempt to leases, native IO, disposal and report publication.
    fn drain_selected(
        &self,
        inputs: &PolicyInputs,
        r: &mut Runner,
        report: &mut Value,
        selected: Option<&str>,
    ) -> Result<(), String> {
        let root = &inputs.policy.coordinator_root;
        let directory = self.directory(root)?;
        if !registered_namespace(directory.exists(), || {
            Ok(no_symlink_parents(&directory, "objects.json")?.exists())
        })? {
            report["producer_objects"].as_array_mut().unwrap().push(value!({"producer":self.id,
                "status":"protected-unknown","reason":"no explicit producer registry; historical objects remain untouched"}));
            return Ok(());
        }
        recover_before_open(selected, || {
            rolling::recover(self, inputs, r, &directory, report)
        })?;
        let mut opened = Store::open(&directory, &self.id, false)?;
        let (objects, registration_errors) = drain_records(
            &mut opened,
            selected,
            |store, path| {
                store.load(path)?;
                Ok((store.state.objects.clone(), vec![]))
            },
            |store| store.records(),
        )?;
        let registry_id = opened.state.directory_id.clone();
        use crate::verified_lifecycle::{all_recovery_rows, replay_entries};
        let mut errors = registration_errors.into_iter();
        let count = errors.len();
        let (failures, _, report) = super::inventory::inventory_pass(
            (Vec::new(), &mut errors, report),
            count,
            |(mut failures, errors, report), _| {
                let error = errors.next().unwrap();
                failures.push(error["error"].to_string());
                report["producer_objects"]
                    .as_array_mut()
                    .unwrap()
                    .push(error);
                (failures, errors, report)
            },
        );
        let (failures, _, _, _, _) = replay_entries(
            (failures, Some(opened), BTreeMap::new(), r, report),
            objects.len(),
            |(mut failures, mut store, mut originals, r, report), index| {
                let snapshot = &objects[index];
                let excluded = (|| -> Result<Option<Lease>, String> {
                    if let Some(binding) = &snapshot.cache_lease {
                        let path = no_symlink_parents(&directory, &binding.path)?;
                        Lease::acquire(&path, Some(&binding.id), false, true, None)
                    } else {
                        Ok(None)
                    }
                })();
                let cache_guard = match excluded {
                    Ok(guard) => guard,
                    Err(error) => {
                        let path = format!("{}{}", self.directory, snapshot.path);
                        failures.push(format!("{path}: {error}"));
                        report["producer_objects"]
                            .as_array_mut()
                            .unwrap()
                            .push(value!({
                                "producer":self.id,"path":path,"status":"failed","error":error,
                                "evidence":"retained","consumers":snapshot.consumers
                            }));
                        drop(store.take());
                        return Ok::<_, String>((failures, store, originals, r, report));
                    }
                };
                let owned = if drain_reads_current(
                    snapshot.disposed,
                    snapshot.cache_lease.is_some(),
                    cache_guard.is_some(),
                ) {
                    if store.is_none() {
                        store = Some(Store::open(&directory, &self.id, false)?);
                    }
                    let current = store.as_mut().unwrap();
                    match admit_snapshot(current.load_available(&snapshot.path)) {
                        SnapshotAdmission::Busy => {
                            report["producer_objects"]
                        .as_array_mut()
                        .unwrap()
                        .push(value!({
                            "producer":self.id,"path":format!("{}{}",self.directory,snapshot.path),
                            "status":"protected","reason":"live allocation metadata transaction"
                        }));
                            drop(store.take());
                            return Ok::<_, String>((failures, store, originals, r, report));
                        }
                        SnapshotAdmission::Failed(error) => {
                            failures.push(format!("{}: {error}", snapshot.path));
                            report["producer_objects"]
                        .as_array_mut()
                        .unwrap()
                        .push(value!({
                            "producer":self.id,"path":format!("{}{}",self.directory,snapshot.path),
                            "status":"failed","error":error,"evidence":"retained"
                        }));
                            drop(store.take());
                            return Ok::<_, String>((failures, store, originals, r, report));
                        }
                        SnapshotAdmission::Loaded => {}
                    }
                    let index = loaded_index(current.state.objects.len(), |i| {
                        current.state.objects[i].path == snapshot.path
                    })
                    .ok_or("producer object missing during recovery")?;
                    let object = &current.state.objects[index];
                    snapshot_matches(
                        object.identity == snapshot.identity,
                        value!(object.intent) == value!(snapshot.intent),
                        value!(object.cache_lease) == value!(snapshot.cache_lease),
                    )?;
                    if let Err(error) = current.stable(object) {
                        // This unavailable allocation cannot establish exclusion or
                        // disposal. Preserve its registration and original outcome,
                        // but do not veto checked siblings in the same producer.
                        let path = format!("{}{}", self.directory, object.path);
                        failures.push(format!("{path}: {error}"));
                        report["producer_objects"].as_array_mut().unwrap().push(value!({
                        "producer":self.id,"path":path,"status":"failed","error":error,
                        "retention_reason":object.retention_reason,"consumers":object.consumers,
                        "registered_generated_objects":object.generated.len(),"evidence":"retained"
                    }));
                        if snapshot.cache_lease.is_some() {
                            drop(store.take());
                        }
                        return Ok::<_, String>((failures, store, originals, r, report));
                    }
                    object.clone()
                } else {
                    snapshot.clone()
                };
                let object = &owned;
                let mut row = value!({"producer":self.id,"path":format!("{}{}",self.directory,object.path),
                "retention_reason":object.retention_reason,"consumers":object.consumers,
                "registered_generated_objects":object.generated.len(),"evidence":"retained"});
                let released =
                    ordinary_released(object.rolling.is_some(), object.consumers.values());
                let route = drain_route(
                    object.rolling.is_some(),
                    object.sealed,
                    object.cache_lease.is_some(),
                    cache_guard.is_some(),
                    released,
                    object.disposed,
                );
                if matches!(route, DrainRoute::Rolling) {
                    drop(store.take());
                    match rolling::drain(self, inputs, r, &directory, object, cache_guard.as_ref())
                    {
                        Ok(result) => {
                            if result["status"] == "failed" {
                                failures.push(format!("{}: {}", object.path, result["error"]));
                            }
                            row["rolling_directory"] = result;
                        }
                        Err(error) => {
                            failures.push(format!("{}: {error}", object.path));
                            row["rolling_directory"] = value!({"status":"failed","error":error});
                        }
                    }
                    row["status"] = row["rolling_directory"]["status"].clone();
                    report["producer_objects"].as_array_mut().unwrap().push(row);
                    return Ok::<_, String>((failures, store, originals, r, report));
                }
                // Body recovery has its own membership and receipts. A historical
                // Cargo disposal bit cannot settle a subsequently adopted body.
                if !object.bodies.is_empty() {
                    if let Some(lease) = body_exclusion(cache_guard.as_ref(), released) {
                        drop(store.take());
                        let bodies = body::drain(
                            self,
                            inputs,
                            r,
                            &directory,
                            object,
                            &registry_id,
                            lease,
                            &mut originals,
                        )?;
                        if bodies["status"] == "failed" {
                            failures.push(format!("{}: {}", object.path, bodies["failures"]));
                        }
                        row["fixture_bodies"] = bodies;
                    } else {
                        row["fixture_bodies"] = value!({"status":"protected",
                        "reason":"live supported holder or unreleased actual consumer"});
                    }
                }
                if matches!(route, DrainRoute::Protected) {
                    row["status"] = value!("protected");
                    row["reason"] = value!(
                        "live kernel holder, unreleased diagnostic consumer, or interrupted retained publication"
                    );
                } else if matches!(route, DrainRoute::Disposed) {
                    row["status"] = value!("already-disposed");
                } else {
                    let mut run = || -> Result<Option<Value>, String> {
                        Store::stable_in(&directory, &self.id, &registry_id, object)?;
                        let prospective: Vec<String> = if object.cache_lease.is_some() {
                            temporary_outputs(self.temporary, || {
                                let intent = json(
                                    &fs::read(directory.join(&object.intent.path))
                                        .map_err(|e| e.to_string())?,
                                )?;
                                serde_json::from_value(intent["generated_outputs"].clone())
                                    .map_err(|e| e.to_string())
                            })?
                        } else {
                            object.generated.keys().cloned().collect()
                        };
                        generated_paths(&prospective)?;
                        if !all_recovery_rows(prospective.len(), |i| {
                            self.generated_outputs.contains(&prospective[i])
                        }) {
                            return Err(
                                "producer output is not in the current exact whitelist".into()
                            );
                        }
                        if object.cache_lease.is_some() {
                            let absent = outputs_absent(prospective.len(), |i| {
                                let path = no_symlink_parents(
                                    &directory.join(&object.path),
                                    prospective[i].trim_end_matches('/'),
                                )?;
                                match fs::symlink_metadata(path) {
                                    Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                                        Ok(false)
                                    }
                                    Err(error) => Err(error.to_string()),
                                    Ok(_) => Ok(true),
                                }
                            })?;
                            if absent {
                                // No producer state or success publication is needed for
                                // a complete, excluded output set that is actually absent.
                                // Keep the short registry read transaction for the next
                                // observation instead of reloading it for each empty row.
                                row["absent_outputs"] = value!(prospective);
                                return Ok(None);
                            }
                            // The exact allocation EX lease excludes reference acquisition;
                            // unrelated allocations may publish during source checks/removal.
                            drop(store.take());
                        }
                        let names: Vec<_> = prospective
                            .iter()
                            .map(|p| format!("{}{}/{p}", self.directory, object.path))
                            .collect();
                        let allocation = directory.join(&object.path);
                        let final_original_guards = replay_entries(
                            Vec::new(),
                            self.source_roots.len(),
                            |mut guards, i| {
                                let git_root = &self.source_roots[i];
                                let host = if git_root == "." {
                                    allocation.clone()
                                } else {
                                    no_symlink_parents(&allocation, git_root)?
                                };
                                if !host.exists() {
                                    return Ok::<_, String>(guards);
                                }
                                let paths = prospective
                                    .iter()
                                    .filter_map(|output| {
                                        let destination =
                                            allocation.join(output.trim_end_matches('/'));
                                        destination
                                            .strip_prefix(&host)
                                            .ok()
                                            .and_then(|relative| relative.to_str())
                                            .filter(|relative| !relative.is_empty())
                                            .map(str::to_owned)
                                    })
                                    .collect::<Vec<_>>();
                                guards.push(crate::removal::Guard::open(&host, &paths)?);
                                Ok(guards)
                            },
                        )?;
                        self.protect_sources(r, &allocation, &prospective)?;
                        let head =
                            if all_recovery_rows(names.len(), |i| !root.join(&names[i]).exists()) {
                                None
                            } else {
                                Some(r.oid(root, "HEAD")?)
                            };
                        let paths = if let Some(head) = &head {
                            artifact_disposal::paths(r, root, head, &names)?
                        } else {
                            replay_entries(Vec::new(), names.len(), |mut paths, i| {
                                paths.push(no_symlink_parents(
                                    root,
                                    names[i].trim_end_matches('/'),
                                )?);
                                Ok::<_, String>(paths)
                            })?
                        };
                        let intent = Store::receipt_in(
                            &directory,
                            "producer-cleanup-intent",
                            &value!({
                                "schema":"chrono-retained-artifact-cleanup-intent/v1","path":object.path,
                                "identity":object.identity,"producer_intent":object.intent,"generated":object.generated,
                                "policy_sha256":sha256(&inputs.anchor_policy_bytes),"released_consumers":object.consumers,
                                "cache_lease":object.cache_lease,"prospective_outputs":prospective,
                                "producer_outcome":"not-established-by-cache-recovery"
                            }),
                        )?;
                        let mut attempt = value!({"automatic_cleanup":true,"intent":intent,"artifact_disposals":[],"status":"failed"});
                        let outcome =
                            artifact_disposal::dispose(root, &names, &paths, &mut attempt, || {
                                inputs.anchor_stable(r)?;
                                Store::stable_in(&directory, &self.id, &registry_id, object)?;
                                if let Some(lease) = &cache_guard {
                                    lease.stable()?;
                                }
                                if let Some(head) = &head {
                                    artifact_disposal::paths(r, root, head, &names)?;
                                }
                                self.protect_sources(r, &allocation, &prospective)?;
                                replay_entries((), final_original_guards.len(), |(), i| {
                                    if let Some(guard) = &final_original_guards[i] {
                                        guard.stable()?;
                                    }
                                    Ok::<_, String>(())
                                })?;
                                replay_entries(
                                    object.generated.iter(),
                                    object.generated.len(),
                                    |mut entries, _| {
                                        let (path, expected) = entries.next().unwrap();
                                        let physical = no_symlink_parents(
                                            &directory.join(&object.path),
                                            path.trim_end_matches('/'),
                                        )?;
                                        generated_identity(
                                            match fs::symlink_metadata(&physical) {
                                                Err(e)
                                                    if e.kind() == std::io::ErrorKind::NotFound =>
                                                {
                                                    Ok(false)
                                                }
                                                Err(e) => Err(e.to_string()),
                                                Ok(_) => Ok(true),
                                            },
                                            || Ok(directory_id(&physical)? == *expected),
                                        )?;
                                        Ok::<_, String>(entries)
                                    },
                                )?;
                                Ok(())
                            });
                        match outcome {
                            Ok(()) => attempt["status"] = value!("cleaned"),
                            Err(error) => attempt["error"] = value!(error),
                        }
                        let receipt =
                            Store::receipt_in(&directory, "producer-cleanup-result", &attempt)?;
                        attempt["receipt"] = value!(receipt);
                        Ok(Some(attempt))
                    };
                    match run() {
                        Ok(None) => row["status"] = value!("already-absent"),
                        Ok(Some(attempt)) => {
                            if store.is_none() {
                                store = Some(Store::open(&directory, &self.id, false)?);
                            }
                            let current = store.as_mut().unwrap();
                            current.load(&object.path)?;
                            let i = loaded_index(current.state.objects.len(), |i| {
                                current.state.objects[i].path == object.path
                            })
                            .ok_or("producer object missing during recovery")?;
                            let cleaned = accept_attempt(
                                value!(current.state.objects[i]) == value!(object),
                                attempt["status"] == "cleaned",
                            )?;
                            let updated = Arc::make_mut(&mut current.state.objects[i]);
                            updated.attempts.push(
                                serde_json::from_value(attempt["receipt"].clone())
                                    .map_err(|e| e.to_string())?,
                            );
                            updated.disposed = cleaned;
                            if !cleaned {
                                failures.push(attempt["error"].to_string());
                            }
                            row["status"] = attempt["status"].clone();
                            row["cleanup"] = attempt;
                            current.save(i)?;
                            if object.cache_lease.is_some() {
                                drop(store.take());
                            }
                        }
                        Err(error) => {
                            failures.push(error.clone());
                            row["status"] = value!("failed");
                            row["error"] = value!(error);
                        }
                    }
                }
                drop(store.take());
                report["producer_objects"].as_array_mut().unwrap().push(row);
                Ok((failures, store, originals, r, report))
            },
        )?;
        drain_result(failures.len(), || failures.join("; "))
    }
}
