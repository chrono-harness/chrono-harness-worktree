//! The launchd worker already has both descriptors when maintenance starts.
//! Move that inode once and wait for the last inherited writer on a later wake.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn scheduled<F>(manager:&str, current:bool, binding:bool, rotate:F) -> (out:Result<(),String>)
    where F:FnOnce()->Result<(),String>,
    requires manager@ == "launchd"@ && current && binding ==> rotate.requires(()),
    ensures if manager@ == "launchd"@ && current && binding { rotate.ensures((),out) }
        else { out == Ok(()) },
{
    if manager == "launchd" && current && binding { rotate() } else { Ok(()) }
}

pub fn due(bytes:u64) -> (yes:bool)
    ensures yes == (bytes >= 16777216),
{
    bytes >= 16 * 1024 * 1024
}

pub fn file_outputs(stdout:bool, stderr:bool) -> (eligible:bool)
    ensures eligible == (stdout && stderr),
{
    stdout && stderr
}

/// Only a staged intent without either output may still refer to the live log.
pub enum Phase { Detach, Seal, Published, Finished }

pub fn phase(raw:bool, archive:bool) -> (step:Phase)
    ensures step == if raw {
        if archive { Phase::Published } else { Phase::Seal }
    } else if archive { Phase::Finished } else { Phase::Detach },
{
    match (raw,archive) {
        (false,false) => Phase::Detach,
        (true,false) => Phase::Seal,
        (true,true) => Phase::Published,
        (false,true) => Phase::Finished,
    }
}

pub fn live_file(regular:bool, links:u64, uid:u32, owner:u32, dev:u64, ino:u64, wanted_dev:u64, wanted_ino:u64)
    -> (same:bool)
    ensures same == (regular && links==1 && uid==owner && dev==wanted_dev && ino==wanted_ino),
{
    regular && links==1 && uid==owner && dev==wanted_dev && ino==wanted_ino
}

/// Publishing the complete archive is reversible. Dropping the redundant
/// bytes requires successful readback and a fresh identity check as well.
pub fn reclaim<V,S,D>(verify:V, stable:S, unlink:D) -> (out:Result<(),String>)
    where V:FnOnce()->Result<(),String>, S:FnOnce()->Result<(),String>, D:FnOnce()->Result<(),String>,
    requires verify.requires(()),stable.requires(()),unlink.requires(()),
    ensures (out.is_err() && verify.ensures((),out)) ||
        (verify.ensures((),Ok(())) && ((out.is_err() && stable.ensures((),out)) ||
            (stable.ensures((),Ok(())) && unlink.ensures((),out)))),
{
    verify()?;
    stable()?;
    unlink()
}

pub fn progress(done:bool, extra:bool, consumed:usize, written:usize)
    -> (out:Result<Option<usize>, &'static str>)
    ensures if done && extra { out == Err("trailing archive bytes") }
        else if done || written>0 { out == Ok(Some(written)) }
        else if consumed>0 { out == Ok(None) }
        else { out == Err("archive stream stalled") },
{
    if done && extra { Err("trailing archive bytes") }
    else if done || written>0 { Ok(Some(written)) }
    else if consumed>0 { Ok(None) }
    else { Err("archive stream stalled") }
}

pub fn savings(packed:u64, raw:u64) -> (yes:bool)
    ensures yes == (packed < raw),
{
    packed < raw
}
}

#[cfg(not(verus_keep_ghost))]
pub use native::rotate;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{Phase, due, file_outputs, live_file, phase, progress, reclaim, savings};
    use crate::{
        NativeAttempts,
        artifact_disposal::publish_entry,
        automatic::{directory_id, write_json},
        check_inputs::local_pair::InputWorkspace,
        document::{copy_hashed, decode, digest, no_symlink_parents},
        ownership::DirectoryLease,
        rebind_inputs::physical_metadata,
        verified_lifecycle::{first_reply, require_match},
    };
    use miniz_oxide::{
        DataFormat, MZFlush, MZStatus,
        deflate::{core::CompressorOxide, stream::deflate},
        inflate::stream::{InflateState, inflate},
    };
    use serde::{Deserialize, Serialize, de::DeserializeOwned};
    use std::{
        fs::{self, File, Metadata, OpenOptions},
        io::{self, BufRead, BufReader, Read, Seek},
        os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt},
        path::Path,
    };

    type Identity = (u64, u64);
    type Content = (String, u64);

    #[derive(Serialize, Deserialize, PartialEq)]
    #[serde(deny_unknown_fields)]
    struct Claim {
        schema: String,
        service: String,
        directory: String,
        source: Identity,
        prefix: Content,
    }

    #[derive(Serialize, Deserialize, PartialEq)]
    #[serde(deny_unknown_fields)]
    struct Receipt {
        claim_sha256: String,
        original: Content,
        deflate: Content,
    }

    enum Codec {
        Encode(Box<CompressorOxide>),
        Decode(Box<InflateState>),
    }

    struct Stream<'a> {
        input: BufReader<&'a File>,
        codec: Codec,
        done: bool,
    }

    impl Stream<'_> {
        // verus-boundary 57d4df049a8af68afb8c85ba4d57587ec92a51da800e143ce2983cd0ec378ede Bind one native buffer and the miniz status to progress. The codec retains its dictionary between calls.
        fn block(&mut self, bytes: &mut [u8]) -> io::Result<Option<usize>> {
            let input = self.input.fill_buf()?;
            let flush = if input.is_empty() {
                MZFlush::Finish
            } else {
                MZFlush::None
            };
            let step = match &mut self.codec {
                Codec::Encode(state) => deflate(state, input, bytes, flush),
                Codec::Decode(state) => inflate(state, input, bytes, flush),
            };
            self.done = step
                .status
                .map_err(|e| io::Error::other(format!("archive codec {e:?}")))?
                == MZStatus::StreamEnd;
            self.input.consume(step.bytes_consumed);
            progress(
                self.done,
                self.done && !self.input.fill_buf()?.is_empty(),
                step.bytes_consumed,
                step.bytes_written,
            )
            .map_err(io::Error::other)
        }
    }

    impl Read for Stream<'_> {
        // verus-boundary f649ac2aed1875366429d53837ba16447c112c1750fe97978c630a3ee8fcd55a Supply first_reply with miniz progress until bytes, terminal status or the original IO failure.
        fn read(&mut self, bytes: &mut [u8]) -> io::Result<usize> {
            if self.done || bytes.is_empty() {
                return Ok(0);
            }
            first_reply(&mut NativeAttempts(|()| self.block(bytes).transpose()))
        }
    }

    struct Compare<'a>(&'a File);
    impl io::Write for Compare<'_> {
        // verus-boundary 135bda07587dbe5f6c295ea748e0c3b336b4fe62cd676fd2a465fbf22582d1ae Supply equal_bytes with one decoded block and the same number of bytes from the locked original. Propagate the first short read.
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            let mut block = [0; 65536];
            let n = bytes.len().min(block.len());
            self.0.read_exact(&mut block[..n])?;
            require_match(
                crate::facts::equal_bytes(&bytes[..n], &block[..n]),
                io::Error::other("worker log decoded bytes differ"),
            )?;
            Ok(n)
        }

        // verus-boundary 59b864887d118afab03a745e4e66878bb5f8ed718132c9e84d489cfba16b98b1 This comparison sink retains no buffered writes.
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    // verus-boundary 94360e0e45bfb62f3322450cfb2b83d201d01a7bd59382e0beb21d53508075f4 Limit native enumeration to the expected entries plus one. Further members cannot authorize moving an unknown directory.
    fn exact_entries(dir: &Path, expected: usize) -> Result<(), String> {
        let entries = fs::read_dir(dir)
            .map_err(|e| e.to_string())?
            .take(expected.saturating_add(1))
            .collect::<io::Result<Vec<_>>>()
            .map_err(|e| e.to_string())?;
        require_match(
            entries.len() == expected,
            "unexpected worker log entries".to_string(),
        )
    }

    // verus-boundary 78372e404109b22236d36e1b3def0f4e46d4069d3a66a552ebac3261b2906293 Use O_NOFOLLOW and the opened file's regular type, owner, link count and device/inode to check live_file against the physical directory entry.
    fn identity(path: &Path, file: &File) -> Result<Identity, String> {
        let entry = fs::symlink_metadata(path).map_err(|e| e.to_string())?;
        let m = file.metadata().map_err(|e| e.to_string())?;
        require_match(
            live_file(
                entry.is_file(),
                entry.nlink(),
                entry.uid(),
                unsafe { libc::getuid() },
                entry.dev(),
                entry.ino(),
                m.dev(),
                m.ino(),
            ),
            format!("log identity changed: {}", path.display()),
        )?;
        Ok((m.dev(), m.ino()))
    }

    // verus-boundary d2435ae2da069a490032bd302ff81544eef983c77976517e3acfe19f0c4911af Open a physical file without following a replacement link or blocking on a FIFO, then validate its identity.
    fn open(path: &Path) -> Result<File, String> {
        let file = OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
            .open(path)
            .map_err(|e| format!("{}: {e}", path.display()))?;
        identity(path, &file)?;
        Ok(file)
    }

    // verus-boundary e94370c5a7869c146a6651a4112d2eec80c7ff35b0ccc1899493b8ad53ab9913 Bind serde decoding to a bounded physical claim or receipt read.
    fn record<T: DeserializeOwned>(path: &Path) -> Result<T, String> {
        let mut bytes = Vec::new();
        open(path)?
            .take(65537)
            .read_to_end(&mut bytes)
            .map_err(|e| e.to_string())?;
        require_match(bytes.len() <= 65536, "oversized log record".to_string())?;
        decode(&bytes)
    }

    // verus-boundary 5013961fa19c1fa146c0e9f6248466c3f3a60aca87dccc3081343013fdf8e986 Persist the directory entry before relying on it after interruption.
    fn sync(path: &Path) -> Result<(), String> {
        File::open(path)
            .and_then(|d| d.sync_all())
            .map_err(|e| format!("sync {}: {e}", path.display()))
    }

    // verus-boundary db4323654915a20f20c4e1859f3082238ddf9746118dbe475c7fee4255718b77 Check the current path and descriptor against the original metadata, including changes which preserve file length.
    fn stable(path: &Path, file: &File, before: &Metadata) -> Result<(), String> {
        let after = file.metadata().map_err(|e| e.to_string())?;
        require_match(
            identity(path, file)? == (before.dev(), before.ino())
                && before.len() == after.len()
                && before.mtime() == after.mtime()
                && before.mtime_nsec() == after.mtime_nsec()
                && before.ctime() == after.ctime()
                && before.ctime_nsec() == after.ctime_nsec(),
            format!("log changed: {}", path.display()),
        )
    }

    // verus-boundary 8c5b21526f7f4feaa90d11e95a34d00309c9e6c9015c129af8262be8f291eddd Rewind the original and stream a bounded prefix into copy_hashed, leaving the file ready for the next read.
    fn content(mut file: &File, length: u64) -> Result<Content, String> {
        file.rewind().map_err(|e| e.to_string())?;
        let observed = copy_hashed(file.take(length), io::sink())?;
        file.rewind().map_err(|e| e.to_string())?;
        Ok(observed)
    }

    // verus-boundary 0631c7276d5925dca2d4f7598a752d7add5b25d9dca2fd2a4c74e3ed6df69fe6 Validate a durable ownership claim against the directory and the original file prefix before any move or publication.
    fn owned(dir: &Path, claim: &Claim, path: &Path, file: &File) -> Result<(), String> {
        require_match(
            directory_id(dir)? == claim.directory
                && identity(path, file)? == claim.source
                && content(file, claim.prefix.1)? == claim.prefix,
            "worker log claim or original prefix changed".to_string(),
        )
    }

    // verus-boundary 589d9281d55cb98672cbadbafce17e52f9b6f1c6165144baf414d383d214d3c9 Stage the compressed stream and its receipt together in a leased workspace. Persist only a smaller complete generation through the atomic no-replace entry.
    fn encode(
        stage: &Path,
        archive: &Path,
        claim: &Claim,
        raw: &File,
        before: &Metadata,
    ) -> Result<bool, String> {
        let folder = stage.join("archive");
        fs::DirBuilder::new()
            .mode(0o700)
            .create(&folder)
            .map_err(|e| e.to_string())?;
        let packed = OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(folder.join("worker.log.deflate"))
            .map_err(|e| e.to_string())?;
        let mut compressor = Box::<CompressorOxide>::default();
        compressor.set_format_and_level(DataFormat::Raw, 3);
        let stream = Stream {
            input: BufReader::new(raw),
            codec: Codec::Encode(compressor),
            done: false,
        };
        let deflate = copy_hashed(stream, &packed)?;
        if !savings(deflate.1, before.len()) {
            return Ok(false);
        }
        packed.sync_all().map_err(|e| e.to_string())?;
        let original = content(raw, before.len())?;
        let receipt = Receipt {
            claim_sha256: digest(claim)?,
            original,
            deflate,
        };
        write_json(&folder.join("receipt.json"), &receipt, true)?;
        sync(&folder)?;
        publish_entry(&folder, archive)?;
        Ok(true)
    }

    // verus-boundary 9da87d360d1264b7bd82bf0e688591751c4a1dde20fd4e1abd8a9625eb427844 Reopen the published bytes, verify both stored digests and byte counts, and check the decoded content against the independent original when present.
    fn readback(dir: &Path, claim: &Claim, raw: Option<(&File, &Metadata)>) -> Result<(), String> {
        let archive = no_symlink_parents(dir, "archive")?;
        exact_entries(&archive, 2)?;
        let path = archive.join("worker.log.deflate");
        let packed = open(&path)?;
        let before = packed.metadata().map_err(|e| e.to_string())?;
        let receipt: Receipt = record(&archive.join("receipt.json"))?;
        require_match(
            receipt.claim_sha256 == digest(claim)?
                && receipt.deflate == content(&packed, u64::MAX)?
                && receipt.original.1 >= claim.prefix.1
                && savings(receipt.deflate.1, receipt.original.1),
            "worker log receipt or archive changed".to_string(),
        )?;
        let decoder = Stream {
            input: BufReader::new(&packed),
            codec: Codec::Decode(InflateState::new_boxed(DataFormat::Raw)),
            done: false,
        };
        let bounded = decoder.take(receipt.original.1.saturating_add(1));
        let decoded = match raw {
            Some((file, m)) => {
                require_match(
                    receipt.original.1 == m.len(),
                    "worker log original changed".to_string(),
                )?;
                copy_hashed(bounded, Compare(file))?
            }
            None => copy_hashed(bounded, io::sink())?,
        };
        require_match(
            decoded == receipt.original,
            "worker log readback differs".to_string(),
        )?;
        sync(dir)?;
        require_match(
            record::<Receipt>(&archive.join("receipt.json"))? == receipt,
            "worker log receipt changed".to_string(),
        )?;
        stable(&path, &packed, &before)
    }

    // verus-boundary cd6f47fa780fbc959754f440f8387930d298feed59b00d96786f711d48cbd6fa Translate durable slot observations into phase. Try exclusive ownership of a detached file and invoke reclaim with published bytes and fresh path checks.
    fn recover(
        state: &DirectoryLease,
        dir: &Path,
        claim: &Claim,
        live: &Path,
        active: &File,
        stage: &Path,
    ) -> Result<(), String> {
        let raw = dir.join("raw");
        let archive = dir.join("archive");
        let source = physical_metadata(&raw)?.is_some();
        let packed = physical_metadata(&archive)?.is_some();
        exact_entries(dir, 1 + source as usize + packed as usize)?;
        let step = phase(source, packed);
        let destination = dir.with_file_name(format!("worker.log.{}", digest(claim)?));
        require_match(
            physical_metadata(&destination)?.is_none(),
            "worker log archive name occupied".to_string(),
        )?;
        match step {
            Phase::Detach => {
                owned(dir, claim, live, active)?;
                state.stable()?;
                publish_entry(live, &raw)?;
                sync(dir)?;
                return sync(dir.parent().ok_or("missing service directory")?);
            }
            Phase::Finished => readback(dir, claim, None)?,
            Phase::Seal | Phase::Published => {
                let file = open(&raw)?;
                file.try_lock()
                    .map_err(|e| format!("preserving pending worker log: {e}"))?;
                let before = file.metadata().map_err(|e| e.to_string())?;
                owned(dir, claim, &raw, &file)?;
                let current = || {
                    state.stable()?;
                    require_match(
                        directory_id(dir)? == claim.directory
                            && record::<Claim>(&dir.join("claim.json"))? == *claim,
                        "worker log slot changed".to_string(),
                    )?;
                    stable(&raw, &file, &before)
                };
                if matches!(step, Phase::Published)
                    || encode(stage, &archive, claim, &file, &before)?
                {
                    reclaim(
                        || readback(dir, claim, Some((&file, &before))),
                        current,
                        || fs::remove_file(&raw).map_err(|e| e.to_string()),
                    )?;
                    sync(dir)?;
                } else {
                    current()?;
                }
            }
        }
        state.stable()?;
        exact_entries(dir, 2)?;
        require_match(
            directory_id(dir)? == claim.directory,
            "worker log directory changed".to_string(),
        )?;
        publish_entry(dir, &destination)?;
        sync(dir.parent().ok_or("missing service directory")?)
    }

    // verus-boundary 8fd61b5ebf6f80853969e2e705a00450d6ef3cf9a26c584b3071694693910268 Load a known claim or publish one complete intent. Re-evaluate the live threshold after recovering the previous generation in this wake.
    fn advance(
        state: &DirectoryLease,
        service: &str,
        dir: &Path,
        live: &Path,
        active: &File,
        stage: &Path,
    ) -> Result<(), String> {
        if physical_metadata(dir)?.is_some() {
            let claim: Claim = record(&dir.join("claim.json"))?;
            require_match(
                claim.schema == "chrono-worker-log/v1"
                    && claim.service == service
                    && claim.directory == directory_id(dir)?
                    && due(claim.prefix.1),
                "unknown worker log slot".to_string(),
            )?;
            recover(state, dir, &claim, live, active, stage)?;
            if physical_metadata(dir)?.is_some() {
                return Ok(());
            }
        }
        let before = active.metadata().map_err(|e| e.to_string())?;
        if !due(before.len()) {
            return Ok(());
        }
        let intent = stage.join("intent");
        fs::DirBuilder::new()
            .mode(0o700)
            .create(&intent)
            .map_err(|e| e.to_string())?;
        let claim = Claim {
            schema: "chrono-worker-log/v1".into(),
            service: service.into(),
            directory: directory_id(&intent)?,
            source: identity(live, active)?,
            prefix: content(active, before.len())?,
        };
        write_json(&intent.join("claim.json"), &claim, true)?;
        sync(&intent)?;
        state.stable()?;
        stable(live, active, &before)?;
        publish_entry(&intent, dir)?;
        sync(dir.parent().ok_or("missing service directory")?)?;
        recover(state, dir, &claim, live, active, stage)
    }

    // verus-boundary b10c01ca05a67a8f41b42c00f13f200fdba7863c94d7b9d4fb5a7cc906d4d8a1 Compare both launchd output descriptors with the physical log. Hold shared locks on their open descriptions through the last close and serialize publication on the service directory.
    pub fn rotate(
        primary: &Path,
        state: &Path,
        service: &str,
        stdout: &File,
        stderr: &File,
    ) -> Result<(), String> {
        // A direct invocation of the registered binary can use pipes or a
        // terminal for the same arguments. It has no launchd log to manage.
        if !file_outputs(
            stdout.metadata().map_err(|e| e.to_string())?.is_file(),
            stderr.metadata().map_err(|e| e.to_string())?.is_file(),
        ) {
            return Ok(());
        }
        let live = no_symlink_parents(state, "worker.log")?;
        identity(&live, stdout)?;
        identity(&live, stderr)?;
        stdout.try_lock_shared().map_err(|e| e.to_string())?;
        stderr.try_lock_shared().map_err(|e| e.to_string())?;
        let dir = no_symlink_parents(state, "worker.log.pending")?;
        if !due(stdout.metadata().map_err(|e| e.to_string())?.len())
            && physical_metadata(&dir)?.is_none()
        {
            return Ok(());
        }
        let gate =
            DirectoryLease::acquire(state, true, None)?.ok_or("worker log directory busy")?;
        let active = open(&live)?;
        require_match(
            identity(&live, &active)? == identity(&live, stdout)?
                && identity(&live, stderr)? == identity(&live, stdout)?,
            "worker log descriptors changed".to_string(),
        )?;
        let stage = InputWorkspace::allocate(primary)?;
        let result = advance(&gate, service, &dir, &live, &active, stage.path());
        let cleaned = stage.finish(true);
        result?;
        require_match(cleaned?, "worker log workspace busy".to_string())
    }
}
