# SlateDB WAL protocol

This specification models SlateDB's single-writer WAL and fencing protocol. It replaces LSM flushes with snapshots of a state machine. The machine state is the sequence of successfully written values. Here, `snapshot` means a snapshot of that state, not a SlateDB manifest snapshot.

The model checks that:

1. The machine data of every writer that has finished initialization (`READY`) is a prefix of the successful write history.
2. A ready writer with the latest manifest contains the complete history.
3. The latest manifest, its snapshot, and the retained WAL can reconstruct all successful writes.
4. Claimed writer epochs are unique, and writers and collectors never reach error states.
5. When `EnableWalReader = TRUE`, a CDC `WalReader` tailing the WAL only ever observes a prefix of the successful write history (`ConsistentWalReaderData`).
6. When `EnableDbReader = TRUE`, a `DbReader` that completes WAL replay (`DR_READY`) exposes a prefix of the successful write history (`ConsistentDbReaderData`).

## Writer initialization

A writer claims an epoch, places a fence record in the WAL, and rebuilds its state before accepting writes in the `READY` state. Other writers and garbage collectors can run between any of these steps.

Every manifest refresh reads the latest manifest, then checks its ID against the manifest GC boundary in a separate step. A manifest at or below that boundary is rejected and the read is retried. The refresh phases are `REFRESH_LOAD`, `REFRESH_CHECK`, and `REFRESH_DONE`; a failed check returns directly to `REFRESH_LOAD`. The writer stays in its current initialization state until the refresh completes.

After claiming an epoch, each epoch-validation state also compares the checked manifest's epoch with the writer's own epoch. A newer epoch means another writer has taken over, so the writer enters `FENCED`. A lower epoch is an `ILLEGAL_STATE`. Passing a boundary check alone does not establish epoch ownership. The diagrams show progress and retries; these shared epoch-error exits also apply at every validation state.

Initialization begins with loading a manifest and claiming an epoch:

```mermaid
flowchart TD
    INITIAL_MANIFEST_LOAD -->|"Manifest refresh<br/>complete"| FIND_NEXT_WAL_ID
    FIND_NEXT_WAL_ID -->|"Candidate selected"| CLAIM_EPOCH
    CLAIM_EPOCH -->|"Manifest write<br/>succeeds"| CHECK_BOUNDARY
    CLAIM_EPOCH -->|"Manifest write<br/>conflicts"| REFRESH_BEFORE_CLAIM
    CHECK_BOUNDARY -->|"At or below<br/>GC boundary"| REFRESH_BEFORE_CLAIM
    REFRESH_BEFORE_CLAIM -->|"Manifest refresh<br/>complete"| CLAIM_EPOCH
    CHECK_BOUNDARY -->|"Above GC boundary;<br/>adopt epoch"| CHECK_WAL_ID
    CHECK_WAL_ID -->|"Candidate<br/>still usable"| WRITE_FENCE
    CHECK_WAL_ID -->|"Candidate too low;<br/>probe again"| VALIDATE_AFTER_RECOMPUTE
    VALIDATE_AFTER_RECOMPUTE -->|"Same epoch and<br/>candidate usable"| WRITE_FENCE
    FENCED -.->|"Restart budget<br/>available;<br/>clear local state"| INITIAL_MANIFEST_LOAD
```

In `INITIAL_MANIFEST_LOAD`, the writer obtains a checked manifest. `FIND_NEXT_WAL_ID` then probes the WAL for a candidate fence position, starting at the first WAL not covered by the manifest. Probing is not atomic: concurrent writes, flushes, and GC can leave the candidate behind the current WAL tip.

In `CLAIM_EPOCH`, the writer attempts to create the next numbered manifest with a higher epoch, using put-if-absent. A successful write must also pass `CHECK_BOUNDARY` before the writer adopts that epoch. A write conflict or failed boundary check sends it to `REFRESH_BEFORE_CLAIM`, which loads a manifest, checks it against the boundary and retries the claim. These retries retain the candidate WAL ID.

An older writer may have flushed more data between discovery and the successful claim. In `CHECK_WAL_ID`, the new writer checks whether its candidate precedes the replay start in its manifest. If so, it probes again, then enters `VALIDATE_AFTER_RECOMPUTE` to refresh the manifest and verify its epoch and candidate. Otherwise, it proceeds directly to `WRITE_FENCE`. A candidate that remains below the replay start after validation yields `ILLEGAL_STATE`.

The writer then places its fence and recovers the database:

```mermaid
flowchart TD
    WRITE_FENCE -->|"Position occupied"| VALIDATE_BEFORE_RETRY
    VALIDATE_BEFORE_RETRY -->|"Same epoch;<br/>try the next ID"| WRITE_FENCE
    WRITE_FENCE -->|"Fence written and<br/>range check passes"| VALIDATE_BEFORE_REPLAY
    VALIDATE_BEFORE_REPLAY -->|"Same epoch"| LOAD_SNAPSHOT
    LOAD_SNAPSHOT -->|"Snapshot loaded or<br/>initial state empty"| REPLAY_WAL
    LOAD_SNAPSHOT -->|"Required snapshot<br/>missing"| FENCED
    REPLAY_WAL -->|"Apply data or<br/>skip a fence"| REPLAY_WAL
    REPLAY_WAL -->|"Required WAL<br/>object missing"| VALIDATE_BEFORE_NOT_FOUND
    VALIDATE_BEFORE_NOT_FOUND -->|"Newer epoch"| FENCED
    VALIDATE_BEFORE_NOT_FOUND -->|"Same epoch"| NOT_FOUND
    REPLAY_WAL -->|"Replay complete"| VALIDATE_AFTER_REPLAY
    VALIDATE_AFTER_REPLAY -->|"Same epoch"| READY
```

`WRITE_FENCE` uses put-if-absent to create an empty WAL object. If the position is occupied, `VALIDATE_BEFORE_RETRY` refreshes the manifest. An unchanged epoch permits another attempt at the next ID; a newer epoch fences the writer. After a successful fence write, the fence ID must be at or beyond the replay start in the writer's manifest. Failure yields `ILLEGAL_STATE`. The writer then refreshes and checks its epoch in `VALIDATE_BEFORE_REPLAY`.

`LOAD_SNAPSHOT` restores the state covered by the checked manifest, or starts with empty state if there is no prior snapshot. A required snapshot that has disappeared fences the writer. `REPLAY_WAL` then reads from the manifest's replay start through the writer's own fence, inclusive. It applies data objects and skips fence objects. This recovery range is fixed; later WAL appends do not extend it. Already-replayed data can be flushed concurrently, as described in the next section.

Note: `firstReplayWalId` is the first WAL ID to replay. It equals SlateDB's `replay_after_wal_id + 1`. A snapshot at ID `n` contains the applied history through WAL ID `n`; its manifest sets
`firstReplayWalId` to `n + 1`.

A missing WAL object sends the writer to `VALIDATE_BEFORE_NOT_FOUND`. It refreshes the manifest to distinguish a takeover from an unexpected gap. A newer epoch fences it; an unchanged epoch leads to `NOT_FOUND`, which violates the safety checks. It does not silently skip the gap.

A fenced writer stops that initialization attempt. If the shared restart budget permits, it can clear its local state and return to `INITIAL_MANIFEST_LOAD` to begin a fresh attempt to take control. Restart preserves the durable objects. `NOT_FOUND` and `ILLEGAL_STATE` are error states, not restart paths.

## Flushes during replay and normal writes

`WriteSnapshot` is enabled in both `REPLAY_WAL` and `READY`. During replay, it snapshots the applied prefix through `wReplayId - 1`. In `READY`, it uses `wNextWalId - 1`.

`wSnapshotId` records a pending snapshot. Replay or appends can continue before `CommitSnapshot` publishes it. The commit uses the captured snapshot ID, not the writer's later cursor. Only one snapshot per writer can await commit. Flushes do not reset the replay cursor or its fixed end.

This permits the important interleaving:

```text
replay a prefix -> write its snapshot -> replay more entries
    -> commit the earlier snapshot -> GC deletes covered WALs -> continue replay
```

A manifest write conflict fences the writer. This shortcut depends on excluding compactor manifest writes. SlateDB instead refreshes and retries, and checks the writer epoch on refresh. With only writer claims and flushes, a conflicting write implies another writer has taken over.

`CommitSnapshot` deliberately omits the boundary check (which the impl does do) after its manifest PUT. SlateDB performs that check for every sequenced write. The omission allows additional stale-writer behavior in this safety model; checked readers still reject any manifest at or below the boundary.

## Garbage collection

Each collector selects one task and loads a checked manifest. A manifest collector then reads the boundary, finds the highest manifest ID below its loaded manifest, and advances the boundary with CAS. A stale CAS restarts the collector. It deletes manifests at or below the saved boundary. The implementation's manifest collector uses a listing rather than this checked manifest read.

A WAL collector deletes only DATA objects with IDs strictly below `firstReplayWalId - 1`, matching SlateDB's strict comparison with `replay_after_wal_id`. It retains that boundary object and every fence. It does not discover or separately protect the last WAL ID. It may also delete state-machine snapshots older than the snapshot referenced by its loaded manifest.

Collectors stop in `DELETE` or `DONE`. `DELETE` permits further eligible deletions but does not start another collection cycle. Use multiple collectors to explore separate collection cycles and concurrent manifest and WAL collection.

## Readers

Two optional reader actors model SlateDB's non-fencing WAL consumers, each gated by a boolean constant:

- **`WalReader` (`EnableWalReader`):** Models SlateDB's CDC `WalReader` / `WalFile::iterator()` (`slatedb/src/wal_reader.rs`). It tails WAL IDs sequentially starting at `1` without reading the manifest. When the next WAL ID is absent (not yet written or deleted by GC), the reader cannot advance (matching `NotFound`). A `DATA` object appends its value to `wrData`; a 0-byte `FENCE` object is treated as a valid empty WAL (`EmptySSTable -> EmptyIterator`) and skipped. `ConsistentWalReaderData` checks that `wrData` is always a prefix of `auxWrittenEntries`.
- **`DbReader` (`EnableDbReader`):** Models SlateDB's `DbReader` with PR `#2341`'s `last_wal_file_id()` guard (`slatedb/src/wal/slatedb/reader.rs`, `slatedb/src/wal/slatedb/iterator.rs`, `slatedb/src/db_reader.rs`). `DbReaderLoadManifest` loads a valid manifest and its snapshot (`DR_LOAD_MANIFEST -> DR_PROBE_WAL`). `DbReaderProbeAndReplay` then scans contiguous existing WAL IDs (`ContiguousLastWalId`, checking existence only, not size/kind) to compute `last`, compares `last` against the latest manifest's `replay_after_wal_id` (`latestReplayAfter`), and—only if `last < latestReplayAfter`—checks whether `wal[last + 1]` is missing or a `FENCE` strictly below `latestReplayAfter` (reloading from manifest on truncation). Otherwise it replays `firstReplayWalId..last` skipping `FENCE` objects and enters `DR_READY` with no post-replay manifest check. `ConsistentDbReaderData` checks that `drMachineData` is a prefix of `auxWrittenEntries` in `DR_READY`.

## Scope and liveness

Compactors, checkpoints, minimum object ages, expected epochs, WAL-disabled mode, and fence GC are out of scope. Retaining fences matches SlateDB's default fence-GC dry run. Ignoring minimum ages and checkpoints makes ordinary WAL GC more aggressive. WAL PUTs have clean success or conflict outcomes; ambiguous responses and their verification are abstracted away.

Each writer has at most one WAL PUT in progress. DATA objects are nonempty, and fence objects carry no values. The initial manifest uses key and ID 1. `TypeOK` includes error states; `ValidWriters` and `ValidGarbageCollectors` require them to remain unreachable.

Fenced writers can restart up to the shared `MaxWriterRestarts` limit. Restart clears the writer's local state and returns it to `INITIAL_MANIFEST_LOAD`. Before claiming an epoch, a writer can refresh and retry without spending that restart budget. With `LivenessSpec` and symmetry disabled, the temporal properties require all values to be written, writers to settle in `READY` or `FENCED`, and collectors to settle in `DELETE` or `DONE`.

## Bugs

### Fixed: stale writer reaches `READY` with torn state after orphan fence (SlateDB `#2225` / PR `#2231`)

Before `ValidateEpochAfterReplay` was adopted in SlateDB (preserved in `SlateDBWAL_TLAPSBENCHBUG.tla`, see [issue #2](https://github.com/Vanlightly/s3-wal-collection/issues/2)), a recovering writer could reach `READY` with non-prefix state (`<<v2>>` instead of `<<v1, v2>>`) if GC deleted a flushed `DATA` entry (`wal[2]`) and a delayed earlier writer planted an orphan `FENCE` in that vacant slot before the recovering writer replayed it. Requiring 4 writer incarnations (`Writers = {w1, w2, w3, w4}` with `MaxWriterRestarts = 0`, or 3 writers with `MaxWriterRestarts = 1`), the bug is now prevented for writers because `ValidateEpochAfterReplay` refreshes the manifest after replay and fences the stale writer before `READY`.

However, `ValidateEpochAfterReplay` does not prevent the delayed writer from polluting the WAL with the orphan `FENCE`—and because default WAL GC never deletes `FENCE` objects, that orphan `FENCE` remains permanently on object storage and breaks both non-fencing readers below with only **3 writer incarnations** (`Writers = {w1, w2, w3}`, `GarbageCollectors = {gc1}`, `Values = {v1, v2}`, `MaxWriterRestarts = 0`).

### Gated bug 1 (`EnableWalReader = TRUE`): CDC `WalReader` silent data loss

- **Violated invariant:** `ConsistentWalReaderData` (`PrefixOf(wrData, auxWrittenEntries)`).
- **Minimal config:** `Writers = {w1, w2, w3}`, `GarbageCollectors = {gc1}`, `Values = {v1, v2}`, `MaxWriterRestarts = 0`, `EnableWalReader = TRUE`, `EnableDbReader = FALSE` (51-state BFS counterexample).
- **Mechanism:**
  1. `w1` writes fence `wal[1]`, appends `v1` at `wal[2]` and `v2` at `wal[3]`.
  2. `w2` probes `wNextWalId = 2`, claims epoch `2`, passes `CheckBoundary` and `CheckWalId`, and stalls in `WRITE_FENCE`.
  3. `w3` claims epoch `3`, writes fence `wal[4]`, replays `<<v1, v2>>`, writes `snapshot[3]`, and commits `manifest[5]` with `firstReplayWalId = 4` (`replay_after_wal_id = 3`).
  4. `gc1` runs `WAL_GC` against `manifest[5]` and deletes `DATA` entry `wal[2]` (`2 < 3`).
  5. Delayed `w2` executes `WriteFenceWalEntry` and writes an orphan `FENCE` into vacant `wal[2]`. (`w2` is later fenced during `ValidateEpochBeforeReplay`, leaving the orphan `FENCE` behind.)
  6. `WalReaderReadNext` reads `wal[1]` (`FENCE`), silently skips orphan `FENCE` `wal[2]` (mapping `EmptySSTable` to `EmptyIterator` instead of returning `NotFound`), and reads `wal[3]` (`v2`), producing `wrData = <<v2>>` while `auxWrittenEntries = <<v1, v2>>`.
- **Why reader-side manifest checks cannot fix this:** `WalReader` is a standalone WAL-only CDC consumer that does not consult the manifest. Fixing this requires preventing or detecting orphan fences at the WAL protocol level (for example, a WAL GC boundary check or epoch/type metadata on fence objects).

### Gated bug 2 (`EnableDbReader = TRUE`): `DbReader` torn non-prefix read bypassing PR `#2341`

- **Violated invariant:** `ConsistentDbReaderData` (`drState = DR_READY => PrefixOf(drMachineData, auxWrittenEntries)`).
- **Minimal config:** `Writers = {w1, w2, w3}`, `GarbageCollectors = {gc1}`, `Values = {v1, v2}`, `MaxWriterRestarts = 0`, `EnableWalReader = FALSE`, `EnableDbReader = TRUE` (50-state BFS counterexample).
- **Mechanism:**
  1. Same writer/GC setup as above, except `DbReaderLoadManifest` loads an earlier manifest (`manifest[4]`, `firstReplayWalId = 1`, empty snapshot) and pauses in `DR_PROBE_WAL`.
  2. `w3` flushes `snapshot[3]` (`manifest[5]`, `firstReplayWalId = 4`, `latestReplayAfter = 3`), `gc1` deletes `wal[2]` (`v1`), and delayed `w2` writes an orphan `FENCE` at `wal[2]`.
  3. `DbReaderProbeAndReplay` executes PR `#2341`'s `last_wal_file_id()` logic: `ContiguousLastWalId(0)` scans `1 (FENCE) -> 2 (orphan FENCE) -> 3 (DATA v2) -> 4 (w3 FENCE)` and returns `last = 4`.
  4. PR `#2341`'s 0-byte fence guard only runs when `last < latestReplayAfter`. Because `4 < 3` is `FALSE`, the guard is bypassed completely. `DbReader` replays `1..4`, silently skips orphan `FENCE` `wal[2]`, and enters `DR_READY` (with no post-replay manifest check) serving torn non-prefix state `drMachineData = <<v2>>` against `auxWrittenEntries = <<v1, v2>>`.
- **Fix note:** Unlike `WalReader`, `DbReader` can additionally be protected on the reader side by validating the latest manifest whenever a `FENCE` is encountered below `latestReplayAfter` (or refreshing the manifest after replay, mirroring `ValidateEpochAfterReplay`), alongside a WAL-level fix for orphan fences.