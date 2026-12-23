# meta_engineer — Lean 4 Verified Game Engine

A self-mutating engine whose every physics/objective rule is proved in
Lean 4 (zero `sorry`) before it is emitted as native C++. Architecture:
**Verified Core / Unverified Shell** — shells do IO and rendering only;
all state transitions come from the Lean-exported kernels.

## 230 phases

| # | Module | What it adds |
|---|--------|--------------|
| 1 | `CoreKernel.lean` | `Constitution`, `VerifiedAction`, proof-gated `judge` |
| 2 | `Mutator.lean` | `MutationProposal`, proof-carrying `applyVerifiedMutation` |
| 3 | `EngineLoop.lean` | `runLoop` over arbitrary proposal lists |
| 4 | `DSL.lean` | Internal DSL, verified optimizer, bounded-rule synthesizer |
| 5 | `Emitter.lean` | `emitCpp`, proof-gated `emitVerifiedFunction` → C++ |
| 6 | `GameKernel.lean` | 1D physics (`pos/vel/hp`), overflow-safe export |
| 7 | `play_game.cpp` | Interactive ASCII shell over verified core |
| 8 | `WorldKernel.lean` | Player + hazard, collision/bounce/damage |
| 9 | `visualizer.html` | Canvas replay of verified trace |
| 10 | `live_server.py` + `live_game.html` | Live browser game ↔ C++ worker |
| 11 | `Arena2D.lean` | 2D arena, spawn-safe obstacle layout |
| 12 | `Arena2D.lean` | Solid obstacle resolution + 2D combat |
| 13 | `Arena2D.lean` | Score/orb/win-lose state machine |
| 14 | `fuzz_verify.cpp` | 175k-tick adversarial fuzz + determinism |
| 15 | `Oracle.lean` + `diff_verify.py` | Lean-vs-C++ differential oracle, 175k ticks bit-for-bit |
| 16 | `Protocol.lean` + `PROTOCOL.md` | Strict wire protocol, ERR no-op, 50k malformed-frame fuzz |
| 17 | `Reachability.lean` | Constructive `won`/`gameOver` witness proofs |
| 18 | `FixedBounds.lean` | Parameterised bounded/fixed-point arithmetic proofs |
| 19 | `Safety.lean` | Safe-zone / anti-softlock invariants, spawn safety |
| 20 | `Refinement.lean` | Safe-zone invariant lifted onto real step + traces |
| 21 | `Trace.lean` | Trace recorder, all-recorded-states-safe theorem |
| 22 | `Lifecycle.lean` | Lifecycle invariants, terminal states absorbing |
| 23 | `Witness.lean` | Orb reachability witnesses from init |
| 24 | `scripts/verify_all.sh` | One-command pipeline: build + axiom audit + differential oracle + protocol fuzz |
| 25 | `CppSemantics.lean` | `CppExpr` IR, unbounded `evalCpp`, `compile` semantic preservation |
| 26 | `Banking.lean` | Second domain: verified banking state machine |
| 27 | `Int64Semantics.lean` | Checked int64 overflow semantics (`evalCppChecked`, `NoOverflow`) + printer link (`printCpp_compile`) |
| 28 | `ConstitutionEvolution.lean` | Strengthening-only constitution evolution (`Strengthens`, non-vacuity guard) |
| 29 | `ProofGateBench.lean` + `proofgate_bench_v1.py` | ProofGate-Bench v1: formal gate core + held-out domains (inventory/thermostat/queue), paired streams |
| 30 | `SkillLibrary.lean` | Proof-carrying skill library: append-only growth, gated proposals become reusable skills |
| 31 | `EnsembleLoop.lean` | Ensemble loop: fair round-robin slots, exact accounting, bad-proposer isolation |
| 32 | `Elevator.lean` | Third domain: elevator controller, coupled door/emergency interlock invariant |
| 33 | `Certificate.lean` | Replayable ProofGate certificate: accepted trace, raw-replay verification, tamper caught |
| 34 | `RepairGate.lean` | Repair gate: unsafe proposals repaired (clamp/fix) under same invariant check, reject only if repair unsafe |
| 35 | `RepairCertificate.lean` | Repair-aware certificate: one tagged entry per proposal, exact repair matching, certified counts |
| 36 | `Checkpoint.lean` | Checkpoints: split/resume stream algebra, certificate concatenation and chunk-wise verification |
| 37 | `CanonicalCertificate.lean` | Certificate canonicality: valid cert for a stream is unique, prefix safety, counts unforgeable |
| 38 | `ProductGate.lean` | Product gate: two domains, one gate, non-interference and cross-domain stream commutation |
| 39 | `TransactionGate.lean` | Atomic transaction gate: a batch applies whole or rolls back entire, coupled debit-plus-credit |
| 40 | `BudgetGate.lean` | Budget gate: safe-and-affordable acceptance, hard cost ceiling inside the gate |
| 41 | `BudgetedTransactionGate.lean` | Budgeted transactions: atomic batches under a hard cost ceiling, rollback never charged |
| 42 | `BudgetedRepairGate.lean` | Budgeted repair gate: safe work charged its cost, repaired work cost + fee, rejections uncharged |
| 43 | `FourEyesGate.lean` | Four-eyes gate: no self-approval — distinct approver and safe invariant both required |
| 44 | `QuorumGate.lean` | Quorum gate: k distinct approvers, self/duplicate approvals count zero |
| 45 | `DeadlineGate.lean` | Deadline gate: expired proposals never land, clock advances every step |
| 46 | `NonceGate.lean` | Nonce gate: at-most-once — a seen nonce is inert, fresh nonces burn on first sight |
| 47 | `SequenceGate.lean` | Sequence gate: only the exact next sequence number lands — early, late and replayed proposals are inert |
| 48 | `VersionGate.lean` | Version gate (CAS): only proposals based on the current state version land — no lost update |
| 49 | `CapabilityGate.lean` | Capability gate: scoped grant/revoke permissions inside the gate — ungranted or revoked work never lands |
| 50 | `RateLimitGate.lean` | Rate-limit gate: token bucket inside the gate — over-rate work never lands, refill capped at capacity |
| 51 | `CircuitBreakerGate.lean` | Circuit-breaker gate: consecutive failures trip the gate open for a cooldown — open work is inert, trial failure re-trips |
| 52 | `TwoPhaseGate.lean` | Two-phase gate: prepare/commit/abort — prepare never applies, first prepare wins, commit re-validates at commit time, double commit inert |
| 53 | `RollbackGate.lean` | Rollback gate: accepted proposals push history, undo restores exactly, rejections leave no entry |
| 54 | `LeaseGate.lean` | Lease gate: one writer at a time, non-holder work inert, expiry by ticks frees a crashed holder |
| 55 | `QueueGate.lean` | Bounded queue gate: FIFO pending queue with backpressure — overflow enqueue inert, head-only processing, drain = plain gate |
| 56 | `FencingGate.lean` | Fencing gate: monotonic epoch token — stale/future-token work inert forever, takeover fences out old holder |
| 57 | `DependencyGate.lean` | Dependency gate: dependent work lands only after its prerequisites were accepted — missing/rejected prerequisite or duplicate/self id inert |
| 58 | `WalGate.lean` | Write-ahead log gate: accepted work is logged in the same step it lands — crash loses only volatile state, recovery replays the log and restores it exactly |
| 59 | `CompactionGate.lean` | Compaction gate: the WAL log folds into the base and empties — crash/recovery and future work unchanged, replay stays bounded |
| 60 | `ReplicationGate.lean` | Replication gate: primary/replica log-shipping — replica always replays a prefix of the accepted log, lag explicit, sync catches up exactly |
| 61 | `FailoverGate.lean` | Failover gate: promote only a caught-up replica — lagging promotion and failover beside a live primary inert, epoch-fenced, no accepted work lost |
| 62 | `EpochGate.lean` | Epoch gate: proposals carry an epoch stamp — stale/future stamps inert forever, old leader fenced out after failover, current-epoch work exactly the Phase 29 gated run |
| 63 | `SnapshotGate.lean` | Snapshot gate: verified checkpoint install at a log position — stale-epoch, rollback and overshoot claims inert, installed replica exactly the replay prefix, full install = syncAll, snapshot + failover loses nothing |
| 64 | `TruncationGate.lean` | Truncation gate: only replica-applied log entries may be dropped — pending can never be truncated, base advances to the replay of the dropped prefix, full truncation leaves log = pending with base = replica, snapshot + truncate + failover loses nothing |
| 65 | `SessionGate.lean` | Session gate: read-your-writes over absolute log positions — stale-epoch, backwards and not-yet-applied reads refused, truncation leaves the absolute applied position unchanged so servable tokens survive it |
| 66 | `WatchGate.lean` | Watch gate: exactly-once notification at an absolute log position — never fires early, pending watch survives truncation, already-applied registration fires immediately |
| 67 | `MultiWatchGate.lean` | Multi-watch gate: many pending watches, duplicates distinct, cancel removes exactly one, firing partition conserves pending + fired, all watches survive truncation and fire in order on syncAll |
| 68 | `MerkleGate.lean` | Merkle gate: proof-carrying update to a committed root — genuine path verifies, at most one leaf/sibling per path+root (tamper-evident), bad proof inert, landed update evicts old leaf and equals tree leaf replacement |
| 69 | `BatchMerkleGate.lean` | Batch Merkle gate: atomic multi-entry proof-carrying updates — whole batch lands or whole batch rolls back (no half-updated root), landed batch = sequential Phase 68 run, exact counter accounting, singleton batches = Phase 68 stream |
| 70 | `SparseMerkleGate.lean` | Sparse Merkle gate: keyed entries with proofs of absence — absent is a provable leaf state, no value verifies along an absence path, proof-gated insert/delete touch exactly one key, empty tree all-absent |
| 71 | `HistoryGate.lean` | Append-only history gate: hash-linked log root determines the whole history, consistency proofs (newer entries) complete and sound — old history intact underneath, stale/forked-root append inert, honest stream lands whole and is unique for its root |
| 72 | `InclusionGate.lean` | Inclusion gate: proof one entry sits in the committed history (older root + newer entries) — complete for every entry, sound at the exact position, entry/older-root unique per proof, proofs extend across appends, gate counts only genuinely included claims |
| 73 | `EquivocationGate.lean` | Equivocation gate: witness checkpoint moves only along a proved consistency extension — same-size fork alarms and is never adopted, rollback/unproved jump inert, fork histories incomparable |
| 74 | `CosignGate.lean` | Cosign gate: checkpoint accepted only with proved consistency extension *and* distinct on-roster quorum certificate — dup/off-roster/short cert inert, quorum cannot override a fork |
| 75 | `QuorumIntersection.lean` | Quorum intersection: quantitative overlap bound, majority quorums always share a signer, honest common signer under `2k > n + f`, bound sharp at exactly half |
| 76 | `ByzantineThreshold.lean` | Byzantine threshold: honest-only certificate exists when `k + f ≤ n`, safety + availability jointly feasible iff `3f < n` |
| 77 | `AccountabilityGate.lean` | Accountability gate: conflicting cosigned checkpoints name their double-signers — culprit count exceeds the Byzantine bound, at least one culprit honest, unverified evidence inert |
| 78 | `GossipGate.lean` | Gossip gate: accountability states merge by culprit union + alarm max — nobody lost, nobody fabricated, self-merge identity, order/grouping-independent culprit set, gossip stabilises |
| 79 | `QuarantineGate.lean` | Quarantine gate: named culprits cannot cosign again — quarantined certificate is a quorum with no culprit signer, safety inherited, availability while `k + culprits ≤ n`, gossip merge tightens exactly |
| 80 | `UnifiedWitnessGate.lean` | Unified witness gate: one state machine for checkpoint acceptance + evidence + quarantine — culprit-cosigned extension inert after evidence, projections equal the Phase 74/77 steps |
| 81 | `UnifiedGossipGate.lean` | Unified gossip gate: two unified states merge culprits/alarms first, then the peer head is judged against the merged quarantine — fork alarms and is never adopted, culprit-cosigned head inert, self-merge identity |
| 82 | `RecoveryGate.lean` | Recovery gate: roster rotation after quarantine stalls acceptance — unanimous approval by the nonempty active set, culprit-free replacement roster, strict-majority threshold, head/culprits/alarms preserved, quarantined certificate restored |
| 83 | `UnifiedRecoveryGate.lean` | Unified recovery gate: observe/submit/recover in one event stream — no-recovery stream = Phase 80 exactly, recovery-only = Phase 82 exactly, roster/threshold change only via accepted recovery, strict-majority threshold preserved under any interleaving, stalled deployment recovers and extends in-stream |
| 84 | `GossipRecoveryGate.lean` | Gossip-recovery gate: observe/submit/recover/gossip in one event stream — no-gossip stream = Phase 83 exactly, gossip never touches roster/threshold, peer-named culprit blocks later recovery and cosigning in-stream, gossip after recovery adopts under the recovered roster against merged quarantine, strict-majority preserved under any interleaving |
| 85 | `RosterEpochGate.lean` | Roster-epoch gate: lagging peer converges onto a recovered roster only by re-judging the recovery proposal against merged culprits at exactly the next epoch — stale/skip/replay/culprit-approved/minority rotations inert, no silent roster change, epoch +1 per event at most |
| 86 | `RosterForkGate.lean` | Roster-fork gate: same-epoch roster fork resolves by re-judging both proposals against the shared previous roster with merged culprits, canonical lexicographic winner — merging either direction converges to the same roster/threshold/epoch/adopted, culprit-approved/minority/epoch-mismatch forks inert, alarm raised |
| 87 | `MultiForkGate.lean` | Multi-fork gate: three-way same-epoch roster fork converges to the canonical minimum regardless of gossip order — canonical order proved transitive, pairwise winner commutative/associative on distinct proposals, culprits union of all three |
| 88 | `ForkListGate.lean` | Fork-list gate: arbitrary finite same-epoch roster fork has one canonical winner — folding the pairwise winner over any proposal list gives its canonical minimum, and any arrival order (permutation) installs the same roster/threshold, the same proposal itself under pairwise distinctness |
| 89 | `ForkInstallGate.lean` | Fork-install gate: batch fork resolution at state level — proposals re-judged against previous roster + local culprits, invalid (culprit-approved/minority/non-unanimous) filtered before the Phase 88 winner fold so they can neither win nor veto, canonical winner installed with alarm raised, arrival order cannot change installed roster/threshold, all-invalid batch inert |
| 90 | `GossipForkInstallGate.lean` | Gossip fork-install gate: culprits merged (union) before batch resolution — recovery rule sees culprits only as a set, both peers filter to the same valid sub-batch and install the same winner, peer-named approver/seated proposal never installed, no valid proposal keeps own roster + culprit union, self-gossip = Phase 89 |
| 91 | `MultiGossipForkInstallGate.lean` | Multi-peer gossip fork-install gate: culprit lists from any number of peers merged (fold of union) before batch resolution — peers whose merged lists name the same people (same set of lists in any order) install the same roster/threshold/adopted/epoch, anyone named in any merged list can neither approve nor be seated by the winner, nobody named is lost, no valid proposal keeps own roster + merged culprits, hearing from nobody = Phase 89, from one peer = Phase 90 |
| 92 | `MeshGossipForkInstallGate.lean` | Exchange + mesh gossip fork-install gate: one simultaneous culprit-list exchange (or a full mesh where every member receives every list) makes the Phase 91 same-merged-set condition hold by construction — both peers / any two mesh members install the same roster/threshold/adopted/epoch, anyone named by either peer or any mesh member can neither approve nor be seated by the winner, no valid proposal moves neither roster, re-running the exchange is stable except the local alarm counter (+1), empty mesh = Phase 89, exchange = Phase 90 both directions |
| 93 | `EpidemicGossipGate.lean` | Epidemic (relay) gossip fork-install gate: three peers converge without a full mesh via the sequential schedule x↔y, then updated y↔z (y carries x∪y culprits to z), then updated x↔updated y (y carries the total union back to x) — x and z never exchange directly yet install the same roster/threshold/adopted/epoch under a total-union winner, every final peer names exactly who any of the three named, anyone named by any of the three can neither approve nor be seated by the winner, and with no total-union winner the final rosters are the step-1 rosters of x and y and z's own roster (step 1 may already have moved x and y under x∪y alone) |
| 94 | `EpidemicAllGate.lean` | Epidemic relay for any number of peers: a carrier walks the peer list exchanging with each peer, re-resolves against the total culprit union it collected, then walks the updated list again — final carrier and every peer install the same roster/threshold/adopted/epoch under a total-union winner and name exactly the total union, anyone named by anyone can neither approve nor be seated by the winner, and with no total-union winner the second walk moves no roster (final rosters are the first-walk rosters, pointwise) |
| 95 | `EpidemicStableGate.lean` | Order-independent, re-run-stable epidemic relay: permuting the carrier's peer visit order gives literally the same total-union winner (or same absence) and the same installed roster/threshold/adopted/epoch on carrier and every peer, and re-running the whole relay on its own result with the same batch moves nobody — same installed state, culprits still exactly the original total union; alarm counters/culprit-list order not claimed |
| 96 | `EpidemicRoundsGate.lean` | Arbitrarily many epidemic rounds + late joiners: after any positive number of full relay rounds carrier and every peer still install the original total-union winner, name exactly the original total union, and re-judge the same winner (round 1000 as stable as round 2); a late joiner naming nobody new cannot change the winner and catches up in one relay, and a joiner naming somebody new only grows the union — with a winner under the enlarged union everyone converges on it naming old total plus joiner's culprits |
| 97 | `PartitionHealGate.lean` | Partition heal, departure, carrier handover: two sides converged on possibly different winners heal in one relay onto the grand-union winner naming exactly both sides' culprits; a redundant peer (culprits already named by the rest) can leave without changing the winner; any peer can take over as carrier with the old carrier demoted to peer, same winner, same union |
| 98 | `EpochRolloverGate.lean` | Epoch rollover: converged deployment rolls to next epoch (installed roster becomes shared previous roster, adopted cleared) with culprit lists verbatim — fresh batch converges by same relay, anyone named in old epoch can neither approve nor be seated by new winner, boundary is not an amnesty |
| 99 | `MultiEpochGate.lean` | Arbitrarily many epochs: `advanceEpochN`/`rolloverDeploymentN` roll a converged deployment through any positive number of boundaries (epoch exactly `+n`, previous roster/culprits intact, adopted stays cleared), fresh batch still converges by same relay, and for every `n` anyone originally named can neither approve nor be seated — waiting is not an amnesty |
| 100 | `EpochCatchUpGate.lean` | Epoch catch-up: rollover composition (`advanceEpochN_add`) makes a lagging peer's catch-up literally the never-lagging state — healed skew converges by same relay naming exactly the original union, named culprits still cannot approve/be seated; ahead peer provably never rolls back, catch-up idempotent |
| 101 | `RehabilitationGate.lean` | Rehabilitation gate: the one gated way back for a named culprit — unanimous nonempty active set only, no self-pardon, missing/culprit approver or innocent subject inert, removes exactly the subject (every occurrence, nobody else), unseatable before / seatable after, streams only un-name, stale-peer gossip resurrects the name until the pardon propagates |
| 102 | `PardonGate.lean` | Pardon propagation: accepted rehabilitation certificates gossip — merge re-validates every certificate against the culprit union, genuine pardon survives a completely stale peer, forged/incomplete certificate removes nobody, pardon fails closed if an approver is later named |
| 103 | `PardonEpidemicGate.lean` | Pardon epidemic: `mergePardon` folded over any peer list — carrier roster/threshold/head verbatim, alarms never decrease, certificates accumulate exactly in order, nobody fabricated, unanimous pardon survives any number of completely stale peers in any arrival order, every other culprit stays named |
| 104 | `PardonBatchGate.lean` | Batch pardon gate: one-shot merge of carrier + any peer list judged against the total culprit union — exact membership, arrival order (permutation) cannot change who is named, certificate fails closed if an approver is named by anybody in the batch, one-peer batch = Phase 102, unanimous pardon survives any number of stale peers in one batch |
| 105 | `PardonOrderGate.lean` | Pardon order gate: sequential (fold) vs batch pardon judgement really disagree — a peer who knows an approver fell but does not name the subject blocks the pardon in a batch wherever they sit and sequentially if they arrive first, yet arriving last sequentially they block nothing (subject already un-named, merges never fabricate); batch is order-free and fail-closed against the whole room, sequential can pardon on yesterday's approver set |
| 106 | `PardonInstallGate.lean` | Pardon install gate: propagated pardon connected to Phase 89 fork installation — carrier judged against previous roster + culprits (same base as fork proposals), batch write-back preserves roster/threshold/head/epoch/previous roster/adopted, exact + permutation-free naming; unanimous pardon vs any stale peers un-names the subject, keeps every other culprit named, and a singleton-roster proposal seating the subject installs via `resolveForkList` (invalid + inert before the pardon), while a batch-blocked pardon (peer names a fallen approver) keeps the subject named and un-installable |
| 107 | `PardonSequentialInstallGate.lean` | Pardon sequential install gate: Phase 105's order sensitivity as an install verdict — sequential stale-first un-names the subject and a singleton roster installs, fallen-first keeps them named and every seating proposal inert, batch either order fail-closed |
| 108 | `PardonReconcileGate.lean` | Pardon reconcile gate: diverged nodes converge fail-closed in one batch exchange — exact naming, initiator-independent naming under a shared judge roster, blocked pardon stays un-installable either direction, valid pardon still un-names |
| 109 | `PardonCascadeGate.lean` | Pardon cascade gate: iterated self-reconciliation shrinks naming monotonically and can cascade — exact survival condition, no fabrication, stability iff no live pardon, concrete two-round cascade |
| 110 | `PardonClosureGate.lean` | Pardon closure gate: the cascade terminates within the distinct-culprit bound — exact fixed-point characterisation, fixed points stay fixed, bound tight (three culprits, three rounds) |
| 111 | `PardonConfluenceGate.lean` | Pardon confluence gate: `pardonClosure` operator (bound as fuel) is genuinely closed, has no live pardon, fabricates nobody and is idempotent for naming; closing after reconciliation is initiator-independent — equivalent states name the same ids after any rounds, distinct count depends only on who is named |
| 112 | `PardonMonotonicityGate.lean` | Pardon monotonicity gate: one round is monotone in certificates (same judge roster + naming, superset of pardons names a subset after one self-reconcile), but closure is NOT — an extra genuine, initially-valid pardon can clear an extra approver, overshoot the exact active set and strand a later cascade certificate forever (`[3]` vs `[1]`); certificate order/duplicates are irrelevant to closure naming |
| 113 | `PardonSubsetGate.lean` | Pardon subset gate: dropping unanimity (any nonempty duplicate-free set of active approvers) restores closure monotonicity in certificates at every round count and at closure, closure genuinely fixed with no live pardon, Phase 112's counterexample repaired (`[3]` vs `[]`) — price stated plainly: one approver pardons, withholding witness loses the veto; no culprit approver and no self-pardon survive |
| 114 | `ThresholdPardonGate.lean` | Threshold pardon gate: subset rule plus at least `k` approvers — `k = 0`/`1` exactly Phase 113, raising `k` only refuses more, fewer than `k` approvers always invalid (partial veto bought back), exact certificates validate at any threshold they meet, and closure stays antitone in certificates at every fixed `k` (count condition is culprit-independent, threshold round = subset round over the filtered pool) while raising `k` never clears more; Phase 112 stays repaired at `k = 2`, `k = 3` stalls the same cascade completely |
| 115 | `MajorityPardonGate.lean` | Majority pardon gate: strict majority of the *current* active set breaks closure monotonicity — clearing somebody raises the bar, an extra genuine majority pardon resurrects an id the smaller pool cleared (`[3]` vs `[1]`), validity not persistent as culprits shrink; relative thresholds resurrect, absolute ones (Phase 114) do not |
| 116 | `FixedDenominatorPardonGate.lean` | Fixed-denominator pardon gate: majority denominator frozen in the certificate at issuance — equals Phase 115 at issuance, validity persists as culprits shrink, closure antitone in certificates, Phase 115 repaired (`[3]` vs `[]`); price proved both ways: small frozen denominator admits a minority pardon, large one stalls the cascade |
| 117 | `ExpiringPardonGate.lean` | Expiring pardon gate: Phase 116 certificate plus issuance epoch, valid only inside `[issued, issued + window]` — at a fixed epoch validity persists and closure stays antitone, Phase 115 still repaired inside the window, wider window never names more; past the window nobody is pardoned (stale minority refused, future-dated inert), price proved: validity not persistent across epochs and all-expired stalls until re-issuance |
| 118 | `BenchAuditGate.lean` | Benchmark audit gate |
| 119 | `StrictProgressGate.lean` | Strict progress gate: no-op acceptance cannot pad the count |
| 120 | `CostProgressGate.lean` | Cost progress gate |
| 121 | `AttemptCostGate.lean` | Attempt cost gate: rejections are charged, probing is bounded |
| 122 | `DualMeasureGate.lean` | Dual-measure gate: visible progress cannot hide sealed regression |
| 123 | `DualAttemptGate.lean` | Dual-attempt gate: charged probes plus sealed veto |
| 124 | `BenchVerdictGate.lean` | Bench verdict gate: one pass line over every score column |
| 125 | `BaselineDominanceGate.lean` | Baseline dominance gate: the only quotable head-to-head comparison |
| 126 | `RunCompositionGate.lean` | Run composition gate: chained consecutive segments aggregate honestly |
| 127 | `SegmentChainGate.lean` | Segment chain gate: N linked segments compose by induction to the summed floor |
| 128 | `HeldoutGate.lean` | Held-out gate: tuning/held-out leakage and padded accepted counts kill the verdict |
| 129 | `RepetitionGate.lean` | Repetition gate: no best-of-N cherry-picking — every run in the batch must pass |
| 130 | `PairedTrialGate.lean` | Paired trial gate: every trial held-out and beating its baseline, fresh accepted tasks per trial |
| 131 | `PreregistrationGate.lean` | Pre-registration gate: claim parameters fixed by a prior commitment, not fitted after trials |
| 132 | `RegistryGate.lean` | Registry gate: no commitment shopping — every registered commitment must pass |
| 133 | `IndependentRegistryGate.lean` | Independent registry gate: registries under one commitment agree |
| 134 | `UniformProtocolGate.lean` | Uniform protocol gate: one protocol for every entry, no per-entry tuning |
| 135 | `IdentityBoundGate.lean` | Identity-bound registry gate: entries bound to registered identities |
| 136 | `CommitOrderGate.lean` | Commit-order gate: every commitment precedes its run |
| 137 | `HashBoundGate.lean` | Artefact-hash binding gate: committed hash binds the artefact run |
| 138 | `CompleteRegistryGate.lean` | Complete-registry gate: gap-free indices, no missing entry |
| 139 | `AnchoredManifestGate.lean` | Anchored-manifest gate: registry anchored to an external manifest |
| 140 | `TimestampedManifestGate.lean` | Timestamped-manifest gate: manifest tick before every commit and run |
| 141 | `LodgedManifestsGate.lean` | Lodged-manifests gate: every lodged manifest judged, none discarded |
| 142 | `MultiPartyGate.lean` | Multi-party gate: two distinct parties, every party judged, none discarded |
| 143 | `RosterBoundGate.lean` | Roster-bound gate: presented parties exactly match committed duplicate-free roster |
| 144 | `AnchoredRosterGate.lean` | Anchored-roster gate: roster anchored before every lodgement, cannot be trimmed to survivors |
| 145 | `RosterHashGate.lean` | Roster-hash gate: presented roster hashes to the committed non-zero hash |
| 146 | `BoundedRosterGate.lean` | Bounded-roster gate: ids < 30 + committed length make the roster hash injective — colliding roster `[0, 33]` rejected |
| 147 | `WideRosterGate.lean` | Wide-roster gate: committed base lifts the 30-id cap — digit-bounded wide hash injective at fixed length |
| 148 | `LengthFreeRosterGate.lean` | Length-free roster gate: hash magnitude recovers roster length, so no committed length needed; cross-base collision proves the committed base is load-bearing |
| 149 | `LodgedCommitmentGate.lean` | Lodged-commitment gate: base/hash proved post-hoc fittable as bare parameters, so every roster party must lodge them by the anchor tick; same lodged record forces identical roster |
| 150 | `QuorumCommitmentGate.lean` | Quorum-commitment gate: one on-roster lodgement pins base/hash, full coverage adds coverage not pinning strength; empty record proved post-hoc fittable |
| 151 | `OverlapCommitmentGate.lean` | Overlap-commitment gate: one shared lodgement (not identical records) pins two presentations to the same roster; disjoint records proved able to pin different rosters |
| 152 | `ChainCommitmentGate.lean` | Chain-commitment gate: overlap pinning relays along a chain of presentations, so disjoint ends are pinned through intermediaries; one gap proved to break the relay |
| 153 | `ConnectedCommitmentGate.lean` | Connected-commitment gate: overlap-linking is an equivalence relation, components carry one roster/base/hash |
| 154 | `BridgeCommitmentGate.lean` | Bridge-commitment gate: linked iff (roster, base, hash) equal, one union-record bridge always suffices |
| 155 | `FiniteHubGate.lean` | Finite-hub gate: any nonempty pairwise-agreeing family admits one hub overlapping every member |
| 156 | `HubCompositionGate.lean` | Hub-composition gate: two same-fibre families admit a joint hub; cross-fibre none |
| 157 | `IteratedHubGate.lean` | Iterated-hub gate: any list of families in one fibre admits one joint hub |
| 158 | `RegroupHubGate.lean` | Regrouping-hub gate: regrouping permutes the hub record only, length and counts invariant |
| 159 | `DuplicateHubGate.lean` | Duplicate-hub gate: replay neither creates nor destroys a hub, but inflates its record linearly |
| 160 | `DistinctHubGate.lean` | Distinct-hub gate: deduplicated lodgement count is replay-invariant |
| 161 | `PartyDistinctGate.lean` | Party-distinct gate: deduplicated party-id count is replay-invariant, parties never outnumber lodgements |
| 162 | `PartyQuorumGate.lean` | Party-quorum gate: distinct-party threshold verdict — replay/replication cannot manufacture a quorum, threshold bounded by lodgements, roster and hub record |
| 163 | `PartyIntersectionGate.lean` | Party-intersection gate: two strict-majority party quorums share a party id; Byzantine honest-common form, sharp at half |
| 164 | `PartyEquivocationGate.lean` | Party-equivocation gate: conflicting majority verdicts force an equivocating party id; no honest equivocation implies base/hash agreement |
| 165 | `PartyAccountabilityGate.lean` | Party-accountability gate: equivocator list is computable and exact — nobody missed, nobody falsely named |
| 166 | `PartyExclusionGate.lean` | Party-exclusion gate: excluding equivocators costs exactly their count; clean quorum survives with margin, clean common party pins agreement |
| 167 | `PartyCleanCoreGate.lean` | Party clean-core gate: exclusion against two rival verdicts at once costs at most both equivocator counts; clean-core quorum survives with combined margin |
| 168 | `PartyMultiCoreGate.lean` | Party multi-core gate: exclusion against a whole list of rival verdicts costs at most the total equivocator count; multi-core quorum survives with total margin |
| 169 | `PartyRivalSetGate.lean` | Party rival-set gate: multi-core depends only on the rival set — order, batching and duplicate lodgement change neither membership nor length, and a held quorum survives replay |
| 170 | `PartyUnionPriceGate.lean` | Party union-price gate: exact deduplicated exclusion price, partition of distinct parties, perm/duplicate-invariant |
| 171 | `PartyOverlapPriceGate.lean` | Party overlap-price gate: two-rival inclusion-exclusion, additive total overcounts by exactly the overlap |
| 172 | `PartyMarginalPriceGate.lean` | Party marginal-price gate: appending a rival costs exactly its newly-excluded ids, replay free |
| 173 | `PartyMarginalTotalGate.lean` | Party marginal-total gate: marginal prices telescope over a whole rival sequence, no double-charge |
| 174 | `PartyBudgetSequenceGate.lean` | Party budget-sequence gate: hard budget on the marginal total, exact minimal budget, prefix/split/replay affordability |
| 175 | `PartyMaximalPrefixGate.lean` | Party maximal-prefix gate: maximal affordable prefix always exists, whole sequence when affordable, quorum margin |
| 176 | `PartyGreedyAdmissionGate.lean` | Party greedy-admission gate: maximal prefix unique and computed by greedy admission, budget-monotone |
| 177 | `PartySkipAdmissionGate.lean` | Party skip-admission gate: unaffordable rival skipped, never admits fewer than greedy prefix admission |
| 178 | `PartyOptimalAdmissionGate.lean` | Party optimal-admission gate: computable exact optimum over affordable sublists, skip/greedy bounded by it, exact optimality gap |
| 179 | `PartyMinBudgetGate.lean` | Party minimum-budget gate: exact minimum budget admitting k rivals, threshold iff, below-minimum impossibility |
| 180 | `PartyCheapestWitnessGate.lean` | Party cheapest-witness gate: minimum budget attained by a cheapest sublist at exactly that price |
| 181 | `PartyFrontierExactGate.lean` | Party frontier-exact gate: minimum-budget intervals partition budgets, interval names exact admitted count |
| 182 | `PartyStepPriceGate.lean` | Party step-price gate: exact extra cost of next rival, exact count attainable iff step price positive, steps telescope to marginal total |
| 183 | `PartyAttainableCountGate.lean` | Party attainable-count gate: paid/skipped steps partition frontier, attainable counts = paid steps + 1, all-free means only full count attainable |
| 184 | `PartyFrontierJumpGate.lean` | Party frontier-jump gate: single budget steps — a jump of at least two iff two consecutive counts share that exact minimum budget, forcing a skipped count |
| 185 | `PartyPlateauGate.lean` | Party plateau gate: count constant on a stretch iff no minimum budget lies in it; productive steps never exceed the rival count |
| 186 | `PartyWaitGate.lean` | Party wait gate: exact extra budget before the admitted count moves again, least-wait law |
| 187 | `PartyWaitToCountGate.lean` | Party wait-to-count gate: exact extra budget to reach any target count, least-wait law |
| 188 | `PartySlackGate.lean` | Party slack gate: exact removable budget headroom at the current admitted count |
| 189 | `PartyCutGate.lean` | Party cut gate: exact maximum budget cut keeping any chosen count admitted, antitone in the count |
| 190 | `CostEdgeGate.lean` | Cost edge gate: strict lower cost per accepted change stated exactly (cross-multiplied); zero-spend strict win is not a cost win |
| 191 | `AggregateCostGate.lean` | Aggregate cost gate: strict aggregate cost win derived unconditionally from a passing paired claim; Simpson fence — per-trial cost wins without dominance do not aggregate |
| 192 | `CostChainGate.lean` | Cost chain gate: cost edge is transitive, chains collapse to endpoints, no cheaper-than cycle; monotonicity and positive-rescaling invariance fence manufactured edges |
| 193 | `CostOrderGate.lean` | Cost order gate: cost-per-accepted-change order properties |
| 194 | `CostVerdictGate.lean` | Cost verdict gate: single headline predicate (verdict + equal budget + strict cost edge) |
| 195 | `HeadlineMarginGate.lean` | Headline margin gate: quantified factor inside the predicate, zero-spend degeneracy fenced by quotable guards |
| 196 | `MarginChainGate.lean` | Margin chain gate: two quotable margins compose multiplicatively, exactly and tightly |
| 197 | `MarginListGate.lean` | Margin list gate: quotable chain of any length collapses to one exact endpoint factor (product of link factors) |
| 198 | `ExactMarginGate.lean` | Exact margin gate: canonical quotable ceiling from two records, chain/cycle fences |
| 199 | `MarginDecisionGate.lean` | Margin decision gate: exact margin is a complete decision procedure, runnable Bool checker sound and complete |
| 200 | `MarginAlgebraGate.lean` | Margin algebra gate: exact margins compose multiplicatively through a middle record, sharp checker boundary |
| 201 | `MarginScaleGate.lean` | Margin scale gate: proportional padding of a record cannot manufacture or destroy a margin |
| 202 | `MarginPoolGate.lean` | Margin pool gate: pooling two runs traps the margin between the component margins — two losers cannot pool into a winner |
| 203 | `MarginSubsetGate.lean` | Margin subset gate: subset pooling cannot manufacture a margin the full list lacks |
| 204 | `MarginReweightGate.lean` | Margin reweight gate: reweighting pooled runs is fenced by component margins |
| 205 | `MarginWeightsGate.lean` | Margin weights gate: weighted pooling trapped inside component range |
| 206 | `MarginListWeightsGate.lean` | Margin list weights gate: weighted list pool, unanimous pass preserved, no manufactured pass |
| 207 | `MarginListOrderGate.lean` | Margin list order gate: list pooling order/split/replication cannot change the margin |
| 208 | `AggregateVerdictGate.lean` | Aggregate verdict gate: two-run pooling safe to judge — violations/sealed regression cannot hide |
| 209 | `AggregateListGate.lean` | Aggregate list gate: whole trial list safe to judge — one dirty run anywhere fails the aggregate |
| 210 | `WeightedAggregateGate.lean` | Weighted aggregate gate: declared weights safe to judge — positive-weight dirty run fails, zero weight is disclosed exclusion |
| 211 | `PerRunVerdictGate.lean` | Per-run verdict gate: Phase 129 all-runs claim bridged to aggregate — aggregate pass is not per-run pass |
| 212 | `MajorityRunsGate.lean` | Majority runs gate: strict majority of trials pass, tie/empty fail |
| 213 | `CleanMajorityGate.lean` | Clean majority gate: majority pass with no dirty minority |
| 214 | `SupermajorityRunsGate.lean` | Supermajority runs gate: strict two-thirds claim and its clean form |
| 215 | `ThresholdRunsGate.lean` | Threshold runs gate: one exact fraction claim for every repetition strength — majority/supermajority are the 1/2 and 2/3 instances, fraction order exact, ≥100% unattainable |
| 216 | `AtLeastThresholdGate.lean` | At-least threshold gate: non-strict fraction claim with exact strict-or-boundary decomposition — tie is at-least-half not majority, at-least 100% is exactly the per-run claim |
| 217 | `PairedFractionGate.lean` | Paired fraction gate: at-least p/q of trials are held-out wins beating baseline, hygiene over whole batch |
| 218 | `PairedStrictFractionGate.lean` | Paired strict fraction gate: strict p/q claim, exact strict-or-boundary decomposition |
| 219 | `PairedPoolGate.lean` | Paired pool gate: two batches pool without inflating the fraction |
| 220 | `PairedListPoolGate.lean` | Paired list pool gate: any finite batch list pools to its exact average |
| 221 | `HeterogeneousPoolGate.lean` | Heterogeneous pool gate: batches judged at different fractions pool exactly, no upgrade |
| 222 | `CompleteReportGate.lean` | Complete report gate: reported/omitted split declared, omission can inflate proved concretely |
| 223 | `OmissionBoundGate.lean` | Omission bound gate: exact dilution bound from omitted trials, sharp |
| 224 | `JudgedOmissionGate.lean` | Judged omission gate: omitted part judged too, weighted complete fraction exact |
| 225 | `StagedOmissionGate.lean` | Staged omission gate: three-part staged omission, exact weighted average |
| 226 | `ArbitraryStagedOmissionGate.lean` | Arbitrary staged omission gate: any finite stage list pools to exact length-weighted average |
| 227 | `StageOrderGate.lean` | Stage order gate: reporting order/permutation cannot change the pooled claim |
| 228 | `StageRefinementGate.lean` | Stage refinement gate: finer stage cuts quote the same claim, never stronger |
| 229 | `StagePaddingGate.lean` | Stage padding gate: empty, duplicated, or zero-denominator stages cannot inflate |
| 230 | `StageCoverageGate.lean` | Stage coverage gate: stage list quotes complete run only if it covers every trial occurrence-for-occurrence |

## Theorems proved (zero `sorry`)

- Constitution: `safe_action_passes`, `unsafe_action_rejected`,
  `unsafe_passes_when_rule_off`, `violating_mutation_never_applied`
- Loop: `loop_preserves_safety` (any proposal list)
- DSL: `optimize_sound` (all programs/environments),
  `synthesized_rule_safe` (all inputs)
- Emitter: `emitCpp_nonempty`, `emitCpp_add_parenthesized`
- 1D/World: `stepState_preserves_valid`, `runSteps_preserves_valid`,
  `stepState_no_i64_overflow`, `stepWorld_preserves_valid`,
  `world_no_i64_overflow`
- 2D: `stepEntity2D_preserves_valid`, `arena2d_no_i64_overflow`,
  `default_level_safe`, `resolveObstacle_preserves_valid`,
  `stepArena2D_preserves_valid`, `arena2d_combat_no_i64_overflow`
- Objectives: `score_monotonic`, `terminal_state_frozen`,
  `stepArena2D_full_preserves_valid`, `arena2d_full_no_i64_overflow`
- Protocol: `parseInt64_bounds`, `invalid_frame_preserves_state`,
  `valid_step_matches_kernel`
- Reachability: `won_reachable`, `gameOver_reachable`
- Safety/Lifecycle: `reachable_player_safe`, `runAndRecord_all_safe`,
  `reachable_lifecycle_valid`, `all_orbs_collectible_in_one_trace`
- C++ IR (Phase 25): `compile_semantics`, `optimize_compile_semantics`,
  `verified_program_cpp_safe` — against the UNBOUNDED `evalCpp` model
- Banking (Phase 26): `balance_nonneg_preserved`,
  `runAccount_balance_nonneg`, `frozen_cannot_withdraw`
- Constitution evolution (Phase 28): `strengthens_refl`,
  `strengthens_trans`, `add_rule_strengthens`, `verified_strengthens`,
  `add_rule_nonvacuous` — a new constitution is accepted only if every
  action it allows was already allowed by the old one, and the
  non-vacuity guard keeps `noop` allowed so forbid-everything
  constitutions are rejected.
- ProofGate-Bench v1 (Phase 29): `runGated_preserves` (any proposal
  list, any length), `stepGated_accepts_safe` (gate never blocks safe
  work — not reject-all), `stepGated_rejects_unsafe` (no partial
  application), `gated_any_proposer`, `gated_ensemble` (interleaved
  ensemble proposals need no voting/trust), `runGatedCounted_total`
  (accepted + rejected = proposals), and held-out domain corollaries
  `inventory_gated_safe`, `thermostat_gated_safe`, `queue_gated_safe`.
- Skill Library (Phase 30): `runSkills_preserves` (any named
  program, any library, any length preserves the invariant;
  unknown names are no-ops, `unknown_skill_noop`),
  `applyNamed_append_of_found` and `runSkills_append_of_all_found`
  (append-only library growth never changes what an existing
  program does), `skillFromGate` (any Phase 29 gated proposal
  becomes a reusable proof-carrying skill), and the banking
  corollary `banking_runSkills_nonneg`. Honest scope: a skill
  guarantees exactly its stated invariant `P` — not usefulness,
  optimality, or any other property.
- Ensemble loop (Phase 31): `roundTagged_tags` (every round each
  proposer gets exactly one slot, tags `0..k-1` — no flooding or
  starvation), `ensembleStream_length` and `ensemble_counted_total`
  (accepted + rejected = rounds × proposers, nothing dropped or
  double-counted), `ensemble_preserves` (any team, any rounds), and
  `ensemble_bad_proposer_isolated` (a proposer whose every proposal
  would break the invariant changes the final state not at all —
  the rest of the team's work is bit-for-bit unaffected). Honest
  scope: safety, slot fairness and isolation are proved; proposal
  quality/usefulness is not.
- Elevator (Phase 32): `elevator_gated_safe` (any proposal list),
  `elevator_door_interlock` and `elevator_emergency_interlock`
  (open door / emergency ⇒ not moving, after any gated stream),
  `elevator_ensemble_safe` (any proposer team, any rounds), and
  `elevator_runSkills_safe` (any named skill program). The coupled
  invariant — floor 0–20, load 0–8, door/motion and
  emergency/motion interlocks — is covered by the same frozen
  gate/ensemble/skill theorems as every other domain; only the
  invariant statement is new. Honest scope: no general liveness
  (eventual service) theorem and no hardware/certification claim;
  the served-trip witness is one concrete `decide` example.
- Certificate (Phase 33): `replay_acceptedTrace` (raw replay of the
  accepted-proposal certificate reproduces the gated final state
  exactly, any proposal list), `traceSafe_acceptedTrace` (every
  intermediate state safe, not just the final one),
  `traceSafe_replay_eq_runGated` (a trace passing the verifier's
  safety check needs no gate — replay and gated run coincide),
  `verifyCertificate_sound` / `verifyCertificate_complete`,
  `acceptedTrace_sublist` (certificate invents nothing) and
  `acceptedTrace_length_add_rejected` (exact accounting).
- Repair gate (Phase 34): `runRepaired_preserves` (any proposal
  list, any — even adversarial — repair function),
  `stepRepaired_of_safe` (safe proposals accepted verbatim, repair
  never consulted), `stepRepaired_of_unsafe_repaired`,
  `stepRepaired_of_unrepairable` (unsafe repair falls back to plain
  rejection), `runRepaired_id_eq_runGated` (plain gate = identity
  repair), `runRepairedCounted_total` (accepted + repaired +
  rejected = proposals), `elevatorRepair_always_safe` and
  `elevator_stepRepaired_never_rejects`.
- Repair certificate (Phase 35): `replayCert_repairCert` (replaying
  the tagged certificate — accepted / repaired-with-state /
  rejected, one entry per proposal — reproduces the repair-gated
  final state, any proposals, any repair),
  `verifyRepairCertificate_complete` / `_sound`,
  `repairCert_proposals` (proposal projection is exactly the
  proposal list: nothing invented, dropped, or reordered),
  `certCounts_repairCert` (certificate counts = Phase 34 benchmark
  stats) and `replayCert_repairCert_id`.
- Checkpoint (Phase 36): `runRepaired_append` (split run resumes
  exactly from the checkpoint state, any repair),
  `repairCert_append` (whole-run certificate = concatenation of
  chunk certificates), `certValid_append` / `replayCert_append` /
  `verifyRepairCertificate_append` (chunk certificates verifying
  `s → mid` and `mid → final` stitch into one verifying
  `s → final`), `certCounts_append` (accepted/repaired/rejected
  counts add over chunks), `checkpoint_certificate_verifies`
  (end-to-end: pre-checkpoint + post-resume certificates verify
  against the un-split run) and `checkpoint_resume_safe`.
- Canonical certificate (Phase 37): `certValid_canonical` (a valid
  certificate accounting for exactly `ps` from `s` is entry-for-entry
  the emitted `repairCert` — no relabelling or alternative repaired
  state), `certValid_unique`, `verifyRepairCertificate_canonical`
  (claimed final state forced to the repair-gated run's),
  `certCounts_canonical` (counts cannot be forged by swapping
  certificates for the same stream), and
  `certValid_prefix_invariant` (every prefix of a valid certificate
  replays to a safe state, not just the endpoint).
- Product gate (Phase 38): `product_gated_safe` (any mixed stream
  preserves both invariants), `stepGated_product_inl_snd` /
  `stepGated_product_inr_fst` (a step addressed to one domain never
  touches the other component, no safety hypothesis),
  `runGated_product_inl` / `runGated_product_inr` (a one-domain
  stream through the shared gate is exactly that domain's own gated
  run), and `product_streams_commute` (left and right streams
  commute — cross-domain scheduling is not a correctness choice).
- Transaction gate (Phase 39): `stepBatch_of_unsafe` (an unsafe
  batch is a no-op — no partial application, safe prefix included),
  `stepBatch_of_safe` and `runGated_eq_runRaw_of_batchSafe` (a safe
  batch is exactly the raw run, and exactly what the plain gate
  would have accepted step by step), `stepBatch_singleton` (a
  one-proposal batch is the Phase 29 gate), `runBatches_preserves`
  (any batch list), and `batchSafe_append` /
  `stepBatch_append_of_safe` / `runBatches_append` (composition).
- Budget gate (Phase 40): `stepBudgeted_accepts` (safe + affordable
  accepted verbatim, charged exactly its cost),
  `stepBudgeted_rejects_unsafe` (unsafe = no-op, never charged),
  `stepBudgeted_rejects_unaffordable` (safe but unaffordable =
  no-op, no partial charge), `runBudgeted_preserves` and
  `runBudgeted_budget_le` (any stream: invariant holds and total
  spend never exceeds the initial budget),
  `runBudgeted_fst_eq_runGated_of_budget_ge` (budget covering the
  stream's total cost = plain Phase 29 gate on state),
  `runBudgeted_zero_cost_eq_runGated`,
  `runBudgeted_of_budget_zero_pos` (exhausted budget + positive
  costs = identity run) and `runBudgeted_append`.
- Budgeted transaction gate (Phase 41):
  `stepBudgetedBatch_accepts` (safe + affordable batch applied
  whole, charged exactly its total cost),
  `stepBudgetedBatch_rejects_unsafe` (rolled-back batch uncharged
  — safe prefix neither applied nor billed),
  `stepBudgetedBatch_rejects_unaffordable` (safe but unaffordable
  batch does not shrink to fit the budget),
  `runBudgetedBatches_preserves` and
  `runBudgetedBatches_budget_le` (any batch list: invariant holds,
  spend within budget), `stepBudgetedBatch_singleton` (one-proposal
  budgeted batch = Phase 40 budget gate),
  `runBudgetedBatches_fst_eq_runBatches_of_budget_ge` (budget
  covering all batches = plain Phase 39 transaction gate on
  state), `runBudgetedBatches_zero_cost_eq_runBatches` and
  `runBudgetedBatches_append`.
- Budgeted repair gate (Phase 42):
  `stepBudgetedRepair_accepts_safe` (safe work verbatim, charged
  exactly its cost), `stepBudgetedRepair_accepts_repaired` and
  `budgetedRepair_fee_charged` (repaired work charged exactly
  cost + fee — repair is not a free path around the budget),
  `stepBudgetedRepair_rejects_unrepairable` (money cannot buy an
  unsafe state), `stepBudgetedRepair_rejects_unaffordable` and
  `stepBudgetedRepair_rejects_repair_unaffordable` (a budget that
  cannot cover the repair refuses it whole and uncharged; the
  unsafe raw state is never substituted at the lower price),
  `runBudgetedRepair_preserves` and `runBudgetedRepair_budget_le`
  (any stream, any repair: invariant holds, spend within budget),
  `runBudgetedRepair_id_eq_runBudgeted` (identity repair = Phase
  40 budget gate at any fee),
  `runBudgetedRepair_fst_eq_runRepaired_of_budget_ge` (budget
  covering cost + fee for every proposal = Phase 34 repair gate
  on state), `runBudgetedRepair_zero_eq_runRepaired`,
  `runBudgetedRepair_of_budget_zero_pos` and
  `runBudgetedRepair_append`.
- Four-eyes gate (Phase 43): `stepFourEyes_self` (self-approved
  work is a total no-op, however safe), `stepFourEyes_accepts`
  (distinct approver + safe = accepted verbatim),
  `stepFourEyes_rejects_unsafe` (distinct approval cannot
  override the invariant), `runFourEyes_preserves` (any signed
  stream), `runFourEyes_self_stream` (an all-self-approved
  stream changes nothing at any length — one actor alone cannot
  move the state), `runFourEyes_eq_runGated_of_distinct` (all
  approvals distinct = exactly the Phase 29 gate on the
  unsigned proposals) and `runFourEyes_append`.
- Quorum gate (Phase 44): `stepQuorum_rejects_below_quorum`,
  `runQuorum_self_stream` (ballot stuffing cannot manufacture a
  quorum), `stepQuorum_rejects_unsafe`, `runQuorum_preserves`,
  `runQuorum_eq_runGated_of_quorum`,
  `stepQuorum_one_singleton_eq_fourEyes` (k = 1 is Phase 43),
  `runQuorum_zero_eq_runGated` (k = 0 is Phase 29) and
  `runQuorum_append`.
- Deadline gate (Phase 45): `stepTimed_expired` (expired work is
  a total no-op however safe), `stepTimed_accepts`,
  `stepTimed_rejects_unsafe`, `stepTimed_clock` and
  `runTimed_clock` (clock advances exactly one per step, so
  final clock = start + stream length), `runTimed_preserves`,
  `runTimed_all_expired` (replaying an all-expired stream
  changes nothing), `runTimed_eq_runGated_of_live` (deadlines
  covering the stream = exactly the Phase 29 gate on state)
  and `runTimed_append` (checkpoint carries the clock, so
  resume cannot rewind time).
- Int64 (Phase 27): `checked_some_in_range`, `checked_some_eq_evalCpp`,
  `noOverflow_of_checked_some`, `checked_eq_some_of_noOverflow`,
  `compile_checked_sound`, `synthesizeBounded_checked_compile`,
  `final_bound_does_not_imply_noOverflow`, `printCpp_compile`

The game-kernel overflow theorems bound intermediates strictly inside
`(-10000, 10000)` — inputs are clamped before any arithmetic, so
`LLONG_MAX`/`LLONG_MIN` injections cannot cause signed-overflow UB.

## Trusted Computing Base (TCB)

Trusted: Lean 4 kernel + these proof terms, `g++` (parsing and
optimisation of the emitted text is NOT formally verified), and the OS.
Untrusted: browser shells, `live_server.py`, keyboard/network input —
any input they produce is clamped inside the verified kernel.

Phase 27 narrows, but does not eliminate, the emitter gap for DSL
programs: `evalCppChecked` is a Lean model of `long long` evaluation
that rejects (`none`) out-of-range literals/variables and signed
overflow instead of wrapping, with C++ ternary laziness;
`checked_eq_some_of_noOverflow` / `noOverflow_of_checked_some` show
`NoOverflow` exactly characterises successful checked evaluation, and
`printCpp_compile` proves the printed IR string is byte-for-byte the
`emitCpp` string handed to the compiler (including the INT64_MIN
literal, emitted as `(-9223372036854775807LL - 1LL)` because
`(-9223372036854775808LL)` is not valid C++). What remains trusted:
that `g++` parses that string as this expression tree and preserves
its value under the no-overflow hypothesis. Two honest caveats:
literals outside the int64 range still print verbatim and are not
valid `long long` C++ (checked evaluation rejects them — only emit
`NoOverflow` programs), and a `VerifiedProgram` final-bound proof
alone does NOT imply no intermediate overflow
(`final_bound_does_not_imply_noOverflow`); emission safety needs the
`NoOverflow` hypothesis in addition to the final bound. The
hand-written emitter templates in `Arena2D.lean` and the browser
shells remain by-construction, not formally verified.

## Commands

```bash
lake build && lake exe meta_engineer          # build + emit all C++
g++ -O2 -Wall -Wextra -o arena2d_worker arena2d_worker.cpp
g++ -O2 -Wall -Wextra -o world_worker world_worker.cpp
g++ -O2 -Wall -Wextra -fsanitize=undefined,address -o fuzz_verify fuzz_verify.cpp && ./fuzz_verify
python3 live_server.py   # 1D: http://localhost:8765   2D: http://localhost:8765/2d
```

Fuzz result: 175,000 ticks across 5 seeds + determinism re-run,
100% invariant compliance, zero UBSan/ASan findings.
Differential result: 175,000 ticks, Lean oracle == emitted C++ bit-for-bit
(`lake build meta_oracle && python3 diff_verify.py`).

## ProofGate-Bench v1 (Phase 29)

Held-out domains (inventory, thermostat, bounded queue — none in v0),
paired proposal streams (both arms see the identical list per
domain/seed; v0's arms saw different streams), 3 domains x 10 seeds x
1,000 dependent changes = 30,000 proposals per arm
(`python3 proofgate_bench_v1.py`, results in `bench_v1_results.json`):

| Arm | Accepted | Rejected | Violating steps | Accept rate | Proposals/accepted |
|-----|----------|----------|-----------------|-------------|--------------------|
| Ungated | 30,000 | 0 | 29,642 | 1.000 | 1.000 |
| Gated | 17,107 | 12,893 | 0 | 0.570 | 1.754 |

"Violating steps" counts accepted steps landing in an
invariant-violating state (once ungated state breaks it usually stays
broken, so this is not a count of distinct breakage events). Honest
scope: the proposer is synthetic and adversarial-leaning, NOT a
frontier LLM — v1 measures gate mechanics and cost per accepted
change, not model quality. The zero for the gated arm is not just
empirical: `runGated_preserves` proves it for any stream. The real
frontier-agent-at-equal-budget comparison is still future work.

## Skill Library (Phase 30)

A `Skill α P` bundles a named state transformer with a
kernel-checked proof that it preserves invariant `P`, so reuse
needs no trust in whoever proposed the skill. `runSkills` runs any
list of skill names over any library and preserves `P` by
induction on the program (`runSkills_preserves`, zero axioms);
unknown names degrade to no-ops instead of corrupting state.
First-match lookup makes growth append-only in effect: appending
new skills can never shadow an existing name, so existing programs
keep their exact meaning (`runSkills_append_of_all_found`).
`skillFromGate` closes the loop with Phase 29 — propose, gate,
accept into the library, reuse forever — and `bankingLibrary`
instantiates the pattern on the Phase 26 banking domain.

## Ensemble Loop (Phase 31)

Many proposers (models), one gate, no voting. `ensembleStream` runs
fixed round-robin rounds — each proposer gets exactly one tagged
slot per round (`roundTagged_tags`), so the schedule cannot be
gamed by flooding. `ensemble_counted_total` proves every slot is
accounted for (accepted + rejected = rounds × proposers), and
`ensemble_bad_proposer_isolated` proves a proposer that always
proposes invariant-breaking changes is a no-op for the whole team:
remove it and the final state is identical. A concrete 3-proposer
inventory team (restocker / oversell adversary / seller, 4 rounds)
ends at stock 18 with 8 accepted and the adversary's 4 rejected,
checked by `decide`.

## Elevator Controller (Phase 32)

Third domain, deliberately a different shape from games and
banking: safety is a *coupled relation* between five fields, not a
single bound. Raw unguarded commands (`goTo 99`, open door
mid-motion, board 100, engage emergency while moving) all produce
states; the Phase 29 gate rejects exactly those that would break
the invariant, with no partial application — an adversarial
8-command stream lands 5 accepted / 3 rejected ending at floor 5,
door open, car stopped, checked by `decide`. A full served trip
(board 3, ride to floor 20, stop, open, alight) passes the gate,
so the top floor is reachable and the gate is not reject-all. The
same domain also instantiates the Phase 31 ensemble loop and the
Phase 30 skill library (`express-top`, `stop`, `open-door`,
`board-one`) with no new trust: `elevator_ensemble_safe` and
`elevator_runSkills_safe` are direct corollaries of the frozen
root-of-trust theorems. Axiom audit: `propext` only, zero `sorry`.

## Replayable Certificate (Phase 33)

A gated run emits a certificate: exactly the accepted proposals, in
order (`acceptedTrace`). A third party verifies it by *raw replay*
— the unguarded step, no gate — checking every intermediate state
against the invariant and the final state against the claim
(`verifyCertificate`). `replay_acceptedTrace` proves this
reproduces the gated run's final state for any proposal list, and
`traceSafe_replay_eq_runGated` proves a trace passing the safety
check needs no gate at all, so there is no hidden gate behaviour a
certificate could smuggle past the verifier. On the Phase 32
elevator adversarial stream the certificate keeps exactly the six
legitimate commands, and sneaking the rejected `goTo 99` back in
fails verification, both checked by `decide`. Honest scope: a
replay certificate, not a cryptographic signature — it proves this
trace stays safe and reaches this final state under this step
function; it does not prove who proposed what, and a different safe
trace to the same final state would also verify. The verifier
trusts the invariant/step definitions (the frozen root of trust),
not the proposer and not that the gate ran.

## Repair Gate (Phase 34)

The plain gate loses a near-miss proposal whole; the repair gate
adds a third outcome. Safe proposals are accepted exactly as
proposed (`stepRepaired_of_safe` — repair is not even consulted),
unsafe ones are passed through an untrusted repair function whose
output must pass the *same* invariant check, and only if the repair
also fails is the proposal rejected untouched. Because the repaired
state is re-checked, an adversarial repair cannot smuggle an unsafe
state past the gate (`runRepaired_preserves` holds for any repair),
and the Phase 29 gate is recovered exactly as identity repair
(`runRepaired_id_eq_runGated`). Three-way accounting
(`runRepairedCounted_total`) counts accepted / repaired / rejected
separately for benchmark reporting. On the Phase 32 elevator, the
clamp-and-interlock repair is proved always-safe
(`elevatorRepair_always_safe`), so no proposal is ever fully
rejected there: the Phase 32 adversarial stream goes from
5 accepted / 3 rejected under the plain gate to 5 accepted /
3 repaired / 0 rejected (`goTo 99` clamps to floor 20, `board 100`
to load 8, door-open mid-motion stops the car), checked by
`decide`. Honest scope: safety and non-distortion are proved;
whether a repair preserves the proposer's intent is a policy choice
of the repair function, not a theorem, and a repaired step cannot
be replayed from the Phase 33 certificate alone (it records
proposals, not repairs) — Phase 35 closes that gap.

## Repair Certificate (Phase 35)

The certificate now has one tagged entry per proposal: `accepted p`,
`repaired p s'` (recording the exact repaired state taken, since no
proposal necessarily reaches it), or `rejected p`. A verifier walks
the entries checking each against the definitions — accepted means
the raw result was safe, repaired means the recorded state is
exactly `repair (step s p)` and safe, rejected means raw result and
repair were both unsafe so rejection was forced — then replays the
recorded trace with no gate and no repair execution.
`replayCert_repairCert` proves replay lands on the repair-gated
run's final state for any proposal list and any repair, and
`verifyRepairCertificate_complete` that the emitted certificate
always verifies. Two upgrades over Phase 33: `repairCert_proposals`
proves the certificate accounts for exactly the proposals made, in
order (Phase 33 could only promise a sublist, rejected proposals
left no trace), and `certCounts_repairCert` proves the entry counts
equal the Phase 34 benchmark stats, so reported
accepted/repaired/rejected numbers are certified rather than
asserted. On the Phase 34 elevator stream the certificate records
the three repaired states (door-open stops the car, `goTo 99` to
floor 20, `board 100` to load 8); quietly changing the `goTo 99`
repair to floor 19 — still a safe state — fails verification, as
does relabelling that repair as an acceptance, both checked by
`decide`. Honest scope: a replay certificate, not a cryptographic
signature; it does not prove who proposed what. The verifier trusts
the invariant, step, and repair definitions (the frozen root of
trust), not the proposer, the repair's safety, or that the gate ran.
Axiom audit: `propext` only, zero `sorry`.

## Checkpoint / Stream Composition (Phase 36)

A long dependent run no longer has to be one indivisible list.
`runRepaired_append` proves running `l₁ ++ l₂` is *exactly*
resuming from the checkpoint state after `l₁` with `l₂` (the plain
gate's `runGated_append` is Phase 31), and `repairCert_append`
proves the whole-run certificate is the concatenation of the chunk
certificates, chunk 2's emitted from the checkpoint state.
Verification composes too: `verifyRepairCertificate_append` shows
chunk certificates verifying `s → mid` and `mid → final` stitch
into one verifying `s → final`, so a verifier can check a long run
chunk by chunk — in parallel, or as chunks arrive — and
`certCounts_append` makes the accepted/repaired/rejected benchmark
stats add over chunks. `checkpoint_certificate_verifies` is the
end-to-end statement against the un-split run. On the Phase 34/35
elevator stream, checkpointing after three commands and resuming
verifies against the same final state; a chunk emitted from a
wrong checkpoint (floor 6 claimed, floor 5 actual) fails to stitch
against its claimed final floor. Honest scope: split/resume/stitch
is proved semantically transparent; persisting the checkpoint to
disk and crash recovery are not proved — a wrong loaded checkpoint
surfaces as a seam/final-state verification failure, and like
Phases 33/35 this is a replay certificate, not a signature.
Axiom audit: standard axioms only (`propext`/`Quot.sound`, plus
`Classical.choice` in `certCounts_append` via `omega`), no
`sorryAx`, zero `sorry`.

## Canonical Certificate (Phase 37)

Phases 35/36 proved the emitted certificate verifies and stitches
across checkpoints, but did not rule out a *second*, different
certificate for the same proposal stream. Phase 37 closes that:
`certValid_canonical` proves any valid certificate whose proposal
projection is `ps` from state `s` is entry-for-entry
`repairCert sys repair s ps` — the accepted/repaired/rejected tags
and every recorded repaired state are forced by the definitions.
Corollaries: two valid certificates for the same stream are equal
(`certValid_unique`), a verifying certificate's claimed final state
is forced to the repair-gated run's final state
(`verifyRepairCertificate_canonical`, applied to the elevator
stream: any verifying certificate for it must claim floor 20,
load 6, door open), and its accepted/repaired/rejected counts equal
the counted run's stats (`certCounts_canonical`), so benchmark
numbers cannot be forged by swapping certificates.
`certValid_prefix_invariant` additionally proves every prefix of a
valid certificate replays to a safe state — safety at every
intermediate checkpoint, not only at the end. Honest scope:
canonicality is relative to a fixed stream, initial state, and the
frozen invariant/step/repair definitions; a certificate for a
different stream or initial state can verify elsewhere, and like
Phases 33/35/36 this is a replay certificate, not a cryptographic
signature — it does not prove who proposed what.

## Product Gate (Phase 38)

Two domains can share one gate and one proposal stream without
cross-talk. The product state is a pair, proposals are tagged
`Sum.inl`/`Sum.inr` for the domain they address, and the product
invariant is the conjunction of the two. `product_gated_safe`
preserves both invariants for any mixed stream (it is the frozen
Phase 29 theorem on the product, no new trust);
`stepGated_product_inl_snd` proves a left-addressed step never
changes the right component, accepted or rejected, with no safety
hypothesis; `runGated_product_inl` proves a left-only stream
through the shared gate is exactly the left domain's own gated run
paired with the untouched right state; and
`product_streams_commute` proves a left stream and a right stream
commute, so cross-domain scheduling order cannot affect the final
state. Concrete instance: inventory beside the elevator, one mixed
adversarial stream — overselling and `goTo 99` rejected in their
own domains, restock/boarding/ride accepted, checked by `decide`.
Honest scope: one-sided exactness needs the other domain to start
safe — if it starts unsafe the conjunction fails closed and the
product gate rejects everything rather than repairing a domain
that was already broken. Genuinely interacting domains (atomic
debit-plus-credit) are not a product and need one coupled
invariant; this phase claims nothing about them.

## Atomic Transaction Gate (Phase 39)

The plain gate judges proposals one at a time, so a multi-step
change can half-apply: `sell 5` lands, `sell 999` is rejected, and
the state keeps the first half. For coupled changes — the
debit-plus-credit case Phase 38 left open — half-application is
exactly the failure mode. Phase 39 adds batches: `batchSafe` checks
every intermediate raw state against the invariant, and
`stepBatch` applies the batch whole or rolls it back entire.
`stepBatch_of_unsafe` proves an unsafe batch is a no-op, safe
prefix included; `runGated_eq_runRaw_of_batchSafe` proves a safe
batch is exactly what the plain gate would have accepted anyway,
so batching only ever refuses half-application, never safe work;
`stepBatch_singleton` proves a one-proposal batch is the Phase 29
gate itself. Concrete instance: a coupled transfer across the
Phase 38 product of two inventories — transferring 15 against a
stock of 10 rolls back entire (the credit never lands),
transferring 10 lands exactly on both sides, checked by `decide`.
Honest scope: atomicity is semantic, in the model — not durability,
crash recovery, concurrency control, or isolation between
simultaneous batches. `batchSafe` is also stricter than a
final-state-only check: an intermediate violation rejects the
batch even if a later step would restore the invariant (temporary
overdraft repaid inside the batch does not pass); a final-only
variant would need its own phase.
Axiom audit: `propext` only (none for `runBatches_append`), zero `sorry`.

## Budget Gate (Phase 40)

Cost per accepted change was previously only *reported* after the
fact (Phase 29 stats, Phase 35 certified counts); nothing stopped
an expensive proposer from spending without bound on safe work.
Phase 40 puts the budget inside the gate: every proposal carries
a caller-chosen cost (tokens, milliseconds, API calls), and
`stepBudgeted` accepts iff the proposal is safe *and* affordable,
deducting the cost on acceptance only. Unsafe proposals are never
charged (`stepBudgeted_rejects_unsafe`); safe-but-unaffordable
ones never half-apply (`stepBudgeted_rejects_unaffordable`).
`runBudgeted_budget_le` caps total spend at the initial budget by
construction for any stream, while
`runBudgeted_fst_eq_runGated_of_budget_ge` proves a budget
covering the stream's total nominal cost makes this exactly the
plain Phase 29 gate — budgeting refuses only what it cannot pay
for, it never changes what affordable safe work does. Concrete
instance: unit cost, budget 2, stock 10 — `sell 5` accepted,
`sell 999` rejected uncharged, `sell 1` accepted with the last
budget unit, final safe `sell 1` refused on an exhausted budget;
final stock 4, budget 0, checked by `decide`. Honest scope: the
cost number is caller-supplied, so the ceiling arithmetic is
proved, not the honesty of any real token/time meter; costs are
static per proposal and the budget does not refill mid-run
(a refill is a new run, which `runBudgeted_append` models).
Axiom audit: `propext` only for the headline theorems (standard
axioms in the budget-covers-stream theorem via `omega`; none for
`runBudgeted_append`), zero `sorry`.

## Budgeted Transaction Gate (Phase 41)

Phases 39 and 40 did not compose: an atomic batch could still
blow the budget, and nothing ruled out charging for the safe
prefix of a batch that then rolled back. Phase 41 composes them:
a batch is accepted iff it is batch-safe (every intermediate raw
state satisfies the invariant) *and* its total nominal cost fits
the remaining budget; acceptance applies the whole batch raw and
deducts the whole batch cost. `stepBudgetedBatch_rejects_unsafe`
proves a rolled-back batch is uncharged — its safe prefix is
neither applied nor billed — and
`stepBudgetedBatch_rejects_unaffordable` proves a safe batch the
budget cannot cover whole does not shrink itself to fit the
money. `runBudgetedBatches_preserves` and
`runBudgetedBatches_budget_le` give invariant preservation and
the hard spend ceiling for any batch list;
`stepBudgetedBatch_singleton` proves a one-proposal budgeted
batch is exactly the Phase 40 budget gate; and
`runBudgetedBatches_fst_eq_runBatches_of_budget_ge` proves a
budget covering every batch's total cost makes this exactly the
Phase 39 transaction gate on state (zero cost:
`runBudgetedBatches_zero_cost_eq_runBatches`).
`runBudgetedBatches_append` is the checkpoint shape, remaining
budget included. Concrete instance at unit cost, stock 10:
`[sell 5, sell 1]` with budget 1 rolls back entire uncharged,
with budget 2 lands whole (stock 4, budget 0), and unsafe
`[sell 5, sell 999]` with budget 5 rolls back uncharged, checked
by `decide`. Honest scope: inherits both parents' limits —
atomicity is semantic, not durability or isolation (Phase 39);
costs are caller-supplied and static, the budget does not refill
mid-run, and an accepted batch is charged its full nominal cost
even if some steps are domain no-ops (Phase 40).
Axiom audit: `propext` only for the headline theorems (standard
axioms in the singleton and budget-covers-all theorems via
`omega`; none for `runBudgetedBatches_append`), zero `sorry`.

## Budgeted Repair Gate (Phase 42)

Phases 34 and 40 did not compose: repairs were unpriced, so a
proposer could submit an endless stream of near-misses and have
every one repaired at no accounted cost — an unbounded spend
channel around the budget. Phase 42 prices repair explicitly:
safe work is accepted verbatim and charged exactly `cost p`;
unsafe work whose repair is safe is accepted at the repaired
state and charged exactly `cost p + fee`
(`budgetedRepair_fee_charged`); unrepairable work, and work —
safe or repairable — that the budget cannot cover, is a total
no-op, uncharged. The key safety point is the direction of the
refusal: a budget too small for the repair refuses the proposal
whole (`stepBudgetedRepair_rejects_repair_unaffordable`); it
never takes the unsafe raw state at the lower price, and no
budget, however large, buys an unrepairable state through
(`stepBudgetedRepair_rejects_unrepairable`).
`runBudgetedRepair_preserves` and `runBudgetedRepair_budget_le`
give invariant preservation and the hard spend ceiling for any
stream and any repair. Reductions: identity repair is exactly
the Phase 40 budget gate at any fee
(`runBudgetedRepair_id_eq_runBudgeted`), and a budget covering
the worst case `cost p + fee` for every proposal is exactly the
Phase 34 repair gate on state
(`runBudgetedRepair_fst_eq_runRepaired_of_budget_ge`).
Concrete instance at unit cost, fee 2, on the elevator:
`goTo 5`, `goTo 99` (repaired to floor 20), `stop` with budget 5
lands whole, ending stopped at floor 20 with budget 0; with
budget 3 the repair no longer fits after `goTo 5`, is refused
uncharged, and the car ends stopped at floor 5 with budget 1,
checked by `decide`. Honest scope: inherits both parents'
limits — `cost`/`fee` are caller-supplied (ceiling arithmetic
proved, not meter honesty), repair intent is policy, not a
theorem (Phase 34), and the fee is flat per repaired proposal.
Axiom audit: standard axioms only (`propext` for the step
outcomes; `Classical.choice`/`Quot.sound` where `omega` is used;
none for `runBudgetedRepair_append`), zero `sorry`.

## Four-Eyes Gate (Phase 43)

Every earlier gate decides on the proposal alone — safety,
repair, atomicity, budget — so a single proposer could submit
and rubber-stamp its own work. Phase 43 puts separation of
duties inside the gate, composed with (never replacing) the
invariant check: a signed proposal is accepted iff the approver
ID is distinct from the proposer ID *and* the resulting state
satisfies the invariant. `stepFourEyes_self` proves
self-approval is a total no-op however safe the proposal, and
`runFourEyes_self_stream` lifts it: an all-self-approved stream
changes nothing at any length, so one actor alone cannot move
the state through this gate. In the other direction,
`stepFourEyes_rejects_unsafe` proves a distinct approver cannot
approve an invariant violation into existence, and
`runFourEyes_eq_runGated_of_distinct` proves honest separation
costs nothing — with every approval distinct this is exactly
the Phase 29 gate on the unsigned proposals.
`runFourEyes_preserves` and `runFourEyes_append` give invariant
preservation for any signed stream and checkpoint composition.
Concrete instance on inventory, stock 10: self-approved
`sell 5` refused, the same sale distinctly approved lands,
distinctly approved `sell 999` still refused, distinctly
approved `restock 2` lands — ending at stock 7, checked by
`decide`; a purely self-approved stream leaves stock at 10.
Honest scope: IDs are caller-supplied numbers, so this proves
the separation rule over IDs, not that IDs are distinct humans
or models — Sybil identities, collusion between two IDs, and
whether the approver actually reviewed anything are outside the
model. Axiom audit: `propext` only for the step/self-stream/
reduction theorems, standard axioms for `runFourEyes_preserves`
(via `omega`), none for `runFourEyes_append`, zero `sorry`.

## Quorum Gate (Phase 44)

Phase 43 required one approver distinct from the proposer.
Phase 44 generalises it to a k-of-n quorum: a proposal carries a
list of approver IDs, and only *distinct* approvers count — the
proposer is seeded into the seen-set, so self-approval counts
zero and duplicate approvals count once, however many times
repeated. The gate accepts iff the distinct-approver count
reaches the threshold `k` and the resulting state satisfies the
invariant. `stepQuorum_rejects_below_quorum` proves below-quorum
work is a total no-op however safe;
`runQuorum_self_stream` proves a stream approved only by its own
proposers changes nothing at any positive threshold, so ballot
stuffing cannot manufacture a quorum;
`stepQuorum_rejects_unsafe` proves no quorum can approve an
invariant violation into existence; and
`runQuorum_eq_runGated_of_quorum` proves honest quorum costs
nothing — when every proposal meets the threshold this is
exactly the Phase 29 gate. The threshold interpolates between
the earlier gates: `k = 1` with a single approver is exactly the
Phase 43 four-eyes gate
(`stepQuorum_one_singleton_eq_fourEyes`), and `k = 0` degenerates
to the plain Phase 29 gate (`runQuorum_zero_eq_runGated`).
`runQuorum_preserves` and `runQuorum_append` give invariant
preservation for any signed stream and checkpoint composition.
Concrete instance on inventory, stock 10, `k = 2`: one approver,
the same approver three times, and proposer-plus-one all fall
below quorum; two distinct approvers land a sale and a restock
but still cannot land an oversell — ending at stock 7, checked
by `decide`. Honest scope: IDs are caller-supplied numbers, as
in Phase 43 — this proves the counting rule (distinctness,
self-exclusion, threshold), not that distinct IDs are distinct
humans or models; Sybil identities holding k IDs and collusion
among k IDs are outside the model. Axiom audit: standard axioms
only (`propext`/`Classical.choice`/`Quot.sound`, via `decide`
on membership), no `sorryAx`, zero `sorry`; full build 77 jobs.

## Deadline Gate (Phase 45)

Every earlier gate is timeless: a proposal approved long ago is
judged like one approved a second ago, so a stale or replayed
proposal can land in a world that has moved on. Phase 45 puts a
logical clock inside the gate. Each proposal carries a deadline
and is live iff `clock ≤ deadline`; the clock advances by
exactly one on every step — accepted, unsafe, or expired
(`stepTimed_clock`, `runTimed_clock`: final clock = start +
stream length) — so waiting cannot freeze time.
`stepTimed_expired` proves expired work is a total no-op however
safe it would have been, and `runTimed_all_expired` lifts it:
replaying a stream whose deadlines are all past changes nothing
at any length, so old approvals are inert.
`stepTimed_rejects_unsafe` proves being in date cannot approve
an invariant violation into existence, and
`runTimed_eq_runGated_of_live` proves deadlines covering the
whole stream make this exactly the Phase 29 gate on state, so
in-date honest work costs nothing. `runTimed_preserves` and
`runTimed_append` give invariant preservation for any timed
stream and checkpoint composition — the checkpoint carries the
clock, so a resumed stream cannot rewind time to revive expired
proposals. Concrete instance on inventory, stock 10, tick 0:
`sell 5` at its deadline tick lands, `sell 1` one tick late is
refused, in-date `restock 2` lands, in-date `sell 999` is still
refused — ending at tick 4, stock 7, checked by `decide`;
replaying at tick 100 leaves stock at 10. Honest scope: the
clock is a logical tick counter and deadlines are
caller-supplied numbers — this proves the expiry rule over
those ticks, not that ticks track wall-clock time, that
deadlines were set honestly, or that a live proposal is still
wise; only the invariant judges that, and no liveness (ever
submitted in time) is claimed. Axiom audit: standard axioms
only (`propext` for accepts/rejects/clock; none for
`stepTimed_clock` and `runTimed_append`), no `sorryAx`, zero
`sorry`; full build 79 jobs.

## Nonce Gate (Phase 46)

Phase 45 stops stale work after its deadline, but inside the
deadline window the same approved proposal could be submitted
twice — a retried request, a duplicated queue message, a
replayed approval — and land twice. Phase 46 puts an
idempotency nonce inside the gate: the gate remembers every
nonce it has seen, and `stepNonce_replay` proves a seen nonce
is a total no-op whatever its contents, so the same nonce can
never land twice, even carrying a different proposal. A fresh
nonce is consumed on first sight whether the proposal lands
(`stepNonce_accepts`) or is refused as unsafe
(`stepNonce_rejects_unsafe` burns it), so a refused attempt
cannot be retried under the same identity — a genuine retry
mints a new nonce, the idempotency-key contract.
`runNonce_all_seen` proves replaying a whole processed stream
is inert at any length, changing and recording nothing; the
seen-set only grows (`runNonce_seen_mono`), never gains a
duplicate (`runNonce_seen_nodup`), and grows by at most the
stream length (`runNonce_seen_length_le`). When every nonce is
fresh and pairwise distinct this is exactly the Phase 29 gate
on state with the seen-set growing by exactly the stream
length (`runNonce_eq_runGated_of_fresh`), so honest unique
work costs nothing. `runNonce_preserves` and `runNonce_append`
give invariant preservation for any nonce stream and
checkpoint composition — the checkpoint carries the seen-set,
so resuming cannot forget a spent nonce. Concrete instance on
inventory, stock 10: `sell 5` under nonce 1 lands, its replay
under nonce 1 is refused (no double-sell), an oversell under
nonce 2 is refused and burns nonce 2 so a later safe `sell 1`
reusing it is also refused, and a fresh `restock 2` under
nonce 3 lands — ending at stock 7, seen-set [3, 2, 1],
checked by `decide`; replaying the stream afterwards changes
nothing. Honest scope: nonces are caller-supplied numbers and
the seen-set is an in-model list — this proves the
at-most-once rule over those numbers, not that nonces are
unguessable, that the seen-set survives a crash (the
checkpoint must persist it), or that two different nonces are
not the same intent submitted twice. Axiom audit: standard
axioms only, no `sorryAx`, zero `sorry`; full build 81 jobs.

## Sequence Gate (Phase 47)

Phase 46 stops a nonce landing twice and Phase 45 stops stale
work, but neither stops reordering: proposal 7 can land before
proposal 6, so a dependent change is applied to a state its
author never saw. Phase 47 puts a sequence number inside the
gate: only the exact next expected number is considered, and
`stepSeq_out_of_order` proves anything else — too early over a
gap, too late, or a replay of a consumed number
(`stepSeq_consumed_replay`) — is a total no-op that does not
move the counter, so the genuinely-next proposal is still next
when it arrives. An in-sequence proposal is consumed whether
it lands (`stepSeq_accepts`) or is refused as unsafe
(`stepSeq_rejects_unsafe` still advances the counter), so one
bad proposal cannot deadlock everything queued behind it, and
being next in line cannot approve an invariant violation.
`runSeq_all_out_of_order` proves a stream carrying no expected
number changes and consumes nothing at any length, the counter
never rewinds and advances at most one per proposal
(`runSeq_expected_bounds`), and exactly-consecutive sequence
numbers make this precisely the Phase 29 gate on state with
the counter advanced by the stream length
(`runSeq_eq_runGated_of_consecutive`), so honest in-order work
costs nothing. `runSeq_preserves` and `runSeq_append` give
invariant preservation for any sequenced stream and checkpoint
composition — the checkpoint carries the expected counter, so
resuming cannot rewind it. Concrete instance on inventory,
stock 10, expecting 0: `sell 5` arriving early as sequence 1
is refused, the same sale as sequence 0 lands, a replay of 0
is refused, an in-sequence oversell is refused but consumes
1, sequence 2's restock lands, and sequence 4 over a gap is
refused — ending at expected 3, stock 7, checked by `decide`.
Honest scope: sequence numbers are caller-supplied and there
is no buffering — an early proposal is refused, not held, so
the sender must resubmit it in turn, and a missing number
blocks everything behind it; this proves the ordering rule
over those numbers, not honest assignment or liveness. Axiom
audit: standard axioms only (`propext` for the step/preserves/
out-of-order theorems; `Classical.choice`/`Quot.sound` where
`omega` is used; none for `runSeq_append`), no `sorryAx`,
zero `sorry`; full build 84 jobs.

## Version Gate (Phase 48)

Phases 45–47 stop stale-by-time, replayed and reordered work,
but none stops the lost update: two proposers both read state
version `v`, both compute against it, and both land — the
second overwriting a state its author never saw. Phase 48
puts a state version inside the gate (compare-and-swap): each
proposal carries its `baseVersion` and is considered only if
that is exactly the current version, otherwise
`stepVersioned_stale` makes it a total no-op, too old or from
the future alike. The version advances by exactly one when,
and only when, a proposal lands (`stepVersioned_accepts`,
`runVersioned_version_eq`: final version = start + accepted
count, a faithful count of state changes, not attempts);
unlike Phase 47's sequence counter, an unsafe fresh proposal
is refused without moving the version
(`stepVersioned_rejects_unsafe`), so other proposals based on
the same version stay honestly based.
`stepVersioned_no_lost_update` proves the headline: of two
proposals both based on `v`, once the first lands the second
is stale and inert. `runVersioned_all_outdated` proves an
all-older-bases stream changes nothing at any length, the
version never rewinds (`runVersioned_version_bounds`), a
fresh proposal is exactly the Phase 29 gate on state
(`stepVersioned_fresh_eq_stepGated`), and
`runVersioned_preserves` / `runVersioned_append` give
invariant preservation and checkpoint composition — the
checkpoint carries the version, so resuming cannot resurrect
stale bases. Concrete instance on inventory, stock 10 at
version 0: `sell 5` based on 0 lands, `restock 100` also
based on 0 is refused as stale, an oversell based on 1 is
refused without moving the version so `restock 2` based on 1
still lands, and a future-based (5) sale is refused — ending
at version 2, stock 7, checked by `decide`. Honest scope:
base versions are caller-supplied numbers — this proves the
CAS rule over those numbers, not that a proposer really read
that version, and a stale writer is refused, not queued, so
no fairness/liveness under contention is claimed. Axiom
audit: standard axioms only (`propext`; `Classical.choice` /
`Quot.sound` where `omega` is used; none for
`runVersioned_append`), no `sorryAx`, zero `sorry`; full
build 85 jobs.

## Capability Gate (Phase 49)

Phases 43–44 check who approved a proposal, but none checks
what the proposer is allowed to do at all: a proposer trusted
only to sell could still restock or ship, as long as the
result was invariant-safe. Phase 49 puts capabilities inside
the gate: the gate holds a set of granted capability numbers,
each proposal carries the capability it exercises, and
`stepCap_ungranted` proves work exercising an unheld
capability is a total no-op however safe. Grant and revoke
are events in the same stream, ordered against proposals
exactly as they arrive, and revocation bites immediately —
`stepCap_revoked_never_lands` proves the next proposal under
a just-revoked capability is inert, while
`stepCap_revoke_other_mem` proves revoking one capability
never disturbs another. Holding a capability cannot override
the invariant (`stepCap_rejects_unsafe`): permission and
safety are separate checks and both must pass. Granting is
idempotent (`stepCap_grant_idempotent`) and the granted set
never gains a duplicate (`runCap_nodup`), so a double grant
cannot survive a single revoke. A granted proposal is exactly
the Phase 29 gate on state (`stepCap_granted_eq_stepGated`),
a stream exercising only ungranted capabilities changes
nothing at any length (`runCap_all_ungranted`), and
`runCap_preserves` / `runCap_append` give invariant
preservation for any event stream and checkpoint composition
— the checkpoint carries the granted set, so resuming cannot
resurrect a revoked capability. Concrete instance on
inventory, stock 10, capability 1 = sell granted, 2 =
restock not: an ungranted restock is refused, a granted sale
lands, granting 2 lets a restock land, revoking 1 makes the
next sale inert, and a granted oversell is refused by the
invariant — ending granted [2], stock 7, checked by
`decide`; a double grant followed by one revoke leaves the
capability unheld. Honest scope: capabilities are
caller-supplied numbers in an in-model list — this proves the
grant/revoke/exercise rule over those numbers, not that a
proposer really holds the capability it names (no unforgeable
tokens or identity binding), and who may issue grant/revoke
events is the caller's authorisation problem, one level up.
Axiom audit: standard axioms only (`propext`,
`Classical.choice`, `Quot.sound`), no `sorryAx`, zero
`sorry`; full build 87 jobs.

## Rate-Limit Gate (Phase 50)

Phase 40 caps total spend but lets a proposer spend it all in
one burst; Phase 31 gives fair slots but not pacing. Phase 50
puts a token bucket inside the gate: before each proposal the
bucket refills by `refill`, capped at `capacity`
(`stepRate_tokens_le_capacity`), so idle time cannot bank an
unbounded burst. A proposal lands iff its cost fits the
refilled bucket and the result is invariant-safe
(`stepRate_accepts`, charged exactly its cost); over-rate work
is refused whole however safe (`stepRate_rejects_over_rate`,
no borrowing against future refills) and unsafe work is
refused however full the bucket (`stepRate_rejects_unsafe`) —
pacing cannot buy safety and safety cannot buy pacing.
With `refill = 0` and a bucket within capacity this is exactly
the Phase 40 budget gate, components swapped
(`stepRate_zero_refill_eq_budgeted`), so the bucket strictly
generalises the budget. Any stream preserves the invariant and
the capacity bound (`runRate_preserves`, `runRate_tokens_le`),
an all-over-rate stream with no refill changes nothing at any
length (`runRate_all_over_rate_no_refill`), and streams compose
over concatenation (`runRate_append` — the checkpoint carries
the token count, so resuming cannot mint a fresh burst).
Concrete instance on inventory, stock 10, capacity 5, refill 1,
selling costs 3 and restocking 2: two sales land, a third
outruns the bucket and is refused, a restock fits the refilled
bucket and lands, and an oversell is first refused as
over-rate, then — once tokens refill — by the invariant —
ending with 3 tokens, stock 6, checked by `decide`; a refill
of 100 still cannot bank past capacity 5. Honest scope: cost,
capacity and refill are caller-supplied numbers and refill is
per proposal step, a logical tick — this proves the bucket
arithmetic over those numbers, not honest cost measurement,
wall-clock tracking, or that the chosen rate is wise; rejected
work is refused, not queued, so no liveness is claimed. Axiom
audit: standard axioms only (`propext`; none for
`runRate_append`), no `sorryAx`, zero `sorry`; full build
89 jobs. (Phase 49 capability theorems were also added to
`checks/AxiomAudit.lean` in this phase; they audit clean.)

## Circuit-Breaker Gate (Phase 51)

Every earlier gate judges proposals without reacting to a
*pattern* of failure: a proposer submitting invariant-breaking
work forever is evaluated and rejected one proposal at a time,
and safe work interleaved with the failures still lands.
Phase 51 puts a circuit breaker inside the gate. While closed,
safe work lands and resets the consecutive-failure count
(`stepBreaker_accepts`), unsafe work is refused and increments
it (`stepBreaker_counts_failure`), and reaching `threshold`
trips the breaker open for `cooldownPeriod` steps
(`stepBreaker_trips`). While open every proposal is inert,
safe or not, and the cooldown counts down by exactly one per
step (`stepBreaker_open`); a stream no longer than the
remaining cooldown changes nothing at all — state, failure
count, and cooldown decremented by exactly the stream length
(`runBreaker_open_stream_inert`). The failure count is left at
the threshold while open, so after cooldown the next proposal
is a trial: success closes the breaker, one failure re-trips
it immediately (`stepBreaker_trial_failure_retrips`) —
recovery must be demonstrated, not assumed from elapsed
steps. With `cooldownPeriod = 0` the breaker never actually
opens and this is exactly the Phase 29 gate on state
(`runBreaker_zero_cooldown_eq_runGated`), so failure counting
alone never changes what safe work does. Any stream preserves
the invariant (`runBreaker_preserves`), the failure count
never exceeds the threshold (`runBreaker_failures_le`), and
streams compose over concatenation (`runBreaker_append` — the
checkpoint carries the breaker state, so resuming cannot
reset a tripped breaker). Concrete instance on inventory,
stock 10, threshold 2, cooldown 2: two oversells trip the
breaker, two safe sales are refused while open, the trial
sale lands and closes it, one oversell counts singly, a
final sale resets the count — ending closed, stock 4,
checked by `decide`; a failed trial re-trips. Honest scope:
"failure" means exactly "would break the invariant", the
only signal the frozen root of trust can see — slow or
semantically wrong but safe work is invisible to this
breaker; threshold/cooldown are caller-supplied and cooldown
counts proposals, not wall-clock time; work refused while
open is not queued, so no liveness is claimed, and the
breaker is shared, not per-proposer (that composition is
not claimed). Axiom audit: standard axioms only (`propext`
for the step/reduction theorems; `Classical.choice` /
`Quot.sound` where `omega` is used; none for
`runBreaker_append`), no `sorryAx`, zero `sorry`; full
build 91 jobs.

## Two-Phase Gate (Phase 52)

Every earlier gate decides a proposal in the step it arrives;
real workflows split plan from application — prepare, review,
then commit or abort — and that split opens three holes Phase 52
closes by proof. Preparing never changes the state
(`stepTwoPhase_prepare_state`: a plan is not an application), a
second prepare cannot hijack the pending slot
(`stepTwoPhase_prepare_first_wins`), and commit re-validates the
invariant on the state as it stands at commit time
(`stepTwoPhase_commit_accepts`,
`stepTwoPhase_commit_rejects_unsafe`) — being safe when prepared
earns nothing, so a stale plan cannot land on a state that has
since moved (the check-then-act hole; the theorems quantify over
whatever state the commit meets). Commit always clears the slot
(`stepTwoPhase_commit_clears`), so a double commit is inert and
a rejected proposal cannot be retried by committing again
(`stepTwoPhase_double_commit`); abort discards the pending
proposal untouched (`stepTwoPhase_abort`), and a stream with no
commit at all changes nothing however many prepares and aborts
it contains (`runTwoPhase_no_commit_inert`). The plain Phase 29
gate is the special case of preparing and immediately committing
every proposal (`runTwoPhase_prepare_commit_eq_runGated`), any
event stream preserves the invariant (`runTwoPhase_preserves`),
and streams compose over concatenation (`runTwoPhase_append` —
the checkpoint carries the pending slot, so resuming cannot drop
a prepared proposal or resurrect a committed one). Concrete
instance on inventory, stock 10: a prepared sale of 4 cannot be
hijacked by a second prepare of an oversell, the commit lands
the 4, a double commit is inert, an aborted oversell never
lands, a committed oversell is refused at re-validation and
cleared, and a final prepared sale of 6 lands — ending with an
empty slot, stock 0, checked by `decide`. Honest scope: one
pending slot, not concurrent transactions (a contending prepare
is safely ignored, not fairly queued); no durability or
crash-recovery claim — the slot is model state and only the
checkpoint composition is proved; who may send
prepare/commit/abort is the caller's authorisation problem
(Phases 43/44/49 compose, not proved here); a proposal never
committed never lands, so no liveness is claimed. Axiom audit:
standard axioms only (`propext`, plus `Classical.choice` for
`runTwoPhase_no_commit_inert`; none for the prepare/abort/
append theorems), no `sorryAx`, zero `sorry`; full build
93 jobs.

## Rollback Gate (Phase 53)

Earlier gates decide whether a proposal lands; none could take a
landed proposal back. Phase 53 keeps the history inside the gate:
an accepted proposal pushes the state it replaced onto a
past-stack (`stepHistory_accepts`), a rejected proposal changes
nothing at all, history included (`stepHistory_rejects` — so a
later undo steps over the rejection and undoes the last real
change, `stepHistory_undo_after_reject`; a rejection cannot shield
a landed change from undo), and undo pops the stack and restores
the popped state bit-for-bit (`stepHistory_undo_pop`), so undoing
right after an acceptance returns the exact pre-proposal history
(`stepHistory_undo_after_accept`) with no inverse operation ever
computed or trusted. Undo on an empty stack is inert
(`stepHistory_undo_empty`). Safety needs every stacked state to
satisfy the invariant (`HistoryValid`), since undo can make any
of them current; that validity is preserved by every event
(`stepHistory_valid`, `runHistory_valid`), so from a valid history
no interleaving of proposals and undos ever makes an unsafe state
current (`runHistory_current_safe`). Undoing stack-depth times
empties the stack (`runHistory_undo_all`), the stack grows by at
most one per event (`runHistory_past_length_le`), a propose-only
stream is exactly the plain Phase 29 gate on the current state
(`runHistory_propose_eq_runGated`), and streams compose over
concatenation (`runHistory_append` — a checkpoint must carry the
stack or resume silently loses undo depth). Concrete instance on
inventory, stock 10: sell 4 lands, an oversell is rejected with no
history entry, undo takes back the sale of 4 itself, sell 3 and
restock 5 land, two undos walk back, a third on the empty stack is
inert, a final sale of 10 lands — ending stock 0 with one history
entry, checked by `decide`; a second example shows there is no
redo. Honest scope: undo restores the modelled state only — side
effects outside the model (sent mail, spent money) are not
recalled; no redo, the abandoned branch is discarded; the stack
is unbounded in the model beyond the length theorem; who may send
undo is the caller's authorisation problem (Phases 43/44/49
compose, not proved here); undo restores a previous safe state,
not a proved-desirable one. Axiom audit: standard axioms only
(`propext`; `Classical.choice`/`Quot.sound` where `omega` is used;
none for the undo/append theorems), no `sorryAx`, zero `sorry`;
full build 95 jobs.

## Lease Gate (Phase 54)

The ensemble phases prove every interleaving of many proposers
stays safe, but two agents can each pass the invariant while
undoing each other's intent. Phase 54 puts a lease inside the
gate: the holder is a single `Option Nat`, so two holders at
once is unrepresentable rather than merely checked for.
Acquiring a held lease is a total no-op
(`stepLease_acquire_held`), a zero-duration acquire grants
nothing (`stepLease_acquire_zero`), and the holder may renew
(`stepLease_acquire_renew`). Only the holder's proposals are
considered — a non-holder's proposal is inert however safe
(`stepLease_nonholder`, for a whole stream
`runLease_nonholder_stream`), an expired lease admits nothing
(`stepLease_expired`), and holding the lease does not override
the invariant (`stepLease_rejects_unsafe` — the rejection
leaves state, holder and ttl unchanged, so one bad proposal
cannot drop or steal the lease). `tick` is the logical clock:
it decrements the remaining time and clears the holder at
expiry, so ticking the whole remaining time always frees the
lease (`runLease_ticks_expire`) and another agent can then
acquire it (`stepLease_expire_then_acquire`) — a crashed
holder blocks writers for at most its remaining ticks,
provided ticks keep arriving. A holder's proposal stream is
exactly the plain Phase 29 gate on state
(`runLease_holder_eq_runGated`), any event stream preserves
the invariant (`runLease_preserves`) and lease validity — a
held lease has time left (`runLease_valid`) — and streams
compose over concatenation (`runLease_append`, the checkpoint
carries holder and ttl). Concrete instance on inventory,
stock 10: agent 1 leases for 2 ticks, agent 2's sale is inert,
1's sale of 4 lands, 1's oversell is refused without dropping
the lease, two ticks expire it, agent 2 acquires and sells
the remaining 6 while 1's sale and release are inert, then 2
releases — ending stock 0, no holder, checked by `decide`; a
zero-duration acquire grants nothing and a contender cannot
displace a live holder. Honest scope: holder ids are
caller-supplied numbers (no unforgeable tokens or identity
binding), who may send acquire/release/tick is the caller's
authorisation problem, tick is a logical step not wall-clock
time — if nobody sends ticks the lease never expires in this
model — and no fairness is claimed: a holder that keeps
renewing can starve the others, by design. Axiom audit:
standard axioms only (`propext`; `Classical.choice` /
`Quot.sound` where `omega` is used; none for
`runLease_append`), no `sorryAx`, zero `sorry`; full build
97 jobs.

## Bounded Queue Gate (Phase 55)

Every earlier gate judges a proposal the moment it arrives, but
proposers produce work faster than it is consumed, so proposals
wait in a queue — where two new failure modes appear: unbounded
growth under a flooding proposer, and a later proposal overtaking
an earlier one it depended on. Phase 55 puts a bounded FIFO queue
inside the gate. `enqueue` appends to the back only while
`pending.length < cap`; at capacity it is a total no-op
(`stepQueueGate_enqueue_full`, for a whole flooding stream
`runQueueGate_enqueue_full_stream`), and a zero capacity admits
nothing. `process` removes exactly the head and puts it through
the plain Phase 29 gate (`stepQueueGate_process_cons`), so a safe
head lands verbatim and an unsafe head is dropped rather than
blocking the queue (`stepQueueGate_process_rejects`); processing
an empty queue is inert. The pending length after any stream is
at most `max cap initial` (`runQueueGate_length_le_max`), hence
at most `cap` from a within-capacity start — backpressure is a
theorem, not a hope about proposer behaviour. Draining the queue
is exactly the Phase 29 gated run over the pending list in FIFO
order (`runQueueGate_drain_eq_runGated`), and enqueueing a batch
that fits then draining is exactly the gated run over that batch
(`runQueueGate_enqueue_drain_eq_runGated`), so queueing honest
work costs it nothing and reorders nothing. Any event stream
preserves the invariant (`runQueueGate_preserves`) and streams
compose over concatenation (`runQueueGate_append` — the
checkpoint carries the pending list). Concrete instance on
inventory, stock 10, capacity 2: two sales queue, a restock
enqueue at capacity is refused, the head sale of 4 lands, the
oversell head is dropped, empty processing is inert, a final
queued sale of 6 lands — ending stock 0, queue empty, checked by
`decide`; a second example shows `sell 10` queued before
`restock 5` processes first, so nothing overtakes. Honest scope:
capacity counts proposals, not bytes or cost (Phase 40 prices
work; composing the two is not proved here); a refused enqueue is
dropped, not signalled — retry is the caller's protocol; no
liveness is claimed (if nobody sends `process`, nothing lands),
and there is no priority or per-proposer fairness in this phase.
Axiom audit: standard axioms only (`propext`; `Classical.choice` /
`Quot.sound` where `omega` is used; none for
`runQueueGate_append`), no `sorryAx`, zero `sorry`; full build
99 jobs.

## Fencing Gate (Phase 56)

Phase 54's lease has the classic hole: holder A pauses, its lease
expires, holder B takes over and writes — then A wakes up still
believing it holds the lease and writes on top of B's work. Expiry
cannot retract a belief. Phase 56 puts the standard fix, a fencing
token, inside the gate: the gate remembers the current epoch, a
takeover (`advance`) increments it by exactly one without touching
the state (`stepFenced_advance`), and only proposals carrying
exactly the current epoch are judged — by the plain Phase 29 gate
(`stepFenced_propose_current`), so safe current work lands verbatim
(`stepFenced_accepts`) and unsafe current work is still refused
(`stepFenced_rejects_unsafe`). Any other token, stale
(`stepFenced_stale`) or from the future (`stepFenced_future`), is a
total no-op however safe it would have been
(`stepFenced_wrong_token`); after one advance the previous holder's
entire remaining stream is inert
(`runFenced_advance_stale_stream`) — it does not matter that it
never learned it was replaced. The epoch grows by exactly the
number of advances and never rewinds (`runFenced_epoch_eq`,
`runFenced_epoch_le`), so no event sequence resurrects an old
token; never advancing and always carrying the current token is
exactly the Phase 29 gated run (`runFenced_current_eq_runGated`);
any stream preserves the invariant (`runFenced_preserves`) and
streams compose over concatenation (`runFenced_append` — the
checkpoint must carry the epoch). Concrete instance on inventory,
stock 10, epoch 1: current holder sells 4, takeover to epoch 2,
stale holder's sale of 6 and a guessed future token's restock are
inert, new holder's oversell is refused, its sale of 6 lands —
ending stock 0, epoch 2, checked by `decide`; two takeovers fence
out both earlier epochs. Honest scope: tokens are caller-supplied
numbers — this proves the gate's arithmetic over them, not that a
token was issued to the right holder or cannot be forged/guessed
(authorisation is Phases 43/44/49), and who may send `advance` is
the caller's problem; what is proved is that once it is sent, every
older token is dead forever with no cooperation from its holder.
Axiom audit: standard axioms only (`propext`; `Classical.choice` /
`Quot.sound` where `omega` is used; none for `stepFenced_advance`
and `runFenced_append`), no `sorryAx`, zero `sorry`; full build
101 jobs.

## Dependency Gate (Phase 57)

The ProofGate claim is about dependent changes, but earlier gates
judge each proposal against the invariant alone — a dependent
proposal arriving before its prerequisite can land on a state it
was never written for. Phase 57 puts the dependency check inside
the gate: every proposal carries an id and prerequisite ids, and
the gate remembers the ids it has *accepted* (`done`). A proposal
with a missing prerequisite is a total no-op and records nothing
(`stepDep_missing_dep`), so it can be retried verbatim once the
prerequisite lands; an already-accepted id is inert
(`stepDep_duplicate`) and a self-dependent proposal can never
land (`stepDep_self_dep`). Ready work is judged by exactly the
Phase 29 invariant check — safe ready work lands verbatim and
records its id (`stepDep_accepts`), unsafe ready work is refused
whole and records nothing (`stepDep_rejects_unsafe`), so a
rejected prerequisite does not unlock its dependents and the same
id may be retried fixed. An id enters `done` only when it was
fresh, every prerequisite was already done, and the result was
safe (`stepDep_added_only_if_ready`); `done` only grows
(`runDep_done_mono`), never duplicates (`runDep_done_nodup`), and
grows by at most the stream length (`runDep_done_length_le`). A
prerequisite no proposal in the stream carries can never become
done (`runDep_never_done_of_no_proposal`), so its dependents stay
inert for the whole stream. A stream whose prerequisites are all
already satisfied with fresh, pairwise-distinct ids is exactly
the Phase 29 gated run on state (`runDep_eq_runGated_of_ready`),
any stream preserves the invariant (`runDep_preserves`), and
streams compose over concatenation (`runDep_append` — the
checkpoint must carry `done`). Concrete instance on inventory,
stock 10: a sale of 12 depending on a restock arrives first and
is inert, the restock lands, the retried sale lands, duplicate
and self-dependent proposals are inert, an unsafe proposal
records nothing so its dependent stays inert, and its fixed
retry lands — ending stock 0, done [4, 2, 1], checked by
`decide`; a reverse-order dependency chain lands nothing until
resubmitted in order. Honest scope: ids and dependency lists are
caller-supplied — this proves a dependent lands only after its
*declared* prerequisites were accepted, not that the declared
dependencies are the true semantic ones, who ids were issued to,
or that a prerequisite will ever arrive (no liveness/fairness
claim; cycles simply never start, with no separate
cycle-detection theorem). Axiom audit: standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`), no `sorryAx`,
zero `sorry`; full build 103 jobs.

## Write-Ahead Log Gate (Phase 58)

Every earlier gate is a pure function of its current state: if the
process dies, the state dies with it, and with it every accepted
change. Phase 58 puts the classic fix, a write-ahead log, inside
the gate: the state carries a durable `base` and a durable `log`
of exactly the accepted proposals, in acceptance order, beside the
volatile `current`. A proposal is judged by exactly the Phase 29
invariant check; safe work lands and is appended to the log in the
same step (`stepWal_accepts`) — no landed-but-unlogged work, and
unsafe work is refused whole leaving no log entry
(`stepWal_rejects_unsafe`), so the log never claims work that did
not land. `crash` loses only the volatile state (`current`
reverts to `base`; `stepWal_crash`), proposals thrown at a crashed
gate are total no-ops (`stepWal_propose_crashed`,
`runWal_crashed_proposes`), and `recover` rebuilds `current` by
raw replay of the log from the base (`stepWal_recover`, the
Phase 33 certificate replay). Crash then recover restores a live
valid gate exactly (`crash_recover_restores`), however many
proposals were thrown at the crashed gate in between
(`crash_proposes_recover_restores`); recovery is idempotent
(`stepWal_recover_idempotent`) and a no-op on a live consistent
gate (`stepWal_recover_of_valid_up`). The log only grows by
appending (`runWal_log_prefix`), by at most one entry per event
(`runWal_log_length_le`), and the base never changes
(`runWal_base`). With no crash the gate is exactly the Phase 29
gated run and its log growth is exactly the Phase 33
accepted-trace certificate (`runWal_proposes_eq_runGated`), so
durability bookkeeping costs honest work nothing. Any event
stream preserves validity (`runWal_valid`) — current state always
safe, log always a step-by-step safe trace from the base, and
whenever the gate is up `current` is exactly the replay of the
log — hence the invariant (`runWal_preserves`), and streams
compose over concatenation (`runWal_append` — the checkpoint must
carry base, log and crashed flag). Concrete instance on
inventory, stock 10: restock 5 and sell 4 land and are logged,
crash loses the volatile stock but not the log, a sale at the
crashed gate is inert, recover replays to stock 11, sell 11
lands, an oversell is refused and unlogged, a second
crash/recover restores stock 0 — checked by `decide`; crash and
recover before any acceptance is the identity, and a double crash
still recovers. Honest scope: `base` and `log` are modelled as
durable — this proves the gate's bookkeeping given a log that
survives the crash, not that any real disk, fsync or replication
layer preserves it; the whole log replays from the base
(checkpoint compaction composing with recovery is not proved);
no liveness is claimed if nobody sends `recover`. Axiom audit:
standard axioms only (`propext`; `Quot.sound` where replay
appending is used; `Classical.choice` only in
`runWal_log_length_le` via `omega`; none for `walInit_valid`,
`stepWal_crash`, `stepWal_recover`, `stepWal_recover_idempotent`
and `runWal_append`), no `sorryAx`, zero `sorry`; full build
105 jobs.

## Compaction Gate (Phase 59)

Phase 58 recovery replays the whole log from the original base,
so the log and replay cost grow forever. Phase 59 adds
compaction as a fourth event on the same WAL state: `compact`
on a live gate folds the log into the base (new base = replay
of the old log), empties the log, and does not move `current`
(`stepCompact_compact_up`, `stepCompact_compact_current`,
`stepCompact_compact_log`); for a valid live gate the new base
is exactly `current` (`compact_base_eq_current_of_valid_up`) —
compaction checkpoints the state the gate already has.
Compacting while crashed is a total no-op
(`stepCompact_compact_crashed`), so a stale volatile state can
never be folded over the durable log; recovery must come first.
Compaction preserves validity (`stepCompact_valid`) and is
idempotent (`stepCompact_compact_idempotent`). Headline:
compact, crash, recover restores the compacted gate exactly
(`compact_crash_recover_restores`) and the same current state
crash/recover alone would have restored
(`compact_crash_recover_current`) — durability unchanged, only
the replay is shorter. Work after compaction reaches the same
current state as the same work without it
(`compact_proposes_current_eq`), and the post-compaction log is
exactly the Phase 33 accepted trace of the new stream
(`compact_proposes_log`) — old history in the base, new history
in the log, nothing double-counted. A stream that never
compacts is exactly the Phase 58 WAL run
(`runCompact_embedWal`); any stream preserves validity and the
invariant (`runCompact_valid`, `runCompact_preserves`), the log
never exceeds the event count (`runCompact_log_length_le`),
and streams compose over concatenation (`runCompact_append`).
Concrete instance on inventory, stock 10: restock 5 and sell 4
land, compact folds to base 11 with an empty log, crash/recover
restores 11 from the folded base alone, sell 11 lands, an
oversell is refused, compact again, crash/recover restores 0 —
checked by `decide`; compaction while crashed leaves the log
intact until recovery, and double compaction is single
compaction. Honest scope: `base`/`log` are modelled as durable
and `compact` is one atomic step — a real crash mid-compaction
(new base written, old log not yet truncated, or vice versa)
and the atomicity of that swap on disk are not modelled or
proved; no claim compaction is ever scheduled. Axiom audit:
standard axioms only (`propext`; `Quot.sound` where validity is
carried; `Classical.choice` only in
`runCompact_log_length_le` via `omega`; none for
`runCompact_append` and `runCompact_embedWal`), no `sorryAx`,
zero `sorry`; full build 107 jobs.

## Replication Gate (Phase 60)

Phases 58/59 made accepted work durable on one gate; the next
failure mode is the machine itself, so a second copy must follow
the primary's accepted log — applying entries later than the
primary accepted them. Phase 60 puts that log-shipping inside
the gate. The state carries `base`, `primary`, the accepted
`log`, `replica`, and `pending`, the suffix of the log the
replica has not applied yet. Validity says the log splits as
`applied ++ pending` and the replica is exactly the replay of
`applied`, so the replica is always a prefix of the primary's
history — it can lag, never lead or diverge
(`replica_eq_replay_prefix`). Proposals are judged by exactly
the Phase 29 invariant check on the primary: safe work lands
there and is appended to both log and pending in the same step
(`stepReplica_accepts`), unsafe work reaches neither copy
(`stepReplica_rejects_unsafe`), and the replica does not move
when a proposal lands — lag is explicit. `syncOne` applies
exactly the oldest pending entry in log order
(`stepReplica_syncOne_cons`) and is inert when caught up;
`syncAll` catches the replica up to the primary exactly and is
idempotent, and at most lag-many `syncOne`s reach the same
caught-up state (`runReplica_syncOne_replicate`). Lag
(`pending.length`) never exceeds the log length, grows by
exactly one per accepted proposal, shrinks by exactly one per
productive `syncOne`, and a caught-up replica is exactly the
primary (`replica_eq_primary_of_pending_nil`). A propose-only
stream is exactly the Phase 29 gated run on the primary, with
log and pending both growing by exactly the Phase 33 accepted
trace and the replica untouched
(`runReplica_proposes_eq_runGated`); any event stream preserves
validity and the invariant on both copies (`runReplica_valid`,
`runReplica_preserves`, `runReplica_replica_preserves`), and
streams compose over concatenation (`runReplica_append`).
Concrete instance on inventory, stock 10: restock 5 and sell 4
land on the primary (11) while the replica sits at 10 with
lag 2, one `syncOne` applies the restock (replica 15), an
oversell is refused and never queued, sell 11 lands (primary
0), `syncAll` catches the replica up to 0 and a further
`syncOne` is inert — checked by `decide`. Honest scope: one
primary, one replica, in-order lossless pending modelled as
shared state; no network loss/reordering/duplication (Phases
46/47 are the in-gate answers), no failover/promotion or
split-brain, and no bound on how long lag lasts — if nobody
syncs, the replica stays behind: safety, not liveness. Axiom
audit: standard axioms only (`propext`; `Quot.sound` where
validity is carried; none for `replicaInit_valid`,
`stepReplica_syncAll`, `replica_eq_replay_prefix` and
`runReplica_append`), no `sorryAx`, zero `sorry`; full build
109 jobs.

## Failover Gate (Phase 61)

Phase 60 proved a replica can lag but never lead, and named
failover as unmodelled. Phase 61 puts promotion inside the gate:
the state wraps the Phase 60 core with a `down` flag, a `leader`
identity bit and a monotonic `epoch`. Proposals at a down primary
are total no-ops (`stepFailover_propose_down`); on a live primary
they are exactly the Phase 60 step (`stepFailover_accepts`,
`stepFailover_rejects_unsafe`). `crashPrimary` only sets the flag
and is idempotent — the crash itself loses no accepted work.
`failover` swaps the copies' roles, flips the leader and bumps
the epoch by exactly one, but only from a down primary to a
caught-up replica (`stepFailover_failover_success`): a lagging
replica can never be promoted (`stepFailover_failover_lagging`),
so accepted work still in `pending` cannot be silently dropped,
and failover beside a live primary is inert
(`stepFailover_failover_up`) — no second leader next to a live
one. Headline no-loss: a successful failover on a valid state
keeps the primary state and the whole accepted log exactly
(`failover_no_loss`), since a caught-up replica already is the
primary. Any event stream preserves validity and the invariant on
both copies (`runFailover_valid`, `runFailover_preserves`,
`runFailover_replica_preserves`), the epoch never decreases
(`runFailover_epoch_mono`), streams compose
(`runFailover_append`), and a propose-only stream on a live
primary is exactly the Phase 29 gated run with the log growing by
the Phase 33 accepted trace (`runFailover_proposes_eq_runGated`).
Concrete instance on inventory, stock 10: restock lands, primary
crashes, lagging failover refused, proposal while down inert,
`syncAll`, promotion (epoch 1) with no loss, sell 11 on the new
leader, sync, crash, fail back (epoch 2), sell 4 to empty —
checked by `decide`. Honest scope: crash is a truthfully-known
flag and promotion one atomic step; failure detection /
partitioned-but-alive split-brain (the epoch is the fencing token
a real deployment would check, cf. Phase 56, but no peer checks it
here), forced promotion of a lagging replica (deliberately
impossible — availability sacrificed for no-loss), >2 copies /
quorum election, and any bound on downtime if nobody syncs and
fails over are not modelled or proved: safety, not liveness.
Axiom audit: standard axioms only (`propext`; `Quot.sound` where
validity is carried; `Classical.choice` only in
`runFailover_epoch_mono` via `omega`; none for `failoverInit_valid`,
`stepFailover_crash_idempotent` and `runFailover_append`), no
`sorryAx`, zero `sorry`; full build 111 jobs.

## Epoch Gate (Phase 62)

Phase 61's epoch was bookkeeping no proposal ever presented, so a
partitioned-but-alive old leader had nothing checking its writes.
Phase 62 makes every proposal carry the epoch its proposer
believes is current (`proposeAt e p`) and judges it only when
`e = st.epoch` exactly: stale stamps (old leader after a
promotion) and future stamps are total no-ops
(`stepEpoch_proposeAt_of_lt`, `stepEpoch_proposeAt_future`), the
invariant never even consulted. A current-epoch proposal is
exactly the Phase 61 step (`stepEpoch_proposeAt_current`) — safe
work lands and queues, unsafe work is refused whole, a down
primary accepts nothing even at the current epoch. Sync, crash
and failover delegate to Phase 61 unchanged. Headline fencing:
once a stamp is behind the gate's epoch it is behind forever —
after any further event stream the old stamp is still inert
(`stale_epoch_inert_forever`), and immediately after a successful
failover the pre-failover epoch is already fenced
(`old_leader_fenced_after_failover`). Any stream preserves
validity and the invariant on both copies
(`runEpoch_preserves`, `runEpoch_replica_preserves`), the epoch
never decreases (`runEpoch_epoch_mono`), streams compose
(`runEpoch_append`), and a current-epoch proposal stream is
exactly the Phase 29 gated run with the log growing by the
Phase 33 accepted trace
(`runEpoch_current_proposes_eq_runGated`) — fencing costs the
legitimate leader nothing. Concrete instance on inventory,
stock 10: epoch-0 restock lands, a future epoch-1 stamp is inert,
crash/sync/failover to epoch 1, the old leader's epoch-0 sale is
fenced while epoch-1 work lands, second failover to epoch 2
fences epoch-1 stamps too, epoch-2 sale empties the stock —
checked by `decide`. Honest scope: stamps are taken at face
value — a forged current-epoch stamp is indistinguishable here
(authentication is a deployment concern), failure detection is
still unmodelled (Phase 61's note stands), one primary/one
replica, no quorum election, no liveness bound: safety, not
liveness. Axiom audit: standard axioms only (`propext`;
`Quot.sound` where validity is carried; `Classical.choice` only
in `runEpoch_epoch_mono` / `stale_epoch_inert_forever` via
`omega`; none for `runEpoch_append`), no `sorryAx`, zero
`sorry`; full build 113 jobs.

## Snapshot Gate (Phase 63)

Phase 60 catch-up is entry-by-entry (`syncOne`) or all-at-once
(`syncAll`), and Phase 61 refuses to promote a lagging replica.
Phase 63 adds the third real catch-up path — installing a
snapshot checkpointed at a position in the accepted log — with
its classic failure modes fenced inside the gate. A claim
`installSnapshot e n` installs only when `e` is exactly the
current epoch, `n` is at or ahead of the replica's applied
position (`appliedLength`, log minus pending) and `n` is within
the accepted log: a stale-epoch snapshot
(`stepSnapshot_install_stale_epoch`), a rollback snapshot behind
the applied position (`stepSnapshot_install_rollback`) and an
overshooting snapshot claiming unaccepted history
(`stepSnapshot_install_future`) are all total no-ops. On install
the replica becomes exactly the gate's own replay of the first
`n` log entries and `pending` the exact remaining suffix
(`stepSnapshot_install_success`) — the installed state is derived
from the log, never taken from the proposer's say-so, and
primary, log, down flag, leader and epoch do not move. The
applied position never decreases under an install attempt and on
success is exactly `n` (`install_appliedLength`), with lag
exactly `log.length - n` (`install_lag`); installing at the
already-applied position is the identity
(`install_at_applied_eq_self`) and at the full log length is
exactly Phase 60 `syncAll` (`install_full_eq_syncAll`), so
snapshot install generalises catch-up rather than forking it.
Headline: a lagging replica installs a full snapshot, then crash
+ failover promotes it with primary state and whole log intact
and the epoch bumped by exactly one
(`snapshot_then_failover_no_loss`). Any stream preserves validity
and the invariant on both copies (`runSnapshot_preserves`,
`runSnapshot_replica_preserves`), the epoch never decreases,
streams compose (`runSnapshot_append`), and a stream with no
snapshot events is exactly the Phase 62 epoch run
(`runSnapshot_embedEpoch`). Concrete instance on inventory, stock
10: restock 5 and sell 4 land (primary 11, replica 10), snapshot
at position 1 installs the restock prefix (replica 15), rollback
/ future-epoch / overshoot claims are inert, full snapshot at
position 2 catches up to 11, crash + failover promotes with no
loss, epoch-1 sale empties the stock — checked by `decide`.
Honest scope: the snapshot is modelled as a verified position in
the log and the gate computes the installed state by replaying
that prefix; this proves the install bookkeeping (admissible
positions, no rollback, no overshoot, epoch fencing), not that
real snapshot bytes over a network match the position claimed for
them — byte-level hashing/signing is a deployment concern, as
with the Phase 62 stamp. One primary, one replica, no liveness
bound. Axiom audit: standard axioms only (`propext`;
`Quot.sound` where validity is carried; `Classical.choice` only
in `install_appliedLength` / `install_at_applied_eq_self` /
`runSnapshot_epoch_mono` via `omega`; none for
`runSnapshot_append` and `runSnapshot_embedEpoch`), no
`sorryAx`, zero `sorry`; full build 115 jobs.

## Truncation Gate (Phase 64)

Phases 60-63 grow the accepted log forever, so replay cost and
storage grow without bound. Phase 64 adds log truncation on top
of the Phase 63 snapshot core, with its classic failure fenced
inside the gate: a claim `truncate e n` drops the first `n` log
entries only when `e` is exactly the current epoch and
`n ≤ appliedLength` — every dropped entry is one the replica
has already applied. A stale-epoch claim
(`stepTruncate_stale_epoch`) and a claim reaching into the
pending suffix (`stepTruncate_beyond_applied`) are total
no-ops, so accepted work still owed to the replica can never
be truncated away. On truncation the base advances to the
gate's own replay of the dropped prefix and the log becomes
the exact remaining suffix (`stepTruncate_success`); primary,
replica, pending and epoch do not move
(`truncate_preserves_copies`), lag is unchanged
(`truncate_lag`), and log length and applied position each
drop by exactly `n` (`truncate_appliedLength`). Validity is
preserved (`stepTruncate_truncate_valid`): the new base is a
replay of a safe-trace prefix, the remaining log is a safe
trace from it to the same primary, and the replica is the
replay of the remaining applied prefix from the new base
(`replay_append` is the splitting lemma). Truncating zero
entries is the identity (`truncate_zero_eq_self`), and
truncating the whole applied prefix leaves `log = pending`
with the base exactly at the replica (`truncate_full_applied`)
— storage proportional to work still owed, not work done.
Headline: install a full snapshot, truncate the whole log,
then crash + failover still promotes with the primary intact,
empty log and pending, epoch bumped by exactly one
(`snapshot_truncate_failover_no_loss`). Any stream preserves
validity and the invariant on both copies
(`runTruncate_preserves`, `runTruncate_replica_preserves`),
the epoch never decreases, streams compose
(`runTruncate_append`), and a stream with no truncation events
is exactly the Phase 63 snapshot run
(`runTruncate_embedSnapshot`). Concrete instance on inventory,
stock 10: restock 5 and sell 4 land (primary 11, lag 2),
truncation before anything is applied is refused, snapshot at
position 1 applies the restock (replica 15), truncating 1
folds it into the base (log `[sell 4]`, lag still 1),
beyond-applied and future-epoch claims are inert, sync +
truncate empties the log with base = primary = 11, crash +
failover promotes (epoch 1), epoch-1 sale empties the stock —
checked by `decide`. Honest scope: this proves the truncation
bookkeeping (admissible prefixes, pending untouchable,
base/log/replica consistency), not on-disk deletion, a second
replica still needing the dropped prefix, or any policy for
when truncation should run. One primary, one replica, no
liveness bound. Axiom audit: standard axioms only (`propext`;
`Quot.sound` where validity/replay splitting is carried;
`Classical.choice` only via `omega` in the length/validity
lemmas; none for `runTruncate_append` and
`runTruncate_embedSnapshot`), no `sorryAx`, zero `sorry`; full
build 117 jobs.

## Session Gate (Phase 65)

Phases 60-64 replicate, fail over, snapshot and truncate, but
nothing served a read: a client that just wrote could read a
replica state from before its own write. Phase 65 adds session
reads on top of the Phase 64 core. The state tracks `dropped`
(entries truncation folded into the base), so the replica's
absolute applied position `absApplied = dropped + appliedLength`
survives truncation — truncating moves entries between the two
summands and leaves the absolute position exactly unchanged
(`absApplied_truncate_eq`), and no event moves it backwards
(`absApplied_mono`, via applied-position monotonicity lemmas for
the Phase 60/61/62/63 steps). A read `read e token` is served
the replica state only at the current epoch, without going
backwards for the session, and only once the replica has
applied the token position (`read_success`); stale-epoch,
backwards and not-yet-applied reads are refused with only the
refused counter moving (`read_stale_epoch`, `read_backwards`,
`read_beyond_applied`, `read_refused_preserves`), so a stale
read is never silently served. Validity additionally requires
`sessionToken ≤ absApplied` and that served reads satisfied the
invariant, preserved by every event (`stepSession_valid`,
`read_served_safe`). Headlines: a token servable before a full
truncation is still servable after it, returning the same
replica state (`read_after_truncate`) — bounded storage does
not break read-your-writes — and after `syncAll` any token
within the absolute log serves the primary's state
(`read_after_syncAll`). Any stream preserves validity and the
invariant on both copies, session token and absolute applied
position never decrease, streams compose (`runSession_append`),
and a read-free stream is exactly the Phase 64 core run
(`runSession_embedTruncate_core`). Concrete instance on
inventory, stock 10: token-1 read refused before sync, served
15 after sync, still served 15 after truncating the whole log
(`dropped` 1, relative applied back to 0), token-2 refused
until the sale syncs then served 11, backwards and
future-epoch reads refused — served 3, refused 4, checked by
`decide`. Honest scope: one session, one replica, tokens are
caller-supplied numbers; the serving rule is proved, not token
honesty, linearisability against concurrent writers, or any
wait bound for a refused read. A served read may be ahead of
the token (at-least-token, not exactly-token). Axiom audit:
standard axioms only (`propext`; `Classical.choice`/`Quot.sound`
where `omega` is used; none for `runSession_append` and
`runSession_embedTruncate_core`), no `sorryAx`, zero `sorry`;
full build 119 jobs.

## Watch Gate (Phase 66)

Phase 65 reads poll: a read ahead of the replica's applied
position is refused and retried. Phase 66 adds the dual — a
watch registered once at an absolute-position token, fired
exactly once when the replica's absolute applied position
reaches it. After every event the pending watch is checked:
reached watches fire immediately (cleared, counted, recorded),
so registering at an already-applied position fires on
registration (`register_ready_fires`) instead of waiting for
an event that might not come, and registering ahead stays
pending (`register_pending`). Registering replaces any
pending watch, which then never fires. Validity carries both
safety facts — a pending watch is strictly ahead of the
applied position (`watch_pending_not_reached`) and a fired
watch's token was genuinely reached (`watch_fired_reached`,
never early) — preserved by every event (`stepWatch_valid`)
via Phase 65's `absApplied_mono`. Exactly-once: a step
increments `fired` by at most one (`stepWatch_fired_le`), no
pending watch means no firing (`stepWatch_no_watch_no_fire`),
and a fired watch is cleared so later syncs cannot re-fire
it. Headlines: truncation cannot lose a pending watch — the
absolute position does not move, so it stays pending at the
same token (`watch_survives_truncate`) — and a watch at any
token within the absolute log fires on `syncAll`
(`watch_fires_after_syncAll`). Any stream preserves validity
and the invariant on both copies, `fired` grows by at most
one per event, streams compose (`runWatch_append`), and pure
session work with no watch is exactly the Phase 65 run
(`runWatch_embedSession`). Concrete instance on inventory,
stock 10: watch at 1 pending until `syncOne` fires it
(replica 15), watch at 2 survives truncating the restock
into the base and fires on `syncAll` (replica 11),
registering at already-applied 1 fires immediately — fired
3, lastFired 1, then a token-2 read serves 11 — checked by
`decide`. Honest scope: one watch, one session, one replica,
caller-supplied tokens; the firing rule is proved, not
network delivery, not telling a replaced watch's client, and
no bound on when a sync fires a pending watch: safety, not
liveness. Axiom audit: standard axioms only (`propext`;
`Classical.choice`/`Quot.sound` where `omega` is used; none
for `watch_pending_not_reached`, `watch_fired_reached` and
`runWatch_append`), no `sorryAx`, zero `sorry`; full build
121 jobs.

## Multi-Watch Gate (Phase 67)

Phase 66 allows one pending watch; registering a second
replaces the first, which then never fires. Phase 67 keeps
a list of pending watch tokens over the Phase 65 session
state. `register` appends — never replaces — and duplicate
tokens are distinct watches, so two clients watching the
same position both fire; `cancel` erases exactly one pending
occurrence and fires nothing (`stepMultiWatch_cancel`,
`cancel_of_not_mem`). After every session event and every
registration the pending list is partitioned: reached
watches move to the `fired` list in registration order,
watches still ahead stay pending in order, and registering
at an already-applied position fires on registration
(`multiRegister_ready_fires`, `multiRegister_pending`).
Exactly-once is an accounting identity: the firing check
conserves `pending.length + fired.length`
(`fireReady_length`, via `watch_partition_length`), a
session event conserves it too
(`stepMultiWatch_session_length`), registration increases
it by exactly one (`stepMultiWatch_register_length`),
cancelling a pending token decreases it by exactly one
(`cancel_of_mem_length`), and no event grows the total by
more than one (`stepMultiWatch_length_le`,
`runMultiWatch_length_le`) — no watch is lost, duplicated,
or invented. Validity carries the Phase 66 facts for every
watch: each pending token is strictly ahead of the applied
position (`multiWatch_pending_not_reached`) and each fired
token was genuinely reached (`multiWatch_fired_reached`,
never early), preserved by every event
(`stepMultiWatch_valid`). Headlines: truncation cannot lose
any pending watch — the absolute position does not move, so
both lists survive a truncation untouched
(`multiWatch_survives_truncate`) — and `syncAll` fires every
watch within the absolute log in registration order
(`multiWatch_fires_after_syncAll`). Any stream preserves
validity and the invariant on both copies, streams compose
(`runMultiWatch_append`), and pure session work with no
watches is exactly the Phase 65 session run
(`runMultiWatch_embedSession`). Concrete instance on
inventory, stock 10: watches 1, 2, 2 registered, one 2
cancelled (pending `[1, 2]`), restock lands and `syncOne`
fires only watch 1 (replica 15), sale lands, truncation
folds the restock into the base and watch 2 survives,
registering at already-applied 1 fires immediately,
`syncAll` fires watch 2 (replica 11), token-2 read serves
11 — pending `[]`, fired `[1, 1, 2]`, checked by `decide`.
Honest scope: one session, one replica, caller-supplied
tokens; the firing and accounting rules are proved, not
network delivery, not telling a cancelled watch's client,
and no bound on when a sync fires a pending watch: safety,
not liveness. Axiom audit: standard axioms only (`propext`;
`Classical.choice`/`Quot.sound` where `omega`/filter lemmas
are used; none for `multiWatch_pending_not_reached`,
`multiWatch_fired_reached` and `runMultiWatch_append`), no
`sorryAx`, zero `sorry`; full build 123 jobs.

## Merkle Gate (Phase 68)

Earlier phases commit to state by replaying logs; a client
who does not hold the log still needs to check one entry
against a published commitment, and the gate needs to accept
an update to one entry without trusting the proposer. A
binary tree of `Nat` leaves hashes to a structural `MHash`
root (`treeHash`); a Merkle path is the sibling hashes from
the leaf upward, each tagged with its side, and `foldPath`
rebuilds a candidate root from a claimed leaf and path for
`verifyProof` to check against the committed root.
Completeness: the path `genPath` extracts for a real leaf
always verifies (`genPath_verifies`), with one step per
direction (`genPath_length`). Tamper-evidence: folding a
fixed path is injective in the starting hash
(`foldPath_injective`), so at most one leaf value verifies
against a given root along a given path (`tamper_leaf`) and
at most one sibling hash can occupy any path position
(`tamper_sibling`); the root determines the whole tree
(`treeHash_injective`), so any change anywhere changes the
root (`treeHash_ne_of_ne`). The gate event
`update old new path` lands only if `old` verifies against
the current root — a bad proof is inert, root and counter
unchanged (`stepMerkle_bad_proof_inert`) — and a landed
update's new root verifies `new` on the same path
(`stepMerkle_new_verifies`) while no longer verifying `old`
when the value changed (`stepMerkle_old_evicted`); updating
to the same value keeps the root
(`stepMerkle_same_value_root`). The proof update is exactly
leaf replacement in the tree: replacing at the same
directions gives a tree whose root is the gate's new root
(`replaceAt_root`), at the same depth (`replaceAt_depth`),
with the same path now proving the new leaf
(`genPath_replaceAt`). Streams compose (`runMerkle_append`)
and accepted updates are counted exactly, at most one per
event (`runMerkle_updates_le`). Concrete instance: leaves
10, 20, 30, 40 — the path for 30 verifies, leaf 31 and a
tampered sibling fail, a proof-gated update 30 → 99 makes 99
verify and 30 fail with counter 1, and a bad proof leaves
the state untouched, all checked by `decide`. Honest scope:
`MHash` is a structural hash (shape plus leaf values), not a
fixed-size cryptographic digest; what is proved is the
Merkle bookkeeping, and collision resistance of a real hash
plus compression to a digest remain TCB items — with a real
hash the tamper theorems would hold only up to collisions.
Zero `sorry`; axiom audit in `checks/AxiomAudit.lean`.

## Batch Merkle Gate (Phase 69)

Phase 68 accepts one proof-carrying update at a time, so a
two-entry change can land its first update and fail its
second, leaving the committed root half-updated. Phase 69 is
the atomic version: `applyMerkleBatch` walks a batch of
Phase 68 update events, checking each proof against the root
the previous updates in the batch produced (sibling hashes
must be refreshed as the root evolves), and returns `some`
final state only if every proof verifies. `stepMerkleBatch`
lands a fully verifying batch whole and leaves the state —
root and counter — exactly as before when any proof is bad
(`stepMerkleBatch_rollback`), however much of the prefix
verified: no partial application. A landed batch is exactly
the sequential Phase 68 run
(`applyMerkleBatch_some_eq_runMerkle`), and conversely a
sequential run that accepted every event is exactly a landed
batch (`applyMerkleBatch_of_runMerkle_full`), so atomicity
only removes the half-updated outcome. Accounting is exact:
a landed batch grows the counter by exactly its length
(`applyMerkleBatch_some_updates`), any batch by at most its
length (`stepMerkleBatch_updates_le`), a failing prefix
poisons any concatenation (`applyMerkleBatch_append_of_none`),
streams of batches compose (`runMerkleBatches_append`), and
singleton batches are exactly the Phase 68 stream
(`runMerkleBatches_singletons_eq_runMerkle`). Concrete
instance on the Phase 68 demo tree (leaves 10, 20, 30, 40):
the batch 30 → 99 then 10 → 11 with refreshed sibling hashes
lands whole, both new leaves verify on refreshed paths,
counter 2; the same batch with a stale second path rolls
back entirely while the sequential run half-lands (counter
1, root changed) — all checked by `decide`. Honest scope:
the gate does not repair stale paths, `MHash` is still the
structural hash of Phase 68 (collision resistance remains a
TCB item), and atomicity covers this gate's state transition,
not durability or concurrent writers. Zero `sorry`; axiom
audit in `checks/AxiomAudit.lean`.

## Sparse Merkle Gate (Phase 70)

Phases 68–69 commit to a fixed list of entries: every leaf
holds a value, so a client can prove what an entry is but
never that an entry does not exist. Phase 70 is the sparse
version. A key is a direction list; its leaf holds `enc v`
with `enc none = 0` (absent) and `enc (some v) = v + 1`, so
absence is a concrete leaf value a Merkle path can prove.
`getAt` distinguishes a non-leaf key (outer `none`), an
absent key (`some none`), and a present key
(`some (some v)`), each characterised exactly
(`getAt_absent_iff`, `getAt_present_iff`). Absence proofs
are sound and exclusive: a genuine absence path verifies
leaf `0` (`absence_proof_sound`), no value verifies along
it (`absence_no_value_verifies`), and leaf `0` verifying
along a genuine path means the key really is absent
(`absence_of_verify`). `setAt` touches exactly one key: the
set key reads back the new value (`getAt_setAt_self`),
every other key keeps its old reading
(`getAt_setAt_other`, via `genPath_replaceAt_ne` — another
key's path may change as sibling hashes change, its value
cannot), depth is preserved, and overwriting is just
replacing (`replaceAt_overwrite`). The empty tree of any
depth has every key of that depth absent
(`getAt_emptyTree`). The gate reuses Phase 68 wholesale: a
`set old new path` event is the Phase 68 update of the
encodings, so insert-into-absence and delete-to-absence are
proof-gated exactly like updates — bad proofs are inert, a
landed insert evicts the absence proof
(`stepSparse_insert_evicts_absence`), a landed delete
evicts the value proof and installs a verifiable absence
(`stepSparse_delete_evicts_value`), sparse streams are
exactly Phase 68 streams of the encoded events
(`runSparse_eq_runMerkle`), and the counter grows by at
most one per event. Concrete instance: depth-2 empty tree,
key `[true, false]` absent with verifying absence path,
proof-gated insert of 7 lands, neighbour stays absent,
proof-gated delete returns the root to the empty root, a
forged insert claiming the key already holds 9 is inert —
all checked by `decide`. Honest scope: keys are raw
direction lists of fixed depth (no key hashing, no
compression of empty subtrees — a depth-`d` tree really has
2^d leaves here), and `MHash` is still the structural hash
of Phase 68, so collision resistance remains a TCB item.
Zero `sorry`; axiom audit in `checks/AxiomAudit.lean`.

## Append-Only History Gate (Phase 71)

Phases 68–70 commit to a current set of entries; Phase 71
commits to a history. Entries (newest-first) fold into an
`MHash` chain (`logRoot`): genesis is `.leaf 0` and appending
`x` over root `h` gives `.node h (.leaf x)`, so the old root
is literally the left child of the new root. The root
determines the whole history (`logRoot_injective`) and its
length is the root's depth (`hashDepth_logRoot`), so a
rewrite, reorder, or truncation never shares a root with the
original, and appending always changes the root
(`logRoot_cons_ne`). A consistency proof is the list of newer
entries: `extendRoot old extra` rebuilds the candidate new
root and `verifyConsistency` checks it — a genuine extension
verifies (`consistency_complete`), and if `extra` verifies
from the root of `ys` to the root of `zs` then
`zs = extra ++ ys` exactly (`consistency_sound`): the old
history is intact underneath, entry for entry, in order.
Every entry sits in the root in extension shape
(`entry_in_root`). The gate event `append claimedPrev x`
lands only if `claimedPrev` is exactly the current root — a
stale or forked claim is inert (`stepLog_stale_inert`),
so whichever of two competing appends lands first moves the
root and the other's claim stops matching; two different
appends from one root diverge (`append_fork_diverges`), a
landed append's `[x]` consistency proof verifies
(`stepLog_extends`) and its root always differs from the
old (`stepLog_root_ne`). Streams compose
(`runLog_append`), size grows by at most one per event
(`runLog_size_le`), and the honest stream — each append
claiming the root the previous one produced — lands whole:
running `xs` over history `ys` ends at exactly
`logRoot (xs.reverse ++ ys)` with size grown by `xs.length`
(`runLog_honest`), so two honest streams from genesis
reaching the same root are the same stream
(`honest_stream_unique`). Concrete instance: appends 10, 20,
30 chain over genesis, consistency from the `[10]` root with
newer entries `[30, 20]` verifies while a rewritten `99` in
place of `20` fails it and roots differently, a stale-root
append after 20 landed is inert, and the honest stream lands
with size 3 — all checked by `decide`. Honest scope: `MHash`
is still the structural hash of Phase 68 (collision
resistance remains a TCB item), entries are `Nat`s, and the
consistency proof is the full list of newer entries — no
logarithmic-size proof is claimed. Zero `sorry`; axiom audit
in `checks/AxiomAudit.lean`.

## Inclusion Gate (Phase 72)

Phase 71 commits to a history and checks that a new root
extends an old one; Phase 72 answers the other
transparency-log question — is entry `x` actually in the
history this root commits to? An inclusion proof is the
root of the history older than `x` plus the entries newer
than `x` (newest-first); `verifyInclusion` rebuilds the
node committing `x` over the older root, extends it by the
newer entries, and checks it against the committed root.
Completeness: every entry of a history has a verifying
proof (`inclusion_complete`, from the Phase 71
`entry_in_root` split). Soundness: a proof verifying
against the root of a real history `zs`, with older root
the root of a real history `ys`, pins the decomposition
exactly — `zs = newer ++ x :: ys` (`inclusion_sound`), so
`x` really is in `zs` (`inclusion_mem`) at the claimed
position, and the newer list is shorter than the history
(`inclusion_newer_length_lt`). Tamper-evidence: extending
a root is injective in the base (`extendRoot_injective`),
so for a fixed root and newer list at most one entry value
verifies (`inclusion_entry_unique`) and at most one older
root verifies (`inclusion_olderRoot_unique`). Proofs
survive appends: prepending the newly appended entries to
the newer list proves the same entry in the extended root
(`inclusion_extend`, via `extendRoot_append`), with the
same exact decomposition underneath
(`inclusion_extend_sound`) — an old proof is extended, not
re-derived. The gate wraps the Phase 71 log with a
verified-claims counter: a claim whose proof does not
verify is a total no-op (`stepInclusion_bad_claim_inert`),
a good claim increments by exactly one and never touches
the log (`stepInclusion_good_claim`,
`stepInclusion_claim_log`), appends are exactly Phase 71
appends on the log component (`stepInclusion_append_log`),
streams compose (`runInclusion_append`), the counter grows
by at most one per event (`runInclusion_verified_le`), and
a claim the gate accepted against a real history really
was in that history (`claim_accepted_mem`). Concrete
instance: history `[30, 20, 10]` — 20 is proved by older
root `logRoot [10]` and newer `[30]`, 21 with the same
proof and 20 with a tampered newer list both fail, the
gate counts the good claim and ignores the bad one, and
after appending 40 the extended proof (newer `[40, 30]`)
verifies while the old proof no longer does — all checked
by `decide`. Honest scope: `MHash` is still the structural
hash of Phase 68 (collision resistance remains a TCB
item), entries are `Nat`s, the proof carries the full list
of newer entries so no logarithmic-size proof is claimed
(the Phase 71 chain root does not support one), and
soundness is relative to the proof's older root being the
root of a real older history. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean`.

## Equivocation Gate (Phase 73)

Phases 71–72 check consistency and inclusion against a root
already trusted; Phase 73 is the long-lived witness's rule
for accepting a *new* checkpoint from a log that might be
split-viewing its clients. A checkpoint (`TreeHead`) is a
size plus a root, and the witness holds one accepted
checkpoint plus an alarm counter. An observed checkpoint of
the same size with a different root is equivocation: the
alarm increments by exactly one and the accepted checkpoint
does not move (`stepWitness_equivocation`), however often
the fork is replayed (`runWitness_fork_replay`). A larger
checkpoint is accepted only with a consistency proof of
exactly the size difference that verifies
(`stepWitness_extends`); re-observing the accepted
checkpoint is idempotent (`stepWitness_same`), and a
rollback (`stepWitness_rollback_inert`) or an unproved jump
(`stepWitness_bad_proof_inert`) is a total no-op — size
alone never moves the witness. The fork mathematics: equal-
length different histories have different roots
(`fork_root_ne`), no consistency proof extends one fork to
the other in either direction
(`no_consistency_between_forks`), and a verifying proof
between real histories has length forced to the size
difference (`consistency_length_forced`), so the length
check refuses nothing honest — a genuine extension with its
genuine proof is always accepted (`witness_accepts_honest`)
and a real fork always alarms (`witness_alarms_on_fork`).
Over any stream the accepted size never decreases
(`runWitness_size_mono`), alarms grow by at most one per
event (`runWitness_alarms_le`), and streams compose
(`runWitness_append`). Concrete instance: witness at
`[20, 10]` accepts the honest extension to `[30, 20, 10]`
with proof `[30]`, alarms on the same-size fork `[99, 10]`
without adopting it, and ignores both a rollback to `[10]`
and an unproved jump with a wrong proof — all checked by
`decide`. Honest scope: this detects equivocation at a
witness when both checkpoints reach it; gossip delivery,
checkpoint signatures, and witnesses comparing notes are
transport/TCB items, as is collision resistance of a real
digest replacing the structural `MHash`. Zero `sorry`;
axiom audit in `checks/AxiomAudit.lean`.

## Cosign Gate (Phase 74)

Phase 73 is one witness's acceptance rule; a client that
trusts a single witness inherits that witness's split view.
Phase 74 is the multi-witness version: a new checkpoint is
accepted only when both the Phase 73 condition holds (a
consistency proof of exactly the size difference verifies)
and a quorum certificate accompanies it — at least
`threshold` distinct signers, every one on the fixed roster
(`certOk`). A repeated signer invalidates the certificate
rather than counting twice
(`stepCosign_dup_signer_inert`), an off-roster signer
invalidates it (`stepCosign_off_roster_inert`), and a short
certificate never moves the gate
(`stepCosign_short_cert_inert`): the proof alone is not
enough, and symmetrically a quorum alone is not enough
either (`stepCosign_quorum_bad_proof_inert`). Acceptance
really implies a valid quorum was presented
(`stepCosign_accepted_quorum`), equivocation alarms and is
never adopted even with a full quorum attached
(`stepCosign_equivocation`), rollbacks are inert, the roster
and threshold never change
(`runCosign_roster_threshold`), accepted size never
decreases, alarms grow by at most one per event, streams
compose, and a genuine extension with its genuine proof and
a valid certificate is always accepted
(`cosign_accepts_honest`). Concrete instance: roster
`[1, 2, 3]`, threshold 2, history `[20, 10]` — cosigners
`[1, 3]` land the extension to `[30, 20, 10]`, while `[1]`,
`[1, 1]`, and `[1, 9]` are inert, the fork `[99, 10]`
alarms with all three cosigning, and a quorum with a wrong
proof is inert, all checked by `decide`. Honest scope: a
signer is a roster id attached to the event; signature
verification and binding of that id to this checkpoint are
TCB items, as are gossip delivery and collision resistance
of a real digest. No quorum-intersection property is
claimed — choosing the threshold so two quorums must
overlap is a deployment decision. Zero `sorry`; axiom audit
in `checks/AxiomAudit.lean`.

## Quorum Intersection (Phase 75)

Phase 74 left quorum intersection explicitly unclaimed; Phase
75 proves it, quantitatively. The counting core
(`nodup_subset_length_le`) is that a duplicate-free list
contained in another list is no longer than it. Splitting one
certificate into signers the other also has (`commonSigners`)
and signers it does not, the second part plus the whole other
certificate is duplicate-free inside the roster, giving the
sharp bound `certs_common_length`: roster size plus common
signers is at least the two certificate sizes added. Hence a
strict-majority threshold (`roster.length < 2 * k`) makes any
two valid certificates share a signer
(`certs_intersect_of_majority`), the textbook `k = n / 2 + 1`
always qualifies (`majority_threshold_intersects`), and under
the classic Byzantine condition `bad.length + roster.length <
2 * k` some common signer is outside the compromised list
(`certs_honest_common`). At gate level, two checkpoints
accepted by `stepCosign` from the same roster at a majority
threshold share a cosigner (`accepted_cosigns_intersect`) —
split-view acceptance by disjoint quorums is impossible, so a
fork accepted somewhere and an honest extension accepted
elsewhere must share a signer who attested to both. The bound
is sharp: at exactly half (roster `[1, 2, 3, 4]`, `k = 2`)
certificates `[1, 2]` and `[3, 4]` are both valid and
disjoint, while at roster `[1, 2, 3]`, `k = 2`, `[1, 3]` and
`[2, 3]` share exactly signer 3 with the bound tight — both
checked by `decide`. Honest scope: this is the counting
theorem; it does not prove the common signer behaved honestly,
that signatures bind ids to checkpoints, or that gossip
delivers both checkpoints to one client (Phase 74 TCB items).
Zero `sorry`; axiom audit in `checks/AxiomAudit.lean`.

## Byzantine Threshold (Phase 76)

Phase 75 proved safety (two certificates share an honest
signer when `f + n < 2k`) but a threshold chosen only for
safety can price the honest witnesses out of ever forming a
certificate. Phase 76 proves the availability half: the
honest signers are the roster minus the compromised list
(`honestSigners`), at most `f` roster members are removed
(`honestSigners_length_ge`), and whenever `k + f ≤ n` the
first `k` honest signers form a valid certificate with no
compromised signer (`honest_cert_exists`). The two threshold
conditions — safety `n + f < 2k` and availability
`k + f ≤ n` — are jointly satisfiable exactly when
`3f < n` (`threshold_feasible_iff`), the classic
`n ≥ 3f + 1` Byzantine bound derived from the Phase 74
certificate definition. Under that condition one threshold
delivers both at once (`byzantine_safety_and_availability`:
honest-only certificate exists, and any two valid
certificates share an honest signer); at `n = 3, f = 1` no
threshold does both, checked concretely. Honest scope: this
is the counting/feasibility theorem for the cosign gate,
assuming at most the listed witnesses are compromised and
honest witnesses actually sign — signature binding, gossip,
detecting `bad`, rounds/views and asynchronous liveness are
not claimed. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean`.

## Accountability Gate (Phase 77)

Phases 73–76 detect equivocation and size the quorum so two
certificates must overlap in an honest signer. Phase 77 turns
that overlap into evidence: a submitted pair of signed
checkpoints that conflict (same size, different root) and
both carry a valid Phase 74 quorum certificate
(`evidenceOk`) is accepted, and the gate records exactly the
witnesses who signed both (`doubleSigners`) and alarms once.
A non-conflicting pair or an invalid certificate is a total
no-op (`stepAccountability_of_not_evidence`,
`stepAccountability_not_conflicting`) — an accusation that
does not check out names nobody, and every newly named
culprit really signed both sides
(`stepAccountability_culprits_sound`). The count is the
point: under the Phase 75 safety condition
`bad.length + roster.length < 2 * k`, the double-signers
strictly outnumber the compromised witnesses
(`doubleSigners_length_gt_bad`), so at least
`bad.length + 1` culprits are identifiable from the two
certificates alone and at least one is outside `bad`
(`exists_honest_double_signer`,
`accountability_names_culprits`). Contrapositively, if no
honest witness ever signs both sides of a conflict, two
valid conflicting certificates cannot both exist
(`no_conflicting_certs_of_no_honest_double`) — accountable
safety: either conflicting checkpoints never both get
certified, or the certificates themselves name more
culprits than the Byzantine bound allows. Recorded culprits
are never removed (`runAccountability_culprits_mono`),
alarms grow by at most one per submitted pair, roster and
threshold never change, and streams compose. Concrete
instance: roster `[1, 2, 3, 4]`, threshold 3, fork histories
`[20, 10]` and `[99, 10]` certified by `[1, 2, 3]` and
`[1, 2, 4]` — evidence verifies and names exactly `[1, 2]`,
two culprits against a one-witness Byzantine bound, checked
by `decide`. Honest scope: a signer is a roster id attached
to a checkpoint; signature binding, gossip delivery of both
certificates to one gate, punishment of named culprits, and
collision resistance of a real digest remain TCB/deployment
items. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean`.

## Gossip Gate (Phase 78)

Phase 77 left one deployment gap in its TCB: both
conflicting certificates must reach one gate before anybody
is named. Phase 78 is the merge rule for accountability
states that different peers built from different evidence:
culprit lists union (`unionCulprits` — left list, then the
right list's entries not already present), alarm counters
take the maximum, roster and threshold come from the left
state. Membership in the merged culprit list is exactly
membership in one of the sources (`mem_merge_culprits`), so
no named culprit is lost (`merge_culprits_left`,
`merge_culprits_right`) and the merge fabricates nobody
(`merge_culprits_sound`). Merging a state with itself is
the identity exactly (`merge_self`), merge is commutative
and associative on culprit sets (`merge_comm_culprits`,
`merge_assoc_culprits`), and two states of the same
deployment merged in either order converge on roster,
threshold, alarm count, and culprit set
(`gossip_converges`; list order may differ, who is named
may not). Gossip stabilises — re-merging either source
after a merge names nobody new (`merge_absorbs_right`,
`merge_absorbs_left`) — merged culprits survive all later
evidence processing (`merge_then_run_mono`), alarms never
decrease and never exceed the larger source counter
(`merge_alarms_bounds`), and duplicate-free culprit lists
stay duplicate-free (`merge_culprits_nodup`). Concrete
instance: peers naming `[1, 2]` and `[2, 4]` merge to
exactly `[1, 2, 4]` with the larger alarm count, and
re-merging a peer changes nothing, checked by `decide`.
Honest scope: this proves the merge rule for states already
produced by the Phase 77 gate; that gossip is delivered,
that a peer's state was honestly produced by verified
evidence rather than invented, and that peers share a
roster/threshold remain transport/deployment TCB items, as
are signature binding and collision resistance of a real
digest. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean`.

## Quarantine Gate (Phase 79)

Phases 77–78 name double-signers from verified evidence
and merge those names across peers, but left punishment
as a deployment item. Phase 79 is the smallest enforceable
consequence inside the certificate rule: a quarantined
certificate is a Phase 74 quorum certificate with no named
culprit among its signers (`quarantinedCertOk_iff`). A
culprit can never cosign again
(`culprit_cannot_cosign`), even on an otherwise valid
certificate, and with nobody named the rule is exactly
Phase 74 (`quarantined_nil_culprits`). Safety is inherited
— two quarantined certificates still share an honest
signer under the Phase 75 condition
(`quarantined_certs_honest_common`) — and availability
survives while the threshold plus the culprit count fits
the roster (`quarantined_cert_exists`); conversely any
quarantined certificate forces the threshold inside the
active pool, roster minus culprits
(`quarantined_k_le_active`). Quarantine only tightens as
evidence accumulates (`quarantined_mono_culprits`), after
gossip it is exactly quarantine against each peer's list
(`quarantined_merge_iff`), and accepted evidence
immediately bars its double-signers from quarantined
certificates (`doubleSigners_quarantined_after_evidence`).
Concrete instance: roster `[1, 2, 3, 4]`, threshold 2,
culprits `[1, 2]` — active pool exactly `[3, 4]`, they
form a quarantined certificate, `[1, 3]` is refused
despite meeting the threshold, and `[3]` is still too
few, all checked by `decide`. Honest scope: this refuses
culprit ids on certificates checked by this rule;
signature binding, every client actually applying the
rule, roster removal or further punishment, and collision
resistance of a real digest remain TCB/deployment items,
and if too many witnesses are named no quarantined
certificate exists — lowering the threshold or replacing
witnesses is a deployment decision. Zero `sorry`; axiom
audit in `checks/AxiomAudit.lean`.

## Unified Witness Gate (Phase 80)

Phases 74, 77 and 79 were three rules over three states:
the cosign gate moves an accepted head only on a proved
extension with a quorum certificate, the accountability
gate names double-signers from verified conflicting
certificates, and the quarantine predicate refuses
certificates containing a named culprit. Left separate, a
deployment could run the cosign gate with a stale or empty
culprit list and the quarantine refusal would never fire.
Phase 80 removes that wiring gap: one state carries the
roster, threshold, accepted head, culprit list and alarm
counter, and one event stream mixes `observe` (checkpoint
with consistency proof and cosigners) and `submit`
(conflicting-certificate evidence). Observation is the
Phase 74 rule with the certificate strengthened to Phase
79 — a fork alarms and is never adopted, a larger
checkpoint lands only with a verifying proof of exactly
the size difference and a quarantined certificate
(`stepUnified_observe_extends`), so acceptance implies no
culprit cosigned (`stepUnified_accepted_no_culprit`), and a
culprit-cosigned observation away from a fork is a total
no-op (`stepUnified_culprit_observe_inert`). Evidence is
the Phase 77 rule unchanged, judged by the plain quorum
rule because the double-signing may predate the naming:
verified evidence appends exactly its double-signers and
alarms once, unverified evidence names nobody. The
end-to-end consequence is proved, not assumed: after
evidence is accepted, an extension cosigned by one of its
double-signers leaves the whole state unchanged
(`evidence_then_culprit_cannot_move`), while a genuine
extension with its genuine proof and a quarantined
certificate is still always accepted
(`unified_accepts_honest`). The unified gate really is the
earlier gates: projecting an observation step with a
quarantined certificate onto the cosign fields gives
exactly the Phase 74 step
(`stepUnified_observe_toCosign_of_quarantined`), and
projecting an evidence step onto the accountability fields
gives exactly the Phase 77 step
(`stepUnified_submit_toAccountability`). Roster and
threshold never change, accepted size never decreases,
culprits are never removed, alarms grow by at most one per
event, and streams compose. Concrete instance: roster
`[1, 2, 3, 4]`, threshold 2, history `[20, 10]` — fork
evidence names `[1, 2]`, then the extension to
`[30, 20, 10]` lands cosigned by active witnesses `[3, 4]`
and is a total no-op cosigned by culprit 1 with witness 3,
checked by `decide`. Honest scope: this is the combined
rule for events that reach this gate; signature binding,
gossip delivery, merging culprit lists across peers
(Phase 78, over the accountability projection), and
collision resistance of a real digest remain
TCB/deployment items, and if quarantine leaves fewer
active witnesses than the threshold no extension can land
until witnesses are replaced or the threshold lowered —
that bound is Phase 79's, not solved here. Zero `sorry`;
axiom audit in `checks/AxiomAudit.lean`.

## Unified Gossip Gate (Phase 81)

Phase 80 unified acceptance, evidence and quarantine in
one state machine but left merging across peers as a
deployment item: Phase 78 merged culprit lists over the
accountability projection, with no rule for how a peer's
head and alarms combine. Phase 81 is that rule for the
unified state. The ordering is the point: `mergeUnified`
first forms the merged base — left roster and threshold,
left head, Phase 78 culprit union, larger alarm counter
— and only then offers the peer's head as an ordinary
Phase 80 observation with its claimed consistency proof
and cosigners, so the peer's own culprit knowledge is
already in force before its head is judged. Culprit
membership in the merge is exactly membership in one
source (`mem_mergeUnified_culprits`), the culprit
projection is exactly the Phase 78 merge
(`mergeUnified_accountability_culprits`), merge is
commutative and absorbing on culprit sets, and merged
culprits survive all later events. The head is never
invented and never rolls back (`mergeUnified_head_cases`,
`mergeUnified_size_ge`): a same-size fork alarms once
over the larger counter and is never adopted
(`mergeUnified_fork`), a larger peer head is adopted only
with a verifying proof of exactly the size difference
and a certificate quarantined against the *merged*
culprit list (`mergeUnified_adopts`), a certificate
containing a witness named by either peer is a total
no-op away from a fork (`mergeUnified_culprit_cert_inert`),
and any adopted head was cosigned by nobody either peer
named (`mergeUnified_adopted_no_culprit`). Alarms never
drop below either source and exceed the larger counter
by at most the fork alarm; alarm counts agree under
swapping peers (`mergeUnified_comm_alarms`), and merging
a state with itself is the identity exactly
(`mergeUnified_self`). Concrete instance: left peer at
history `[20, 10]` naming culprit 1, right peer at the
extension `[30, 20, 10]` naming culprit 2 — gossip
cosigned by active `[3, 4]` adopts the extension with
culprits `[1, 2]`, cosigned by culprit 1 it merges
culprits but keeps the old head, and a fork head merges
culprits, keeps the old head and alarms once over the
larger counter, checked by `decide`. Honest scope: this
is the merge rule for two states of the same deployment
(left roster/threshold authoritative); gossip delivery,
signature binding and collision resistance of a real
digest remain TCB/deployment items, and head convergence
is conditional on a verifying proof plus a
merged-quarantine certificate actually being presented —
without them culprits and alarms still merge and the
head stays. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean`.

## Recovery Gate (Phase 82)

Phases 79–81 leave one liveness bound open on purpose:
once named culprits leave fewer active witnesses than the
threshold, no quarantined certificate exists and no proved
extension can land. Phase 82 is the narrow rotation rule
for that state. A recovery proposal (replacement roster,
replacement threshold, approvers) lands only when the
approvers are exactly the nonempty active set — unanimity,
not an old quorum, because recovery is needed precisely
when the active set may be below the old threshold, and
every remaining active witness keeps a veto
(`recoveryOk_iff`, `recovery_active_approves`). A named
culprit can never approve (`culprit_cannot_approve_recovery`),
one missing active approval makes the proposal inert
(`stepRecovery_missing_active_inert`), and with no active
witness left recovery is deliberately impossible
(`recovery_impossible_of_no_active`) — that resurrection
needs external governance, not a rule here. The replacement
roster must be duplicate-free and contain no named culprit
(`recovery_new_roster_no_culprit`), and the replacement
threshold must be a feasible strict majority of it
(`recovery_majority_threshold`,
`recovery_threshold_le_roster`), so rotation cannot launder
a culprit back in or weaken the quorum rule to a minority.
An accepted recovery changes only roster and threshold;
every proposal, accepted or not, preserves the accepted
head, culprit list and alarm counter verbatim
(`stepRecovery_of_ok`, `stepRecovery_preserves`), and an
invalid proposal is a total no-op (`stepRecovery_of_not_ok`).
Recovery restores the missing object: a quarantined
certificate exists under the new deployment against the
preserved culprit list
(`recovery_restores_quarantined_cert`), and a genuine proved
extension can land again (`recovery_then_honest_extension`).
Streams compose and still cannot touch head, culprits or
alarms (`runRecovery_append`, `runRecovery_preserves`).
Concrete instance: roster `[1, 2, 3, 4]`, threshold 3,
culprits `[1, 2]` — active `[3, 4]` is below threshold and
acceptance is stalled; unanimous approval `[4, 3]` rotates
to `[3, 4, 5, 6]` at threshold 3, while a missing approval,
a culprit approver, a culprit back on the roster, and a
minority threshold are each inert, checked by `decide`.
Honest scope: approver/roster ids are modelled ids —
signature binding of approvals to this exact proposal,
Sybil resistance of new roster ids, and collision
resistance of a real digest remain TCB/deployment items.
Unanimity protects recovery only while at least one active
witness is honest and withholds approval from a bad
replacement; if every active witness is compromised this
rule cannot tell. Certificate existence after recovery is
not liveness — the new witnesses still have to sign. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean`.

## Unified Recovery Gate (Phase 83)

Phase 80 put checkpoint acceptance, evidence and
quarantine in one state machine so the cosign gate could
not run with a stale culprit list; Phase 82 then added
roster recovery as a separate step over the same state,
reopening that wiring seam — recovery could be applied to
a copy while acceptance continued under the old roster.
Phase 83 removes the seam: one event type,
`FullWitnessEvent`, wraps a Phase 80 witness event
(observe / submit) or a Phase 82 recovery proposal, and
`stepFullWitness` dispatches to exactly the earlier steps
(`stepFullWitness_witness`, `stepFullWitness_recover`).
It is not a lookalike: a stream with no recovery is
bit-for-bit the Phase 80 run (`runFullWitness_witness_map`)
and a recovery-only stream is bit-for-bit the Phase 82
run (`runFullWitness_recover_map`). For any interleaving,
the accepted head never rolls back
(`runFullWitness_size_mono`), culprits are never un-named
(`runFullWitness_culprits_mono`), and alarms grow by at
most one per event (`runFullWitness_alarms_le`). Roster
and threshold change only through an accepted recovery —
witness events never touch them
(`stepFullWitness_witness_roster_threshold`), a rejected
recovery is inert, an accepted one installs exactly the
proposed roster and threshold — and a feasible
strict-majority threshold stays strict-majority under
every interleaving (`runFullWitness_majority_preserved`),
so no ordering of evidence and recovery can weaken the
quorum rule to a minority. End to end in one stream: the
stalled deployment of Phase 82 (roster `[1, 2, 3, 4]`,
threshold 3, culprits `[1, 2]`) recovers on unanimous
active approval and the proved extension to
`[30, 20, 10]` lands in the next event, culprits and
alarms preserved (`runFullWitness_recovery_then_extension`,
concrete instance by `decide`); the same extension before
recovery is inert, a culprit-approved recovery is inert
(`stepFullWitness_culprit_recover_inert`), and a culprit
cosigning after recovery still cannot move the gate
(`runFullWitness_recovery_culprit_observe_inert`).
Honest scope: dispatch/interleaving rule for events that
reach this gate; signature binding, gossip delivery,
Sybil resistance of new roster ids and collision
resistance of a real digest remain TCB/deployment items,
unanimity still needs one active witness to withhold
approval from a bad replacement, an empty active set
still cannot recover here, and certificate existence
after recovery is not liveness. Zero `sorry`; axiom audit
in `checks/AxiomAudit.lean`.

## Gossip Recovery Gate (Phase 84)

Phase 81 merged two unified states and Phase 83 unified
observe/submit/recover into one stream, but gossip still
sat outside that stream: a deployment could merge a
peer's culprits into a copy, recover against a stale
culprit list, or keep accepting under a roster the merged
culprit knowledge had already stalled. Phase 84 closes
that seam: `FullGossipEvent` wraps a Phase 83 event or a
gossip merge (peer state, claimed consistency proof,
cosigners), and `stepFullGossip` dispatches to exactly
`stepFullWitness` or exactly `mergeUnified`. A stream
with no gossip is bit-for-bit the Phase 83 run
(`runFullGossip_full_map`), and mixed streams compose.
For any interleaving the accepted head never rolls back
(`runFullGossip_size_mono`), culprits are never un-named
(`runFullGossip_culprits_mono`), and a culprit learned
from a peer survives every later event, recovery included
(`runFullGossip_peer_culprit_survives`). Roster and
threshold change only through an accepted recovery:
gossip events keep them
(`stepFullGossip_gossip_roster_threshold`), so merging a
peer still on an old roster cannot revert a recovered
deployment and gossip cannot renegotiate the quorum rule;
a feasible strict-majority threshold stays strict-majority
(`runFullGossip_majority_preserved`). Cross-effects are
proved: after gossip names a culprit, that culprit
approving a recovery is inert
(`runFullGossip_peer_culprit_recover_inert`) and cosigning
an extension is inert
(`runFullGossip_peer_culprit_observe_inert`), while gossip
after an accepted recovery adopts a larger peer head under
the recovered roster, judged against the merged quarantine
(`runFullGossip_recovery_then_gossip_adopts`). A gossip
step's alarms never drop below either peer and exceed the
larger counter by at most the fork alarm — gossip can
import a peer's larger counter, so no per-event +1 bound
over the local counter is claimed for mixed streams.
Concrete instance: stalled roster `[1, 2, 3, 4]`,
threshold 3, culprits `[1, 2]` recovers to `[3, 4, 5, 6]`,
then gossip naming culprit 5 adopts the extension
`[30, 20, 10]` cosigned by `[3, 4, 6]` with culprits
`[1, 2, 5]`; cosigned by 5 it keeps the old head, and
gossip first naming 3 makes the `[3, 4]`-approved recovery
inert, checked by `decide`. Honest scope: dispatch rule
for events that reach this gate; gossip delivery,
signature binding, Sybil resistance of new roster ids and
collision resistance of a real digest remain
TCB/deployment items, merge keeps the left
roster/threshold authoritative so peers recovered to
different rosters do not converge rosters here, and
certificate existence is not liveness. Zero `sorry`;
axiom audit in `checks/AxiomAudit.lean`.

## Roster Epoch Gate (Phase 85)

Phase 84 left roster convergence open: merge keeps the
left roster authoritative, so a peer that missed a
recovery keeps judging certificates under the stalled
roster forever, and peers that recovered to different
rosters never converge. Adopting a peer roster on a
claimed higher epoch would fix convergence by trusting
exactly the claim an attacker controls. Phase 85 instead
makes roster-carrying gossip present the recovery
proposal itself — replacement roster, threshold and
approvers — and re-judges it here by the Phase 82 rule
against the *merged* culprit list, at exactly the next
epoch (`rosterAdoptOk_iff`). Culprits and alarms merge
first, then the peer head is offered under the surviving
roster. A stale target epoch, a skipped epoch, a replay
of an adopted recovery, approval by a culprit named by
either peer, a culprit on the replacement roster, and a
minority threshold are each inert for roster, threshold
and epoch (`mergeRosterEpoch_stale_roster_inert`,
`mergeRosterEpoch_skip_roster_inert`,
`mergeRosterEpoch_replay_inert`,
`mergeRosterEpoch_culprit_approver_inert`,
`mergeRosterEpoch_culprit_roster_inert`,
`mergeRosterEpoch_minority_roster_inert`); a non-adopted
merge is exactly the Phase 81 merge
(`mergeRosterEpoch_of_not_adopted`). A lagging peer
presented the proposal the peer recovered under converges
onto the peer's roster, threshold and epoch exactly
(`mergeRosterEpoch_converges`), and can adopt the peer
head in the same step under the new roster
(`mergeRosterEpoch_adopts_head`). Local recovery follows
the same discipline — accepted recovery increments the
epoch by exactly one, rejected recovery is the identity
— and one event stream mixes witness events, recoveries
and roster-carrying gossip, so there is no side channel:
a step that leaves the epoch unchanged leaves roster and
threshold unchanged
(`stepRosterEpoch_no_silent_roster_change`), the epoch
rises by at most one per event
(`runRosterEpoch_epoch_le`), head size and culprits are
monotone, and a feasible strict-majority threshold stays
strict-majority under any interleaving
(`runRosterEpoch_majority_preserved`). Concrete instance:
stalled `[1, 2, 3, 4]` at epoch 0 adopts `[3, 4, 5, 6]`,
the extension head and epoch 1 from a recovered peer in
one gossip step; replay changes nothing; the same
proposal from a peer that named approver 3 merges the
culprit but keeps the old roster, checked by `decide`.
Honest scope: approver/roster ids are modelled ids —
signature binding of approvals to this exact proposal,
Sybil resistance of new roster ids, gossip delivery and
collision resistance of a real digest remain
TCB/deployment items. Two peers that both recover to
different rosters at the same next epoch still do not
converge here (neither target is next for the other;
culprits, alarms and heads still merge) — that fork needs
a further agreement round this phase does not claim, and
certificate existence is not liveness. Zero `sorry`;
axiom audit in `checks/AxiomAudit.lean`.

## Roster Fork Gate (Phase 86)

Phase 85 left one seam open by design: two peers that both
recover, to *different* rosters, at the same next epoch do
not converge — neither target epoch is next for the other.
Taking the peer's roster on claim would converge by
trusting exactly what an attacker controls, and
first-seen-wins never converges because each peer saw its
own recovery first. Phase 86 instead remembers the
pre-rotation roster and the adopted proposal, and resolves
a same-epoch fork by re-judgement plus a canonical order:
the fork is genuine only when both peers share epoch and
previous roster, each adopted proposal really installs its
peer's current roster/threshold, and *both* proposals
still pass the Phase 82 rule against the previous roster
with the merged culprit list (`forkConditions_iff`). The
winner is the smaller proposal under a fixed lexicographic
order on `(newRoster, newThreshold)` (`lexLt_trichotomy`,
`keyLt_not_both` — the winner is unique), computed
identically on both peers; the loser switches
roster/threshold/adopted at the same epoch, the winner
keeps, and both raise the alarm so the fork stays visible.
Headline: `mergeFork_converges` — when both peers judge
the fork genuine, merging in either direction ends at the
same roster, threshold, epoch and adopted proposal. A
culprit named by either peer approving or sitting on the
peer proposal, a minority threshold, and an epoch mismatch
are each inert (`mergeFork_culprit_approver_inert`,
`mergeFork_culprit_roster_inert`, `mergeFork_minority_inert`,
`mergeFork_epoch_mismatch_inert`); a non-fork is exactly the
Phase 81 merge. Local recovery and Phase 85 next-epoch
adoption record previous roster + adopted proposal in the
same event stream, fork steps never move the epoch, and
head size, culprits and strict-majority are preserved
under any interleaving (`runRosterFork_epoch_bounds`,
`runRosterFork_mono`, `runRosterFork_majority_preserved`).
Concrete instance: peers rotated from `[1, 2, 3, 4]` to
`[3, 4, 5, 6]` and `[3, 4, 5, 7]` at epoch 1 both end on
`[3, 4, 5, 6]`, alarm raised; a culprit-approved competing
proposal changes nothing, checked by `decide`. Honest
scope: approver/roster ids are modelled ids — signature
binding, Sybil resistance of new roster ids, gossip
delivery and real-digest collision resistance remain
TCB/deployment items. Convergence is proved for a pair
that both judge the fork genuine; a peer that never
receives the fork gossip keeps its roster, three-way forks
converge pairwise rather than in one proved round, and
certificate existence is not liveness. Zero `sorry`; axiom
audit in `checks/AxiomAudit.lean`.

## Multi-Fork Gate (Phase 87)

Phase 86 resolved a same-epoch roster fork between two
peers and left three-way forks converging only pairwise.
Phase 87 proves the three-way statement. The core fact
Phase 86 never needed is transitivity of the canonical
order (`lexLt_trans`, `keyLt_trans`): without it a cycle
`p < q < r < p` would make the winner depend on which
pair merged first. With it, the pairwise winner a
genuine Phase 86 merge installs (`winner2`,
`mergeFork_installs_winner2`) is commutative
(`winner2_comm`) and associative (`winner2_assoc`) on
canonically distinct proposals, so the three-way winner
(`winner3`) is one of the three proposals
(`winner3_mem`) and no proposal is canonically below it
(`not_keyLt_winner3`). Headline:
`mergeFork3_order_independent` — three peers with
canonically distinct adopted proposals, each sequential
merge judged a genuine fork at the moment it happens
(culprits learned along the way already merged into the
re-judgement), end at the same roster, threshold, epoch,
previous roster and adopted proposal — the three-way
canonical minimum — whether peer B or peer C is merged
first, with culprits the union of all three peers'.
Concrete instance: peers rotated from `[1, 2, 3, 4]` to
`[3, 4, 5, 8]`, `[3, 4, 5, 7]`, `[3, 4, 5, 6]` at epoch 1
both merge orders end on `[3, 4, 5, 6]`, checked by
`decide`. Honest scope: modelled ids as in Phases
82/85/86 — signature binding, Sybil resistance of new
roster ids, gossip delivery and real-digest collision
resistance remain TCB/deployment items; a merge that
stops being genuine because gossip named a new culprit
is inert by Phase 86 (the safe outcome, not
convergence), a peer that never receives the gossip
keeps its roster, and more than three peers are covered
only insofar as they reduce to such genuine sequential
merges. Certificate existence is not liveness. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean`.

## Fork-List Gate (Phase 88)

Phase 87 proved three-way fork convergence and left
more than three peers covered only insofar as they
reduce to genuine sequential merges. Phase 88 removes
the number three at the proposal level: `winnerList`
folds the pairwise winner (`winner2`, exactly what a
genuine Phase 86 `mergeFork` installs) over any list of
competing recovery proposals. The winner is always one
of the proposals (`winnerList_mem` — the gate invents
no roster) and no proposal in the list is canonically
below it (`not_keyLt_winnerList`), so it is the
canonical minimum of the whole list at any length
(`exists_canonical_min`); the key step is
`not_keyLt_winner2_of_not_keyLt_right` — anything that
does not beat the right candidate cannot beat the
pairwise winner either. Headline:
`winnerList_perm_keyEq` — permuting the list, i.e. any
gossip arrival order for any number of peers, cannot
change the winning roster or threshold, with no
distinctness hypothesis needed (a roster/threshold tie
may return either tied proposal, but installs the same
roster/threshold). Under pairwise canonical
distinctness the winner proposal itself is
order-independent (`winnerList_perm_eq_of_distinct`),
and on three distinct proposals the list winner is
exactly Phase 87's `winner3` (`winnerList_three`).
Concrete instance: four peers rotated from
`[1, 2, 3, 4]` to `[3, 4, 5, 9]`, `[3, 4, 5, 7]`,
`[3, 4, 5, 8]`, `[3, 4, 5, 6]`, threshold 3 — two
different arrival orders both end on `[3, 4, 5, 6]`,
checked by `decide`. Honest scope: this is the
proposal-level winner over a list that reaches the
gate; it does not by itself prove a deployment of more
than three peers stays genuine at every sequential
state merge — a merge that stops being genuine because
gossip named a new culprit is inert by Phase 86, the
safe outcome, not convergence. Modelled ids as in
Phases 82/85/86/87 — signature binding, Sybil
resistance of new roster ids, gossip delivery and
real-digest collision resistance remain
TCB/deployment items. Certificate existence is not
liveness. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean`.

## Fork-Install Gate (Phase 89)

Phase 88 proved any list of competing proposals has
one canonical winner, but at proposal level only:
nothing installed that winner into a state, and
nothing re-judged the proposals first. Phase 89 is
batch resolution at state level. `resolveForkList`
filters the batch to proposals passing the Phase 82
recovery rule against the shared previous roster with
the local culprit list (`validForkProposals`), then
installs the Phase 88 canonical winner of the
survivors — roster, threshold and adopted proposal
become the winner's, alarm +1, epoch/previous
roster/head/culprits kept verbatim
(`resolveForkList_preserves`). An invalid proposal can
neither win nor veto the batch
(`resolveForkList_invalid_never_installed` — a
culprit-approved proposal with the canonically
smallest roster still loses to every valid one), an
all-invalid batch is a total no-op
(`resolveForkList_all_invalid`), the winner is
canonically minimal among the valid proposals
(`resolveForkList_minimal`) with a feasible
strict-majority threshold
(`resolveForkList_majority`). Headline:
`resolveForkList_perm` — any arrival order installs
the same roster and threshold, no distinctness
hypothesis needed. Concrete instance: previous roster
`[1, 2, 3, 4]`, culprits `[1, 2]`; the smallest
proposal `[3, 4, 5, 6]` is culprit-approved and
filtered out, valid `[3, 4, 5, 7]` installs over
`[3, 4, 5, 8]` in either order, checked by `decide`.
Honest scope: the batch is judged against the local
culprit list and previous roster — merging peer
culprits first (Phase 81 ordering) and delivering the
batch to every peer remain deployment steps, and a
peer that never receives it keeps its roster.
Re-running the same batch keeps the roster but raises
the alarm again; alarm idempotence is not claimed.
Modelled ids as in Phases 82/85/86/87/88 — signature
binding, Sybil resistance, gossip delivery and
real-digest collision resistance remain
TCB/deployment items. Certificate existence is not
liveness. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean`.

## Gossip Fork-Install Gate (Phase 90)

Phase 89 resolved a batch against the *local* culprit
list and left a seam open: peers holding different
culprit lists can judge the same batch differently — a
proposal valid for X may be approved by someone Y has
already named, so X installs it while Y refuses it.
Phase 90 merges culprits first (Phase 81 ordering, as
Phase 86 did pairwise): `gossipResolveForkList` unions
the two culprit lists, then runs Phase 89. The key
lemma is `recoveryOk_eq_of_culprits_mem_eq` — the
recovery rule sees culprits only as a set, so the union
computed in opposite orders still filters the batch to
exactly the same valid sub-batch
(`validForkProposals_gossip_eq`). Headline:
`gossipResolve_converges_of_winner` — with a shared
previous roster and epoch, both peers install the same
roster, threshold, adopted proposal and epoch, culprit
lists naming the same people; a proposal approved by
or seating a culprit named by either peer never
installs (`gossipResolve_peer_named_approver_never_installed`,
`gossipResolve_peer_named_seated_never_installed`),
nobody named is lost (`mem_gossipResolve_culprits`),
arrival order cannot change the outcome
(`gossipResolve_perm`), and self-gossip is exactly
Phase 89 (`gossipResolve_self`). Concrete instance:
X named culprit 1, Y named culprit 2; the smallest
proposal `[3, 4, 5, 6]` (approvers `[2, 3, 4]`) is
valid for X alone and X alone installs it, but after
the merge both peers install `[3, 4, 5, 7]`, checked
by `decide`. Honest scope: with no proposal valid
under the merged culprits each peer keeps its own
roster and adopts only the culprit union
(`gossipResolve_no_winner`) — agreement is not
invented where no valid recovery exists; heads and
alarms stay local; validity is not monotone in culprit
growth (the active set shrinks, so a proposal can
become valid under the union — both peers then judge
it the same way, which is what is proved). Modelled
ids as in Phases 82/85/86/87/88/89 — signature
binding, Sybil resistance, gossip delivery and
real-digest collision resistance remain TCB/deployment
items. Certificate existence is not liveness. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean`.

## Multi-Peer Gossip Fork-Install Gate (Phase 91)

Phase 90 merged exactly one peer's culprit list before
resolving a batch; a real deployment gossips with many
peers, in whatever order their messages arrive, and
each peer may have heard from a different subset.
Phase 91 generalises: `gossipResolveAll x css ps`
merges the local culprit list with every list in `css`
(`mergeAllCulprits`, a fold of the Phase 78 union;
`mem_mergeAllCulprits` — named exactly when some source
list names them), then runs the Phase 89 batch
resolution. Headline:
`gossipResolveAll_converges_of_winner` — two peers
with a shared previous roster and epoch whose merged
culprit lists name the same people install exactly the
same roster, threshold, adopted proposal and epoch;
in particular hearing from the same set of lists in
any order converges (`gossipResolveAll_perm_css`).
A proposal approved by or seating anyone named in any
merged list can never install
(`gossipResolveAll_named_approver_never_installed`,
`gossipResolveAll_named_seated_never_installed`),
nobody named by anyone is lost
(`mem_gossipResolveAll_culprits`), batch arrival order
still cannot change the outcome
(`gossipResolveAll_perm`), the installed threshold is
a feasible strict majority (`gossipResolveAll_majority`),
hearing from nobody is exactly Phase 89
(`gossipResolveAll_nil`) and from one peer exactly
Phase 90 (`gossipResolveAll_singleton`). Concrete
instance: previous roster `[1, 2, 3, 4]`; X named
culprit 1 and hears `[2]`, `[3]`, Y named culprit 3
and hears `[2]`, `[1]` — the two smallest proposals
are culprit-approved / culprit-seating, so both
install `[4, 5, 6, 7]` (approver `[4]`), culprit
lists naming `{1, 2, 3}` in different orders, checked
by `decide`. Honest scope: convergence needs a shared
previous roster and epoch, a batch reaching both
peers, and merged lists naming the same people — a
peer who heard from fewer peers can still judge
differently; with no proposal valid under the merged
culprits each peer keeps its own roster and adopts
only the union (`gossipResolveAll_no_winner`); heads
and alarms stay local; validity is not monotone in
culprit growth. Modelled ids as in
Phases 82/85/86/87/88/89/90 — signature binding,
Sybil resistance, gossip delivery and real-digest
collision resistance remain TCB/deployment items.
Certificate existence is not liveness. Zero `sorry`;
axiom audit in `checks/AxiomAudit.lean`.

## Exchange + Mesh Gossip Fork-Install Gate (Phase 92)

Phase 91 converged peers whose merged culprit lists
already named the same people, and left open that a
peer who heard from fewer peers can still judge
differently. Phase 92 removes that hypothesis by
construction for the two deployment shapes that
occur. `exchangePair x y ps`: both peers
simultaneously swap culprit lists and resolve the
same batch — the merged lists name the same people
because union is symmetric as a set, so with a
shared previous roster and epoch both install the
same roster, threshold, adopted proposal and epoch
(`exchange_converges_of_winner`), whatever either
had heard before; after the exchange both name
exactly who either named (`exchange_culprits`).
`meshResolve x xs ps`: every member of `xs`
receives every member's culprit list, merges and
resolves; any two members with a shared previous
roster and epoch converge
(`mesh_converges_of_winner`), the merged list
naming exactly who some member named
(`mem_meshResolve_merged`). A proposal approved by
or seating anyone named by either peer
(`exchange_named_approver_never_installed`,
`exchange_named_seated_never_installed`) or by any
mesh member (`mesh_named_approver_never_installed`,
`mesh_named_seated_never_installed`) can never
install. Re-running the exchange on its own result
is stable — same roster, adopted proposal and
culprit set on both sides
(`exchange_stable_of_winner`,
`gossipResolveAll_exchange_stable`); only the local
alarm counters rise by one, alarm idempotence is
not claimed. With no proposal valid under the
merged culprits neither roster moves
(`exchange_no_winner`); an empty mesh is exactly
Phase 89 (`meshResolve_nil`) and one exchange is
exactly Phase 90 in both directions
(`exchangePair_eq_gossipResolveForkList`). Concrete
instance: previous roster `[1, 2, 3, 4]`; X named
culprit 1, Y named culprit 2; the smallest proposal
`[3, 4, 5, 6]` (approvers `[2, 3, 4]`) is valid for
X alone and X alone installs it, but after one
exchange both install `[4, 5, 6, 7]` (approvers
`[3, 4]`), culprit lists `[1, 2]` / `[2, 1]`, and a
second exchange re-installs the same roster with
alarms 3 → 4 and 6 → 7, checked by `decide`. Honest
scope: convergence still needs a shared previous
roster and epoch and the same batch reaching both
peers; the exchange/mesh delivery itself — both
messages actually arriving, no equivocating sender
giving different lists to different peers — is a
deployment step, not proved here. Heads and alarms
stay local; validity is not monotone in culprit
growth. Modelled ids as in
Phases 82/85/86/87/88/89/90/91 — signature binding,
Sybil resistance, gossip delivery and
real-digest collision resistance remain TCB/deployment
items. Certificate existence is not liveness. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean`.

## Epidemic (Relay) Gossip Fork-Install Gate (Phase 93)

Phase 92 converged two peers by a simultaneous
exchange and any number by a full mesh where every
member receives every culprit list. Phase 93 proves
the smallest relay schedule, where culprits reach a
peer through an intermediary: `epidemic3 x y z ps`
runs `exchangePair x y`, then the updated `y`
exchanges with `z` (carrying the `x ∪ y` culprits to
`z`), then the updated `x` exchanges with the
updated `y` (carrying the total union back to `x`);
`x` and `z` never exchange directly. After the relay
every peer names exactly the people named by any of
the three (`epidemic3_culprits`), winner or not.
With a shared previous roster and epoch and a winner
under the total union of all three culprit lists,
all three final peers install the same roster,
threshold, adopted proposal and epoch, with culprit
memberships agreeing pairwise
(`epidemic3_converges_of_winner`) — step 1 may have
installed a different roster on `x` and `y` under
`x ∪ y` alone, and step 3 re-resolving the same
batch under the total union is what converges. A
proposal approved by or seating anyone named by any
of the three peers, even `z` whom `x` never met, can
never be the total-union winner
(`epidemic3_named_approver_never_installed`,
`epidemic3_named_seated_never_installed`). With no
proposal valid under the total union, the final
rosters are exactly the step-1 rosters of `x` and
`y` and `z`'s own roster (`epidemic3_no_winner`) —
not necessarily the original rosters of `x` and `y`,
because step 1 may already have moved them; agreement
is not invented where no valid recovery exists under
the total union. Concrete instance: previous roster
`[1, 2, 3, 4]`; X named culprit 1, Y culprit 2, Z
culprit 3; `[3, 4, 5, 6]` and `[3, 4, 5, 7]`
(approvers `[3, 4]`) are valid under `x ∪ y` and
step 1 installs `[3, 4, 5, 6]`, but both seat and
are approved by Z's culprit 3, so under the total
union `{1, 2, 3}` (only active signer 4) all three
end on `[4, 5, 6, 7]` (approver `[4]`), culprit
lists `[1, 2, 3]` / `[2, 1, 3]` / `[3, 2, 1]`,
alarms 4 / 8 / 8, checked by `decide`. Honest scope:
the schedule itself — the three exchanges actually
happening, in that order, each delivering the
sender's current culprit list and the same batch —
is a deployment assumption, not proved here;
equivocation (a peer sending different lists to
different peers) is not modelled or proved
impossible. Convergence still needs a shared
previous roster and epoch; heads and alarms stay
local; validity is not monotone in culprit growth.
Modelled ids as in Phases 82/85/86/87/88/89/90/91/92
— signature binding, Sybil resistance, gossip
delivery and real-digest collision resistance remain
TCB/deployment items. Certificate existence is not
liveness. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean`.

## Epidemic Relay for Any Number of Peers (Phase 94)

Phase 93 proved the smallest relay schedule, for
three peers where two never exchange directly.
Phase 94 removes the "three": a carrier peer walks
a list of peers exchanging with each in turn
(`relayForward`), so the carrier ends the walk
naming exactly the total union of all culprit lists
(`relayForward_carrier_culprits`), re-resolves the
batch against that total list, then walks the
updated peer list a second time (`epidemicAll`).
Every second-walk exchange judges under the total
union, because the carrier already names it and
each peer names a subset of it
(`exchangePair_installs_of_total`). Headline:
`epidemicAll_converges_of_winner` — with a shared
previous roster and epoch across carrier and every
peer, and a winner under the total union, the final
carrier and every final peer install the same
roster, threshold, adopted proposal and epoch,
however many peers there are and although most
pairs never exchanged directly. Culprit totality
holds winner or not (`epidemicAll_culprits`), peer
count is preserved (`epidemicAll_peers_length`),
and with no proposal valid under the total union
the second walk moves no roster
(`epidemicAll_no_winner` — final rosters are the
first-walk rosters, pointwise, not the original
rosters, because the first walk judges under
partial unions). A proposal approved by or seating
anyone named by the carrier or any peer can never
be the total-union winner
(`epidemicAll_named_approver_never_installed`,
`epidemicAll_named_seated_never_installed`), even
if it won an early first-walk exchange. Concrete
instance: previous roster `[1, 2, 3, 4]`; carrier
named culprit 1, peers culprits 2 and 3; after one
walk the peers disagree (`[3, 4, 5, 6]` stale vs
`[4, 5, 6, 7]`), after the second walk carrier and
both peers are on `[4, 5, 6, 7]` adopting the same
proposal, checked by `decide`. Honest scope: the
schedule itself — the carrier actually exchanging
with every peer twice, in list order, same batch
each time — is a deployment assumption, not proved
here; a peer the carrier never reaches keeps its
own judgement, and equivocation is not modelled or
proved impossible. Convergence still needs a
shared previous roster and epoch; heads and alarms
stay local; validity is not monotone in culprit
growth. Modelled ids as in Phases
82/85/86/87/88/89/90/91/92/93 — signature binding,
Sybil resistance, gossip delivery and real-digest
collision resistance remain TCB/deployment items.
Certificate existence is not liveness. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean`.

## Order-Independent, Re-Run-Stable Epidemic Relay (Phase 95)

Phase 94 converged any number of peers by a carrier
walking the peer list twice, in list order. Phase 95
removes the two deployment worries that left. Visit
order cannot change the outcome: permuting the peer
list names exactly the same total union
(`totalNamed_perm`), so the total-union winner is
literally the same proposal, or the same absence of
one (`winner_total_perm` — no visit order can create
a winner another order lacks), and both orders
install the same roster, threshold, adopted proposal
and epoch on the carrier and on every peer
(`epidemicAll_perm_carrier`). And gossip repeats, so
re-running the whole relay on its own result with
the same batch is a fixpoint of the deployment state
(`epidemicAll_stable_of_winner`): the second run's
total union names exactly who the first run's did,
so the same winner is re-judged
(`winner_total_epidemicAll`) and carrier and every
peer keep the roster, threshold, adopted proposal
and epoch the first run installed, still naming
exactly the original total union — nothing the first
run quarantined becomes eligible again. Concrete
instance: Phase 94's deployment (carrier culprit 1,
peers culprits 2 and 3) visited Z-before-Y still
installs `[4, 5, 6, 7]` everywhere, and a full
second relay on that result installs `[4, 5, 6, 7]`
again, checked by `decide`. Honest scope: stability
and order-independence cover the installed state,
not local alarm counters or culprit-list order,
which may differ between orders and rise on re-runs;
alarm idempotence is not claimed. Both headlines
need Phase 94's hypotheses (shared previous roster
and epoch, total-union winner); with no winner,
permuting peers still cannot create one, but
first-walk rosters may differ between orders and no
cross-order equality is claimed there. The schedule
itself — carrier reaching every peer twice with the
same batch — remains a deployment assumption, and
equivocation is not modelled. Modelled ids as in
Phases 82/85-94 — signature binding, Sybil
resistance, gossip delivery and real-digest
collision resistance remain TCB/deployment items.
Certificate existence is not liveness. Zero `sorry`;
axiom audit in `checks/AxiomAudit.lean`.


## Arbitrarily Many Epidemic Rounds and Late Joiners (Phase 96)

Phase 95 proved one re-run of the epidemic relay is a
fixpoint. Phase 96 removes the "one": `epidemicRounds n`
runs `n` full rounds (carrier walks the current peer
list twice per round, same batch), and
`epidemicRounds_succ_converged` proves by induction
that after any positive number of rounds the deployment
is in the converged bundle (`EpidemicConverged`) for the
original total-union winner — carrier and every peer
install that winner's roster and threshold, adopt it,
keep the original previous roster and epoch, name
exactly the original total union, peer count unchanged,
and re-judging the same batch still finds the same
winner. Any two positive round counts therefore agree
on the installed state (`epidemicRounds_stable`):
repetition cannot drift the roster or resurrect a
quarantined approver, however many rounds run.

Peers also join late. A joiner naming only people the
deployment already names does not change the total
union (`totalNamed_cons_of_subset`) or the winner
(`winner_total_cons_of_subset`), and one relay including
it catches it up while moving nobody
(`epidemicAll_late_joiner`): everyone installs the
original winner, names exactly the original total
union, and the peer count grows by exactly one. A
joiner naming somebody new only grows the union —
joining never un-names anyone (`totalNamed_cons_mono`)
— and if a winner still exists under the enlarged
union, everyone converges on it naming both the old
total and the joiner's culprits
(`epidemicAll_late_joiner_expanded`). Concrete instance:
Phase 94's deployment after five full rounds still
installs `[4, 5, 6, 7]` on carrier and both peers, and
one relay including a stale late joiner (old roster,
culprit 2, already named) brings all three peers onto
`[4, 5, 6, 7]`, checked by `decide`. Honest scope: the
schedule itself — carrier reaching every peer twice per
round, same batch each round, the joiner actually being
included in a relay — remains a deployment assumption;
stability covers installed state and culprit membership,
not alarm counters or culprit-list order; a joiner
naming new culprits may destroy the winner, and nothing
is claimed then. Modelled ids as in Phases 82/85-95 —
signature binding, Sybil resistance, gossip delivery
and real-digest collision resistance remain
TCB/deployment items. Certificate existence is not
liveness. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean`.


## Partition Heal, Departure, and Carrier Handover (Phase 97)

Phase 96 converged one deployment and let late
joiners catch up. Phase 97 handles the deployment
splitting and churning. A partition can leave two
sides converged on different winners, each judged
against only its own culprit union.
`partitionHeal_converges` proves that if each side
is in the Phase 96 converged bundle, both share the
previous roster and epoch, and a winner `w` exists
under the grand union of both sides' culprits, one
heal relay (side one's carrier walking its peers
plus side two's carrier and peers) lands everyone
in the converged bundle for `w`, naming exactly the
grand union (`totalNamed_partitionHeal`,
`totalNamed_combined`); neither side's local winner
survives unless it is the grand winner, and nobody
named by either side is un-named
(`partitionHeal_overrides`). Churn is covered both
ways: a peer whose culprits are already named by
the remaining deployment can leave without changing
the winner, and the rest still converge naming the
same union (`epidemicAll_departure`); and the
carrier role is not a trusted party — any peer
sharing the previous roster and epoch can take over
as carrier with the old carrier demoted to a peer,
converging on literally the same winner naming
exactly the same union
(`epidemicAll_carrier_handover`,
`totalNamed_swap_carrier`). Concrete instance:
Phase 96's deployment split as carrier+peer-Y versus
peer-Z alone heals onto `[4, 5, 6, 7]` on the
carrier and both peers, a handover to peer Y
converges on the same roster, checked by `decide`.
Honest scope: the heal relay reaching every peer on
both sides, the leaver really being redundant (a
sole namer leaving can change the union; nothing
is claimed then), and the new carrier actually
running the relay are deployment assumptions; a
grand winner is assumed, since healing may destroy
both side winners and produce none. Modelled ids as
in Phases 82/85-96 — signature binding, Sybil
resistance, gossip delivery and real-digest
collision resistance remain TCB/deployment items.
Certificate existence is not liveness. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean`.

## Epoch Rollover (Phase 98)

Phases 93-97 converged one deployment within one
epoch. Phase 98 crosses the boundary: a converged
deployment rolls over (`advanceEpoch`,
`rolloverDeployment`) — every participant moves to
exactly the next epoch, the installed winner's
roster becomes the shared previous roster, the
adopted proposal is cleared, and every culprit list
is kept verbatim, so carrier and peers still name
exactly the original total union
(`rollover_of_converged`, `totalNamed_rollover`).
A fresh batch judged in the new epoch then
converges by the same relay as before, landing in
the Phase 96 converged bundle for the new winner
(`epochRollover_converges`), still naming exactly
the old union (`epochRollover_converges_culprits`).
Headline: anyone named by anybody in the old epoch
can neither approve nor be seated by the new
epoch's winner
(`epochRollover_named_approver_never_installed`,
`epochRollover_named_seated_never_installed`) — the
epoch boundary is not an amnesty, and the
accountability chain does not reset for free.
Concrete instance: Phase 97's deployment converged
on `[4, 5, 6, 7]` at epoch 1 naming culprits 1, 2
and 3 rolls to epoch 2 with previous roster
`[4, 5, 6, 7]`; a fresh batch whose
lexicographically smallest proposal would seat
culprit 1 instead installs `[4, 5, 6, 8]` on the
carrier and both peers, checked by `decide`.
Honest scope: every participant actually rolling
over, the fresh batch reaching everyone, and a
winner existing under the carried union are
deployment assumptions; a peer left on the old
epoch is simply not covered. Rollover deliberately
never clears culprits, so there is no rehabilitation
path in this phase — forgiving a culprit would need
its own gated rule and is not claimed. Modelled ids
as in Phases 82/85-97 — signature binding, Sybil
resistance, gossip delivery and real-digest
collision resistance remain TCB/deployment items.
Certificate existence is not liveness. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean`.

## Arbitrarily Many Epochs, No Amnesty by Waiting (Phase 99)

Phase 98 crossed one epoch boundary with culprit
lists intact. Phase 99 removes the "one":
`advanceEpochN n` / `rolloverDeploymentN n` roll a
state or a whole deployment through `n` boundaries.
The base survives verbatim for every `n`
(`advanceEpochN_base`), the epoch advances by
exactly `n` (`advanceEpochN_epoch`), and after at
least one rollover the adopted proposal stays
cleared and the previous roster stays the current
roster — no wrap, decay, or resurfacing. A converged
deployment rolled through any positive number of
boundaries lands everyone at epoch `c.epoch + n`
sharing the installed winner's roster as previous
roster, still naming exactly the original total
union (`rolloverN_of_converged`,
`totalNamed_rolloverN`), and a fresh batch judged
afterwards converges by the same relay
(`multiEpoch_converges`). Headline: for *every*
`n`, anyone named by anybody in the original
deployment can neither approve nor be seated by a
winner judged after `n` rollovers
(`multiEpoch_named_approver_never_installed`,
`multiEpoch_named_seated_never_installed`) — a
quarantined culprit cannot simply outwait the
deployment. Concrete instance: Phase 97's
deployment converged on `[4, 5, 6, 7]` at epoch 1
naming culprits 1, 2 and 3, rolled through three
boundaries to epoch 4, still installs `[4, 5, 6, 8]`
from Phase 98's fresh batch on carrier and both
peers, checked by `decide`. Honest scope: every
participant rolling the same number of times, the
fresh batch reaching everyone, and a winner
existing under the carried union are deployment
assumptions; a peer rolling a different number of
times is not covered. Culprits are kept verbatim,
so no decay is proved, but no gated rehabilitation
rule exists yet and none is claimed. Modelled ids
as in Phases 82/85-98 — signature binding, Sybil
resistance, gossip delivery and real-digest
collision resistance remain TCB/deployment items.
Certificate existence is not liveness. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean`.


## Epoch Catch-Up, No Rollback (Phase 100)

Phases 98-99 assumed every participant rolled the
same number of epoch boundaries; a peer offline for
some boundaries shared neither epoch nor previous
roster and was simply uncovered. Phase 100 removes
that assumption for the lagging direction. The
missing algebra is composition: rolling `m`
boundaries then `n` more is literally rolling
`m + n` (`advanceEpochN_add`, commuting by
`advanceEpochN_comm`), so `catchUpEpoch target`
(roll exactly the missing boundaries, identity at
or past the target) reconstructs the never-lagging
state exactly (`catchUpEpoch_advanceEpochN`) — same
base, culprit list verbatim, adopted cleared. A
lagging peer of a converged deployment catches up
into the rolled deployment's bundle
(`lagging_peer_catches_up`), the enlarged deployment
names exactly the original total union
(`totalNamed_rolloverN_append_catchUp`), one relay
of a fresh batch then converges
(`epochCatchUp_converges`), and anyone originally
named can still neither approve nor be seated
(`epochCatchUp_named_approver_never_installed`,
`epochCatchUp_named_seated_never_installed`) —
healing skew is not an amnesty. The other direction
is proved impossible: epochs only move forward
(`advanceEpochN_epoch_ge`), zero boundaries is the
only way to stay put (`advanceEpochN_eq_self_iff`),
catch-up never rolls an ahead peer back
(`catchUpEpoch_of_ge`), and it is idempotent
(`catchUpEpoch_idempotent`). Concrete instance:
Phase 97's deployment converged on `[4, 5, 6, 7]`
at epoch 1; carrier and one peer roll three
boundaries to epoch 4, the second peer rolls one
(epoch 2) then catches up to 4, and one relay of
Phase 98's fresh batch installs `[4, 5, 6, 8]` on
carrier and both peers, checked by `decide`.
Honest scope: catch-up repairs epoch skew only for
a peer holding the converged base — a peer that
missed a roster-changing convergence must rejoin
via the relay/partition-heal path (Phases 93-97);
an ahead peer cannot be repaired downwards, the
deployment must catch up to it. Culprits kept
verbatim, so no gated rehabilitation rule exists
yet and none is claimed. Modelled ids as in Phases
82/85-99 — signature binding, Sybil resistance,
gossip delivery and real-digest collision
resistance remain TCB/deployment items.
Certificate existence is not liveness. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean`.

## Rehabilitation Gate (Phase 101)

Phases 77-100 name culprits, quarantine them, gossip
the names, recover around them, and carry the names
verbatim across arbitrarily many epoch boundaries and
catch-ups — each stating the same gap: no rehabilitation
path exists, so a culprit named once is named forever.
Phase 101 adds exactly one way back, as hard to use as
Phase 82 recovery: a proposal names one subject and its
approvers, and lands only when the subject really is a
named culprit and the approvers are exactly the nonempty
active set (`rehabOk_iff`) — every active witness holds a
veto (`stepRehab_missing_active_inert`), no culprit can
approve (`rehab_approver_not_culprit`), so the subject can
never approve their own pardon
(`rehab_subject_not_approver`), and pardoning an innocent
is inert (`stepRehab_of_not_culprit`). An accepted pardon
removes exactly the subject — every occurrence, nobody
else (`rehab_removes_exactly_subject`) — and every
proposal preserves roster, threshold, head and alarms
(`stepRehab_preserves`); invalid proposals are total
no-ops. Headline boundary: before rehabilitation no
Phase 82 recovery proposal can seat the subject
(`rehab_subject_unseatable_before`); after it, one can
(`rehab_subject_seatable_after`, duplicate-free roster) —
rehabilitation seats nobody by itself, it only re-opens
eligibility. Any stream of pardons only un-names
(`runRehab_culprits_subset`). Proved limitation, not
hidden: merging with a stale peer that still names the
subject resurrects the name
(`rehab_undone_by_stale_peer`), so a pardon must reach
every peer before it survives gossip. Concrete instance:
roster `[4, 5, 6, 7]`, culprits `[1, 2, 3]`; unanimous
pardon of 1 leaves `[2, 3]`, missing-approver /
culprit-approver / innocent-subject variants are inert,
and afterwards recovery can seat 1 again, checked by
`decide`. Honest scope: modelled ids as in Phases
82/85-100 — signature binding, Sybil resistance and
gossip delivery remain TCB/deployment items; unanimity
protects only while one active witness is honest; empty
active set means rehabilitation is deliberately
impossible, as with recovery; whether a pardon is
deserved is a governance judgement the gate does not
make. Certificate existence is not liveness. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean`.

## Pardon Propagation (Phase 102)

Phase 101's rehabilitation was local: merging with a
stale peer that still names the subject resurrects the
name (`rehab_undone_by_stale_peer`). Phase 102 makes
the pardon itself gossipable. A `PardonState` records
every certificate Phase 101 accepted (`stepPardon`,
inert otherwise), and `mergePardon` first forms the
Phase 78 culprit union of both sides, then re-validates
every certificate either side carries against that
union (`pardonCertOk`: subject really named, approvers
exactly the nonempty active set) and removes exactly
the subjects of certificates that still validate.
Re-validation is the point: a forged or incomplete
pardon validates against no union and removes nobody
(`mergePardon_keeps_unpardoned`), while a genuine
unanimous pardon re-validates against the stale peer's
own list, so end to end a pardon merged with a
completely stale peer leaves the subject un-named and
every other culprit named (`pardon_then_stale_merge`).
Merged membership is exact (`mem_mergePardon_culprits`),
nobody is fabricated, certificates accumulate for
further propagation, and merge is commutative on
culprit membership under a shared roster
(`mergePardon_comm_mem`); left roster/threshold/head
and max alarms follow Phase 81's merged base, head
adoption itself remaining Phase 81's rule. Proved
limitation: if an approver has since been named a
culprit, the certificate stops re-validating
(`pardonCertOk_invalid_of_approver_named`) and the
subject can return — pardons fail closed when their
approvers fall, they are not unconditional tombstones.
Concrete instance: roster `[4, 5, 6, 7]`, culprits
`[1, 2, 3]`; unanimous pardon of 1 merged with the
stale peer stays `[2, 3]`, a forged missing-approver
certificate removes nobody, and naming approver 4
brings 1 back, checked by `decide`. Honest scope:
modelled ids as in Phases 82/85-101 — signature
binding, Sybil resistance and gossip delivery remain
TCB/deployment items; different rosters are outside
the claim. Certificate existence is not liveness.
Zero `sorry`; axiom audit in `checks/AxiomAudit.lean`.

## Pardon Epidemic (Phase 103)

Phase 102's pardon survived one stale peer; a gossip
deployment meets a stream of them. `mergePardonAll`
folds `mergePardon` over an arbitrary peer list in
arrival order. Proved: the carrier's roster, threshold
and head survive verbatim (`mergePardonAll_preserves`),
alarms never decrease and no peer's alarm is silenced
(`mergePardonAll_alarms_le`,
`mergePardonAll_peer_alarms_le`), certificates
accumulate exactly — carrier's then every peer's, in
order (`mergePardonAll_pardons`,
`mem_mergePardonAll_pardons`) — and nobody is
fabricated (`mergePardonAll_no_fabrication`). Headline
(`pardon_survives_stale_peers`): a unanimous pardon
merged with any number of completely stale peers (each
naming exactly the pre-pardon culprits, carrying no
certificates) leaves the subject un-named and every
other culprit named, in whatever order they arrive —
the certificate re-validates at every step because each
union has exactly the pre-pardon culprit membership.
Concrete instance: pardon of 1, then three stale peers,
culprits stay `[2, 3]`, certificate still carried,
checked by `decide`. Honest scope: "completely stale"
is the proved hypothesis — a peer naming somebody new
(in particular a fallen approver, Phase 102's proved
limitation) can still bring the subject back, failing
closed; peers carrying their own valid certificates for
other subjects are outside the "every other culprit
stays named" claim. Modelled ids, signature binding,
Sybil resistance and gossip delivery remain
TCB/deployment items. Certificate existence is not
liveness. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (998 theorems, standard axioms
only).

## Batch Pardon Gate (Phase 104)

Phase 103 judged certificates against the union seen so
far, in arrival order. `mergePardonBatch` judges everybody
at once: total culprit union of carrier and every peer,
every certificate anybody carried re-validated once
against that total union, exactly the valid subjects
removed. Proved: exact membership
(`mem_mergePardonBatch_culprits`), nobody fabricated
(`mergePardonBatch_no_fabrication`), no removal without a
certificate valid against the total union
(`mergePardonBatch_keeps_unpardoned`,
`batch_pardon_survives`), carrier roster/threshold/head
verbatim with certificates accumulated exactly and alarms
at least everybody's (`mergePardonBatch_preserves`), and
arrival order is irrelevant — permuting the peer list
cannot change who is named (`mergePardonBatch_perm_mem`).
Fail-closed against the whole room
(`batch_pardon_invalid_of_approver_named`): an approver
named by the carrier or any peer in the batch kills the
certificate, with no arrival order that sneaks it past
that peer. A one-peer batch names exactly who Phase 102's
`mergePardon` names (`mergePardonBatch_singleton_mem`),
and a unanimous pardon judged in one batch against any
number of completely stale peers keeps the subject
un-named and every other culprit named
(`batch_pardon_survives_stale_peers`). Concrete instance:
pardon of 1 against three stale peers stays `[2, 3]`;
adding a peer who knows approver 4 fell brings 1 back;
a forged missing-approver certificate removes nobody,
checked by `decide`. Honest scope: batch and sequential
(Phase 103) judgement are not claimed equal in general —
they re-validate against different unions (total vs
prefix), a policy choice; roster/threshold/head come from
the carrier, so batches are for one deployment. Modelled
ids, signature binding, Sybil resistance and gossip
delivery remain TCB/deployment items. Certificate
existence is not liveness. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (1012 theorems, standard axioms
only).

## Pardon Order Gate (Phase 105)

Phase 104 left batch and sequential judgement
uncompared: they re-validate against different
unions (total vs prefix), so equality was not
claimed. Phase 105 proves the difference is real.
A peer who knows an approver has fallen but does
not name the subject blocks the pardon in a batch
wherever they sit in the peer list
(`batch_pardon_blocked_by_fallen_peer` — judged
against the total union, the certificate fails
closed), yet arriving last in the sequential fold
they block nothing
(`sequential_pardon_before_fallen_peer` — stale
peers merged first remove the subject, and merges
never fabricate a culprit to resurrect them).
Arriving first sequentially, the same peer blocks
the pardon for good
(`sequential_fallen_peer_first_blocks` — once the
fallen approver is named in the carrier, the
certificate can never re-validate). Headline
(`pardon_order_sensitive`): one carrier, one stale
crowd, one fallen-approver peer — sequential
judgement pardons or refuses depending on arrival
order, batch refuses in both orders, so the choice
is a real policy decision: batch is order-free and
fail-closed against the whole room; sequential can
pardon on yesterday's approver set if news of an
approver's fall arrives late and does not itself
re-name the subject. Concrete instance: pardon of
1, stale peer `[1, 2, 3]`, fallen peer `[2, 3, 4]`
— sequential stale-first `[2, 3, 4]`, fallen-first
`[2, 3, 4, 1]`, batch either order keeps 1 named;
if the fallen peer also names 1, even sequential
last refuses, checked by `decide`. Honest scope:
peers carry no certificates of their own, as in
Phases 103-104; modelled ids, signature binding,
Sybil resistance and gossip delivery remain
TCB/deployment items. Certificate existence is not
liveness. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (1095 theorems, standard
axioms only).

## Pardon Install Gate (Phase 106)

Phases 101-105 un-name a culprit in gossip state and
Phase 89 installs a roster, but nothing connected
them. Phase 106 does: `PardonForkState` is a fork
state plus its pardon certificates, the carrier is
judged against `forkJudgeBase` (previous roster plus
culprits — the same base fork proposals are judged
against, so pardon and install verdicts share one
active set), and `mergePardonForkBatch` writes the
Phase 104 batch result back preserving roster,
threshold, head, epoch, previous roster and adopted
proposal verbatim, with exact
(`mem_mergePardonForkBatch_culprits`),
fabrication-free and permutation-free naming.
Headline A (`pardon_installs_after_stale_batch`): a
unanimous pardon carried as the only certificate,
batch-merged with any number of completely stale
peers, leaves the subject un-named and every other
pre-pardon culprit named, and the subject becomes
installable — a singleton-roster proposal seating
them, approved by the whole post-merge active set,
passes against the merged judge base and Phase 89's
`resolveForkList` installs exactly that roster and
threshold; before the pardon every proposal seating
the subject is invalid and inert. Headline B
(`batch_blocked_pardon_does_not_install`): if some
peer names a fallen approver and the subject is
named by the carrier or some peer, the subject stays
named after the batch, so every proposal seating
them is invalid against the merged judge base and
inert — Phase 105's fail-closed verdict is an
install verdict, not just a naming one. Concrete
instance: roster/previous roster `[4, 5, 6, 7]`,
culprits `[1, 2, 3]`, pardon of 1 — stale batch
leaves `[2, 3]` and the singleton proposal installs
`[1]` at threshold 1 (inert before the merge);
fallen-approver batch leaves `[1, 2, 3, 4]` and the
proposal inert, checked by `decide`. Honest scope:
previous roster is the judge roster by design; the
pardon is the only certificate and peers carry none,
as in Phases 103-105; the singleton install is an
existence witness, not a recommendation. Modelled
ids, signature binding, Sybil resistance and gossip
delivery remain TCB/deployment items. Certificate
existence is not liveness. Zero `sorry`; axiom audit
in `checks/AxiomAudit.lean` (1103 theorems, standard
axioms only).

## Pardon Sequential Install Gate (Phase 107)

Phase 105 proved sequential pardon judgement is
order-sensitive and batch judgement is not, at the
level of culprit naming; Phase 106 connected batch
judgement to roster installation. Phase 107 closes
the corner: the same order sensitivity as an install
verdict. `mergePardonForkSequential` applies the
pardon to the judge base first, folds peers in
arrival order (Phase 103), and writes culprits,
alarms and certificates back preserving roster,
threshold, head, epoch, previous roster and adopted
proposal verbatim, with alarms at least everybody's
and certificates accumulated exactly
(`mergePardonForkSequential_preserves`,
`mergePardonForkSequential_no_fabrication`).
Headline (`pardon_install_order_sensitive`): one
unanimous pardon, a nonempty completely stale crowd,
one peer naming a fallen approver but not the
subject — sequential stale-first leaves the subject
un-named and installable (singleton proposal passes,
Phase 89 installs it), sequential fallen-first keeps
the subject named with every seating proposal inert,
and batch in either order keeps the subject named
and un-installable. Judgement choice is therefore a
choice about who can be seated on yesterday's
approver set. Concrete instance: pardon of 1, stale
`[1, 2, 3]`, fallen `[2, 3, 4]` — sequential
stale-first `[2, 3, 4]` and roster `[1]` installs,
fallen-first `[2, 3, 4, 1]` and the proposal is
inert, batch either order keeps 1 named, checked by
`decide`. Honest scope: stale crowd nonempty and
completely stale, peers carry no certificates, the
fallen peer does not name the subject, and one
approver un-named by the fallen peer keeps the
active set nonempty for the install witness; the
singleton install is an existence witness, not a
recommendation. Modelled ids, signature binding,
Sybil resistance and gossip delivery remain
TCB/deployment items. Certificate existence is not
liveness. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (1107 theorems, standard
axioms only).

## Pardon Reconcile Gate (Phase 108)

Phase 107 proved sequential pardon judgement is
order-sensitive as an install verdict: stale-first can
seat the pardoned subject, fallen-first cannot. Phase
108 answers what happens when the two diverged nodes
later exchange state. `reconcilePardonFork x y`
batch-merges `x`'s carrier with `y`'s carrier as sole
peer, re-judging every certificate against the total
union while keeping `x`'s roster, threshold, head,
epoch, previous roster and adopted proposal verbatim.
Exactness (`mem_reconcilePardonFork_culprits`): `w` is
named afterwards iff `x` or `y` named `w`, minus
subjects of certificates either side carries that stay
valid against the union — nobody fabricated, nobody
silently dropped. Convergence (`reconcile_comm_mem`):
with a shared previous (judge) roster, reconciliation
names exactly the same ids whichever side initiates
it. Headline (`reconcile_blocked_pardon_uninstallable`):
both nodes carry the same single pardon, some approver
is named by either node and the subject is named by
either node — then reconciliation in either direction
keeps the subject named and every proposal seating
them invalid and inert, so the stale-first node's
installable verdict does not survive contact with the
fallen-first node's state; convergence is fail-closed,
not first-speaker-wins. Dual
(`reconcile_valid_pardon_unnames`): a pardon still
valid against the total union un-names its subject
after reconciliation either way, so convergence does
not resurrect a cleared culprit. Concrete instance:
Phase 107's diverged nodes (`[2, 3, 4]` stale-first,
`[2, 3, 4, 1]` fallen-first) reconcile either way to
naming 1, with the singleton proposal inert, checked
by `decide`. Honest scope: shared judge roster and
the same single certificate in the headline; one batch
exchange of carriers, not a gossip schedule; a roster
already installed before reconciliation is not undone
here. Modelled ids, signature binding, Sybil
resistance and gossip delivery remain TCB/deployment
items. Certificate existence is not liveness. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean` (1113
theorems, standard axioms only).

## Pardon Cascade Gate (Phase 109)

Phase 108 proved two diverged nodes converge
fail-closed in one batch exchange, but not that the
converged verdict is a fixed point — and it need not
be. A certificate is valid only when its approvers
are exactly the active set, so clearing a named
approver in round one enlarges the active set and
can validate a second certificate in round two.
`reconcileSelf x` reconciles a node with itself (the
step a converged pair repeats) and `reconcileIter n
x` iterates it. Exactness (`mem_reconcileSelf_iff`):
`w` survives a self-reconcile iff `w` was named and
no carried certificate valid against the node's own
culprits pardons `w`. Monotonicity
(`reconcileSelf_subset`,
`mem_reconcileIter_succ_subset`,
`mem_reconcileIter_subset_initial`): each round
names a subset of the previous round, hence of the
start — naming only shrinks, never oscillates back.
Stability (`reconcileIter_stable_of_no_valid`): with
no live pardon against the current culprits, the
next round changes naming not at all; closure is
exactly "no live pardon". Headline
(`pardon_cascade_exists`): culprits `[1, 4]` on
previous roster `[4, 5, 6, 7]`, pardons of 4 by
`[5, 6, 7]` and of 1 by `[4, 5, 6, 7]` — round one
clears 4 only, round two clears 1, checked by
`decide`. One exchange is not closure; iteration
un-names in dependency order. Honest scope: repeated
batch self-reconciliation, not a gossip schedule; no
termination bound proved (subset monotonicity only);
installation stays Phase 89's step. Modelled ids,
signature binding, Sybil resistance and gossip
delivery remain TCB/deployment items. Certificate
existence is not liveness. Zero `sorry`; axiom audit
in `checks/AxiomAudit.lean` (1120 theorems, standard
axioms only).

## Pardon Closure Gate (Phase 110)

Phase 109 proved iterated self-reconciliation
shrinks naming monotonically and can cascade, but
left termination informal. Phase 110 closes that
gap. The measure is the number of distinct named
ids (`distinctIds`, defined locally — Lean core has
no dedup — with exact membership
`mem_distinctIds` and duplicate-freedom
`nodup_distinctIds`), so duplicates in a culprit
list cannot inflate or fake progress. A round that
changes naming at all strictly lowers the measure
(`distinctIds_length_lt_of_strict_subset`): the new
distinct list fits inside the old one with the
removed id erased. Headline
(`reconcileIter_reaches_fixed_point`), by strong
induction on the measure: from any state, some
round `n` no larger than the initial
distinct-culprit count is a fixed point for naming
— round `n+1` names exactly who round `n` names.
Closure is reached within a proved bound, not just
approached. The characterisation is exact in both
directions (`reconcileSelf_fixed_iff_no_valid`):
naming is unchanged by a round iff no carried
certificate valid against the current culprits
pardons a currently named id, so "stable" and "no
live pardon" are the same statement. And a fixed
point stays fixed (`reconcileIter_fixed_forever`,
via exact certificate carriage
`mem_reconcileIter_pardons` and judge-roster
preservation `reconcileIter_prevRoster`): once two
consecutive rounds name the same ids, every later
round does too, so stopping at closure is sound.
Tightness (`pardon_cascade_bound_tight`): culprits
`[1, 4, 8]` on previous roster `[4, 5, 6, 7, 8]`
with pardons of 8 by `[5, 6, 7]`, of 4 by
`[5, 6, 7, 8]`, of 1 by `[4, 5, 6, 7, 8]` clear
exactly one id per round — `[1, 4]`, `[1]`, `[]` —
so three distinct culprits really can need three
rounds and the bound cannot be lowered in general,
checked by `decide`. Honest scope: the bound
counts distinct named ids, not list length, and
bounds rounds of repeated batch
self-reconciliation, not gossip messages or
wall-clock time; late certificate delivery is a
deployment question. Installation stays Phase 89's
step. Modelled ids, signature binding, Sybil
resistance and gossip delivery remain
TCB/deployment items. Certificate existence is not
liveness. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (1131 theorems, standard
axioms only).

## Pardon Confluence Gate (Phase 111)

Phase 108 proved two diverged nodes name the same
ids after one reconciliation, whichever side
initiates, and Phase 110 proved iterated
self-reconciliation reaches a naming fixed point
within the distinct-culprit bound. Neither gave a
closure operator a deployment can call, nor proved
closing after reconciliation is initiator-
independent: the reconciled states keep different
roster fields verbatim and their culprit lists may
differ in order and duplicates. `pardonClosure x`
iterates self-reconciliation exactly the initial
distinct-culprit count of times — Phase 110's bound
used as fuel, no search. It is genuinely closed
(`pardonClosure_fixed`: one more round names exactly
the same ids, because the fixed round Phase 110
finds within the bound stays fixed up to the bound),
has no live pardon (`pardonClosure_no_live_pardon`:
no carried certificate valid against the closed
culprits pardons a named id, so closure is the
cascade exhausted, not fuel running out), fabricates
nobody (`pardonClosure_subset_initial`), and is
idempotent for naming (`pardonClosure_idempotent_mem`:
closing a closed state changes nothing). Headline
(`pardon_closure_confluent`): with a shared previous
(judge) roster, closing `reconcile x y` and closing
`reconcile y x` name exactly the same ids. The
engine is `reconcileIter_mem_eq_of_equiv` — states
agreeing on judge roster, naming and carried
certificates name the same ids after any number of
rounds, so order, duplicates and verbatim roster
fields cannot leak into the verdict — plus exact
certificate carriage (`mem_reconcilePardonFork_pardons`)
and fuel agreement (`distinctIds_length_eq_of_mem_eq`:
the distinct count depends only on who is named).
Concrete instance (`pardon_closure_cascade_example`):
Phase 110's tight cascade closes to naming nobody
while one round still names `[1, 4]`, checked by
`decide`. Honest scope: confluence is about naming,
not whole-state equality; shared judge roster and
batch reconciliation assumed, not a gossip schedule;
certificates a node never receives pardon nobody
there. Installation stays Phase 89's step. Modelled
ids, signature binding, Sybil resistance and gossip
delivery remain TCB/deployment items. Certificate
existence is not liveness. Zero `sorry`; axiom audit
in `checks/AxiomAudit.lean` (1141 theorems, standard
axioms only).

## Pardon Monotonicity Gate (Phase 112)

Phase 111 gave a closure operator and proved it
confluent. A deployment will naturally assume
monotonicity — more pardon certificates should mean
no more ids named at closure — and this phase tests
that assumption instead of assuming it. One round
really is monotone (`reconcileSelf_antitone_pardons`):
same judge roster, same naming, superset of
certificates, subset of names after one
self-reconcile. Closure is not
(`pardon_closure_not_monotone_pardons`): same fork,
`y` carries every certificate `x` carries plus one
more that is itself valid against the starting
culprits, yet `x` closes naming `[3]` while `y`
closes naming `[1]`. The mechanism is Phase 101's
exact active-set rule: culprits `[1, 2, 3]` on
previous roster `[2, 3, 4, 5]`, pardons of 2 by
`[4, 5]` and of 1 by `[2, 4, 5]` cascade to clear
1; adding a pardon of 3 by `[4, 5]` clears 2 and 3
in round one, the active set overshoots to
`[2, 3, 4, 5]`, and 1's approvers are never exactly
the active set again. The extra pardon blocks the
cascade by succeeding too well; clearing 1 then
needs a re-issued certificate against the new
active set, not more gossip of the old one. What
does survive: certificate order and duplicates are
irrelevant to closure naming
(`pardonClosure_mem_eq_of_pardons_mem_eq`,
`pardonClosure_add_duplicate_mem`). Honest scope:
shared judge roster, batch self-reconciliation, not
a gossip schedule; whether the rule should accept
approver supersets is a design question this phase
exposes but does not decide. Installation stays
Phase 89's step. Modelled ids, signature binding,
Sybil resistance and gossip delivery remain
TCB/deployment items. Certificate existence is not
liveness. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (1145 theorems, standard
axioms only).

## Pardon Subset Gate (Phase 113)

Phase 112 proved closure under the exact
active-set rule is not monotone in certificates
and left open whether the rule should change.
Phase 113 evaluates the natural alternative
beside the installed rule instead of assuming
it: the subset rule (`subsetPardonCertOk`) —
subject named, approvers duplicate-free,
nonempty and all active, but approvers need not
exhaust the active set. Unanimity is the one
condition dropped. It is a strict weakening
(`pardonCertOk_imp_subsetPardonCertOk`,
`subset_pardon_strictly_weaker`): every exact
certificate validates, and one approver out of a
two-member active set now pardons while the
withholding witness has no veto. That veto loss
is the price, stated plainly. What is not lost:
no approver is a culprit and there is no
self-pardon (`subsetPardon_approver_not_culprit`,
`subsetPardon_subject_not_approver`). The
mechanism that broke monotonicity is gone:
subset validity persists when culprits shrink
(`subsetPardonCertOk_of_culprits_subset`),
because clearing somebody enlarges the active
set and approvers who were all active stay all
active. Headline
(`subsetIter_antitone_pardons`,
`subsetClosure_antitone_pardons`): same roster,
same starting naming, more certificates never
leaves anybody named at any round count or at
closure who fewer certificates cleared — the
exact negation of Phase 112's headline for the
exact rule. Closure is real, not just fuel
(`subsetClosure_fixed`,
`subsetClosure_no_live_pardon`, distinct-count
measure as in Phase 110), and Phase 112's
counterexample is repaired
(`subset_pardon_repairs_phase112`): subset
closure names `[3]` without the extra pardon
and `[]` with it, 1 cleared either way. Design
consequence: monotonicity under gossip and the
unanimity veto cannot both be had from this rule
shape; which price to pay is governance, and
this phase does not change the installed rule.
Honest scope: shared roster, batch rounds, not a
gossip schedule. Installation stays Phase 89's
step. Modelled ids, signature binding, Sybil
resistance and gossip delivery remain
TCB/deployment items. Certificate existence is
not liveness. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (1165 theorems, standard
axioms only).

## Threshold Pardon Gate (Phase 114)

Phase 113's trade looked stark: unanimity with
non-monotone closure (Phase 112), or monotonicity
with a single-approver pardon and no veto. Phase
114 evaluates the interpolation: the threshold rule
(`thresholdPardonCertOk k`) — subset-valid and at
least `k` approvers, still duplicate-free, all
active, no culprit approver, no self-pardon. The
ladder is ordered: `k = 0` and `k = 1` are exactly
Phase 113 (`threshold_zero_eq_subset`,
`threshold_one_eq_subset`; nonemptiness means
`k = 0` admits no empty-approver pardon), raising
`k` only refuses more (`threshold_antitone_k`), and
fewer than `k` approvers is always invalid
(`threshold_invalid_of_length_lt`) — the bought-back
veto, precisely: a coalition keeping the approver
count below `k` blocks the pardon. Exact
certificates validate at any threshold they meet
(`exact_imp_threshold`,
`exact_imp_threshold_of_active_le`): unanimity is
the top of the ladder, not a different rule.
Headline (`thresholdClosure_antitone_pardons`):
closure is antitone in certificates at every fixed
`k` — Phase 112's resurrection does not return at
any threshold, because the count condition reads
only the certificate, never the culprit list, so a
threshold round is a subset round over the filtered
pool and Phase 113's monotonicity carries over.
Raising `k` never clears more
(`thresholdClosure_antitone_k`), and closure is
genuinely fixed with no live threshold pardon
(`thresholdClosure_fixed`,
`thresholdClosure_no_live_pardon`). Concretely:
one approver of a four-member active set pardons
under Phase 113 but not at `k = 2`, two approvers
pardon at `k = 2` while the exact rule refuses
(`threshold_ladder_example`); Phase 112's
counterexample stays repaired at `k = 2` (`[3]`
without the extra pardon, `[]` with it,
`threshold_repairs_phase112`); but `k = 3` stalls
that cascade completely (`threshold_too_high_stalls`)
— a threshold above what certificates are issued
with pardons nobody. Design consequence:
monotonicity under gossip does not force the
single-approver rule; `k` trades cascade liveness
against coalition size, and choosing `k` (or making
it track the active-set size) is governance. This
phase does not change the installed rule. Honest
scope: `k` is an absolute count of modelled ids,
not a fraction, and no value of `k` is chosen or
justified here; shared roster, batch rounds, not a
gossip schedule. Installation stays Phase 89's
step. Modelled ids, signature binding, Sybil
resistance and gossip delivery remain
TCB/deployment items — `k` distinct ids are only as
distinct as the identity layer makes them.
Certificate existence is not liveness. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean`
(1186 theorems, standard axioms only).

## Majority Pardon Gate (Phase 115)

Phase 114 left open whether the approver threshold
should track the active-set size instead of being
absolute. Phase 115 answers for the canonical
relative rule, strict majority
(`majorityPardonCertOk`): subset-valid and
approvers more than half the active set. The
answer is no. The rule sits strictly between
subset and exact (`majority_strictly_between`),
exact certificates are always majorities
(`exact_imp_majority`), the veto is precise
(approvers at or below half never pardon,
`majority_invalid_of_not_majority`), and closure
is genuinely fixed (`majorityClosure_fixed`,
`majorityClosure_no_live_pardon`). But validity
does not persist when culprits shrink
(`majority_validity_not_persistent`): clearing
somebody enlarges the active set and raises the
bar, so a majority can stop being one because
other pardons succeeded — the mechanism Phase 114
avoided by reading only the certificate. Headline
(`majority_resurrection`,
`majorityClosure_not_antitone_pardons`): on roster
`[1,2,3,4,5]` naming `[1,2,3]`, certificates
`⟨2,[4,5]⟩` and `⟨1,[2,4]⟩` close to `[3]`, but
adding the genuine majority certificate
`⟨3,[4,5]⟩` closes to `[1]` — the extra pardon
clears 3 in the same round as 2, the active set
jumps to four, `[2,4]` is exactly half, and 1,
cleared without the extra certificate, is named
forever. Phase 112's resurrection returns through
the relative threshold. Design consequence:
monotonicity under gossip survives an absolute
approver floor but not a floor tracking the
active set; a fraction-of-active deployment pays
re-issuance against the new active set, or fixes
the denominator at issuance time (a different
rule, not proved here). This phase does not
change the installed rule. Honest scope: strict
majority of modelled ids, shared roster, batch
rounds, not a gossip schedule; other fractions
not evaluated. Installation stays Phase 89's
step. Modelled ids, signature binding, Sybil
resistance and gossip delivery remain
TCB/deployment items. Certificate existence is
not liveness. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (1207 theorems, standard
axioms only).

## Fixed-Denominator Pardon Gate (Phase 116)

Phase 115 left one untried alternative: fix the
majority denominator at issuance time rather than
evaluation time. Phase 116 proves it. A
`FixedDenomCert` carries its denominator (the
active-set size when issued) inside the
certificate; validity (`fixedDenomPardonCertOk`)
is subset-valid plus approvers a strict majority
of the frozen denominator. At issuance the rules
agree exactly (`fixedDenom_eq_majority_at_issuance`):
denominator equal to the current active-set size
*is* Phase 115 majority. But the count condition
now reads only the certificate, never the culprit
list, so validity persists as culprits shrink
(`fixedDenom_validity_persistent` — the exact
negation of Phase 115's mechanism), the rule is a
culprit-independent pool filter over Phase 113
closure, and headline
`fixedDenomClosure_antitone_pardons` holds: more
certificates never leave anybody named who fewer
cleared. Phase 115's counterexample is repaired
at honest issuance denominators
(`fixedDenom_repairs_phase115`): closure `[3]`
without the extra pardon, `[]` with it, because
`[2,4]` stays a majority of its frozen
denominator 3 after the active set grows to four.
Closure is genuinely fixed
(`fixedDenomClosure_fixed`,
`fixedDenomClosure_no_live_pardon`), and the veto
against the frozen denominator is precise
(`fixedDenom_invalid_of_not_majority`). The price
is staleness, proved in both directions: a
denominator frozen when the active set was small
admits a minority pardon — one approver of four
at `denom = 1`, where current majority refuses
(`fixedDenom_stale_small_admits_minority`) — and
denominators frozen large stall the cascade
completely (`fixedDenom_stale_large_stalls`).
Design consequence: monotonicity under gossip is
compatible with a majority rule only if the
denominator is frozen in the certificate;
governance must then bound denominator age or
re-issue, and no such bound is chosen or justified
here. This phase does not change the installed
rule. Honest scope: modelled ids, shared roster,
batch rounds, not a gossip schedule; a forged or
misreported denominator is indistinguishable inside
this model, so binding `denom` to a real issuance
state is a deployment item. Installation stays
Phase 89's step. Modelled ids, signature binding,
denominator authenticity, Sybil resistance and
gossip delivery remain TCB/deployment items.
Certificate existence is not liveness. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean`
(1225 theorems, standard axioms only).

## Expiring Pardon Gate (Phase 117)

Phase 116 recovered monotonicity by freezing the
majority denominator in the certificate, and proved
the price: a denominator frozen small admits a
minority pardon forever. It said governance must
bound denominator age or re-issue, and chose no
bound. Phase 117 proves one such bound. An
`ExpiringCert` adds an issuance epoch; at epoch
`now` with window `window` it is valid iff
fixed-denominator valid and
`issued ≤ now ≤ issued + window`
(`expiringPardonCertOk`). Freshness reads only the
certificate and the epoch parameters, never the
culprit list, so at any fixed epoch Phase 116's
mechanism survives: validity persists as culprits
shrink (`expiring_validity_persistent_culprits`),
closure is antitone in certificates
(`expiringClosure_antitone_pardons`), Phase 115's
counterexample is still repaired inside the window
(`expiring_repairs_phase115_within_window`), and a
wider window never names anybody a narrower window
cleared (`expiringClosure_antitone_window`). What
expiry buys is a hard end to staleness: past the
window a certificate pardons nobody
(`expiring_expired_invalid`), Phase 116's minority
pardon is refused once its window closes
(`expiring_stale_small_refused_after_expiry`), and
a future-dated certificate is inert
(`expiring_future_invalid`). What it costs is
persistence in time, proved not hidden: validity
is not persistent across epochs
(`expiring_validity_not_persistent_time`), and once
every window closes the cascade stalls completely
until re-issuance (`expiring_all_expired_stalls`).
Monotonicity is a per-epoch property here; time
itself can retire a live pardon. No window length
is chosen or justified — that is governance. This
phase does not change the installed rule. Honest
scope: modelled ids and epochs, shared roster,
batch rounds, not a gossip schedule or a clock;
installation stays Phase 89's step. Modelled ids,
signature binding, denominator and epoch
authenticity, Sybil resistance and gossip delivery
remain TCB/deployment items — a forged `issued`
epoch is indistinguishable inside this model.
Certificate existence is not liveness. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean`
(1244 theorems, standard axioms only).

## Benchmark Audit Gate (Phase 118)

Phases 106-117 hardened one rule family; this phase
turns back to the measurable claim and attacks its
weakest measurement point, the one both Gemini reviews
of ProofGate-Bench v1 named: zero violations alone
proves nothing, because a system that rejects or stalls
everything also scores zero. Three audit results are
proved in `BenchAuditGate.lean`. First, stall is
invisible to the invariant: an all-unsafe stream ends
exactly where it started (`runGated_eq_of_all_unsafe`)
with zero accepted and all rejected
(`runGatedCounted_all_unsafe`), no-op streams likewise
never move (`runGated_eq_of_all_noop`), and concretely
a stalling inventory stream and a progressing one get
the same invariant-only score, `true`
(`invariant_score_cannot_rank`) — a violations-only
leaderboard ranks the staller equal to the worker.
Second, the invariant is only as good as its spec: the
inventory invariant bounds stock below but not above,
so for any bound `B` one accepted proposal pushes
stock past `B` while staying invariant-true
(`inventory_gaming_unbounded`); spec-gaming is a
spec-completeness failure, invariant quality is TCB,
and no gate theorem substitutes for it. Third, a
progress-aware gate separates them: `stepProgressGated`
accepts only invariant-safe proposals that do not
regress a benchmark-supplied progress measure `μ`; it
preserves the invariant over any stream
(`runProgressGated_preserves`), never decreases `μ`
(`runProgressGated_monotone`), still accepts safe
progressing work (`stepProgressGated_accepts`), and
rejects safe-but-regressing proposals the plain gate
waves through (`stepProgressGated_rejects_regressing`,
concrete separation in
`progress_gate_separates_stall_from_work`). Honest
scope: choosing a `μ` that tracks real feature progress
rather than a gameable proxy is the sealed,
independent-oracle benchmark design that remains
future work; this phase proves the measurement
mechanism, not the measure, and the v1 proposer is
still synthetic, not a frontier LLM. Zero violations
is not progress, and no superiority claim is made
here. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (1257 theorems, standard
axioms only).

## Strict Progress Gate (Phase 119)

Phase 118's progress gate accepts safe proposals
that do not regress `μ` — but non-regression allows
equality, so no-ops are accepted and an
accepted-count (or cost-per-accepted-change) column
can be padded without any progress. Phase 119
proves the hole and its repair in
`StrictProgressGate.lean`. Concretely, with
`μ` = stock, Phase 118's gate accepts `restock 0`,
the plain gate counts three accepted on a stream
with one real change, and a restock/sell cycle
counts two accepted while returning to the start
(`progress_gate_accepts_noop_padding`). The strict
gate accepts iff invariant-safe and `μ` strictly
increases (`stepStrictGated`); it preserves the
invariant over any stream
(`runStrictGated_preserves`), still accepts safe
strictly-progressing work
(`stepStrictGated_accepts`), and rejects unsafe,
regressing, equal-`μ` and no-op proposals
(`stepStrictGated_rejects_unsafe`,
`stepStrictGated_rejects_nonincreasing`,
`stepStrictGated_rejects_noop`). The headline is
the accounting bound `μ s + accepted ≤ μ final`
for any stream and any proposer
(`runStrictGated_progress_bound`): every accepted
proposal buys at least one unit of `μ`, so a
positive accepted count means real progress
(`runStrictGated_accepted_pos_imp_progress`), a run
ending where it started accepted nothing — cycles
cannot be counted as work
(`runStrictGated_no_return`) — and under a `μ` cap
`B`, accepted is at most `B - μ s`
(`runStrictGated_accepted_le_of_mu_bound`).
Honest scope: strictness moves the gaming surface
to `μ` itself, which must still be a sealed,
independent-oracle measure of real feature
progress — benchmark-design future work — and the
v1 proposer is still synthetic, not a frontier LLM.
A strict gate can also reject legitimate equal-`μ`
refactoring; whether `μ` should credit those is not
decided here. Accepted is not progress unless the
gate makes it so, and no superiority claim is made
here. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (1270 theorems, standard
axioms only).

## Cost Progress Gate (Phase 120)

Phases 118-119 made accepted-count honest against a
progress measure `μ`, but left the cost column of the
measurable claim (lower cost per accepted change than
a frontier agent held out) unmodelled: recorded costs
can be gamed by zero-cost proposals that look free,
and nothing stopped spend passing the stated budget.
Phase 120 puts cost inside the gate in
`CostProgressGate.lean`: `stepCostGated` accepts iff
invariant-safe, `μ` strictly increases, cost is
strictly positive, and cost fits the remaining budget,
deducting on acceptance. The headline accounting
(`runCostGated_accounting`) proves for any stream and
any proposer that `μ s + accepted ≤ μ final`,
`accepted ≤ spent`, and `spent + remaining = budget`
— so spend never exceeds budget
(`runCostGated_spent_le_budget`), accepted never
exceeds budget (`runCostGated_accepted_le_budget`),
zero-cost and over-budget proposals are refused
however safe and progressing
(`stepCostGated_rejects_zero_cost`,
`stepCostGated_rejects_over_budget`), affordable real
work is still accepted (`stepCostGated_accepts`), and
zero budget is an exposed hard stall, not free
progress (`runCostGated_zero_budget`; concrete budget
arithmetic in `cost_gate_concrete`). Honest scope:
the cost function is benchmark-supplied like `μ` —
if real proposer calls (tokens, retries, rejected
proposals, charged nothing here) are not priced into
it, the gate faithfully accounts a fictional price;
cost-model completeness is TCB. The v1 proposer is
still synthetic, not a frontier LLM, and no
lower-cost or superiority claim is made. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean`
(1282 theorems, standard axioms only).

## Attempt Cost Gate (Phase 121)

Phase 120 charged only accepted proposals and named
the hole itself: rejected proposals were charged
nothing, so a proposer could spam unbounded failed
attempts — the real tokens and retries a frontier
agent burns — and report a cost-per-accepted-change
pricing only its successes. Phase 121 charges every
considered attempt in `AttemptCostGate.lean`:
`stepAttemptGated` considers an attempt only if it is
positively priced and fits the remaining budget
(zero-priced and over-budget attempts are unconsidered
and uncharged — the budget is a hard wall, not an
overdraft), and a considered attempt pays whether
Phase 119's strict gate accepts or rejects it
(`stepAttemptGated_rejects_but_charges`). The headline
accounting (`runAttemptGated_accounting`) proves for
any stream and any proposer that `μ s + accepted ≤
μ final`, `accepted ≤ attempts`, `attempts ≤ spent`,
and `spent + remaining = budget` — so considered
attempts never exceed the budget itself
(`runAttemptGated_attempts_le_budget`), retry spam is
bounded by what was paid for, affordable real work is
still accepted (`stepAttemptGated_accepts`), and zero
budget considers nothing (`runAttemptGated_zero_budget`).
Concretely (`attempt_gate_concrete`), three oversell
proposals priced at 2 against budget 5 spend 4 with
2 charged attempts and 0 accepted here, versus spend
0 under Phase 120's accepted-only pricing — the
free-retry hole, closed. Honest scope: the attempt
price is benchmark-supplied like `μ` and cost; hidden
retries inside one priced "attempt" would make the
gate account a fictional price, so attempt-cost
completeness is TCB, and proposals generated outside
the gate are bounded only once considered. The v1
proposer is still synthetic, not a frontier LLM, and
no lower-cost or superiority claim is made. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean`
(1295 theorems, standard axioms only).

## Dual-Measure Gate (Phase 122)

Phases 119-121 made accepted-count, cost and attempts
honest against one progress measure `μ`, and each named
the same hole: a proposer can chase `μ` itself. If the
visible measure `μv` is a proxy for the sealed measure
`μs` that actually matters, strict visible progress is
compatible with sealed regression — proved by
construction in `DualMeasureGate.lean`: on inventory,
`reserve 5` strictly increases visible `reserved`
(0 → 5) while sealed available stock `stock - reserved`
falls (10 → 5), and Phase 119's visible-only gate
accepts it (`visible_gate_accepts_sealed_regression`;
over `[reserve 5, reserve 5]` it ends at reserved 10 /
available 0). Phase 122 adds a second veto:
`stepDualGated` accepts iff invariant-safe, `μv`
strictly increases, and `μs` does not regress. For any
stream and any proposer, sealed progress never regresses
over the whole run (`runDualGated_sealed_monotone`), the
Phase 119 accounting bound survives on the visible
measure (`runDualGated_visible_bound`), positive accepted
count means visible progress with no sealed loss
(`runDualGated_accepted_pos_imp`), safe dual-progressing
work is still accepted (`stepDualGated_accepts`), and
sealed-regressing work is refused however good it looks
visibly (`stepDualGated_rejects_sealed_regression`).
Honest scope: this does not choose or seal `μs` — if it
leaks it becomes another visible proxy and gaming moves
one level up; sealing, rotation and independent-oracle
design remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, and no superiority claim
is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (1303 theorems, standard
axioms only).

## Dual-Attempt Gate (Phase 123)

Phase 122 added the sealed veto but left every
rejection free, and a free rejection is an oracle:
each refused proposal tells the proposer something
about the sealed measure `μs`, so unlimited free
probes can extract `μs` by binary search and turn it
back into a visible proxy. Phase 121 charged
attempts, but only against one visible measure, so
its accounting cannot see sealed regression.
Phase 123 composes the two in `DualAttemptGate.lean`:
`stepDualAttemptGated` considers an attempt only if
positively priced and within budget, a considered
attempt pays win or lose, and acceptance requires
Phase 122's dual test (invariant-safe, `μv` strictly
increases, `μs` does not regress). Headline
accounting (`runDualAttemptGated_accounting`), any
stream, any proposer: `μv s + accepted ≤ μv final`,
`μs s ≤ μs final`, `accepted ≤ attempts`,
`attempts ≤ spent`, `spent + remaining = budget` —
so considered probes of the sealed measure never
exceed the budget (`runDualAttemptGated_attempts_le_budget`),
sealed-regressing probes are refused and still pay
(`stepDualAttemptGated_rejects_sealed_but_charges`),
and safe dual-progressing affordable work is still
accepted (`stepDualAttemptGated_accepts`).
Concretely (`dual_attempt_gate_concrete`), three
`reserve 5` probes priced at 2 against budget 5 spend
4 with 2 charged attempts and 0 accepted, versus free
probing under Phase 122. Honest scope: charging
bounds probing, it does not seal `μs` — a large budget
still buys many probes, accepted steps also leak
feedback, and sealing/rotation/oracle design plus
attempt-price completeness remain benchmark TCB. The
v1 proposer is still synthetic, not a frontier LLM,
and no lower-cost or superiority claim is made. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean`
(1313 theorems, standard axioms only).

## Bench Verdict Gate (Phase 124)

Phases 118-123 closed the measurement holes one
column at a time, but the columns still lived in
separate theorems, so a report could quote whichever
flattered it. Phase 124 fixes one pass line in
`BenchVerdictGate.lean`: `benchVerdict k score`
passes iff accepted ≥ k (liveness floor), violations
= 0, spent ≤ budget, attempts ≤ budget, and the
sealed measure did not regress. Every degenerate
strategy fails the same predicate for a proved
reason — reject-all at any positive floor
(`reject_all_fails_verdict`), any violation, over-
budget spend, over-budget probe attempts, and sealed
regression. A pass bounds cost per accepted change
exactly, no division: `spent * k ≤ budget * accepted`
(`verdict_cost_per_accepted`), and verdicts are
monotone in the floor, so floors cannot be shopped
after the fact. Tied to the real gate
(`dual_attempt_verdict_iff_floor`): for any stream,
any proposer and any budget, the Phase 123
dual-attempt run's verdict is equivalent to reaching
the accepted floor — every other clause is discharged
by the earlier accounting, so it passes exactly when
it did real work and stalling never passes.
Concretely (`bench_verdict_concrete`), the gaming
probe stream scores clean on every column except
accepted and fails floor 1; the mixed real-work
stream passes it at the same spend. Honest scope:
this is the ruler, not the measurement — it does not
choose the floor, budget, measures or tasks, and
seals nothing; benchmark design, sealing, rotation
and the independent oracle remain TCB. The v1
proposer is still synthetic, not a frontier LLM, and
no lower-cost or superiority claim is made. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean`
(1324 theorems, standard axioms only).

## Baseline Dominance Gate (Phase 125)

Phase 124 fixed one pass line for one run, but the
measurable claim is comparative — lower cost per
accepted change than a frontier agent held out, same
tasks, same budget — and a single-run verdict does
not stop a comparison being rigged with a bigger
budget or a worse sealed start for the baseline.
Phase 125 defines the only quotable comparison in
`BaselineDominanceGate.lean`: `dominates a b` iff
same budget, same sealed start, accepted no less,
spent/attempts/violations no more, sealed final no
lower. It is a preorder (`dominates_refl`,
`dominates_trans`); unequal budget or sealed start
can never dominate (`dominates_same_budget`,
`dominates_same_sealed_start`); dominating a passing
baseline passes the same floor
(`dominates_verdict_transfer`); and dominance bounds
head-to-head cost per accepted change exactly,
`a.spent * b.accepted ≤ b.spent * a.accepted`
(`dominates_cost_per_accepted`). `strictlyBeats`
(dominance plus a strict edge in accepted or spent)
is irreflexive and acyclic
(`strictlyBeats_irrefl`, `strictlyBeats_no_cycle`),
so "A beats B beats A" is unprovable. Honest scope:
dominance is partial — cheaper-but-less versus
pricier-but-more are incomparable both ways
(`dominance_concrete`, which also shows one real
restock strictly beating one refused sealed probe on
the Phase 123 gate at same budget/start), and no
winner is manufactured between incomparable runs;
any total ranking needs a stated exchange rate, a
benchmark-design choice. This does not run the
baseline: same tasks in practice, sealing, rotation
and the independent oracle remain TCB, the v1
proposer is still synthetic, not a frontier LLM, and
no superiority claim is made — this is the form such
a claim would have to take. Zero `sorry`; axiom
audit in `checks/AxiomAudit.lean` (1335 theorems,
standard axioms only).

## Run Composition Gate (Phase 126)

Phases 124-125 scored one run and compared two, but
the measurable claim is many consecutive dependent
changes, and aggregation is where a long claim gets
rigged: reset the sealed start between segments,
quote summed accepted work against one segment's
budget, or drop a segment's violations. Phase 126
defines the only quotable aggregation in
`RunCompositionGate.lean`: `composeScore a b` sums
accepted, attempts, violations, spent and budget,
sealed start from `a`, sealed final from `b`, and
`chained a b` requires `b` to start exactly where
`a` ended on the sealed measure. Two passing chained
segments compose to a pass at the summed floor
(`verdict_compose`) — the induction step of a long
consecutive claim; a violation in either segment
fails the composite at every floor
(`compose_violation_fails`); grouping cannot change
the total (`compose_assoc`); the empty run is a
two-sided identity; and Phase 125 dominance survives
composing the same segment on either side
(`dominates_compose_left`, `dominates_compose_right`).
Honest scope, proved: an unchained composite can
pass while a segment regressed
(`unchained_hides_regression_concrete`), and even a
chained composite pass does not imply each segment
passed — a mid-run sealed dip can recover
(`compose_pass_not_segment_concrete`) — so the
quotable claim needs every segment's own verdict,
chained; the composite alone proves only totals.
Concretely (`compose_concrete`), a real Phase 123
restock segment chained with a second segment passes
floor 2 at summed spend 4 of summed budget 10.
Segments really running consecutively on dependent
state, sealing, rotation and the independent oracle
remain TCB; the v1 proposer is still synthetic, not
a frontier LLM, and no superiority claim is made.
Zero `sorry`; axiom audit in `checks/AxiomAudit.lean`
(1348 theorems, standard axioms only).

## Segment Chain Gate (Phase 127)

Phase 126 composed two segments, but the measurable
claim is 1,000 consecutive dependent changes, and
aggregation over a long list is where segments get
dropped, reset, or quoted against one segment's
budget. Phase 127 scales composition to any list in
`SegmentChainGate.lean`: `chainScore s l` folds
`composeScore` over the segments from the empty run
at sealed value `s`, and `chainLinked s l` requires
the first segment to start at `s` and every later
segment to start exactly where its predecessor ended
on the sealed measure. Headline (`chain_verdict`, by
induction through `verdict_compose`): a linked chain
whose every segment passes floor `k` passes floor
`l.length * k` as one aggregate, with the claim's
shape as `chain_1000` — 1,000 linked floor-1 segments
compose to a floor-1000 pass. Every counted column
is exactly the sum over segments (`chain_accepted`,
`chain_violations`, `chain_budget`), the sealed start
is `s` (`chain_sealedStart`), a violation in any one
segment fails the whole chain at every floor
(`chain_violation_fails`), and the empty chain passes
no positive floor (`chain_empty_fails`). Honest
scope, proved: without linkage a sealed regression
can still hide inside a passing aggregate
(`unlinked_chain_hides_regression`), so the quotable
claim needs `chainLinked` plus every segment's own
verdict. Concretely (`chain_concrete`), three linked
segments sealed 10 → 15 → 20 → 25 pass floor 3
against summed budget 15. This proves aggregation
arithmetic only: segments really running
consecutively on dependent state, sealing, rotation
and the independent oracle remain TCB, the v1
proposer is still synthetic, not a frontier LLM, and
`chain_1000` is the shape of the claim, not a claim
that 1,000 such segments have been run. No lower-cost
or superiority claim is made. Zero `sorry`; axiom
audit in `checks/AxiomAudit.lean` (1363 theorems,
standard axioms only).

## Held-out Gate (Phase 128)

Phases 124-127 fixed the pass line, the fair
comparison and N-segment aggregation, but none said
which tasks the accepted work was on: a run tuned on
the tasks it is scored on, or counting one easy task
repeatedly, passed every earlier verdict while
measuring nothing held out. Phase 128 adds that
clause in `HeldoutGate.lean`: `heldoutVerdict`
requires the Phase 124 verdict, tuning and held-out
task lists disjoint, and the accepted count witnessed
by that many distinct tasks all drawn from the
held-out list. Proved consequences: the floor can
never exceed the held-out task count
(`heldout_floor_le_length` — a floor-1000 claim needs
≥1,000 distinct held-out tasks), any tuning/held-out
overlap kills the verdict (`overlap_fails_heldout`),
an accepted task outside the held-out list kills it,
and padding the accepted column past the distinct
witness kills it (`padded_accepted_fails`).
Disjointness is symmetric and survives shrinking
either list, and a linked Phase 127 chain with a
distinct held-out witness is a held-out pass at the
summed floor (`chain_heldout_verdict`). Concretely
(`heldout_gate_concrete`), the same clean score
passes plain Phase 124 yet fails held-out under
leakage and under padding. Honest scope: task
identity is a `Nat` label — that labels denote
genuinely different tasks, the witness faithfully
records completions, and tuning never saw held-out
content under another label remain benchmark TCB;
the v1 proposer is still synthetic, not a frontier
LLM, and no lower-cost or superiority claim is made.
Zero `sorry`; axiom audit in `checks/AxiomAudit.lean`
(1375 theorems, standard axioms only).

## Repetition Gate (Phase 129)

Phases 124-128 fixed the pass line, the fair
comparison, N-segment aggregation and held-out
tasks, but none said how many times the run was
repeated: a system run twenty times that passes
once passes every earlier verdict on the quoted
run while measuring luck, not capability. Phase 129
defines the only quotable repetition claim in
`RepetitionGate.lean`: `allRunsVerdict k runs`
requires a non-empty batch in which every run
passes the Phase 124 verdict at floor `k`. One
failing member kills the whole batch
(`failing_member_kills_allRuns`), the empty batch
passes nothing, lowering the floor is the only
preserving direction, batches compose and split
(`allRuns_append`, `allRuns_of_append_left/right`),
and any non-empty subcollection of a passing batch
passes (`allRuns_subset`). Aggregate columns are
forced: batch accepted is at least
`runs.length * k`, batch violations are exactly
zero, and batch spend never exceeds batch budget.
Concretely (`cherry_pick_concrete`), one clean run
plus one violation has a passing member to quote
yet is no all-runs pass, while two clean runs are.
Honest scope: that the batch list contains every
run actually performed, that runs used fresh seeds,
and that `k` was fixed before the batch ran remain
benchmark TCB; every-run-passes is deliberately
strict, and a quantile claim would need its own
predicate. The v1 proposer is still synthetic, not
a frontier LLM, and no lower-cost or superiority
claim is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (1389 theorems, standard
axioms only).


## Paired Trial Gate (Phase 130)

Phases 124-129 closed each measurement hole in
isolation, but combining them naively reopens one
none of them sees: repetition on the same held-out
tasks. After the first trial those tasks have been
seen, so later trials are no longer held out, yet
Phase 128 (one run, one list) and Phase 129 (no
task identity) both still pass; likewise Phase 125
compares single scores, so one quoted winning
pairing could hide losing pairings. Phase 130
defines the combined claim in `PairedTrialGate.lean`:
`pairedVerdict k tuning heldout trials` requires a
non-empty trial list, tuning disjoint from held-out,
every trial's system score a Phase 128 held-out pass
at floor `k` strictly beating that trial's baseline
(same budget, same sealed start), and the
concatenated accepted-task lists duplicate free — no
task counted in two trials. Headline
(`paired_floor_le_heldout`): the held-out list needs
at least `trials.length * k` distinct tasks, so a
repeated floor-1000 claim needs fresh held-out tasks
scaling with the trial count, not one set replayed.
The system runs form a Phase 129 all-runs pass
(`paired_allRuns`); total accepted equals the
distinct accepted-task count and is bounded by the
held-out list; in aggregate the system accepted at
least as much as the baseline while spending no
more, on equal total budget, with zero total
violations. Empty trials, one non-beating or
non-held-out trial, tuning overlap, and reused
accepted tasks each kill the claim — concretely
(`paired_trial_concrete`), two individually clean
baseline-beating trials reusing tasks [1, 2] fail,
while the same scores on disjoint [1, 2] and [3, 4]
pass. Honest scope: same tasks/budget in practice,
faithful accepted-task records, distinct labels
being genuinely unseen tasks, a real frontier
baseline rather than a strawman, and the trial list
containing every trial run remain benchmark TCB; the
v1 proposer is still synthetic, not a frontier LLM,
no such trial has been run against one, and no
lower-cost or superiority claim is made. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean`
(1405 theorems, standard axioms only).

## Pre-registration Gate (Phase 131)

Phase 130 fixed the shape of a quotable comparative
claim, but its parameters — floor, tuning/held-out
split, trial count, per-trial budget — could still
be chosen after seeing results: lower the floor
until runs pass, drop the losing trial, shrink the
held-out list to accepted tasks, or inflate the
budget. Phase 131 binds the claim to a prior
commitment in `PreregistrationGate.lean`: a
`Commitment` records floor, tuning, held-out, exact
trial count and exact per-trial budget, and
`preregisteredVerdict` requires a Phase 130 paired
pass at exactly those parameters, exactly that many
trials, every trial at exactly that budget, and
positive floor and trial count. Proved: wrong trial
count and off-budget trials fail however clean,
total budget is exactly `trialCount * budget`
(`preregistered_total_budget`), the held-out list
needs at least `trialCount * floor` distinct tasks
(`preregistered_floor_le_heldout`), and the claim
contains the all-runs pass with zero total
violations and aggregate spend no more than the
baseline. Concretely (`preregistration_concrete`),
the Phase 130 example passes its honest commitment
yet the same trials fail a 3-trial commitment and a
floor-3 commitment. Honest scope: this binds a
claim to a commitment record, it does not prove the
record predates the trials — timestamping/hashing
it into a public log first, a real frontier
baseline, and all Phase 130 TCB remain benchmark
TCB; the v1 proposer is still synthetic, not a
frontier LLM, and no lower-cost or superiority
claim is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (1417 theorems, standard
axioms only).

## Registry Gate (Phase 132)

Phase 131 bound a claim to one prior commitment
but not to how many commitments were made:
register twenty varying floor, split, trial count
and budget, then quote the one the results happen
to satisfy, and every Phase 131 predicate on the
quoted entry is true while the pass line was
still selected after seeing the data. Phase 132
makes the registry the quotable object in
`RegistryGate.lean`: `registryVerdict entries`
requires a non-empty registry in which every
registered commitment passes Phase 131 on its own
trials. One failing registered commitment kills
the whole registry
(`failing_commitment_kills_registry`), a singleton
registry is exactly Phase 131
(`registry_singleton_iff`), registries compose
and split, and every entry inherits the committed
total budget, the `trialCount * floor` held-out
bound, zero total violations and the all-runs
pass. Concretely (`commitment_shopping_concrete`),
the Phase 131 example passes alone and registered
twice, yet beside a floor-3 commitment on the
same trials the registry fails — a passing member
exists to quote, and it is not quotable. Honest
scope: that the registry contains every commitment
actually registered, that entries were timestamped
into a public log before their trials, that an
abandoned commitment is distinguishable from a
losing one, a real frontier baseline, and all
Phase 130/131 TCB remain benchmark TCB; the v1
proposer is still synthetic, not a frontier LLM,
and no lower-cost or superiority claim is made.
Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (1430 theorems, standard
axioms only).

## Independent Registry Gate (Phase 133)

Phase 132 made the whole registry quotable, but
its own concrete example exposed the next hole:
the same passing entry registered twice passes
`registryVerdict`, so one set of held-out tasks
could be quoted as two replications — after the
first trials those tasks have been seen. A second
cross-entry hole: one entry's tuning list could
contain another entry's held-out tasks, each
entry alone still disjoint from its own held-out
list. Phase 133 adds both clauses in
`IndependentRegistryGate.lean`:
`independentRegistryVerdict` requires a Phase 132
pass, the concatenation of all held-out lists
duplicate free, and all tuning lists disjoint
from all held-out lists. A duplicate registration
claiming any held-out task fails
(`duplicate_entry_kills_independent`), any
cross-entry tuning leak fails
(`cross_tuning_leak_kills`), and the headline
bound sums over the registry
(`independent_floor_sum_le_heldout`): total
`trialCount * floor` over all entries is at most
the number of distinct held-out tasks in the
whole registry, so quotable registrations need
fresh held-out tasks scaling with total committed
work. Independent registries compose across a
disjoint, leak-free seam and restrict to each
non-empty part. Concretely
(`independent_registry_concrete`), the Phase 131
entry beside a fresh entry on held-out tasks
[5, 6, 7, 8] passes, while the same entry twice
and a second entry tuned on the first entry's
held-out task 1 both pass Phase 132 yet fail
here. Honest scope: distinct labels being
genuinely unseen content, tuning never seeing
held-out content under another label, the
registry containing every commitment and being
timestamped before its trials, a real frontier
baseline, and all Phase 130-132 TCB remain
benchmark TCB; the v1 proposer is still
synthetic, not a frontier LLM, and no lower-cost
or superiority claim is made. Zero `sorry`;
axiom audit in `checks/AxiomAudit.lean`
(1444 theorems, standard axioms only).

## Uniform Protocol Gate (Phase 134)

Phase 133 made registrations independent, but an
independent registry can still mix protocols — one
entry at floor 2, another at floor 1, a third at
ten times the budget — and be quoted as "N
registered replications" of one claim. Phase 134
adds `UniformProtocolGate.lean`:
`uniformRegistryVerdict` requires a Phase 133 pass
plus every pair of entries sharing floor, trial
count, and per-trial budget (`sameProtocol`;
held-out lists still differ, as Phase 133 forces).
Two members differing in floor, trial count, or
budget kill the claim
(`heterogeneous_floor_kills` and siblings), and
the aggregate bounds become per-replication
bounds: for any member `e`,
`entries.length * (e.trialCount * e.floor)` is at
most the number of distinct held-out tasks in the
registry (`uniform_floor_bound`), so N quotable
replications of one protocol need fresh held-out
tasks scaling with N, and total committed budget
is exactly
`entries.length * (e.trialCount * e.budget)`
(`uniform_total_budget`). Uniform registries
compose across a disjoint, leak-free,
same-protocol seam and restrict to each non-empty
part. Concretely (`uniform_registry_concrete`),
the Phase 133 two-entry floor-2 registry is
uniform, while replacing the second entry by a
floor-1 entry on the same fresh tasks passes
Phase 133 yet fails here. Honest scope: same
floor/count/budget labels do not prove the same
system, baseline, task distribution, or
difficulty; that, registry completeness and
timestamping, a real frontier baseline, and all
Phase 130-133 TCB remain benchmark TCB; the v1
proposer is still synthetic, not a frontier LLM,
and no lower-cost or superiority claim is made.
Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (1459 theorems, standard
axioms only).

## Identity-Bound Registry Gate (Phase 135)

Phase 134 forced equal floor, trial count, and
budget, but equal protocol numbers do not say
what ran: two entries could be different
systems beating different baselines on
different distributions under different oracles,
quoted as "N replications" of a claim that does
not exist. Phase 135 adds
`IdentityBoundGate.lean`: each entry carries a
`ReplicationIdentity` (system, baseline,
distribution, oracle labels, all non-zero), and
`identifiedRegistryVerdict` requires a Phase
134 uniform pass plus pairwise identical, fully
named identities. Differing in any one label
kills the claim (`different_system_kills` and
siblings), a zero placeholder label kills it
(`zero_system_kills`), every member carries the
identity of any chosen member
(`identified_identity_eq`), and the Phase 134
bounds carry over as bounds on one named
comparison: `entries.length *
(e.trialCount * e.floor)` fresh held-out tasks
(`identified_floor_bound`) bought at exactly
`entries.length * (e.trialCount * e.budget)`
total (`identified_total_budget`). Identified
registries compose across a disjoint, leak-free,
same-protocol, same-identity seam and restrict
to each non-empty part. Concretely
(`identified_registry_concrete`), the Phase 134
two-entry registry under one identity passes,
while changing only the second entry's system
label still passes Phase 134 yet fails here.
Honest scope: equal labels do not prove the same
code, baseline build, difficulty, or grader ran;
binding labels to artefact hashes and checking
the runs used them, registry completeness and
timestamping, a real frontier baseline, and all
Phase 130-134 TCB remain benchmark TCB; the v1
proposer is still synthetic, not a frontier LLM,
and no lower-cost or superiority claim is made.
Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (1475 theorems,
standard axioms only).

## Commit-Order Gate (Phase 136)

Phase 135 bound replications to one named
system, baseline, distribution, and oracle,
but left registry timestamping in the TCB —
and per-entry preregistration alone does not
stop optional stopping across entries: run
replication one, see it pass, then register
replication two; had the first failed, no
second entry would exist. Phase 136 adds
`CommitOrderGate.lean`: each entry carries a
commit tick and a run tick, and
`commitOrderedVerdict` requires a Phase 135
identified pass plus every commit tick
strictly before every run tick in the
registry. A commit at or after its own run
kills the claim (`late_commit_kills`), and so
does a commit at or after any member's run
(`adaptive_registration_kills`) — registering
after an earlier result is exactly the
excluded shape. The Phase 135 bounds carry
over (`commit_ordered_floor_bound`,
`commit_ordered_total_budget`): N
non-adaptively committed replications need
fresh held-out tasks scaling with N, bought
at exactly N times the one protocol price,
with the whole spend committed before the
first run. Registries compose across a seam
where every commit on either side precedes
every run on the other, and restrict to each
non-empty part. Concretely
(`commit_ordered_concrete`), the Phase 135
two-entry registry committed at ticks 1 and 2
with runs at 10 and 11 passes, while moving
only the second commit to tick 10 — when the
first run starts — still passes Phase 135 yet
fails here. Honest scope: ticks are labels;
a real uncontrolled clock, registry
completeness (a discarded registry is
invisible here), artefact-hash binding, a
real frontier baseline, and all Phase 130-135
TCB remain benchmark TCB; the v1 proposer is
still synthetic, not a frontier LLM, and no
lower-cost or superiority claim is made.
Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (1488 theorems,
standard axioms only).

## Artefact-Hash Binding Gate (Phase 137)

Phase 136 forced every commitment to precede
every run, and Phase 135 bound replications to
one named system, baseline, distribution, and
oracle, but artefact-hash binding stayed in
the TCB — labels and ticks do not stop a
swap: commit "system X", then run a tuned
variant or patched grader under the same
labels, and every earlier gate still passes.
Phase 137 adds `HashBoundGate.lean`: each
entry carries a committed artefact hash and a
run artefact hash, and `hashBoundVerdict`
requires a Phase 136 commit-ordered pass plus
every run hash equal to its committed hash and
non-zero. A swapped artefact kills the claim
(`swapped_artefact_kills`), a zero placeholder
hash kills it (`zero_hash_kills`), and the
Phase 136 bounds carry over
(`hash_bound_floor_bound`,
`hash_bound_total_budget`): N hash-bound
replications still need fresh held-out tasks
scaling with N at exactly N times the one
protocol price. Registries compose across the
Phase 136 seam and restrict to each non-empty
part. Concretely (`hash_bound_concrete`), the
Phase 136 two-entry registry with matching
hashes 101 and 102 passes, while changing
only the second run hash to 999 still passes
Phase 136 yet fails here. Honest scope: hashes
are labels; that a hash is a
collision-resistant digest of the actual
artefacts computed by someone the experimenter
does not control, registry completeness, a
real uncontrolled clock, a real frontier
baseline, and all Phase 130-136 TCB remain
benchmark TCB; the v1 proposer is still
synthetic, not a frontier LLM, and no
lower-cost or superiority claim is made.
Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (1501 theorems,
standard axioms only).

## Complete-Registry Gate (Phase 138)

Phase 137 bound each run to its committed
artefact, but registry completeness stayed in
the TCB: every earlier gate quantifies only
over the entries presented, so dropping the
failed replications and presenting the clean
ones still passed. Phase 138 adds
`CompleteRegistryGate.lean`: each entry
carries a sequence index, and
`completeVerdict total entries` requires a
Phase 137 hash-bound pass plus indices exactly
`0 … length-1` in order plus `length = total`,
the count committed before any run. An index
at or past the presented length kills the
claim (`out_of_range_index_kills`), a missing
index below it kills it (`missing_index_kills`),
and presenting a different count than the
committed total kills it (`truncation_kills`).
The Phase 137 bounds carry over
(`complete_floor_bound`,
`complete_total_budget`), two complete
registries compose when the second is shifted
by the first's total (`complete_append_shifted`),
and a complete registry restricts to a
gap-free hash-bound prefix (`complete_prefix`).
Concretely (`complete_concrete`), the Phase 137
registry numbered 0,1 against total 2 passes,
while renumbering the second entry to 2 — the
shape left by dropping entry 1 — still passes
Phase 137 yet fails here, as does presenting
only the first entry against total 2. Honest
scope: indices and total are labels; that the
total was committed beforehand to someone the
experimenter does not control, that indices
were assigned then rather than renumbered
afterwards, a real uncontrolled clock,
collision-resistant hashes, a real frontier
baseline, and all Phase 130-137 TCB remain
benchmark TCB; a wholly discarded registry is
still invisible. The v1 proposer is still
synthetic, not a frontier LLM, and no
lower-cost or superiority claim is made.
Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (1513 theorems,
standard axioms only).

## Anchored-Manifest Gate (Phase 139)

Phase 138 made a presented registry internally
complete against its committed total, but every
check was inside the presented artefact: renumber
a surviving subset, rewrite the total to match, or
substitute artefacts under fresh hashes, and it
still passed. Phase 139 adds
`AnchoredManifestGate.lean`: a manifest — the
`(index, committed artefact hash)` list committed
before any run to a party the experimenter does
not control — and `anchoredVerdict manifest
entries` requires a Phase 138 complete registry
against `manifest.length` presenting exactly that
manifest. Any mismatch kills the claim
(`manifest_mismatch_kills`), every entry's pair
occurs in the manifest
(`anchored_pair_mem_manifest`), the manifest's
indices are forced gap-free with non-zero hashes
(`manifest_indices`, `manifest_hash_nonzero`),
two registries anchored to the same manifest
agree on every index and hash
(`anchored_unique_manifest`), the Phase 138
bounds carry over (`anchored_floor_bound`,
`anchored_total_budget`), and anchored registries
compose under the Phase 138 seam with manifests
concatenating, second shifted
(`anchored_append_shifted`). Concretely
(`anchored_concrete`), the Phase 138 registry
anchors to `[(0,101),(1,102)]`, while swapping
only the two artefact hashes still passes Phase
138 yet fails here. Honest scope: the manifest is
a label list; that it was really committed
beforehand to an independent party, that hashes
are collision-resistant digests of the actual
artefacts, a real uncontrolled clock, a real
frontier baseline, and all Phase 130-138 TCB
remain benchmark TCB; a manifest the experimenter
can rewrite anchors nothing. The v1 proposer is
still synthetic, not a frontier LLM, and no
lower-cost or superiority claim is made. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean`
(1526 theorems, standard axioms only).

## Timestamped-Manifest Gate (Phase 140)

Phase 139 anchored the registry to a manifest
committed outside it, but the manifest carried
no time: run the trials first, see which
artefacts passed, then write a manifest naming
exactly those, and Phase 139 still passed.
Phase 140 adds `TimestampedManifestGate.lean`:
`timestampedVerdict tick manifest entries`
requires a Phase 139 anchored registry plus
the manifest tick strictly before every
entry's commit tick — hence, by Phase 136,
before every run tick (`manifest_before_run`).
A tick at or after any commit kills the claim
(`late_manifest_kills`), as does a tick at or
after any run (`manifest_after_run_kills`);
the manifest stays gap-free
(`timestamped_manifest_indices`), two
registries under one manifest still agree
(`timestamped_unique_manifest`), the Phase 139
bounds carry over (`timestamped_floor_bound`,
`timestamped_total_budget`), and timestamped
registries under one tick compose under the
Phase 139 seam (`timestamped_append_shifted`).
Concretely (`timestamped_concrete`), the
Phase 139 registry (commits at ticks 1 and 2)
passes at manifest tick 0, while tick 1 still
passes Phase 139 anchored yet fails here.
Honest scope: the tick is a label; that it is
a real timestamp from an uncontrolled clock,
that the manifest was lodged then rather than
backdated, that no other manifest was lodged
and discarded, collision-resistant hashes, a
real frontier baseline, and all Phase 130-139
TCB remain benchmark TCB. The v1 proposer is
still synthetic, not a frontier LLM, and no
lower-cost or superiority claim is made. Zero
`sorry`; axiom audit in
`checks/AxiomAudit.lean` (1539 theorems,
standard axioms only).

## Lodged-Manifests Gate (Phase 141)

Phase 140 judged only the one manifest
presented: lodge many manifests early, run
the trials, then present the single manifest
matching the passing artefacts and discard
the rest, and Phase 140 still passed. Phase
141 adds `LodgedManifestsGate.lean`:
`lodgedVerdict lodged entries` requires a
non-empty lodged list where every
`(tick, manifest)` lodgement is a Phase 140
timestamped verdict for the same entries. One
failing lodgement kills the claim
(`discarded_manifest_kills`), all lodged
manifests are forced identical
(`lodged_manifests_agree`), every lodgement
precedes every commit and run
(`lodged_before_commit`, `lodged_before_run`),
a singleton is exactly Phase 140
(`lodged_singleton_iff`), the Phase 140
bounds carry over (`lodged_floor_bound`,
`lodged_total_budget`), and lodged lists
compose by append and restrict to sublists.
Concretely (`lodged_concrete`), the Phase 140
registry passes with its manifest lodged
twice at tick 0, while adding one lodgement
at tick 1 kills the claim here even though
presenting only the tick-0 manifest still
passes Phase 140. Honest scope: the lodged
list is a label list; that it is really the
complete list lodged with an independent
party, that nothing was lodged off-list or
with a second party and discarded, real
uncontrolled-clock timestamps,
collision-resistant hashes, a real frontier
baseline, and all Phase 130-140 TCB remain
benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, and no
lower-cost or superiority claim is made. Zero
`sorry`; axiom audit in
`checks/AxiomAudit.lean` (1552 theorems,
standard axioms only).

## Multi-Party Gate (Phase 142)

Phase 141 judged the whole lodged list, but
only one party's list: lodge variant manifests
with several parties, run the trials, then
present the single party whose list matches the
passing artefacts and discard the other parties,
and Phase 141 still passed. Phase 142 adds
`MultiPartyGate.lean`: `multiPartyVerdict
parties entries` requires two entries with
distinct party ids and every `(partyId, lodged)`
pair a Phase 141 lodged verdict for the same
entries. One failing party kills the claim
(`failing_party_kills`), a single party or the
same party listed twice fails
(`multi_party_singleton_fails`,
`multi_party_same_party_fails`), manifests agree
across parties (`multi_party_manifests_agree`),
every lodgement at every party precedes every
commit and run (`multi_party_before_commit`,
`multi_party_before_run`), the Phase 141 bounds
carry over (`multi_party_floor_bound`,
`multi_party_total_budget`), and party lists
compose by append and restrict to sublists
keeping two distinct parties. Concretely
(`multi_party_concrete`), the Phase 141 registry
passes lodged at tick 0 with two distinct
parties, while a second party holding a tick-1
lodgement kills the claim here even though the
first party alone still passes Phase 141.
Honest scope: party ids and lodged lists are
labels; that ids are really independent parties
rather than one experimenter under two names,
that the party list is complete with no off-list
party holding a discarded manifest, complete
lodged lists, real uncontrolled-clock
timestamps, collision-resistant hashes, a real
frontier baseline, and all Phase 130-141 TCB
remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, and no lower-cost
or superiority claim is made. Zero `sorry`;
axiom audit in `checks/AxiomAudit.lean` (1566
theorems, standard axioms only).

## Roster-Bound Gate (Phase 143)

Phase 142 judged every party presented, but
the party list itself was chosen by the
presenter: lodge variant manifests with
parties 1, 2 and 3, run the trials, then
present only parties 1 and 2 and discard
party 3, and Phase 142 still passed. Phase
143 adds `RosterBoundGate.lean`:
`rosterBoundVerdict roster parties entries`
requires a Phase 142 multi-party verdict,
presented party ids exactly the committed
`roster` in order, and `roster`
duplicate-free. Any mismatch kills the claim
(`roster_mismatch_kills`), as do a missing
roster party (`missing_party_kills`), an
extra off-roster party (`extra_party_kills`)
and a duplicated roster id
(`duplicate_roster_kills`); presented ids are
duplicate-free, the roster contains two
distinct parties, manifests agree across
parties, every lodgement precedes every
commit and run, the Phase 142 bounds carry
over (`roster_bound_floor_bound`,
`roster_bound_total_budget`), and disjoint
rosters compose by append
(`roster_bound_append`). Concretely
(`roster_bound_concrete`), the Phase 142
registry passes against roster `[1, 2]`,
while roster `[1, 2, 3]` — the shape left by
discarding party 3 — still passes Phase 142
yet fails here, as does roster `[1, 1]`.
Honest scope: the roster is a label list;
that it was really committed beforehand to an
independent party, that ids are really
independent parties, that no party was lodged
with off-roster, complete lodged lists, real
uncontrolled-clock timestamps,
collision-resistant hashes, a real frontier
baseline, and all Phase 130-142 TCB remain
benchmark TCB; a roster the experimenter can
rewrite binds nothing. The v1 proposer is
still synthetic, not a frontier LLM, and no
lower-cost or superiority claim is made. Zero
`sorry`; axiom audit in
`checks/AxiomAudit.lean` (1583 theorems,
standard axioms only).

## Anchored Roster Gate (Phase 144)

Phase 143 bound the presented parties to a
committed roster, but the roster was still a
label supplied at presentation time: lodge
with parties 1, 2 and 3, discard party 3,
then present roster `[1, 2]` written after
the fact, and Phase 143 still passed. Phase
144 adds `AnchoredRosterGate.lean`:
`anchoredRosterVerdict anchorTick roster
parties entries` requires a Phase 143 verdict
and `anchorTick` no later than every
lodgement tick at every roster party, so the
roster predates the lodgements and cannot be
trimmed to the survivors. A late anchor kills
the claim (`late_anchor_kills`), the anchor
precedes every commit and run, manifests
agree, ids stay duplicate-free, the Phase 143
bounds carry over, anchored lists compose by
append at a shared tick over disjoint
rosters, and moving the anchor earlier
preserves the claim (`anchored_roster_mono`).
Concretely (`anchored_roster_concrete`), the
Phase 143 registry passes anchored at tick 0
against roster `[1, 2]`, while anchor tick 1
still passes Phase 143 yet fails here. Honest
scope: anchor tick and roster are labels; that
the roster really was committed at that tick
to an uncontrolled party, a real uncontrolled
clock, really independent parties, no
off-roster lodgement, complete lodged lists,
collision-resistant hashes, a real frontier
baseline, and all Phase 130-143 TCB remain
benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, and no
lower-cost or superiority claim is made. Zero
`sorry`; axiom audit in
`checks/AxiomAudit.lean` (1596 theorems,
standard axioms only).

## Roster-Hash Gate (Phase 145)

Phase 144 anchored the roster in time, but the
anchor was only a tick: nothing bound that tick
to the roster's contents. Anchor "a roster" at
tick 0, lodge with parties 1, 2 and 3, discard
party 3, then present roster `[1, 2]` claiming
it is the anchored one — the tick is early, so
Phase 144 still passed. Phase 145 adds
`RosterHashGate.lean`: `rosterHashVerdict
anchorTick committedHash roster parties entries`
requires a Phase 144 verdict, `rosterHash
roster = committedHash` for a fixed polynomial
fold over the roster ids (membership and order
both feed the digest), and `committedHash ≠ 0`.
A roster hashing to anything else kills the
claim (`swapped_roster_kills`), as does the zero
placeholder (`zero_roster_hash_kills`); two
presentations under one committed hash present
equal digests (`roster_hash_unique_digest`), the
anchor still precedes every commit and run,
manifests agree, ids stay duplicate-free, the
Phase 144 bounds carry over, and moving the
anchor earlier preserves the claim
(`roster_hash_mono`). Concretely
(`roster_hash_concrete`), the Phase 144 registry
passes under the true hash of `[1, 2]` (6792),
while the same parties, entries and anchor tick
under committed hash 6793 — the shape left by
anchoring one roster and presenting another —
still passes Phase 144 yet fails here.
Honest scope: `rosterHash` is a toy polynomial
fold, not a collision-resistant digest; that the
committed hash really was published at the anchor
tick to an uncontrolled party, a real uncontrolled
clock, really independent parties, no off-roster
lodgement, complete lodged lists,
collision-resistant artefact hashes, a real
frontier baseline, and all Phase 130-144 TCB
remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, and no lower-cost
or superiority claim is made. Zero `sorry`;
axiom audit in `checks/AxiomAudit.lean` (1610
theorems, standard axioms only).

## Bounded-Roster Gate (Phase 146)

Phase 145 bound the presented roster to a
committed hash, but `rosterHash` feeds unbounded
digits `x + 1` into a base-31 fold, so a digit
can carry: `rosterHash [1, 2] = 6792` and
`rosterHash [0, 33] = 6792`. Two different
rosters, one committed hash — Phase 145 pinned a
digest, not a roster. Phase 146 adds
`BoundedRosterGate.lean`: `boundedRosterVerdict
anchorTick committedHash committedLength roster
parties entries` requires a Phase 145 verdict,
every roster id `< 30` (digits `1..30`, strictly
below the base, so no carry), and
`roster.length = committedLength`. Under that
bound the digest is injective at fixed length
(`rosterHash_inj_of_bounded`, by peeling the last
digit with `% 31` and the prefix hash with
`/ 31`), so two bounded presentations under one
committed hash and length present the identical
roster (`bounded_roster_unique`) — stronger than
Phase 145's equal-digests. An id `≥ 30` kills the
claim (`unbounded_id_kills`), as does a length
mismatch (`roster_length_mismatch_kills`); the
anchor still precedes every commit and run,
manifests agree, ids stay duplicate-free, the
Phase 145 bounds carry over, and moving the
anchor earlier preserves the claim
(`bounded_roster_mono`). Concretely
(`bounded_roster_concrete`), the Phase 145
registry passes bounded under hash 6792 at length
2, while the colliding roster `[0, 33]` hashes
to the same 6792 yet fails here, as does the true
roster at committed length 3. Honest scope: ids
are labels; that the committed hash and length
really were published at the anchor tick to an
uncontrolled party, a real uncontrolled clock,
really independent parties, no off-roster
lodgement, complete lodged lists,
collision-resistant artefact hashes, a real
frontier baseline, and all Phase 130-145 TCB
remain benchmark TCB, and the `< 30` bound caps
this gate at 30 distinct party ids. The v1
proposer is still synthetic, not a frontier LLM,
and no lower-cost or superiority claim is made.
Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (1626 theorems,
standard axioms only).

## Wide-Roster Gate (Phase 147)

Phase 146 made the roster digest injective, but
only by capping every party id below 30 — the
fixed base 31 leaves no room for a larger id, so
a registry with 31+ parties, or one party with
id 33, cannot use the gate at all. Phase 147
commits the base itself. `WideRosterGate.lean`
adds `wideHash base roster` (the same polynomial
fold with `base` in place of 31) and
`wideRosterVerdict anchorTick committedBase
committedHash committedLength roster parties
entries`: a Phase 144 anchored-roster verdict,
`wideHash committedBase roster = committedHash`,
a non-zero committed hash, every digit `x + 1`
strictly below the committed base (no digit can
carry, at any base), and `roster.length =
committedLength`. Injectivity generalises:
`wideHash_inj_of_bounded` peels the last digit
with `% base` and the prefix hash with `/ base`
for every base, so two wide presentations under
one committed base, hash and length present the
identical roster (`wide_roster_unique`) — ids up
to `committedBase - 2`, unbounded as the base
grows. A digit reaching the base kills the claim
(`digit_at_base_kills`), as do a hash mismatch,
the zero placeholder and a length mismatch; the
anchor still precedes every commit and run,
manifests agree, ids stay duplicate-free, the
Phase 144 bounds carry over, and moving the
anchor earlier preserves the claim
(`wide_roster_mono`). Phase 146 is the base-31
special case (`wideHash_31`,
`bounded_roster_of_wide_31`). Concretely
(`wide_roster_concrete`), the Phase 144 registry
passes wide under base 100, hash 70203, length
2; `[0, 33]`, which collided with `[1, 2]` under
base 31, hashes to 70134 at base 100 and fails
under the committed 70203; base 3 is too narrow
for `[1, 2]` (digit 3 would carry) and fails at
any committed hash. Honest scope: `wideHash` is
still a toy polynomial fold, not a
collision-resistant digest — a larger base only
widens the id range and buys no collision
resistance. That the committed base, hash and
length really were published at the anchor tick
to an uncontrolled party, a real uncontrolled
clock, really independent parties, no
off-roster lodgement, complete lodged lists,
collision-resistant artefact hashes, a real
frontier baseline, and all Phase 130-146 TCB
remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, and no
lower-cost or superiority claim is made. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean`
(1646 theorems, standard axioms only).

## Length-Free Roster Gate (Phase 148)

Phase 147 pinned the roster with three committed
values — base, hash and length. Phase 148 audits
which commitments are load-bearing. The length is
not: at any base `≥ 2` with every digit below the
base, a length-`n` roster's wide hash lies in
`[7 * base^n, 8 * base^n)` (`wideHash_bounds`),
and those intervals are disjoint across lengths,
so equal hashes force equal lengths
(`wideHash_length_eq_of_bounded`) and the digest
is injective across all lengths at a fixed base
(`wideHash_inj_of_bounded_any_length`).
`LengthFreeRosterGate.lean` adds
`lengthFreeRosterVerdict anchorTick committedBase
committedHash roster parties entries` with no
committed length: two length-free presentations
under one committed base and hash present the
identical roster (`length_free_unique`), Phase 147
is recovered by committing the presented length
(`wide_of_length_free`), and every wide verdict is
length-free (`length_free_of_wide`). The base, by
contrast, is load-bearing, proved adversarially:
`cross_base_collision` exhibits `[1, 2]` at base
100 and `[202]` at base 10000, each digit-bounded
at its own base, both hashing to 70203 — drop the
base commitment and one hash pins nothing. A digit
reaching the base, a swapped roster (including a
different-length one, caught by magnitude) and the
zero placeholder still kill the claim; the anchor
still precedes every commit and run, manifests
agree, ids stay duplicate-free, the Phase 144
bounds carry over, and moving the anchor earlier
preserves the claim (`length_free_mono`).
Concretely (`length_free_concrete`), the Phase 144
registry passes length-free under base 100, hash
70203, while `[1]` (hash 702) and `[0, 33]` fail.
Honest scope: `wideHash` is still a toy polynomial
fold, not a collision-resistant digest, and length
recovery is a magnitude argument about this fold,
not a security property. That the committed base
and hash really were published at the anchor tick
to an uncontrolled party, a real uncontrolled
clock, really independent parties, no off-roster
lodgement, complete lodged lists,
collision-resistant artefact hashes, a real
frontier baseline, and all Phase 130-147 TCB
remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, and no lower-cost
or superiority claim is made. Zero `sorry`; axiom
audit in `checks/AxiomAudit.lean` (1670 theorems,
standard axioms only).

## Lodged-Commitment Gate (Phase 149)

Phase 148 pinned the roster relative to a
committed base and hash, but those values were
free parameters of the verdict — nothing said
they were fixed before the presentation. Phase
149 proves that hole adversarially first:
`length_free_posthoc_fittable` shows every
anchored roster is a Phase 148 verdict for some
base and hash chosen after the roster is known
(pick a base above every digit, hash the roster
you have), so the bare parameters pin nothing.
`LodgedCommitmentGate.lean` therefore adds the
lodged record: `lodgedCommitmentVerdict
anchorTick committedBase committedHash roster
parties entries commitments` requires a Phase
148 verdict, commitment party ids exactly
`roster`, every lodgement tick no later than
the anchor tick, and every lodged base and hash
equal to the presented ones. Two presentations
sharing the same lodged record present the
identical roster whatever parameters each
presenter chose (`lodged_commitment_unique`) —
the record fixes the base and hash. A late
lodgement (`late_commitment_kills`), a lodged
base or hash mismatch, and a missing or extra
party commitment each kill the claim while the
same registry still passes Phase 148; every
lodgement precedes every commit and run, the
Phase 144 bounds carry over, and moving the
anchor earlier preserves the claim only down
to the latest lodgement tick
(`lodged_commitment_mono`). Concretely
(`lodged_commitment_concrete`), the Phase 148
registry passes lodged under base 100, hash
70203 with both parties lodging at tick 0,
while a tick-1 lodgement, a lodged hash of
70204, or a missing party-2 commitment fail.
Honest scope: that the record really was lodged
at those ticks with uncontrolled parties, no
off-record commitment, a real uncontrolled
clock, really independent parties, complete
lodged lists, collision-resistant artefact
hashes, a real frontier baseline, and all
Phase 130-148 TCB remain benchmark TCB;
`wideHash` is still a toy polynomial fold, not
a collision-resistant digest. The v1 proposer
is still synthetic, not a frontier LLM, and no
lower-cost or superiority claim is made. Zero
`sorry`; axiom audit in
`checks/AxiomAudit.lean` (1689 theorems,
standard axioms only).

## Quorum-Commitment Gate (Phase 150)

Phase 149 required every roster party to lodge
the committed base and hash. Phase 150 audits
which part of that is load-bearing: only
nonemptiness. `QuorumCommitmentGate.lean` adds
`quorumCommitmentVerdict anchorTick
committedBase committedHash roster parties
entries commitments`: a Phase 148 verdict, a
nonempty lodged record, every lodger on-roster,
every lodgement no later than the anchor tick,
and every lodged base and hash equal to the
presented ones. One lodgement already fixes the
base and hash, so two presentations sharing the
same record present the identical roster
(`quorum_commitment_unique`), a single on-roster
lodgement makes the whole claim
(`single_lodgement_suffices`), every Phase 149
verdict is a quorum verdict
(`quorum_of_lodged_commitment`), and full
coverage recovers Phase 149 exactly
(`lodged_of_quorum_commitment_full`) — full
coverage adds coverage, not pinning strength.
Nonemptiness is load-bearing, proved
adversarially: with an empty record any two
anchored rosters each fit some base and hash
chosen after the fact
(`empty_commitments_posthoc`), so an empty
record is rejected outright
(`empty_commitments_kills`). An off-roster
lodger, a late lodgement, and a lodged base or
hash mismatch each still kill the claim; every
lodgement precedes every commit and run, the
Phase 144 bounds carry over, and moving the
anchor earlier preserves the claim down to the
latest lodgement tick (`quorum_commitment_mono`).
Concretely (`quorum_commitment_concrete`), the
Phase 148 registry passes quorum under base 100,
hash 70203 with only party 1's tick-0 lodgement
— a record Phase 149 rejects — while an empty
record, an off-roster party-3 lodgement, and a
late party-1 lodgement fail. Honest scope: that
the record really was lodged at those ticks with
uncontrolled parties, no off-record commitment,
a real uncontrolled clock, really independent
parties, no off-roster lodgement, complete
lodged lists, collision-resistant artefact
hashes, a real frontier baseline, and all
Phase 130-149 TCB remain benchmark TCB;
`wideHash` is still a toy polynomial fold, not
a collision-resistant digest. The v1 proposer is
still synthetic, not a frontier LLM, and no
lower-cost or superiority claim is made. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean`
(1709 theorems, standard axioms only).

## Overlap-Commitment Gate (Phase 151)

Phase 150 proved uniqueness when two quorum
presentations share the *same* lodged record.
Phase 151 proves the sharp form: one lodgement
in common is enough. `OverlapCommitmentGate.lean`
shows a shared commitment forces the presented
base and hash to agree
(`quorum_shared_params_agree`) and the rosters
to be identical (`quorum_unique_of_shared`,
`quorum_unique_of_overlap`), whatever else each
record contains and whatever anchor each
presenter chose. Dropping lodgements cannot
unpin a presentation (`quorum_of_subrecord`:
any nonempty subrecord is still a quorum
record), adding matching on-roster lodgements
preserves it (`quorum_extend`), and the literal
overlap of the two records is itself a quorum
record for both (`quorum_overlap_record`),
reducing overlap to Phase 150's same-record
case. Overlap is exactly the boundary, proved
adversarially: two different anchored rosters
can each be fitted after the fact with a
singleton lodged record, and those records are
automatically disjoint
(`disjoint_records_can_pin_different`) — so
"each side lodged something" pins nothing;
only a lodgement in common does. Equivalently,
quorum presentations of different rosters always
have disjoint records
(`quorum_disjoint_of_ne_roster`). Concretely
(`overlap_commitment_concrete`), the Phase 148
registry passes with the full two-party record,
with only party 2's lodgement, and with only
party 1's. Honest scope: that the shared
lodgement really was lodged at that tick with
an uncontrolled party, no off-record commitment,
a real uncontrolled clock, really independent
parties, complete lodged lists,
collision-resistant artefact hashes, a real
frontier baseline, and all Phase 130-150 TCB
remain benchmark TCB; `wideHash` is still a toy
polynomial fold, not a collision-resistant
digest. The v1 proposer is still synthetic, not
a frontier LLM, and no lower-cost or superiority
claim is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (1718 theorems,
standard axioms only).

## Chain-Commitment Gate (Phase 152)

Phase 151 proved one lodgement in common pins two quorum
presentations to the same roster, and disjoint records
pin nothing against each other. Phase 152 proves the
relay form: `ChainCommitmentGate.lean` packages a
presentation with its verdict (`QuorumPresentation`),
defines overlap between presentations and a chain where
every consecutive pair overlaps, and proves every member
of a chain is pinned to the head's roster, base and hash
(`chain_mem_eq_head`), so any two members present the
identical roster and parameters (`chain_all_roster_eq`,
`chain_all_params_eq`) even when their own records are
disjoint — direct overlap between the compared
presentations is not needed, intermediaries carry the
pin across any distance. Suffixes of a chain are chains
(`chain_tail`), prepending an overlapping presentation
extends the relay (`chain_cons`), and a two-presentation
list is a chain exactly when the pair overlaps
(`chain_two_iff_overlap`). The boundary is exact, proved
adversarially: one gap breaks the relay — two anchored
rosters that differ admit quorum presentations that
neither overlap nor form a chain
(`gap_can_pin_different`), so the pin travels only along
unbroken overlap links. Concretely
(`chain_relay_concrete`), the Phase 148 registry
presented with only party 1's lodgement, then both, then
only party 2's, forms a chain whose ends share no
lodgement yet are pinned to the same roster; deleting
the middle leaves Phase 151's disjoint unpinned pair.
Honest scope: that every shared lodgement really was
lodged at that tick with an uncontrolled party, no off-
record commitment, really independent intermediaries
rather than one party presenting repeatedly, a real
uncontrolled clock, complete lodged lists, collision-
resistant artefact hashes, a real frontier baseline, and
all Phase 130-151 TCB remain benchmark TCB; `wideHash`
is still a toy polynomial fold, not a collision-
resistant digest. The v1 proposer is still synthetic,
not a frontier LLM, and no lower-cost or superiority
claim is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (1731 theorems, standard axioms
only).

## Connected-Commitment Gate (Phase 153)

Phase 152 proved a chain of overlapping quorum
presentations pins every member to one roster,
base and hash. Phase 153 takes the closure:
`ConnectedCommitmentGate.lean` defines
`OverlapLinked` — a finite relay of overlap
links — and proves linked presentations always
agree on roster, base and hash (`linked_eq`),
that linking is reflexive, symmetric and
transitive (`linked_equivalence`), so
presentations partition into connected
components each carrying exactly one roster and
parameter pair (`component_unique`), and that
the closure is exactly Phase 152 chain
membership from the head (`linked_iff_chain`):
every relay is a chain and every chain is a
relay, nothing more. The boundary is exact,
proved adversarially: different rosters are
never linked by a relay of any length through
any intermediaries (`ne_roster_not_linked`),
and the Phase 152 gap pair admits no relay at
all (`gap_not_linked`) — components for
different rosters are genuinely disjoint.
Concretely (`linked_concrete`), the Phase 148
registry presented with only party 1's
lodgement and only party 2's shares no
lodgement between the ends, yet the ends are
linked through the full record. Honest scope:
that every shared lodgement really was lodged
at that tick with an uncontrolled party, no
off-record commitment, really independent
intermediaries rather than one party presenting
repeatedly, a real uncontrolled clock, complete
lodged lists, collision-resistant artefact
hashes, a real frontier baseline, and all
Phase 130-152 TCB remain benchmark TCB;
`wideHash` is still a toy polynomial fold, not
a collision-resistant digest. The v1 proposer
is still synthetic, not a frontier LLM, and no
lower-cost or superiority claim is made. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean`
(1746 theorems, standard axioms only).

## Bridge-Commitment Gate (Phase 154)

Phase 153 proved linked presentations agree on
roster, base and hash. Phase 154 proves the
converse: `BridgeCommitmentGate.lean` constructs
an explicit bridge — the later-anchor presentation
hosting the union of both lodged records
(`bridgePresentation`) — and proves it overlaps
both ends whenever the two agree on roster, base
and hash, whatever their anchors, parties, entries
or records (`bridge_exists_of_eq`). So agreement
on the triple always links (`linked_of_eq`),
linking is exactly triple equality
(`linked_iff_eq`: Phase 153's components are
precisely the fibres of (roster, base, hash),
neither smaller nor larger), and one intermediary
always suffices — any relay collapses to at most
two links (`two_link_relay`). The boundary is
exact in every coordinate: differing base or hash
each alone makes linking impossible by any relay
(`ne_base_not_linked`, `ne_hash_not_linked`,
joining Phase 153's roster case). Concretely
(`bridge_concrete`), the Phase 148 registry
presented with only party 1's lodgement and only
party 2's has disjoint records yet admits a
single bridge overlapping both. Honest scope: the
bridge is a constructed presentation, not evidence
any real party presented the union record; that
every lodgement really was lodged at that tick
with an uncontrolled party, no off-record
commitment, really independent intermediaries
rather than one party presenting repeatedly, a
real uncontrolled clock, complete lodged lists,
collision-resistant artefact hashes, a real
frontier baseline, and all Phase 130-153 TCB
remain benchmark TCB; `wideHash` is still a toy
polynomial fold, not a collision-resistant
digest. The v1 proposer is still synthetic, not
a frontier LLM, and no lower-cost or superiority
claim is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (1756 theorems, standard
axioms only).

## Finite-Hub Gate (Phase 155)

Phase 154 proved two presentations agreeing on
roster, base and hash admit one bridge
overlapping both. Phase 155 generalises the
bridge from a pair to any finite family:
`FiniteHubGate.lean` proves any nonempty list
of presentations pairwise agreeing on the
triple admits a single hub overlapping every
member at once (`finite_family_hub`) — the
latest-anchor member hosts the union of all
records (`hubPresentation`,
`exists_max_anchor_member`), so a whole finite
component is pinned by one presentation, not
merely pairwise by relays, however disjoint
the members' records are. The characterisation
is exact (`finite_family_hub_iff`): a nonempty
family admits a common hub iff its members
pairwise agree on roster, base and hash;
across fibres no hub exists
(`no_common_hub_of_ne`,
`ne_hash_no_common_hub`). Concretely
(`hub_concrete`), the Phase 148 registry
presented with only party 1's lodgement and
only party 2's has disjoint records yet admits
a hub whose record is exactly the two
lodgements together. Honest scope: the hub is
a constructed presentation, not evidence any
real party presented the union record; that
every lodgement really was lodged at that tick
with an uncontrolled party, no off-record
commitment, really independent intermediaries
rather than one party presenting repeatedly, a
real uncontrolled clock, complete lodged lists,
collision-resistant artefact hashes, a real
frontier baseline, and all Phase 130-154 TCB
remain benchmark TCB; `wideHash` is still a toy
polynomial fold, not a collision-resistant
digest. The v1 proposer is still synthetic, not
a frontier LLM, and no lower-cost or
superiority claim is made. Zero `sorry`; axiom
audit in `checks/AxiomAudit.lean` (1765
theorems, standard axioms only).

## Hub-Composition Gate (Phase 156)

Phase 155 gave every nonempty family in one
fibre a single hub carrying the union record.
Phase 156 proves hubs compose:
`HubCompositionGate.lean` shows a hub whose
record contains another presentation's whole
nonempty record overlaps it
(`overlap_of_record_subset`), so a family's
hub overlaps the hub of any nonempty subfamily
(`subfamily_hub_overlap`) — refining or
coarsening the family never breaks the pin.
Two families in one fibre admit a joint hub
for their concatenation whose record is exactly
the two union records appended, overlapping
every member of both and each family's own hub
(`two_family_joint_hub`): separately computed
hubs merge after the fact with no record lost
or invented. The boundary is exact: if any
member of one family disagrees on roster, base
or hash with any member of the other, no
presentation overlaps every member of both
(`cross_fibre_no_joint_hub`), and the two
families' own hubs admit no common hub either
(`cross_fibre_hubs_no_common_hub`) — composition
is possible precisely inside one fibre, never
across fibres, and cannot be rescued one level
up. Concretely (`joint_hub_concrete`), the
disjoint party-1 and party-2 presentations of
Phase 148 as singleton families admit a joint
hub whose record is exactly the two lodgements.
Honest scope: every hub is a constructed
presentation, not evidence any real party
presented a union or joint record; that every
lodgement really was lodged at that tick with
an uncontrolled party, no off-record
commitment, really independent intermediaries,
a real uncontrolled clock, complete lodged
lists, collision-resistant artefact hashes, a
real frontier baseline, and all Phase 130-155
TCB remain benchmark TCB; `wideHash` is still
a toy polynomial fold, not a
collision-resistant digest. The v1 proposer is
still synthetic, not a frontier LLM, and no
lower-cost or superiority claim is made. Zero
`sorry`; axiom audit in
`checks/AxiomAudit.lean` (1773 theorems,
standard axioms only).

## Iterated-Hub Gate (Phase 157)

Phase 156 composed two families. Phase 157
iterates composition to any list of families:
`IteratedHubGate.lean` shows a list of families
whose flattened members are nonempty and
pairwise agree on roster, base and hash admits
one joint hub overlapping every member of every
family, whose record is exactly the
concatenation of the families' union records
(`iterated_family_hub`) — grouping first and
merging hubs afterwards loses and invents
nothing. Individual families may be empty; only
the flattened total must be nonempty
(`iterated_hub_empty_piece`), so a partition
with an empty piece still composes. The
characterisation is exact
(`iterated_family_hub_iff`): a joint hub exists
iff all members across all families pairwise
agree. Across fibres regrouping cannot rescue
composition: if a member of one family
disagrees on the triple with a member of
another, no presentation overlaps every member
of every family (`cross_family_no_iterated_hub`).
Concretely (`iterated_hub_concrete`), the
disjoint party-1 and party-2 presentations of
Phase 148, grouped as `[[p], [], [q]]`, admit a
joint hub whose record is exactly the two
lodgements. Honest scope: every hub is a
constructed presentation, not evidence any real
party presented a union or joint record; that
every lodgement really was lodged at that tick
with an uncontrolled party, no off-record
commitment, really independent intermediaries,
a real uncontrolled clock, complete lodged
lists, collision-resistant artefact hashes, a
real frontier baseline, and all Phase 130-156
TCB remain benchmark TCB; `wideHash` is still a
toy polynomial fold, not a collision-resistant
digest. The v1 proposer is still synthetic, not
a frontier LLM, and no lower-cost or
superiority claim is made. Zero `sorry`; axiom
audit in `checks/AxiomAudit.lean` (1781
theorems, standard axioms only).

## Regrouping-Hub Gate (Phase 158)

Phase 157 composed any list of families into
one joint hub. Phase 158 pins down that grouping
is presentational, not substantive:
`RegroupHubGate.lean` shows permuting the
flattened member list permutes the union record
and nothing else (`perm_flatMap_record`), so any
two groupings of the same members admit joint
hubs whose records are permutations of each
other, with equal length and equal count of
every lodgement (`regroup_hub_perm`). Accounting
is exact: the hub record's length is the sum of
all member record lengths (`hub_record_length`),
and every member's whole record fits inside the
hub (`member_length_le_hub`) — composition
drops, duplicates and invents nothing.
Regrouping cannot manufacture agreement either:
if two members disagree on roster, base or hash,
every regrouping of the same members admits no
joint hub (`regroup_no_rescue`). Concretely
(`regroup_hub_concrete`), the disjoint party-1
and party-2 presentations grouped as `[[p],[q]]`
and as `[[q],[p]]` admit hubs carrying exactly
the two lodgements in opposite orders, each of
length two. Honest scope: every hub is a
constructed presentation, not evidence any real
party presented a union or joint record; that
every lodgement really was lodged at that tick
with an uncontrolled party, no off-record
commitment, really independent intermediaries,
a real uncontrolled clock, complete lodged
lists, collision-resistant artefact hashes, a
real frontier baseline, and all Phase 130-157
TCB remain benchmark TCB; `wideHash` is still
a toy polynomial fold, not a
collision-resistant digest. The v1 proposer is
still synthetic, not a frontier LLM, and no
lower-cost or superiority claim is made. Zero
`sorry`; axiom audit in
`checks/AxiomAudit.lean` (1788 theorems,
standard axioms only).

## Duplicate-Hub Gate (Phase 159)

Phase 158 pinned regrouping invariance with
exact record accounting. Phase 159 closes the
replay hole in that accounting:
`DuplicateHubGate.lean` shows presenting a
member already in a family again neither
creates nor destroys a common hub
(`duplicate_hub_iff`) — existence is
idempotent, a repeat is not a new party and
adds no agreement. But the constructed hub's
record is not idempotent: the repeated member's
whole record is carried again
(`duplicate_flatMap_record`,
`duplicate_hub_record`), so `n` copies of one
presentation admit a hub whose record length
is exactly `n * record.length`
(`replicate_hub_record`), every lodgement
counted `n` times over. Replay cannot rescue
a cross-fibre family either
(`duplicate_no_rescue`): disagreeing members
stay disagreeing however often an existing
member is repeated. Concretely
(`duplicate_hub_concrete`), the party-1
presentation alone admits a hub carrying its
lodgement once, while listed twice it admits
a hub carrying the same lodgement twice —
identical hub existence, doubled length and
count, so a hub record must never be read as
a distinct-party or distinct-lodgement count
without a separate distinctness check. Honest
scope: every hub is a constructed
presentation, not evidence any real party
presented a union or joint record, nor that
listed members are distinct parties rather
than one party presenting repeatedly; that
every lodgement really was lodged at that tick
with an uncontrolled party, no off-record
commitment, really independent intermediaries,
a real uncontrolled clock, complete lodged
lists, collision-resistant artefact hashes, a
real frontier baseline, and all Phase 130-158
TCB remain benchmark TCB; `wideHash` is still
a toy polynomial fold, not a
collision-resistant digest. The v1 proposer is
still synthetic, not a frontier LLM, and no
lower-cost or superiority claim is made. Zero
`sorry`; axiom audit in
`checks/AxiomAudit.lean` (1795 theorems,
standard axioms only).

## Distinct-Hub Gate (Phase 160)

Phase 159 showed a hub record inflates under
replay and must not be read as a distinct
count without a separate distinctness check.
Phase 160 supplies that check:
`DistinctHubGate.lean` defines
`distinctRecord` (fold-insert deduplication,
each lodgement kept once) and
`distinctLodgements family`, the distinct
lodgement count across a family's union
record. Membership is preserved exactly
(`mem_distinctRecord`, `mem_distinct_family`),
the deduplicated record is repeat-free
(`nodup_distinctRecord`), every lodgement in
it counts exactly once and every absent one
zero times (`count_distinctRecord`), and the
distinct count never exceeds the hub record's
length (`distinct_hub`). Headline replay
invariance: repeating a member already
present leaves the distinct count unchanged
(`duplicate_distinct_invariant`) — exactly
where the raw hub record doubles — and `n`
copies of one presentation have the distinct
count of one (`replicate_distinct_invariant`).
The count is live, not vacuous: a nonempty
family has at least one distinct lodgement
(`distinct_positive`). Concretely
(`distinct_hub_concrete`), the party-1
presentation alone and listed twice both have
distinct count one, while their hub records
have lengths one and two. Honest scope:
distinct lodgements are not distinct parties
— one party can lodge many lodgements and
several can share one — so this still does
not certify party distinctness or
independence; every hub is a constructed
presentation, not evidence any real party
presented a union or joint record; that every
lodgement really was lodged at that tick with
an uncontrolled party, no off-record
commitment, really independent
intermediaries, a real uncontrolled clock,
complete lodged lists, collision-resistant
artefact hashes, a real frontier baseline,
and all Phase 130-159 TCB remain benchmark
TCB; `wideHash` is still a toy polynomial
fold, not a collision-resistant digest. The
v1 proposer is still synthetic, not a
frontier LLM, and no lower-cost or
superiority claim is made. Zero `sorry`;
axiom audit in `checks/AxiomAudit.lean` (1808
theorems, standard axioms only).

## Party-Distinct Gate (Phase 161)

Phase 160 supplied the distinct lodgement
count, caveating that distinct lodgements are
not distinct parties. Phase 161 supplies the
party-level accounting: `PartyDistinctGate.lean`
deduplicates the party ids (first component
of each `(partyId, tick, base, hash)`
lodgement) across a family's union record as
`distinctParties`. Membership is exact
(`mem_party_family`: an id is counted iff some
member lodged under it), the deduplicated list
is repeat-free with each party counted exactly
once (`nodup_distinctNats`,
`count_distinctNats`), and replay cannot
manufacture a party: repeating a member or
listing one presentation `n` times leaves the
count unchanged (`duplicate_party_invariant`,
`replicate_party_invariant`). Parties never
outnumber lodgements
(`party_le_distinct_lodgements`), hence never
the hub record (`party_le_hub`); the count is
live (`party_positive`), and the two counts
genuinely differ (`party_lodgement_separation`:
one party at two ticks is two distinct
lodgements, one distinct party). Concretely
(`party_hub_concrete`), the party-1
presentation alone and listed twice both have
distinct party count one, hub record lengths
one and two. Honest scope: distinct party ids
in the record are not distinct real parties —
one real party can use several ids, several
can share one — so no independence or Sybil
resistance is certified; every hub is a
constructed presentation; real lodgement,
uncontrolled parties/clock, no off-record
commitment, independent intermediaries,
complete lodged lists, collision-resistant
hashes, a real frontier baseline, and all
Phase 130-160 TCB remain benchmark TCB;
`wideHash` is still a toy polynomial fold.
The v1 proposer is still synthetic, not a
frontier LLM, and no lower-cost or superiority
claim is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (1822 theorems,
standard axioms only).


## Party-Quorum Gate (Phase 162)

Phase 161 supplied the replay-proof distinct party
count, but no verdict consumed it: a claim could
still be quoted on one party's presentation listed a
hundred times. Phase 162 adds the missing predicate:
`partyQuorum k family` requires at least `k` distinct
party ids across the family's union record, and
`partyQuorumVerdict` adds the Phase 155 hub
conditions, so a passing family admits one hub
overlapping every member with record at least `k`
long (`partyQuorumVerdict_hub`). Lowering the
threshold is the only direction that preserves a
quorum (`partyQuorum_mono_k`); appending
presentations never destroys one
(`partyQuorum_append_left/right`, via
`distinctParties_le_of_subset`); and the headline
replay facts: repeating a member neither creates nor
destroys a quorum at any threshold
(`duplicate_partyQuorum_iff`), and a single-party
presentation replicated any positive number of times
never reaches quorum 2
(`replicate_single_party_fails`) — replay volume is
not party multiplicity. The threshold is bounded by
the distinct lodgement count
(`partyQuorum_le_distinctLodgements`) and by any
roster list containing every lodged party id
(`partyQuorum_le_roster`), so a threshold above the
roster size is unmeetable however the record is
padded (`partyQuorumVerdict_fails_above_roster`).
The gate is live: every nonempty family meets quorum
1, the empty family no positive quorum, and
concretely (`party_quorum_concrete`) the party-1
presentation listed twice passes the quorum-1
verdict, fails quorum 2, and still fails quorum 2
listed a hundred times. Honest scope: `k` distinct
party ids in the record are not `k` distinct real
parties — one real party can use several ids, several
can share one — so no independence or Sybil
resistance is certified; real lodgement, uncontrolled
parties/clock, no off-record commitment, independent
intermediaries, complete lodged lists,
collision-resistant hashes, a real frontier baseline,
and all Phase 130-161 TCB remain benchmark TCB;
`wideHash` is still a toy polynomial fold. The v1
proposer is still synthetic, not a frontier LLM, and
no lower-cost or superiority claim is made. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean`
(1835 theorems, standard axioms only).

## Party-Intersection Gate (Phase 163)

Phase 162 required a verdict to meet a distinct-party
threshold, but two verdicts could still pass on
completely disjoint party ids — a split view with no
party in common. Phase 163 closes that gap:
`PartyIntersectionGate.lean` names the deduplicated
party-id list `partyIds` (length exactly
`distinctParties`, exact membership, no repeats) and
proves the sharp counting bound
`partyIds_common_length`: distinct party counts of two
families sum to at most roster length plus the number
of common party ids. Hence at a strict-majority
threshold (`roster.length < 2 * k`) any two families
meeting `partyQuorum k` share a party id that lodged
in both (`partyQuorum_intersect_of_majority`), and so
do any two passing verdicts
(`partyQuorumVerdict_intersect_of_majority`) — disjoint
majority verdicts are impossible. The textbook
threshold `k = roster.length / 2 + 1` always qualifies
(`partyQuorum_majority_threshold_intersects`), and the
Byzantine form (`partyQuorum_honest_common`): if
compromised ids `bad` satisfy
`bad.length + roster.length < 2 * k`, some common party
id is not in `bad`. Sharpness at exactly half is
checked (`party_intersection_sharp_at_half`: `[1,2]`
and `[3,4]` in a 4-roster are disjoint), and
concretely (`party_intersection_concrete`) the party-1
presentation listed twice meets quorum 1 over roster
`[1]`, a strict majority, with common party 1. Honest
scope: a common party id in the record is not a common
real party — one real party can use several ids,
several can share one — so no independence, Sybil
resistance, or honest behaviour of the common id is
certified; real lodgement, uncontrolled parties/clock,
no off-record commitment, independent intermediaries,
complete lodged lists, collision-resistant hashes, a
real frontier baseline, and all Phase 130-162 TCB
remain benchmark TCB; `wideHash` is still a toy
polynomial fold. The v1 proposer is still synthetic,
not a frontier LLM, and no lower-cost or superiority
claim is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (1845 theorems, standard
axioms only).

## Party-Equivocation Gate (Phase 164)

Phase 163 proved two strict-majority verdicts share
a party id, but the common id might have lodged
conflicting commitments on the two sides.
`PartyEquivocationGate.lean` names that event
(`partyEquivocates`: one id, both families,
different `(base, hash)` pairs) and proves it is
forced: if two strict-majority verdict families'
committed base/hash disagree, some party id
equivocates between them
(`majority_conflict_equivocator`), so with no
equivocator the verdicts agree on base and hash
(`majority_no_equivocation_agree`). Byzantine form:
under `bad.length + roster.length < 2 * k` a
conflict forces an equivocator outside `bad`
(`honest_conflict_equivocator`), hence no honest
equivocation implies agreement
(`honest_no_equivocation_agree`). The hypothesis is
not vacuous — a verdict family never equivocates
against itself (`no_self_equivocation`), since every
recorded lodgement carries the family's one
base/hash pair (`entry_params_eq_of_verdict`) — and
the boundary is exact: same party, tick and
base/hash across presentations is one shared
lodgement pinning roster, base and hash
(`same_tick_agreement_pins`), which a common id at
different ticks does not. Concretely
(`party_equivocation_concrete`) the party-1
presentation listed twice passes quorum 1 and
equivocates against itself under no id. Honest
scope: an equivocating id in the record is not a
proved dishonest real party — ids can be shared or
multiplied, and a base/hash change across ticks may
be an honest update; real lodgement, uncontrolled
parties/clock, no off-record commitment, independent
intermediaries, complete lodged lists,
collision-resistant hashes, a real frontier baseline,
and all Phase 130-163 TCB remain benchmark TCB;
`wideHash` is still a toy polynomial fold. The v1
proposer is still synthetic, not a frontier LLM, and
no lower-cost or superiority claim is made. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean`
(1856 theorems, standard axioms only).

## Party-Accountability Gate (Phase 165)

Phase 164 proved conflicting strict-majority verdicts
force some party id to have lodged both sides, but only
existentially — an auditor had no named, checkable list
of who equivocated. Phase 165 makes it computable:
`PartyAccountabilityGate.lean` defines a decidable
boolean scan `equivocatesBool` over the two union
records, proved exactly equivalent to Phase 164's
`partyEquivocates` (`equivocatesBool_iff`, yielding a
`Decidable` instance), and `equivocatorIds f g`, the
deduplicated party ids of `f` passing that scan.
Membership is exact (`mem_equivocatorIds`: listed iff
equivocating — nobody missed, nobody falsely named),
the list is duplicate-free (`nodup_equivocatorIds`),
every listed id lodged in both families
(`equivocatorIds_common`), its length is bounded by
each side's distinct party count
(`length_equivocatorIds_le`), emptiness is exact
(`equivocatorIds_eq_nil_iff`), and swapping families
names the same ids (`mem_equivocatorIds_symm`).
Headline (`majority_conflict_equivocatorIds`):
conflicting strict-majority verdicts make the computed
list nonempty with every listed id genuinely
equivocating; Byzantine form
(`honest_conflict_equivocatorIds`): under
`bad.length + roster.length < 2 * k` some listed id
lies outside `bad`. Concretely
(`party_accountability_concrete`) the party-1
presentation listed twice has an empty accountability
list against itself. Honest scope: the list names
party ids in the record, not proved dishonest real
parties — ids can be shared or multiplied, and a
base/hash change across ticks may be an honest update;
real lodgement, uncontrolled parties/clock, no
off-record commitment, independent intermediaries,
complete lodged lists, collision-resistant hashes, a
real frontier baseline, and all Phase 130-164 TCB
remain benchmark TCB; `wideHash` is still a toy
polynomial fold. The v1 proposer is still synthetic,
not a frontier LLM, and no lower-cost or superiority
claim is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (1866 theorems, standard
axioms only).

## Party-Exclusion Gate (Phase 166)

Phase 165 computed the accountability list but naming
equivocators is not a remedy. Phase 166 prices the
remedy exactly: `PartyExclusionGate.lean` defines
`cleanPartyIds f g`, `f`'s deduplicated party ids
that do not equivocate against `g`, with exact
membership (`mem_cleanPartyIds`), no repeats
(`nodup_cleanPartyIds`), and an exact partition
(`equivocator_add_clean`): equivocators plus clean
parties equals `f`'s distinct party count, so
excluding every equivocator removes precisely their
count and never a clean party. Quorum survival
(`clean_quorum_of_margin`,
`clean_quorum_of_verdict_margin`): if the distinct
count beats threshold `k` by at least the
equivocator count, the clean parties alone still
meet `k`. A clean party lodged in both families pins
base/hash agreement with no majority hypothesis
(`common_clean_agree`), so under a genuine conflict
no clean party of `f` lodged in `g` — the overlap is
equivocators only (`conflict_clean_disjoint`);
clean-and-common is symmetric
(`clean_common_symm`). Byzantine form
(`honest_clean_quorum_of_margin`): margin for both
equivocators and a compromised list `bad` still
leaves `k` honest clean parties, since removing
`bad` costs at most its length
(`clean_le_honest_add_bad`). Concretely
(`party_exclusion_concrete`) the party-1 presentation
listed twice keeps a clean quorum of 1 against
itself. Honest scope: "clean" means only not shown
equivocating between these two records — off-record
or absent-from-`g` equivocation counts as clean, ids
can be shared or multiplied, and no real stake is
slashed; real lodgement, uncontrolled parties/clock,
no off-record commitment, independent intermediaries,
complete lodged lists, collision-resistant hashes, a
real frontier baseline, and all Phase 130-165 TCB
remain benchmark TCB; `wideHash` is still a toy
polynomial fold. The v1 proposer is still synthetic,
not a frontier LLM, and no lower-cost or superiority
claim is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (1878 theorems, standard
axioms only).

## Party Clean-Core Gate (Phase 167)

Phase 166 priced excluding equivocators against one
rival family. Phase 167 excludes against two rivals
`g` and `h` at once: `PartyCleanCoreGate.lean`
defines `cleanCoreIds f g h`, the party ids of `f`
equivocating against neither rival, with exact
membership (`mem_cleanCoreIds`), no repeats
(`nodup_cleanCoreIds`), containment in each
single-rival clean list (`cleanCore_subset_left`,
`cleanCore_subset_right`), and rival-swap symmetry
(`mem_cleanCoreIds_swap`). The price is at most
additive (`distinct_le_cleanCore_add`): distinct
parties are bounded by the clean core plus both
equivocator counts, so a margin covering both keeps
a clean-core quorum alive
(`cleanCore_quorum_of_margin`,
`cleanCore_quorum_of_verdict_margin`); ids that
equivocated against both rivals only lower the true
price. A core party lodged in both rivals pins
agreement with both
(`common_cleanCore_agree_both`), and under a genuine
conflict with `g` no core party lodged in `g`
(`conflict_cleanCore_disjoint`). Byzantine form
(`honest_cleanCore_quorum_of_margin`): margin for
both equivocator counts and a compromised list `bad`
still leaves `k` honest clean-core parties.
Concretely (`party_clean_core_concrete`) the party-1
presentation listed twice keeps a clean core of 1
against itself twice over. Honest scope: "clean
core" means only not shown equivocating against
either of these two records — off-record or
third-family equivocation counts as clean, ids can
be shared or multiplied, and no real stake is
slashed; real lodgement, uncontrolled parties/clock,
no off-record commitment, independent
intermediaries, complete lodged lists,
collision-resistant hashes, a real frontier
baseline, and all Phase 130-166 TCB remain benchmark
TCB; `wideHash` is still a toy polynomial fold. The
v1 proposer is still synthetic, not a frontier LLM,
and no lower-cost or superiority claim is made. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean`
(1891 theorems, standard axioms only).

## Party Multi-Core Gate (Phase 168)

Phase 167 excluded equivocators against two rival
families. Phase 168 generalises to a whole list of
rivals: `PartyMultiCoreGate.lean` defines
`cleanCoreAllIds f rivals` by folding exclusion
over the list, with exact membership
(`mem_cleanCoreAllIds`): lodged in `f` and
equivocating against no listed rival; no repeats
(`nodup_cleanCoreAllIds`); with no rivals the core
is every distinct party
(`cleanCoreAllIds_nil_length`); adding rivals only
shrinks it (`cleanCoreAll_length_antitone`); and it
sits inside each single-rival clean list and each
Phase 167 two-rival core
(`cleanCoreAll_subset_clean`,
`cleanCoreAll_subset_core`). The price is at most
additive over the whole list
(`distinct_le_cleanCoreAll_add`): distinct parties
are bounded by the multi-core plus
`equivocatorTotal`, the sum of per-rival
equivocator counts, so a margin covering that
total keeps a multi-core quorum alive
(`cleanCoreAll_quorum_of_margin`,
`cleanCoreAll_quorum_of_verdict_margin`); ids
equivocating against several rivals are counted
several times, so the true price can only be
lower. A core party lodged in any listed rival
pins agreement with it
(`common_cleanCoreAll_agree`), and under a genuine
conflict with a listed rival no core party lodged
in it (`conflict_cleanCoreAll_disjoint`). Byzantine
form (`honest_cleanCoreAll_quorum_of_margin`):
margin for the total equivocator count and a
compromised list `bad` still leaves `k` honest
multi-core parties. Concretely
(`party_multi_core_concrete`) the party-1
presentation listed twice keeps a multi-core of 1
against itself three times over. Honest scope:
"multi-core" means only not shown equivocating
against any of these listed records — off-record or
unlisted-family equivocation counts as clean, ids
can be shared or multiplied, and no real stake is
slashed; real lodgement, uncontrolled parties/clock,
no off-record commitment, independent
intermediaries, complete lodged lists,
collision-resistant hashes, a real frontier
baseline, and all Phase 130-167 TCB remain
benchmark TCB; `wideHash` is still a toy polynomial
fold. The v1 proposer is still synthetic, not a
frontier LLM, and no lower-cost or superiority
claim is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (1905 theorems, standard
axioms only).

## Party Rival-Set Gate (Phase 169)

Phase 168 folded exclusion over a list of rival
families. Phase 169 proves the result is a
function of the rival *set*, not arrival order
or multiplicity: `PartyRivalSetGate.lean` splits
membership over append
(`mem_cleanCoreAllIds_append_iff`), so batching
and swapping batches change nothing
(`cleanCoreAll_length_append_comm`); mutually
included rival lists give identical membership
and length (`cleanCoreAll_mem_congr_of_subset`,
`cleanCoreAll_length_congr_of_subset`), covering
permutation (`mem_cleanCoreAllIds_perm`,
`cleanCoreAll_length_perm`). Listing an
already-listed rival again is free
(`mem_cleanCoreAllIds_cons_of_mem`,
`cleanCoreAll_length_cons_of_mem`, immediate
duplicate forms `mem_cleanCoreAllIds_cons_dup`,
`cleanCoreAll_length_cons_dup`), and a quorum
already held survives the duplicate arrival
(`cleanCoreAll_quorum_dup_rival`) — even though
the Phase 168 price bound `equivocatorTotal`
does grow under duplication
(`equivocatorTotal_cons_dup`), so that bound is
not tight under replay. The honest core length
is likewise permutation-invariant
(`honestCleanCoreAll_length_perm`). Concretely
(`party_rival_set_concrete`) the party-1
presentation listed twice keeps the same
multi-core length against itself twice as once,
at least 1. Honest scope: set-invariance covers
only the listed rivals — off-record or unlisted
equivocation still counts as clean, ids can be
shared or multiplied, and no real stake is
slashed; real lodgement, uncontrolled
parties/clock, no off-record commitment,
independent intermediaries, complete lodged
lists, collision-resistant hashes, a real
frontier baseline, and all Phase 130-168 TCB
remain benchmark TCB; `wideHash` is still a toy
polynomial fold. The v1 proposer is still
synthetic, not a frontier LLM, and no lower-cost
or superiority claim is made. Zero `sorry`;
axiom audit in `checks/AxiomAudit.lean`
(1919 theorems, standard axioms only).

## Party Union-Price Gate (Phase 170)

Phase 168 bounded the exclusion price by
`equivocatorTotal`, the sum of per-rival
equivocator counts, and Phase 169 proved that
bound is not tight under replay. Phase 170
replaces the loose bound with the exact price:
`PartyUnionPriceGate.lean` defines
`unionEquivocatorIds f rivals`, the deduplicated
party ids of `f` equivocating against at least
one listed rival, with exact membership
(`mem_unionEquivocatorIds`) and no repeats
(`nodup_unionEquivocatorIds`). The headline is
an exact partition, not a bound
(`distinct_eq_cleanCoreAll_add_union`): distinct
parties equal the multi-core plus the union
price, so every excluded id is counted exactly
once however many rivals it equivocated against.
The union price never exceeds the old additive
total (`union_le_equivocatorTotal`), equals it
for a single rival (`union_singleton_length`),
is zero with no rivals
(`unionEquivocatorIds_nil`), and — unlike the
total — is invariant under permutation and
duplicate listing of rivals
(`union_length_perm`, `union_length_cons_dup`),
matching the Phase 169 set-invariance of the
core itself. Quorum survival therefore needs
only a margin covering the union price
(`cleanCoreAll_quorum_of_union_margin`,
`cleanCoreAll_quorum_of_union_verdict_margin`),
a strictly weaker hypothesis than Phase 168's
total margin whenever an id equivocates against
several rivals or a rival is replayed; the
Byzantine form adds the compromised list
(`honest_cleanCoreAll_quorum_of_union_margin`).
Concretely (`party_union_price_concrete`) the
party-1 presentation listed twice has union
price 0 against itself twice over and keeps a
multi-core of at least 1. Honest scope: the
union price counts only ids shown equivocating
against a listed rival — off-record or
unlisted-family equivocation is not priced here,
ids can be shared or multiplied, and no real
stake is slashed; real lodgement, uncontrolled
parties/clock, no off-record commitment,
independent intermediaries, complete lodged
lists, collision-resistant hashes, a real
frontier baseline, and all Phase 130-169 TCB
remain benchmark TCB; `wideHash` is still a toy
polynomial fold. The v1 proposer is still
synthetic, not a frontier LLM, and no lower-cost
or superiority claim is made. Zero `sorry`;
axiom audit in `checks/AxiomAudit.lean`
(1932 theorems, standard axioms only).

## Party Overlap-Price Gate (Phase 171)

Phase 170 priced exclusion exactly and showed it
never exceeds the additive total. Phase 171 names
the gap for two rivals:
`PartyOverlapPriceGate.lean` defines
`overlapEquivocatorIds f g h`, the deduplicated
party ids of `f` equivocating against both `g`
and `h`, with exact membership
(`mem_overlapEquivocatorIds`) and no repeats
(`nodup_overlapEquivocatorIds`). The headline is
exact inclusion–exclusion
(`union_two_add_overlap`, from the generic filter
identity `length_filter_or_add_and`): the
two-rival union price plus the overlap equals the
sum of the single-rival counts, so the additive
total overcounts by precisely the overlap. The
second rival's incremental cost is its count
minus the overlap
(`union_two_eq_add_sub_overlap`);
subadditivity holds with equality iff the overlap
is empty (`union_two_le_add`,
`union_two_eq_add_iff`); a replayed rival is the
extreme case where overlap equals the whole
count and adds nothing (`overlap_self_length`,
`union_self_two_length`); the overlap sits inside
the union and each single count
(`overlap_le_union_two`, `overlap_le_left`,
`overlap_le_right`) and is swap-invariant
(`mem_overlapEquivocatorIds_symm`,
`overlap_length_symm`). Quorum survival for two
rivals therefore needs only the
sum-minus-overlap margin
(`cleanCoreAll_quorum_of_two_margin`).
Concretely (`party_overlap_price_concrete`) the
party-1 presentation against itself twice has
overlap 0, union price 0, and keeps a multi-core
of at least 1. Honest scope: the overlap counts
only ids shown equivocating against both listed
rivals — off-record or unlisted-family
equivocation is not priced here, ids can be
shared or multiplied, and no real stake is
slashed; real lodgement, uncontrolled
parties/clock, no off-record commitment,
independent intermediaries, complete lodged
lists, collision-resistant hashes, a real
frontier baseline, and all Phase 130-170 TCB
remain benchmark TCB; `wideHash` is still a toy
polynomial fold. The v1 proposer is still
synthetic, not a frontier LLM, and no lower-cost
or superiority claim is made. Zero `sorry`;
axiom audit in `checks/AxiomAudit.lean`
(1948 theorems, standard axioms only).

## Party Marginal-Price Gate (Phase 172)

Phase 171 priced the two-rival overlap. Phase 172
generalises to any rival list:
`PartyMarginalPriceGate.lean` defines
`marginalEquivocatorIds f rivals h`, the
deduplicated party ids of `f` equivocating
against a new rival `h` but no already-listed
rival, and `alreadyExcludedIds f rivals h`, those
already excluded by some listed rival, both with
exact membership (`mem_marginalEquivocatorIds`,
`mem_alreadyExcludedIds`) and no repeats. The
headlines are exact: the new rival's single count
splits into marginal plus already-excluded
(`equivocator_eq_marginal_add_already`), and
appending `h` grows the union price by exactly
the marginal (`union_append_singleton_length`) —
already-excluded ids are never charged twice.
Marginal is zero iff every equivocator against
`h` is already excluded
(`marginal_length_eq_zero_iff`); replaying an
already-listed rival is free
(`marginal_length_eq_zero_of_mem`,
`union_append_mem_length`); with no listed rivals
the marginal is the whole count
(`marginal_nil_length`); the marginal never
exceeds the single count
(`marginal_le_equivocator`) and the
already-excluded part sits inside the existing
union price (`already_le_union`). Quorum survival
after appending `h` needs only the old union
price plus the marginal margin
(`cleanCoreAll_quorum_of_marginal_margin`).
Concretely (`party_marginal_price_concrete`) the
party-1 presentation against itself, with itself
already listed, has marginal 0 and keeps a
multi-core of at least 1. Honest scope: the
marginal counts only ids shown equivocating
against the new rival and no listed rival —
off-record or unlisted-family equivocation is not
priced here, ids can be shared or multiplied, and
no real stake is slashed; real lodgement,
uncontrolled parties/clock, no off-record
commitment, independent intermediaries, complete
lodged lists, collision-resistant hashes, a real
frontier baseline, and all Phase 130-171 TCB
remain benchmark TCB; `wideHash` is still a toy
polynomial fold. The v1 proposer is still
synthetic, not a frontier LLM, and no lower-cost
or superiority claim is made. Zero `sorry`;
axiom audit in `checks/AxiomAudit.lean`
(1964 theorems, standard axioms only).

## Party Marginal-Total Gate (Phase 173)

Phase 172 priced adding one rival exactly.
Phase 173 composes that step over a whole
rival sequence: `PartyMarginalTotalGate.lean`
defines `marginalTotal f seen rivals`, charging
each rival in order only its marginal against
everything seen before it. The headline is the
exact telescope
(`union_append_eq_add_marginalTotal`): the union
price of `seen ++ rivals` equals the seen price
plus the marginal total, so no id is charged
twice across the whole run and none is missed.
From scratch the union price is the marginal
total (`union_eq_marginalTotal_nil`) and distinct
parties split into the multi-core plus the total
(`distinct_eq_cleanCoreAll_add_marginalTotal`);
the total never exceeds the sum of single-rival
counts (`marginalTotal_le_sum_single`), the gap
being exactly the double-counting removed. The
total is zero iff the sequence adds nothing to
the union price
(`marginalTotal_eq_zero_iff_union_eq`), so
replaying already-seen rivals is free in bulk
(`marginalTotal_eq_zero_of_subset`,
`marginalTotal_replay_eq_zero`). Totals compose
over concatenated sequences
(`marginalTotal_append`), the from-scratch total
is order-invariant (`marginalTotal_nil_perm`)
even though individual marginals are not, it
never exceeds the distinct party count
(`marginalTotal_nil_le_distinct`), and quorum
survival after the whole sequence needs only
the seen price plus the marginal-total margin
(`cleanCoreAll_quorum_of_marginalTotal_margin`).
Concretely (`party_marginal_total_concrete`)
replaying the party-1 presentation's rival list
costs total 0 and keeps a multi-core of at
least 1. Honest scope: the total counts only
ids shown equivocating against listed rivals —
off-record or unlisted-family equivocation is
not priced here, ids can be shared or
multiplied, and no real stake is slashed; real
lodgement, uncontrolled parties/clock, no
off-record commitment, independent
intermediaries, complete lodged lists,
collision-resistant hashes, a real frontier
baseline, and all Phase 130-172 TCB remain
benchmark TCB; `wideHash` is still a toy
polynomial fold. The v1 proposer is still
synthetic, not a frontier LLM, and no lower-cost
or superiority claim is made. Zero `sorry`;
axiom audit in `checks/AxiomAudit.lean`
(1978 theorems, standard axioms only).

## Party Budget-Sequence Gate (Phase 174)

Phase 173 priced a whole rival sequence
exactly. Phase 174 turns that price into an
admission rule: `PartyBudgetSequenceGate.lean`
defines `affordableSequence f seen rivals
budget` (marginal total fits the budget). The
headline (`affordable_iff_union_le`) is that
affordability is exactly the final union price
staying within the seen price plus the budget,
so the budget caps the true deduplicated
exclusion price, not the inflated sum of
single-rival counts. The marginal total is the
exact minimal budget (`affordable_exact_budget`,
`not_affordable_below_total`), affordability is
monotone in the budget
(`affordable_mono_budget`), prefixes of an
affordable sequence are affordable at the same
budget (`affordable_prefix`), split budgets
compose over blocks
(`affordable_append_of_split`), replaying
already-seen rivals is affordable at budget 0
(`affordable_replay_zero`), from-scratch
affordability is order-invariant
(`affordable_nil_perm`), a sum-of-singles budget
is sufficient but not necessary
(`affordable_of_sum_single_le`), and quorum
survival needs only the budget margin
(`cleanCoreAll_quorum_of_affordable`).
Concretely (`party_budget_sequence_concrete`)
replaying the party-1 presentation's rival list
is affordable at budget 0 and keeps a multi-core
of at least 1. Honest scope: the budget caps
only ids shown equivocating against listed
rivals — off-record or unlisted-family
equivocation is not priced here, ids can be
shared or multiplied, and no real stake is
slashed or spent; real lodgement, uncontrolled
parties/clock, no off-record commitment,
independent intermediaries, complete lodged
lists, collision-resistant hashes, a real
frontier baseline, and all Phase 130-173 TCB
remain benchmark TCB; `wideHash` is still a toy
polynomial fold. The v1 proposer is still
synthetic, not a frontier LLM, and no lower-cost
or superiority claim is made. Zero `sorry`;
axiom audit in `checks/AxiomAudit.lean`
(1990 theorems, standard axioms only).

## Party Maximal-Prefix Gate (Phase 175)

Phase 174 turned the marginal total into a
budget admission rule, but a reject-everything
gate also satisfies a budget. Phase 175 proves
liveness beside safety:
`PartyMaximalPrefixGate.lean` defines
`MaximalAffordablePrefix f seen rivals budget
a` (a prefix that fits the budget and cannot
be extended by the next rival without breaking
it). The headline
(`exists_maximalAffordablePrefix`) is that such
a prefix always exists, so the gate admits
rivals in order exactly up to the budget
boundary — never stopping early out of caution,
never overspending. If the whole sequence is
affordable, every maximal prefix is the whole
sequence
(`maximal_prefix_eq_whole_of_affordable`), so
nothing is dropped when everything fits; the
next rival after a maximal prefix provably
pushes the marginal total past the budget
(`maximal_prefix_next_exceeds_budget`); the
admitted prefix is affordable
(`affordable_of_maximal_prefix`), no longer
than the sequence (`maximal_prefix_length_le`),
and quorum survival for it needs only the
budget margin
(`cleanCoreAll_quorum_of_maximal_prefix`).
Concretely (`party_maximal_prefix_concrete`)
replaying the party-1 presentation's rival
list at budget 0 has a maximal prefix equal to
the whole list and keeps a multi-core of at
least 1. Honest scope: maximality is with
respect to the given rival order and listed
rivals only — a different order could admit a
different set, off-record or unlisted-family
equivocation is not priced here, ids can be
shared or multiplied, and no real stake is
slashed or spent; real lodgement, uncontrolled
parties/clock, no off-record commitment,
independent intermediaries, complete lodged
lists, collision-resistant hashes, a real
frontier baseline, and all Phase 130-174 TCB
remain benchmark TCB; `wideHash` is still a toy
polynomial fold. The v1 proposer is still
synthetic, not a frontier LLM, and no lower-cost
or superiority claim is made. Zero `sorry`;
axiom audit in `checks/AxiomAudit.lean`
(1997 theorems, standard axioms only).

## Party Greedy-Admission Gate (Phase 176)

Phase 175 proved a maximal affordable prefix
exists, but not that it is unique or computable.
Phase 176 closes both:
`PartyGreedyAdmissionGate.lean` defines
`greedyAdmit` (admit the head rival iff its
marginal price fits the remaining budget, deduct,
recurse; stop at the first that does not fit) and
proves it maximal (`greedyAdmit_is_maximal`).
Every maximal prefix is the longest affordable
prefix (`maximal_prefix_length_max`), so maximal
prefixes are unique (`maximal_prefix_unique`) and
each equals the greedy output
(`maximal_prefix_eq_greedyAdmit`) — the gate's
admission decision for a given rival order and
budget is deterministic and computed by a program.
Greedy admission never overspends
(`greedyAdmit_affordable`), admits the whole
sequence when everything fits
(`greedyAdmit_eq_whole_of_affordable`), and a
bigger budget never admits fewer rivals
(`greedyAdmit_length_mono_budget`). Concretely
(`party_greedy_admission_concrete`) greedy
admission on the party-1 replay list at budget 0
admits the whole list and keeps a multi-core of
at least 1. Honest scope: uniqueness and
greediness are with respect to the given rival
order and listed rivals only — a different order
could admit a different set, and greedy-by-order
is not claimed to maximise the admitted count
over all subsets; off-record or unlisted-family
equivocation is not priced here, ids can be
shared or multiplied, and no real stake is
slashed or spent; real lodgement, uncontrolled
parties/clock, no off-record commitment,
independent intermediaries, complete lodged
lists, collision-resistant hashes, a real
frontier baseline, and all Phase 130-175 TCB
remain benchmark TCB; `wideHash` is still a toy
polynomial fold. The v1 proposer is still
synthetic, not a frontier LLM, and no lower-cost
or superiority claim is made. Zero `sorry`;
axiom audit in `checks/AxiomAudit.lean`
(2007 theorems, standard axioms only).

## Party Skip-Admission Gate (Phase 177)

Phase 176's greedy admission is a prefix rule:
it stops at the first rival whose marginal
price exceeds the remaining budget, even if
later rivals are free. Phase 177 defines
`skipAdmit` in `PartySkipAdmissionGate.lean`,
which skips a rival that does not fit and
keeps scanning (`skipAdmit_head_skip`), while
admitting and charging a head rival that fits
(`skipAdmit_head_admit`). The headline
(`greedyAdmit_length_le_skipAdmit`) is that
skip-admission never admits fewer rivals than
the Phase 176 prefix rule at the same seen set
and budget, while never overspending
(`skipAdmit_affordable`). The admitted list is
a sublist of the rival sequence
(`skipAdmit_sublist`), so nothing is invented
or reordered (`skipAdmit_length_le`,
`mem_of_mem_skipAdmit`); when the whole
sequence is affordable, skip-admission admits
all of it (`skipAdmit_eq_whole_of_affordable`)
and agrees with greedy admission
(`skipAdmit_eq_greedyAdmit_of_affordable`), and
quorum survival for the admitted set needs
only the budget margin
(`cleanCoreAll_quorum_of_skipAdmit`).
Concretely (`party_skip_admission_concrete`)
skip-admission on the party-1 replay list at
budget 0 admits the whole list and keeps a
multi-core of at least 1. Honest scope:
skipping is with respect to the given rival
order and listed rivals only — a different
order could admit a different set,
skip-admission is not claimed to maximise the
admitted count over all subsets, and a skipped
rival is not guaranteed unaffordable at the
end (later admissions can cover its marginal
ids); off-record or unlisted-family
equivocation is not priced here, ids can be
shared or multiplied, and no real stake is
slashed or spent; real lodgement, uncontrolled
parties/clock, no off-record commitment,
independent intermediaries, complete lodged
lists, collision-resistant hashes, a real
frontier baseline, and all Phase 130-176 TCB
remain benchmark TCB; `wideHash` is still a toy
polynomial fold. The v1 proposer is still
synthetic, not a frontier LLM, and no lower-cost
or superiority claim is made. Zero `sorry`;
axiom audit in `checks/AxiomAudit.lean`
(2018 theorems, standard axioms only).

## Party Optimal-Admission Gate (Phase 178)

Phase 177's skip admission was explicitly not
claimed to maximise the admitted count over all
subsets. Phase 178 closes that gap with a
computable optimum: `PartyOptimalAdmissionGate.lean`
defines `optimalAdmit`, which at each rival
compares skipping it against taking it (paying
its marginal price) and keeps the longer
affordable continuation. The headline
(`optimalAdmit_length_max`) is that no affordable
sublist of the rival sequence admits more rivals,
so the optimal length is the exact maximum, not
a heuristic score. Skip and greedy admission are
both bounded by it
(`skipAdmit_length_le_optimalAdmit`,
`greedyAdmit_length_le_optimalAdmit`), and
`admissionGap` measures exactly how many rivals
skip admission leaves on the table
(`skipAdmit_add_admissionGap`), zero iff skip
admission already attains the optimum length
(`admissionGap_eq_zero_iff`). Optimal admission
never overspends (`optimalAdmit_affordable`),
invents or reorders nothing
(`optimalAdmit_sublist`), admits the whole
sequence when everything fits
(`optimalAdmit_eq_whole_of_affordable`), a bigger
budget never lowers the optimum
(`optimalAdmit_length_mono_budget`), and quorum
survival needs only the budget margin
(`cleanCoreAll_quorum_of_optimalAdmit`).
Concretely (`party_optimal_admission_concrete`)
optimal admission on the party-1 replay list at
budget 0 admits the whole list with gap 0 and
keeps a multi-core of at least 1. Honest scope:
optimality is over sublists of the listed rivals
in the given order under the marginal-total
price — a ceiling for this admission problem,
not a claim that skip/greedy attains it, and the
exponential take/skip comparison is a
specification-grade benchmark ceiling, not a
claimed efficient algorithm; off-record or
unlisted-family equivocation is not priced here,
ids can be shared or multiplied, and no real
stake is slashed or spent; real lodgement,
uncontrolled parties/clock, no off-record
commitment, independent intermediaries, complete
lodged lists, collision-resistant hashes, a real
frontier baseline, and all Phase 130-177 TCB
remain benchmark TCB; `wideHash` is still a toy
polynomial fold. The v1 proposer is still
synthetic, not a frontier LLM, and no lower-cost
or superiority claim is made. Zero `sorry`;
axiom audit in `checks/AxiomAudit.lean`
(2030 theorems, standard axioms only).

## Party Minimum-Budget Gate (Phase 179)

Phase 178 fixed the exact maximum rivals
admissible at a given budget. Phase 179 inverts
it into the cost form: `PartyMinBudgetGate.lean`
defines `minBudgetForCount`, a computable
bounded search for the cheapest budget admitting
`k` rivals. Every count up to the optimum is
attainable (`le_optimalAdmit_length_iff`: `k`
fits under the optimum iff some affordable
sublist has length exactly `k`, via a prefix of
the optimal list), and at the whole sequence's
marginal total everything is admitted
(`optimalAdmit_at_total_budget`), so every `k`
within the rival count is attainable at a budget
no larger than that total
(`exists_budget_admits_of_le_length`). The
headline threshold law
(`le_optimalAdmit_length_iff_minBudget_le`) is
that a budget admits `k` rivals iff it is at
least `minBudgetForCount`: the minimum itself
works (`minBudgetForCount_admits`), and below it
no affordable sublist of length `k` exists at
all (`not_exists_affordable_length_k_below_minBudget`).
The minimum never exceeds the marginal total
(`minBudgetForCount_le_total`), is zero for
`k = 0` (`minBudgetForCount_zero`), and never
decreases as `k` grows
(`minBudgetForCount_mono_count`). Concretely
(`party_min_budget_concrete`) admitting both
rivals on the party-1 replay list has minimum
budget exactly 0 and keeps a multi-core of at
least 1. Honest scope: the minimum is over
budgets for sublists of the listed rivals in the
given order under the marginal-total price — an
exact price for this admission problem, not a
claim that an efficient rule finds the attaining
sublist, and the bounded search is not a claimed
efficient algorithm; off-record or
unlisted-family equivocation is not priced here,
ids can be shared or multiplied, and no real
stake is slashed or spent; real lodgement,
uncontrolled parties/clock, no off-record
commitment, independent intermediaries, complete
lodged lists, collision-resistant hashes, a real
frontier baseline, and all Phase 130-178 TCB
remain benchmark TCB; `wideHash` is still a toy
polynomial fold. The v1 proposer is still
synthetic, not a frontier LLM, and no lower-cost
or superiority claim is made. Zero `sorry`;
axiom audit in `checks/AxiomAudit.lean`
(2047 theorems, standard axioms only).

## Party Cheapest-Witness Gate (Phase 180)

Phase 179 priced the cheapest budget admitting
`k` rivals but left the attaining set implicit.
Phase 180 names it: `PartyCheapestWitnessGate.lean`
defines `IsCheapestSublist`, a length-`k` sublist
whose marginal total no other length-`k` sublist
undercuts. The headline
(`exists_isCheapestSublist`) is that a cheapest
sublist exists for every `k` within the rival
count, and its price is exactly the Phase 179
minimum (`exists_sublist_marginalTotal_eq_minBudget`):
the minimum budget is attained by a concrete
admitted set, with no slack. Every length-`k`
sublist costs at least the minimum
(`minBudget_le_marginalTotal_of_sublist`), a
length-`k` sublist is cheapest iff its price
equals the minimum
(`marginalTotal_eq_minBudget_iff_isCheapest`),
admitting every rival costs exactly the whole
marginal total (`minBudgetForCount_full`), and
the minimum is zero iff some length-`k` sublist
is already free (`minBudgetForCount_eq_zero_iff`).
On the frontier, optimal admission at the
minimum budget for `k` admits a count whose own
minimum is that same budget
(`minBudgetForCount_optimal_length_at_minBudget`),
and below the minimum for `k + 1` rivals it
admits at most `k`
(`optimalAdmit_length_le_of_budget_lt_minBudget_succ`).
A cheapest witness carries quorum survival under
the budget margin
(`exists_cheapest_quorum_of_margin`).
Concretely (`party_cheapest_witness_concrete`)
the party-1 replay list has a cheapest 2-sublist
of price exactly 0 and keeps a multi-core of at
least 1. Honest scope: cheapest is over sublists
of the listed rivals in the given order under the
marginal-total price — an exact witness for this
admission problem, not a claim that an efficient
rule finds it; off-record or unlisted-family
equivocation is not priced here, ids can be
shared or multiplied, and no real stake is
slashed or spent; real lodgement, uncontrolled
parties/clock, no off-record commitment,
independent intermediaries, complete lodged
lists, collision-resistant hashes, a real
frontier baseline, and all Phase 130-179 TCB
remain benchmark TCB; `wideHash` is still a toy
polynomial fold. The v1 proposer is still
synthetic, not a frontier LLM, and no lower-cost
or superiority claim is made. Zero `sorry`;
axiom audit in `checks/AxiomAudit.lean`
(2058 theorems, standard axioms only).

## Party Frontier-Exact Gate (Phase 181)

Phase 180 attained each minimum budget with a
cheapest sublist but left the budget frontier
implicit. Phase 181 closes it:
`PartyFrontierExactGate.lean` proves that below
the full rival count, optimal admission admits
exactly `k` rivals iff the budget lies in the
interval `[minBudget k, minBudget (k+1))`
(`optimalAdmit_length_eq_iff_interval`). The
intervals cover every budget that does not admit
everyone (`exists_interval_of_length_lt`) with no
overlap (`interval_unique`), and at or above the
full minimum everyone is admitted
(`optimalAdmit_length_eq_full_of_min_le`). A flat
step `minBudget (k+1) = minBudget k` holds iff
the minimum for `k` already admits `k + 1`
(`minBudget_succ_eq_iff_admits_succ`), making the
`k` interval empty (`interval_empty_of_flat_step`).
A cheapest sublist is affordable iff the budget
reaches its count's minimum
(`isCheapest_affordable_iff`), never below it
(`not_isCheapest_affordable_below_minBudget`).
Endpoints are unique: the empty set is the only
cheapest 0-sublist (`isCheapest_zero_iff`) and
the whole sequence the only cheapest full
sublist (`isCheapest_full_iff`). Concretely
(`party_frontier_exact_concrete`) the party-1
replay list at budget 0 admits both rivals, its
full minimum is 0, and the whole list is its
unique cheapest 2-sublist keeping a multi-core
of at least 1. Honest scope: exactness is over
sublists of the listed rivals in the given order
under the marginal-total price — an exact
budget/count frontier for this admission problem,
not a claim that an efficient rule finds the
cheapest set; off-record or unlisted-family
equivocation is not priced here, ids can be
shared or multiplied, and no real stake is
slashed or spent; real lodgement, uncontrolled
parties/clock, no off-record commitment,
independent intermediaries, complete lodged
lists, collision-resistant hashes, a real
frontier baseline, and all Phase 130-180 TCB
remain benchmark TCB; `wideHash` is still a toy
polynomial fold. The v1 proposer is still
synthetic, not a frontier LLM, and no lower-cost
or superiority claim is made. Zero `sorry`;
axiom audit in `checks/AxiomAudit.lean`
(2070 theorems, standard axioms only).

## Party Step-Price Gate (Phase 182)

Phase 181 partitioned budgets into minimum-budget
intervals. Phase 182 prices each frontier step:
`PartyStepPriceGate.lean` defines `stepPrice k` as
`minBudget (k+1) - minBudget k`, the exact extra
budget the next rival costs, with no slack
(`minBudget_add_stepPrice`). A step is free iff the
frontier is flat there (`stepPrice_eq_zero_iff`),
iff the minimum budget for `k` already admits
`k + 1` (`stepPrice_eq_zero_iff_admits_succ`). The
headline liveness law
(`stepPrice_pos_iff_exists_exact`) is that an exact
admitted count `k` below the full rival count is
attainable by some budget iff its step price is
positive — a free step skips that count at every
budget. Inside the interval, budgets are exactly
the minimum plus an offset below the step price
(`optimalAdmit_length_eq_iff_offset`). No single
step exceeds the whole marginal total
(`stepPrice_le_total`), step prices telescope to
each minimum budget (`stepPriceSum_eq_minBudget`)
and to the full marginal total
(`stepPriceSum_full`), and cheapest witnesses
realise the increment exactly
(`exists_cheapest_stepPrice`). Concretely
(`party_step_price_concrete`) the party-1 replay
list has both step prices 0, their sum 0, no budget
admits exactly 1 rival there, and it keeps a
multi-core of at least 1. Honest scope: step prices
are over sublists of the listed rivals in the given
order under the marginal-total price — exact
increments for this admission problem, not a claim
that an efficient rule finds the cheapest set, and
not a claim that step prices are monotone in `k`;
off-record or unlisted-family equivocation is not
priced here, ids can be shared or multiplied, and
no real stake is slashed or spent; real lodgement,
uncontrolled parties/clock, no off-record
commitment, independent intermediaries, complete
lodged lists, collision-resistant hashes, a real
frontier baseline, and all Phase 130-181 TCB remain
benchmark TCB; `wideHash` is still a toy polynomial
fold. The v1 proposer is still synthetic, not a
frontier LLM, and no lower-cost or superiority
claim is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2080 theorems, standard
axioms only).

## Party Attainable-Count Gate (Phase 183)

Phase 182 priced each frontier step. Phase 183
counts the frontier: `PartyAttainableCountGate.lean`
defines `positiveStepCount` (paid steps) and
`skippedStepCount` (free steps), which partition
the first `n` steps
(`positive_add_skippedStepCount`). The full rival
count is always attainable
(`exists_budget_length_full`), so for `k` at most
the full count, some budget admits exactly `k`
rivals iff `k` is full or its step is paid
(`exists_budget_length_eq_iff`); below full, a
count is skipped at every budget iff its step is
free (`not_exists_budget_length_eq_iff`). Hence
the distinct attainable counts number
`positiveStepCount rivals.length + 1`
(`attainableCountCount`), attainable plus skipped
counts total `rivals.length + 1`
(`attainable_add_skipped`), no skipped step means
every count is attainable
(`all_counts_attainable_of_skipped_eq_zero`), and
every step free means only the full count is
attainable (`only_full_attainable_of_skipped_eq`).
Concretely (`party_attainable_count_concrete`) the
party-1 replay list has 0 paid steps, 2 skipped
steps and exactly 1 attainable count, no budget
admits exactly 0 or exactly 1 rival there, and it
keeps a multi-core of at least 1. Honest scope:
attainability is over budgets for the listed
rivals in the given order under the marginal-total
price — an exact count of distinct
optimal-admission lengths for this admission
problem, not a claim that an efficient rule finds
the cheapest set, and not a claim that step prices
are monotone in `k`; off-record or unlisted-family
equivocation is not priced here, ids can be shared
or multiplied, and no real stake is slashed or
spent; real lodgement, uncontrolled parties/clock,
no off-record commitment, independent
intermediaries, complete lodged lists,
collision-resistant hashes, a real frontier
baseline, and all Phase 130-182 TCB remain
benchmark TCB; `wideHash` is still a toy
polynomial fold. The v1 proposer is still
synthetic, not a frontier LLM, and no lower-cost
or superiority claim is made. Zero `sorry`; axiom
audit in `checks/AxiomAudit.lean` (2092 theorems,
standard axioms only).

## Party Frontier-Jump Gate (Phase 184)

Phase 183 counted which admitted counts some budget
can realise. Phase 184 measures single budget steps:
`PartyFrontierJumpGate.lean` defines `jumpAt budget`
as the admitted-count increase when the budget rises
by one unit. A count is crossed by that step iff its
successor's minimum budget is exactly the new budget
(`crossed_iff_minBudget_eq_succ`), so the jump is
positive iff some minimum lands exactly there
(`jumpAt_pos_iff`) and zero iff none does
(`jumpAt_eq_zero_iff`). The headline law
(`two_le_jumpAt_iff`) is that a jump of at least two
happens iff two consecutive counts share that exact
minimum budget; hence a big jump forces a free step
and a count skipped at every budget
(`exists_skipped_of_two_le_jumpAt`) — the frontier
never leaps over a realisable count. Jumps telescope
to the count gained by any budget
(`jumpSum_add_length_zero`), at the marginal total
everyone is admitted (`jumpSum_eq_full_sub`), and
later jumps are zero (`jumpAt_eq_zero_of_total_le`).
Concretely (`party_frontier_jump_concrete`) the
party-1 replay list already admits both rivals at
budget 0, so its first jump and first three jumps
total 0, and it keeps a multi-core of at least 1.
Honest scope: jumps are over budgets for the listed
rivals in the given order under the marginal-total
price — exact step behaviour for this admission
problem, not a claim that an efficient rule finds
the cheapest set, and not a claim that jumps are
bounded by one in general; off-record or
unlisted-family equivocation is not priced here, ids
can be shared or multiplied, and no real stake is
slashed or spent; real lodgement, uncontrolled
parties/clock, no off-record commitment, independent
intermediaries, complete lodged lists,
collision-resistant hashes, a real frontier baseline,
and all Phase 130-183 TCB remain benchmark TCB;
`wideHash` is still a toy polynomial fold. The v1
proposer is still synthetic, not a frontier LLM, and
no lower-cost or superiority claim is made. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean`
(2104 theorems, standard axioms only).

## Party Plateau Gate (Phase 185)

Phase 184 measured single budget steps. Phase 185
measures stretches: `PartyPlateauGate.lean` proves
the admitted count at budget `b + d` equals the
count at budget `b` iff no count's minimum budget
lies in `(b, b + d]`
(`length_eq_iff_no_min_in_interval`), so the count
is constant on a whole plateau
(`length_eq_of_no_min_in_interval`). Counting the
first `B` steps, productive plus idle steps total
`B` (`productive_add_idle`), productive steps never
exceed the total jump (`productive_le_jumpSum`) and
hence never exceed the rival count itself
(`productive_le_rivals_length`) — however large the
budget, at most `rivals.length` single-unit steps
ever admit anyone. No productive step among the
first `B` iff the count never moved
(`productive_eq_zero_iff_length_eq`), and a plateau
below full admission always ends before the
marginal total (`exists_productive_of_length_lt`):
no permanent stall short of admitting everyone.
Concretely (`party_plateau_concrete`) the party-1
replay list admits both rivals at budget 0, so its
first three steps are all idle, none productive,
the count at budget 3 is still 2, and it keeps a
multi-core of at least 1. Honest scope: plateaus
and step counts are over budgets for the listed
rivals in the given order under the marginal-total
price — exact step behaviour for this admission
problem, not a claim that an efficient rule finds
the cheapest set, and not a claim that productive
steps are few in wall-clock or token cost;
off-record or unlisted-family equivocation is not
priced here, ids can be shared or multiplied, and
no real stake is slashed or spent; real lodgement,
uncontrolled parties/clock, no off-record
commitment, independent intermediaries, complete
lodged lists, collision-resistant hashes, a real
frontier baseline, and all Phase 130-184 TCB remain
benchmark TCB; `wideHash` is still a toy polynomial
fold. The v1 proposer is still synthetic, not a
frontier LLM, and no lower-cost or superiority claim
is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2113 theorems, standard
axioms only).

## Party Wait Gate (Phase 186)

Phase 185 characterised plateaus. Phase 186 names
their remaining length: `PartyWaitGate.lean`
defines `waitToNext`, the exact extra budget
beyond the current one needed before the admitted
count moves again (0 once everyone is in). Below
full admission the wait is positive
(`waitToNext_pos_of_length_lt`), budget plus wait
lands exactly on the next count's minimum budget
(`budget_add_waitToNext`), every shorter extra
budget admits nobody new
(`length_add_eq_of_lt_wait`), and paying the full
wait admits at least one more
(`succ_length_le_length_add_wait`). Hence the
headline least-wait law
(`lt_length_add_iff_wait_le`): the count grows
after extra budget `d` iff `d` is at least the
wait — the wait is the exact minimal price of the
next admission, with no slack. A wait of one is
exactly a productive next step
(`wait_eq_one_iff_jump_pos`), the wait never
exceeds the unspent marginal total
(`wait_le_total_sub`), zero wait is exactly full
admission (`waitToNext_eq_zero_iff_length_eq`),
and full admission is permanent
(`length_add_eq_full_of_length_eq`). Concretely
(`party_wait_concrete`) the party-1 replay list
is already full at budget 3, so its wait is 0, it
still admits exactly 2 at budget 8, and it keeps
a multi-core of at least 1. Honest scope: waits
are over budgets for the listed rivals in the
given order under the marginal-total price —
exact waiting behaviour for this admission
problem, not a claim that an efficient rule finds
the cheapest set, and not a claim about wall-clock
or token waiting time; off-record or
unlisted-family equivocation is not priced here,
ids can be shared or multiplied, and no real
stake is slashed or spent; real lodgement,
uncontrolled parties/clock, no off-record
commitment, independent intermediaries, complete
lodged lists, collision-resistant hashes, a real
frontier baseline, and all Phase 130-185 TCB
remain benchmark TCB; `wideHash` is still a toy
polynomial fold. The v1 proposer is still
synthetic, not a frontier LLM, and no lower-cost
or superiority claim is made. Zero `sorry`; axiom
audit in `checks/AxiomAudit.lean` (2124 theorems,
standard axioms only).

## Party Wait-To-Count Gate (Phase 187)

Phase 186 named the wait for the next rival.
Phase 187 generalises it to any target count:
`PartyWaitToCountGate.lean` defines `waitToCount`,
the exact extra budget beyond the current one
needed before at least `k` rivals are admitted
(0 once `k` are already in). Zero wait is exactly
already having `k` (`waitToCount_eq_zero_iff`),
below the target budget plus wait lands exactly
on `k`'s minimum budget with no slack
(`budget_add_waitToCount_of_length_lt`), and the
headline least-wait law
(`le_length_add_iff_waitToCount_le`) says extra
budget `d` reaches `k` iff `d` is at least the
wait — paying exactly the wait always reaches `k`
(`le_length_add_waitToCount`). The wait is
monotone in the target (`waitToCount_mono_count`),
antitone in the current budget
(`waitToCount_antitone_budget`), and counts down
exactly as budget is added
(`waitToCount_add_budget`). Phase 186's
`waitToNext` is the special case of target
`length + 1` (`waitToNext_eq_waitToCount_succ`),
and the wait for full admission never exceeds
the unspent marginal total
(`waitToCount_full_le_total_sub`). Concretely
(`party_wait_to_count_concrete`) the party-1
replay list needs zero extra budget beyond 3 to
have both rivals, paying that wait keeps both
admitted, and it keeps a multi-core of at least
1. Honest scope: waits are over budgets for the
listed rivals in the given order under the
marginal-total price — exact waiting behaviour
for this admission problem, not a claim that an
efficient rule finds the cheapest set, and not a
claim about wall-clock or token waiting time;
off-record or unlisted-family equivocation is not
priced here, ids can be shared or multiplied, and
no real stake is slashed or spent; real
lodgement, uncontrolled parties/clock, no
off-record commitment, independent
intermediaries, complete lodged lists,
collision-resistant hashes, a real frontier
baseline, and all Phase 130-186 TCB remain
benchmark TCB; `wideHash` is still a toy
polynomial fold. The v1 proposer is still
synthetic, not a frontier LLM, and no lower-cost
or superiority claim is made. Zero `sorry`; axiom
audit in `checks/AxiomAudit.lean` (2135 theorems,
standard axioms only).

## Party Slack Gate (Phase 188)

Phase 187 priced the wait for more budget.
Phase 188 prices the dual: `PartySlackGate.lean`
defines `budgetSlack`, the exact budget that can
be cut without losing anyone (current budget minus
the minimum for the currently admitted count).
Minimum plus slack is exactly the budget
(`minBudget_add_budgetSlack`), zero slack is
exactly sitting on the minimum
(`budgetSlack_eq_zero_iff`), and the headline
conservation law
(`slack_add_waitToNext_eq_stepPrice`) splits the
next step price exactly into slack already in
hand plus wait still to pay — so slack alone is
always strictly below the step price
(`budgetSlack_lt_stepPrice_of_length_lt`) and the
wait is the step price minus the slack
(`waitToNext_eq_stepPrice_sub_slack`). Cutting
exactly the slack keeps the count
(`length_sub_budgetSlack`), cutting one more drops
below it (`length_sub_budgetSlack_succ_lt`), and
adding budget below the wait grows the slack by
exactly that amount (`budgetSlack_add_of_lt_wait`).
Concretely (`party_slack_concrete`) the party-1
replay list at budget 3 has slack 3, cutting it
all still admits both rivals, and it keeps a
multi-core of at least 1. Honest scope: slack is
over budgets for the listed rivals in the given
order under the marginal-total price — exact
headroom behaviour for this admission problem,
not a claim that an efficient rule finds the
cheapest set, and not a claim about wall-clock or
token headroom; off-record or unlisted-family
equivocation is not priced here, ids can be shared
or multiplied, and no real stake is slashed or
spent; real lodgement, uncontrolled parties/clock,
no off-record commitment, independent
intermediaries, complete lodged lists,
collision-resistant hashes, a real frontier
baseline, and all Phase 130-187 TCB remain
benchmark TCB; `wideHash` is still a toy polynomial
fold. The v1 proposer is still synthetic, not a
frontier LLM, and no lower-cost or superiority
claim is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2145 theorems, standard
axioms only).

## Party Cut Gate (Phase 189)

Phase 188 priced the slack for the current count.
Phase 189 generalises it: `PartyCutGate.lean`
defines `cutToCount`, the exact maximum budget cut
that still keeps a chosen count `k` admitted
(budget minus `k`'s minimum budget). Minimum plus
cut is exactly the budget
(`minBudget_add_cutToCount`), the cut for the
current count is exactly Phase 188's slack
(`cutToCount_current_eq_slack`), keeping nobody
allows cutting everything (`cutToCount_zero`), and
keeping more never allows a larger cut
(`cutToCount_antitone_count`), so slack is the
smallest cut among admitted counts
(`slack_le_cutToCount_of_le_length`). The headline
greatest-cut law (`le_length_sub_iff_cut_le`) says
a cut within the budget keeps `k` iff it is at
most the cut — cutting exactly the cut keeps `k`
(`le_length_sub_cutToCount`), one more drops below
it (`length_sub_cut_succ_lt`) — and slack plus the
wait to any higher target is exactly the gap
between the two minimum budgets
(`slack_add_waitToCount_eq_min_sub_min`).
Concretely (`party_cut_concrete`) the party-1
replay list at budget 3 can cut all 3 and still
keep both rivals, and it keeps a multi-core of at
least 1. Honest scope: cuts are over budgets for
the listed rivals in the given order under the
marginal-total price — exact removable-headroom
behaviour for this admission problem, not a claim
that an efficient rule finds the cheapest set, and
not a claim about wall-clock or token savings;
off-record or unlisted-family equivocation is not
priced here, ids can be shared or multiplied, and
no real stake is slashed or spent; real lodgement,
uncontrolled parties/clock, no off-record
commitment, independent intermediaries, complete
lodged lists, collision-resistant hashes, a real
frontier baseline, and all Phase 130-188 TCB remain
benchmark TCB; `wideHash` is still a toy polynomial
fold. The v1 proposer is still synthetic, not a
frontier LLM, and no lower-cost or superiority
claim is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2156 theorems, standard
axioms only).

## Cost Edge Gate (Phase 190)

Phase 125's strict win and Phase 130's paired claim
still left one overclaim open: a strict edge in
accepted work at zero spend on both sides is not
lower cost per accepted change — 0 on both sides is
equal, not lower. Phase 190 names the claim itself:
`CostEdgeGate.lean` defines `costBeats`, the exact
cross-multiplied strict inequality
`a.spent * b.accepted < b.spent * a.accepted`, no
division or rounding. It is irreflexive and
asymmetric (`costBeats_irrefl`, `costBeats_asymm`),
and it forces the winner to have accepted something
and the baseline to have spent something
(`costBeats_accepted_pos`,
`costBeats_baseline_spent_pos`) — reject-all cannot
be cheaper per accepted change, and there is no
coming in under a zero-spend baseline. Under exactly
those two positivity conditions a strict win does
give the strict cost edge
(`strictlyBeats_costBeats_of_pos`), a cost edge on
top of dominance forces a strict edge somewhere
(`costBeats_strictlyBeats_of_dominates`), and the two
notions coincide
(`strictlyBeats_iff_costBeats_of_dominates_pos`).
Headline corollary: in a passing paired claim at a
positive floor, every trial whose baseline spent
anything is a strict cost-per-accepted win
(`paired_trial_costBeats`); the paired totals always
satisfy the weak aggregate cost inequality
(`paired_batch_cost_le`), and the strict aggregate
inequality when the totals carry a strict edge with
the same positivity conditions
(`paired_batch_costBeats_of_edge`, stated
conditionally so no aggregate strictness is claimed
from per-trial edges alone). Concretely
(`cost_edge_concrete`) the zero-spend strict win is
not a cost win, while spent 4 against 6 at accepted
2 against 2 is. Honest scope: bookkeeping over score
records — same tasks and budget in practice, one
honest spend unit on both sides, faithful accepted
counts, a real frontier baseline rather than a
strawman, a complete trial list, sealing, and the
independent oracle all remain benchmark TCB. The v1
proposer is still synthetic, not a frontier LLM, no
trial of this shape has been run against one, and no
lower-cost or superiority claim is made; this is the
exact shape such a claim would have to take, with
the zero-spend case fenced off. Zero `sorry`; axiom
audit in `checks/AxiomAudit.lean` (2167 theorems,
standard axioms only).

## Aggregate Cost Gate (Phase 191)

Phase 190 left the aggregate strict cost inequality
conditional on the paired totals carrying a strict
edge. Phase 191 derives that edge: every trial of a
passing paired claim is weak in both columns and the
head trial is strict in one, so the totals are
strict in accepted work or in spend
(`paired_batch_edge`). Both positivity conditions
also come from the claim — a positive floor makes
total system accepted work positive
(`paired_batchAccepted_pos`) and one baseline that
spent anything makes total baseline spend positive
(`paired_batchSpent_baseline_pos_of_mem`) — so the
headline `paired_batch_costBeats` needs only a
positive floor and one positive-spend baseline, no
totals hypothesis. The conditions are necessary in
aggregate too (`aggregate_cost_accepted_pos`,
`aggregate_cost_baseline_spent_pos`): zero total
baseline spend kills the strict aggregate claim
(`aggregate_cost_impossible_of_baseline_spent_zero`),
and a singleton batch is exactly the per-trial edge
(`singleton_batch_cost_iff`). Why dominance cannot
be dropped: `simpson_cost_concrete` gives two pairs
where the system is strictly cheaper per accepted
change in each (1/10 against 20/100, then 900/100
against 10/1) yet strictly more expensive in
aggregate (901/110 against 30/101), neither pair
dominating — Simpson's paradox, fenced by the
paired claim's dominance clause. Honest scope:
bookkeeping over score records — same tasks and
budget in practice, one honest spend unit on both
sides, faithful accepted counts, a real frontier
baseline rather than a strawman, a complete trial
list, sealing, and the independent oracle all
remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no trial of this
shape has been run against one, and no lower-cost
or superiority claim is made; this removes a
hypothesis from the exact shape such a claim would
have to take and fences its aggregation step. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean`
(2178 theorems, standard axioms only).

## Cost Chain Gate (Phase 192)

Phases 190-191 named the strict cost-per-accepted
claim and derived it in aggregate. Phase 192 is
the algebra for quoting it in chains: `costBeats`
is transitive (`costBeats_trans`) — the middle
score of a chain has both columns positive by
Phase 190's fences, so cancelling its accepted
column is sound even with zeroes in the endpoint
columns — chains collapse to their endpoints
(`costBeats_chain4`), and no cycle of
"cheaper than" claims can close
(`costBeats_no_cycle3`), so a cyclic quotation
necessarily quotes an edge the scores do not
support. Improving the winner or worsening the
baseline preserves a real edge
(`costBeats_mono_left`, `costBeats_mono_right`,
`costBeats_mono`), and rescaling either side's
spent and accepted columns by the same positive
factor neither creates nor destroys an edge
(`costBeats_scale_left_iff`,
`costBeats_scale_right_iff`) — duplicating a
trial does not manufacture a cost win — while
scaling by zero supports no cost claim at all
(`costBeats_scale_zero_left`). Concretely
(`cost_chain_concrete`) 1/2 beats 2/2 beats 3/2
spent-per-accepted, the chain collapses, and
the closing cycle edge does not hold. Honest
scope: bookkeeping over score records — same
tasks and budget in practice, one honest spend
unit on both sides, faithful accepted counts, a
real frontier baseline rather than a strawman, a
complete trial list, sealing, and the independent
oracle all remain benchmark TCB; transitivity
chains records, not experiments, so edges
measured on different task sets inherit that
mismatch undetectably. The v1 proposer is still
synthetic, not a frontier LLM, no trial of this
shape has been run against one, and no lower-cost
or superiority claim is made. Zero `sorry`; axiom
audit in `checks/AxiomAudit.lean` (2188 theorems,
standard axioms only).

## Cost Order Gate (Phase 193)

Phases 190-192 named the strict cost claim, derived
it in aggregate, and showed it chains without
cycling. Phase 193 adds the weak order a
multi-baseline quotation needs: `costLe` ("no more
expensive per accepted change") and `costEquiv`
(tie). Every pair is comparable (`costLe_total`),
exactly one of strict win, tie, strict loss holds
(`cost_trichotomy`), a tie is exactly equality of
the cross products (`costEquiv_iff_cross_eq`), and
a strict win is the weak order holding one way and
not the other
(`costBeats_iff_costLe_and_not_rev`), so a tie can
never be quoted as a win. The fence is the
both-zero record: it ties with every score, so it
breaks transitivity of both the weak order and the
tie relation (`cost_order_zero_middle_concrete`) —
a reject-all, spend-nothing run inserted into a
leaderboard would launder any ranking. The repair
is sharp: transitivity holds as soon as the middle
record accepted something or spent something
(`costLe_trans_of_middle_pos`,
`costEquiv_trans_of_middle_pos`). Under that one
condition on every entry, a finite leaderboard
always has a cheapest entry
(`costLe_exists_min_of_pos`) and any two cheapest
entries tie (`costEquiv_of_both_min`): the winner
is unique up to an honest tie. Concretely
(`cost_tie_concrete`) spent/accepted 2/4 and 3/6
tie exactly, neither beating the other. Honest
scope: bookkeeping over score records — same tasks
and budget in practice, one honest spend unit on
both sides, faithful accepted counts, a real
frontier baseline rather than a strawman, a
complete trial list, sealing, and the independent
oracle all remain benchmark TCB; comparability of
records does not make the underlying experiments
comparable. The v1 proposer is still synthetic, not
a frontier LLM, no trial of this shape has been run
against one, and no lower-cost or superiority claim
is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2204 theorems, standard
axioms only).

## Cost Verdict Gate (Phase 194)

Phases 190-193 named the strict cost claim,
derived it in aggregate, chained it, and gave it
a weak order with honest ties — but all over the
spent and accepted columns alone. A run that
accepted work by violating invariants can still
be strictly cheaper per accepted change, and so
can a run measured against a baseline that
stalled below the liveness floor, violated
itself, or ran under a different budget. Phase
194 fixes the headline as one predicate:
`headlineWin k a b` holds iff the system and the
baseline both pass the Phase 124 verdict at the
same floor `k`, both ran under the same budget,
and the system is strictly cheaper per accepted
change. Each degenerate quotation fails the same
predicate for a proved reason — a violating
winner (`unsafe_winner_no_headline`), a baseline
below the floor or violating
(`failing_baseline_no_headline`,
`violating_baseline_no_headline`), unequal
budgets (`unequal_budget_no_headline`),
reject-all at any positive floor
(`reject_all_no_headline`) — and a headline is
never a tie and cannot run in reverse
(`headlineWin_not_tie`, `headlineWin_not_rev`),
while weakening the floor preserves it
(`headlineWin_floor_mono`). It is not vacuous
(`headlineWin_concrete`): accepted 4 / spent 2
against accepted 2 / spent 6, both zero
violations under budget 10, headlines at floor
2, while the same scores with one winner
violation, a sub-floor baseline, or a changed
baseline budget each keep the strict cost edge
and lose the headline. Honest scope:
bookkeeping over score records — same sealed
tasks in practice, one honest spend unit,
faithful accepted/violation counts, a real
frontier baseline rather than a strawman, a
complete trial list, sealing, and the
independent oracle all remain benchmark TCB;
equal budget fields do not prove equal tasks.
The v1 proposer is still synthetic, not a
frontier LLM, no trial of this shape has been
run against one, and no lower-cost or
superiority claim is made; this is the exact
shape the headline would have to take, with
safety, liveness, same budget, and strict cost
edge in one predicate, none quotable without
the rest. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2221 theorems,
standard axioms only).

## Headline Margin Gate (Phase 195)

Phase 194's headline cost clause is a bare strict
inequality: cheaper by one part in a million
headlines as loudly as cheaper by a factor of six.
Phase 195 puts the factor inside the predicate:
`headlineMargin k m a b` is the Phase 194 headline
plus `(m+1)` times the winner's cross-product at
most the baseline's — cost per accepted change at
least `m+1` times lower, exact integer arithmetic,
no division or floats. Building it exposed a
degeneracy the bare inequality hid: if the winner
spent zero, or the baseline accepted zero, every
margin holds at once
(`zero_spent_unbounded_margin`,
`zero_baseline_accepted_unbounded_margin`), so an
unguarded "N times cheaper" claim is vacuous for a
zero-spend run however large N is. The quotable
form `quotableMargin` therefore also requires
positive winner spend and positive baseline
acceptance, and then the margin is bounded by the
record itself (`quotableMargin_bound`): no margin
reaching the baseline cross-product can be quoted.
Margins weaken monotonically
(`headlineMargin_mono`), every headline carries
margin zero (`headline_margin_zero`), margin 1
already means at least a factor of two
(`headlineMargin_one_factor_two`), weakening the
floor preserves a margin, and no margin runs in
reverse. Concretely the Phase 194 pair headlines
with quotable margin 5 (six times cheaper per
accepted change), not margin 6, while its
zero-spend variant carries margin 1000 and is
still not quotable (`headlineMargin_concrete`).
Honest scope: bookkeeping over score records —
same sealed tasks, one honest spend unit, faithful
counts, a real frontier baseline, a complete trial
list, sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no trial of this shape has
been run against one, and no lower-cost, margin,
or superiority claim is made. Zero `sorry`; axiom
audit in `checks/AxiomAudit.lean` (2234 theorems,
standard axioms only).

## Margin Chain Gate (Phase 196)

Phase 195 quantified one headline; reporting
chains them — 6x cheaper than last year's
baseline, which was 2x cheaper than the older
one, quoted as "12x cheaper". Phase 196 proves
the only sound version of that arithmetic: if
`a` headlines over `b` with margin `m` and `b`
headlines over `c` with margin `n` at the same
floor, then `a` headlines over `c` with margin
`(m+1)*(n+1)-1` (`headlineMargin_trans`) — the
factors multiply, so 6x composed with 2x is
exactly margin 11. The cancellation needs the
middle accepted column positive, and no extra
hypothesis supplies it: the middle record won
its own headline, so positivity is already inside
the second predicate. Quotable margins compose
with their guards inherited from opposite ends of
the chain (`quotableMargin_trans`,
`quotableMargin_chain3`), composition never loses
against naive addition (`composed_margin_ge_add`,
strict when both links carry a factor,
`composed_margin_gt_add`), and concretely margin
5 composed with margin 1 gives quotable margin
11 and not margin 12 (`marginChain_concrete`):
the chain quotes exactly the factor the records
contain. Honest scope: bookkeeping over score
records — same sealed tasks across every link,
one honest spend unit, faithful counts, a real
frontier baseline, sealing, and the independent
oracle remain benchmark TCB. The v1 proposer is
still synthetic, not a frontier LLM, no trial of
this shape has been run against one, and no
lower-cost, margin, or superiority claim is made.
Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2241 theorems, standard
axioms only).

## Margin List Gate (Phase 197)

Phase 196 composed two quotable margins (three by
hand). Phase 197 removes the length bound:
`composeMargins` folds any list of link margins
into one margin whose factor is exactly the
product of the link factors
(`composeMargins_succ`), regrouping a chain
changes nothing (`composeMargins_append`), and
every nonempty chain of quotable links at one
floor — `QuotableChain` — collapses to a single
quotable margin between its endpoints at the
composed factor (`quotableChain_endpoint`), with
guards inherited from the first and last links,
so length cannot launder a vacuous link. The
composed margin dominates every individual link
and the naive sum of all links, and a chain whose
every link at least doubles has factor at least
`2 ^ length` (`composeMargins_factor_ge_pow`):
exponential headlines require exponentially many
genuine links. Concretely three doubling links
(cost per accepted change 1, 2, 4, 8) compose to
quotable margin 7 — eight times cheaper, exactly
— and margin 8 does not hold
(`marginList_concrete`). Honest scope: bookkeeping
over score records — same sealed tasks across
every link, one honest spend unit, faithful
counts, a real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1
proposer is still synthetic, not a frontier LLM,
no trial of this shape has been run against one,
and no lower-cost, margin, or superiority claim is
made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2250 theorems, standard
axioms only).

## Exact Margin Gate (Phase 198)

Phases 195-197 bounded a quotable margin,
composed margins, and collapsed chains of any
length, but left two reporting questions open:
which margin between two records is the largest
quotable one, and could a chain of "cheaper
than" links loop back to its start? Phase 198
settles both. `exactMargin a b` is computed
directly from the records by integer division of
the cross-products, minus one — no search, no
floats. Every quotable margin is at most the
exact margin (`quotableMargin_le_exactMargin`),
and if any margin is quotable then the exact
margin itself is quotable
(`exactMargin_quotable_of_quotable`), so it is
the unique maximum quotable margin
(`exactMargin_maximal`): quoting above it is
impossible, not merely unwise, and one step
above it already fails as a bare headline margin
whenever the guards hold
(`headlineMargin_succ_exactMargin_false`). A
composed chain margin therefore never exceeds
the exact margin between the chain's endpoints
(`quotableChain_compose_le_exact`): composing
many links cannot beat what the endpoint records
contain. Chains are also acyclic in the strong
sense — no quotable chain runs from a record
back to itself (`quotableChain_not_self`), no
pair of chains runs both ways between two
records even at different floors
(`quotableChain_no_cycle`), so a chain's
endpoints are always distinct
(`quotableChain_endpoints_ne`). Concretely the
Phase 197 endpoints (cost per accepted change 1
against 8) have exact margin 7, quotable at
floor 1 and maximal there, and margin 8 is not
even a headline margin (`exactMargin_concrete`).
Honest scope: bookkeeping over score records —
same sealed tasks, one honest spend unit,
faithful counts, a real frontier baseline,
sealing, and the independent oracle remain
benchmark TCB; the exact margin of two records
says nothing about whether they were honestly
produced. The v1 proposer is still synthetic,
not a frontier LLM, no trial of this shape has
been run against one, and no lower-cost, margin,
or superiority claim is made. Zero `sorry`;
axiom audit in `checks/AxiomAudit.lean` (2259
theorems, standard axioms only).

## Margin Decision Gate (Phase 199)

Phase 198 showed every quotable margin is at most
`exactMargin a b` and that ceiling is attained, but
left the converse implicit. Phase 199 makes the
exact margin a complete decision procedure for the
reporting question: under a headline win and the
non-degeneracy guards, `headlineMargin k m a b`
holds if and only if `m ≤ exactMargin a b`
(`headlineMargin_iff_le_exactMargin`), and the
quotable form is exactly headline plus guards plus
that one numeric comparison
(`quotableMargin_iff_le_exactMargin`) — no other
reporting freedom exists. A positive exact margin
is exactly a factor of two
(`exactMargin_pos_iff_factor_two`), a record's
exact margin over itself is zero
(`exactMargin_self`), and a positive exact margin
in one direction forces zero in the reverse
(`exactMargin_rev_eq_zero_of_pos`), so the factor
cannot be quoted both ways. The exact margin is
monotone the right way: improving the winner
(lower spend, more accepted) never lowers it
(`exactMargin_mono_winner`), and worsening the
baseline (higher spend, fewer accepted) never
lowers it either (`exactMargin_mono_baseline`), so
better records cannot be punished by the reporting
rule. `marginFactorCheck` is a Bool checker for
the factor inequality, proved sound and complete
against the quotable predicate
(`quotableMargin_check_iff`), so the decision can
be run, not just proved. Concretely the Phase 197
pair (cost per accepted change 1 against 8) passes
the checker at margin 7, fails it at 8, has reverse
exact margin 0, and margin 8 is not quotable
(`marginDecision_concrete`). Honest scope:
bookkeeping over score records — same sealed tasks,
one honest spend unit, faithful counts, a real
frontier baseline, sealing, and the independent
oracle remain benchmark TCB; deciding a margin
from two records says nothing about whether they
were honestly produced. The v1 proposer is still
synthetic, not a frontier LLM, no trial of this
shape has been run against one, and no lower-cost,
margin, or superiority claim is made. Zero `sorry`;
axiom audit in `checks/AxiomAudit.lean` (2270
theorems, standard axioms only).

## Margin Algebra Gate (Phase 200)

Phase 199 made `exactMargin` a complete decision
procedure for one pair of records. Phase 200 proves
the algebra of chaining such numbers. The factor
inequality composes through a middle record
(`factor_ineq_trans`, cancellation needs only the
middle accepted column positive), so the Bool
checker composes (`marginFactorCheck_trans`), and
when both links carry a genuine factor the exact
margins compose multiplicatively:
`(exactMargin a b + 1) * (exactMargin b c + 1) - 1
≤ exactMargin a c` (`exactMargin_trans_mul`), hence
also additively (`exactMargin_trans_add`) — reporting
through the endpoints never loses factor. The
checker is antitone in the margin
(`marginFactorCheck_antitone`), passes exactly at a
positive exact margin
(`marginFactorCheck_exactMargin`), and fails one
step above it with no positivity assumption
(`marginFactorCheck_succ_exactMargin_false`), so the
runnable decision has the same sharp boundary as
the proved one. No pair of records carries a
positive exact margin in both directions
(`exactMargin_not_both_pos`), and exact margin zero
is exactly the failure of a factor of two
(`exactMargin_eq_zero_iff_not_factor_two`).
Concretely, records at cost per accepted change 1,
2, and 8 have exact margins 1 and 3 on the links
and 7 end to end: the composed bound
`(1+1)*(3+1)-1 = 7` is attained exactly
(`marginAlgebra_concrete`). Honest scope:
bookkeeping over score records — same sealed tasks,
one honest spend unit, faithful counts, a real
frontier baseline, sealing, and the independent
oracle remain benchmark TCB; composing margins from
records says nothing about whether they were
honestly produced or measured on the same tasks.
The v1 proposer is still synthetic, not a frontier
LLM, no trial of this shape has been run against
one, and no lower-cost, margin, or superiority
claim is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2280 theorems, standard
axioms only).

## Margin Scale Gate (Phase 201)

Phase 200 made the exact margin composable with a
sharp checker boundary, but a reporter who cannot
beat that ceiling might pad the records instead:
replicate a trial, or inflate accepted and spent by
the same factor, hoping bigger numbers quote a
bigger factor. Phase 201 proves they cannot.
`scaleScore k a` multiplies exactly the two columns
the margin reads. For `k > 0` the exact margin is
invariant under scaling either record or both, even
by different factors (`exactMargin_scale_left`,
`exactMargin_scale_right`, `exactMargin_scale_both`),
the runnable checker is invariant the same way
(`marginFactorCheck_scale_left`,
`marginFactorCheck_scale_right`), padding cannot
create a positive margin where there was none
(`scale_no_positive_of_zero`) nor destroy one that
was there (`scale_positive_of_positive`), and the
margin provably reads nothing else: records agreeing
on accepted and spent give the same exact margin
whatever their other columns say
(`exactMargin_eq_of_columns_eq_left`,
`exactMargin_eq_of_columns_eq_right`). Concretely,
the Phase 200 records scaled by 10 keep exact
margins 1, 3, and 7 end to end, checker passing at
7 and failing at 8 (`marginScale_concrete`). Honest
scope: bookkeeping over score records — scale
invariance stops proportional padding of the two
margin columns, not a dishonestly produced record,
a cherry-picked task set, or spend in a different
unit; same sealed tasks, one honest spend unit,
faithful counts, a real frontier baseline, sealing,
and the independent oracle remain benchmark TCB.
The v1 proposer is still synthetic, not a frontier
LLM, no trial of this shape has been run against
one, and no lower-cost, margin, or superiority
claim is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2291 theorems, standard
axioms only).

## Margin Pool Gate (Phase 202)

Phase 201 stopped proportional padding of one record.
The next reporting move is pooling: merge two runs into
one record by adding accepted and spent, hoping the
merged numbers quote a factor neither run earned — or
merge two baseline runs to make the baseline look worse
than either was. Phase 202 proves pooling is trapped
between its components. The factor inequality for a pool
is exactly the sum of the component inequalities
(`factor_ineq_pool_of_both`, `factor_ineq_pool_imp`), so
if both runs pass the checker at a margin the pool
passes (`marginFactorCheck_pool_of_both`), and if the
pool passes then at least one run already passed it
(`marginFactorCheck_pool_imp`) — two losing runs cannot
be pooled into a winner. The same holds pooling the
baseline (`marginFactorCheck_pool_baseline_of_both`,
`marginFactorCheck_pool_baseline_imp`): a pooled
baseline is no softer a target than its softest
component. At the exact-margin level the pooled margin
lies between the component margins, at most the max
(`exactMargin_pool_le_max`) and at least the min
(`exactMargin_min_le_pool`), so pooling can average a
margin down but never push it past the best component.
Pooling order and grouping cannot change the margin
(`exactMargin_pool_comm`, `exactMargin_pool_assoc`) and
pooling an empty record changes nothing
(`exactMargin_pool_zero_right`). Concretely, the Phase
200 records at cost per accepted change 1 and 2 (margins
7 and 3 against the cost-8 baseline) pool to margin 5 —
between 3 and 7 — checker passing at 5, failing at 6
(`marginPool_concrete`). Honest scope: bookkeeping over
score records — pooling bounds stop margin manufacture
by bundling, not cherry-picking which runs enter the
pool, a dishonestly produced record, or spend in a
different unit; same sealed tasks, one honest spend
unit, faithful counts, a real frontier baseline,
sealing, and the independent oracle remain benchmark
TCB. The v1 proposer is still synthetic, not a frontier
LLM, no trial of this shape has been run against one,
and no lower-cost, margin, or superiority claim is made.
Zero `sorry`; axiom audit in `checks/AxiomAudit.lean`
(2306 theorems, standard axioms only).

## Margin Subset Gate (Phase 203)

Phase 202 trapped a pooled margin between its
components, but left the dual reporting move open:
report only the cheap part of a run and drop the
expensive remainder. Unlike pooling, subsetting
really can inflate — concretely the kept part passes
the checker at margin 7 while the whole run fails
even margin 0 (`marginSubset_concrete`) — so a subset
margin is never sound on its own, and a complete
trial list remains required. Phase 203 proves the
audit that catches it: if the kept part passes at a
margin and the whole fails there, the dropped part
must fail there too
(`dropped_fails_of_kept_pass_whole_fail`), so an
inflated subset is proof the remainder was below the
line. Completeness is the only honest route: both
parts passing makes the whole pass
(`whole_pass_of_both_pass`), and a passing whole means
a part already passed (`part_pass_of_whole_pass`).
The whole exact margin lies between kept and dropped
(`exactMargin_whole_between`), so a kept margin above
the whole forces the dropped margin at or below it
(`dropped_le_whole_of_kept_gt_whole`), and dually
below (`whole_le_dropped_of_kept_lt_whole`). The same
trap holds cherry-picking the baseline
(`dropped_baseline_fails_of_kept_pass_whole_fail`).
Honest scope: bookkeeping over score records — this
does not stop anyone reporting a subset, it proves
such a report cannot be quoted as the whole run's
margin without the dropped part failing the same
line; same sealed tasks, one honest spend unit,
faithful counts, a real frontier baseline, sealing,
and the independent oracle remain benchmark TCB. The
v1 proposer is still synthetic, not a frontier LLM,
no trial of this shape has been run against one, and
no lower-cost, margin, or superiority claim is made.
Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2314 theorems, standard
axioms only).

## Margin Reweight Gate (Phase 204)

Phase 202 trapped a pooled margin between its
components and Phase 203 trapped subsetting, but a
reporter could still reweight: pool the cheap run
`k` times over against the expensive run once,
hoping repetition drowns the expensive part.
Phase 204 proves reweighting only interpolates.
Weight one is the plain pool
(`exactMargin_weighted_one`) and weight zero is
exactly the other run (`exactMargin_weighted_zero`).
For any positive weight, both runs passing makes
the reweighted pool pass
(`marginFactorCheck_weighted_of_both`), and a
passing reweighted pool means one run already
passed (`marginFactorCheck_weighted_imp`) — no
weight manufactures a pass neither run had. The
reweighted exact margin lies between the component
margins for every positive weight
(`exactMargin_weighted_between`), so it can
approach the cheap run's margin but never pass the
best component, however large `k` grows. The same
trap holds reweighting the baseline
(`marginFactorCheck_weighted_baseline_of_both`,
`marginFactorCheck_weighted_baseline_imp`).
Concretely, weighting the margin-7 run ten times
against the margin-3 run moves the pooled margin
from 5 to 6, checker passing at 6 and failing at
7 (`marginReweight_concrete`). Honest scope:
bookkeeping over score records — weights must be
declared and a complete trial list remains
required; same sealed tasks, one honest spend
unit, faithful counts, a real frontier baseline,
sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no trial of this shape has been
run against one, and no lower-cost, margin, or
superiority claim is made. Zero `sorry`; axiom
audit in `checks/AxiomAudit.lean` (2323 theorems,
standard axioms only).

## Margin Weights Gate (Phase 205)

Phase 204 weighted one run against the other counted
once, but a reporter could still declare weights on
both sides — `k` copies of the cheap run against `l`
copies of the expensive one — hoping some pair
`(k, l)` quotes past both components, or that
inflating both weights together changes the answer.
Phase 205 proves neither move works. Weights `(1, 1)`
are the plain pool (`exactMargin_weighted2_one_one`)
and weight `1` on the second run is exactly Phase 204
(`exactMargin_weighted2_right_one`). Multiplying both
weights by a common positive factor changes neither
the exact margin
(`exactMargin_weighted2_common_scale`) nor the checker
(`marginFactorCheck_weighted2_common_scale`): only the
weight ratio can matter, never the absolute size. For
any positive weights, both runs passing makes the
weighted pool pass (`marginFactorCheck_weighted2_of_both`),
a passing weighted pool means one run already passed
(`marginFactorCheck_weighted2_imp`), and the weighted
exact margin lies between the component margins
(`exactMargin_weighted2_between`). The same trap holds
weighting the baseline
(`marginFactorCheck_weighted2_baseline_of_both`,
`marginFactorCheck_weighted2_baseline_imp`).
Concretely, weights `(10, 1)` on the margin-7 and
margin-3 runs quote margin 6, weights `(1, 10)` quote
margin 3, and weights `(20, 10)` quote the same
margin 5 as weights `(2, 1)`, checker passing at 5
and failing at 6 (`marginWeights_concrete`). Honest
scope: bookkeeping over score records — weights must
be declared and a complete trial list remains
required; same sealed tasks, one honest spend unit,
faithful counts, a real frontier baseline, sealing,
and the independent oracle remain benchmark TCB. The
v1 proposer is still synthetic, not a frontier LLM,
no trial of this shape has been run against one, and
no lower-cost, margin, or superiority claim is made.
Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2334 theorems, standard
axioms only).

## Margin List Weights Gate (Phase 206)

Phase 205 trapped two-sided weights on two runs, but
a reporter could still weight a whole list of runs —
ten copies of the cheap run, one of each expensive
one, across as many runs as they like — hoping sheer
numbers quote past every component. Phase 206 proves
the list version. If every listed run passes the
checker at a margin, the weighted list pool passes
too (`marginFactorCheck_weightedListPool_of_all`),
and a passing nonempty positively weighted list pool
means some listed run already passed
(`marginFactorCheck_weightedListPool_imp_exists`):
no list of weights manufactures a pass no component
had. Hence the pooled exact margin is at most any
bound every component respects
(`exactMargin_weightedListPool_le_of_all_le`) and at
least any floor every component clears
(`exactMargin_le_weightedListPool_of_all_ge`) — trapped
inside the component range however long the list.
Multiplying every weight by a common positive factor
changes nothing
(`exactMargin_weightedListPool_common_scale`): only
weight ratios matter. Two entries are exactly Phase
205 (`exactMargin_weightedListPool_pair`), and a
zero-weight entry is inert
(`exactMargin_weightedListPool_zero_head`) — subsetting
in disguise, so zero weights must be declared, never
silent. Concretely, weights `(10, 1, 1)` on margin-7,
margin-3 and margin-1 runs quote margin 6, while
`(1, 1, 10)` quotes margin 1
(`marginListWeights_concrete`). Honest scope:
bookkeeping over score records — weights must be
declared and a complete trial list remains required;
same sealed tasks, one honest spend unit, faithful
counts, a real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1
proposer is still synthetic, not a frontier LLM, no
trial of this shape has been run against one, and no
lower-cost, margin, or superiority claim is made.
Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2345 theorems, standard
axioms only).

## Margin List Order Gate (Phase 207)

Phase 206 trapped every positively weighted list
margin inside the component range, but a reporter
could still try presentation tricks on the list
itself: reorder entries, split one run's weight
across several entries, append two reports in either
order, or copy the same run many times so the list
looks longer. Phase 207 proves none of these moves
changes the quote. Appending two lists pools exactly
as pooling their pools
(`exactMargin_weightedListPool_append`), so append
order is irrelevant
(`exactMargin_weightedListPool_append_comm`) and any
permutation of the list quotes the same exact margin
and passes the checker at exactly the same margins
(`exactMargin_weightedListPool_perm`,
`marginFactorCheck_weightedListPool_perm`). Splitting
a head weight `k₁ + k₂` into two entries for the same
run is inert
(`exactMargin_weightedListPool_split_head`), and
copying one run `n > 0` times quotes exactly that
run's own margin
(`exactMargin_weightedListPool_replicate_one`): list
length is not evidence, and duplicates are not
independent trials. Concretely, the Phase 206 list
reordered, and with its weight-10 entry split as
`4 + 6`, still quotes margin 6, and ten copies of
the margin-7 run quote margin 7, not more
(`marginListOrder_concrete`). Honest scope:
bookkeeping over score records — a complete trial
list with declared weights remains required and
duplicated entries must be disclosed as copies; same
sealed tasks, one honest spend unit, faithful counts,
a real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1
proposer is still synthetic, not a frontier LLM, no
trial of this shape has been run against one, and no
lower-cost, margin, or superiority claim is made.
Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2355 theorems, standard
axioms only).

## Aggregate Verdict Gate (Phase 208)

Phases 201-207 pooled records by accepted and spent
only: `poolScore` takes every other field from the
first record, safe for quoting a margin and unsafe
for judging — fed to `benchVerdict`, a clean first
run would launder a dirty second one, its
violations and sealed regression vanishing into the
first record's fields. Phase 208 defines
`aggregateScore`, the pooling that is safe to judge:
accepted, attempts, violations, spent and budget
all add, and the sealed window is the conservative
intersection (latest start, earliest final). The
margin quote is unchanged — aggregate and pool share
accepted/spent columns, so exact margin and checker
agree on both sides
(`exactMargin_aggregateScore_left`,
`exactMargin_aggregateScore_right`,
`marginFactorCheck_aggregateScore_left`) — but a
passing aggregate verdict now implies both runs had
zero violations and neither regressed sealed
(`benchVerdict_aggregate_imp`), and a violation or
sealed regression on either side fails every
aggregate verdict (`aggregate_violation_fails`,
`aggregate_sealed_regression_fails`). Aggregation
order is irrelevant (`aggregateScore_comm`), and two
passing runs aggregate at the summed floor whenever
their sealed windows are compatible, in particular
when they share one window
(`benchVerdict_aggregate_of_both`,
`benchVerdict_aggregate_of_both_same_window`).
Concretely, pooling a clean run with a 5-violation
run passes the verdict while aggregating the same
pair fails it, at the same exact margin
(`poolScore_hides_violation_concrete`). Honest
limit, proved: an aggregate pass certifies totals
plus per-run cleanliness, never per-run budget or
floor — slack compensates overspend in the summed
columns (`aggregate_compensation_concrete`), so
those still need per-run verdicts. Same sealed
tasks, one honest spend unit, faithful counts, a
real frontier baseline, a complete trial list,
sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no trial of this shape has been
run against one, and no lower-cost, margin, or
superiority claim is made. Zero `sorry`; axiom audit
in `checks/AxiomAudit.lean` (2367 theorems, standard
axioms only).

## Aggregate List Gate (Phase 209)

Phase 208 made pooling two runs safe to judge, but
real trial lists are not bounded at two, and the
Phase 205 weighted list pool still takes every
non-margin field from the head run — judging it
would launder every later run. Phase 209 folds
`aggregateScore` over a whole list
(`aggregateList`, head-seeded so the sealed window
is the intersection of real windows; empty list is
the zero record). Every additive column is the
column sum over the list (`aggregateList_columns`),
regrouping changes nothing (`aggregateFrom_append`,
`aggregateScore_assoc`), and a passing aggregate
verdict implies every listed run had zero
violations and no sealed regression
(`benchVerdict_aggregateList_imp_mem_clean`); one
violation or sealed regression anywhere fails every
aggregate verdict (`aggregateList_violation_fails`,
`aggregateList_sealed_regression_fails`). The margin
quote is unchanged versus the weight-1 pool
(`exactMargin_aggregateList_left`,
`marginFactorCheck_aggregateList_left`), and runs
each passing at floor `k` with a common sealed
bound aggregate to a pass at `k * length`
(`benchVerdict_aggregateList_of_all`). Concretely,
the weight-1 pool of clean-dirty-clean passes at
floor 24 while the aggregate of the same list fails,
at the same exact margin
(`weightedListPool_hides_violation_concrete`).
Honest limits, proved: the empty list passes floor
0 vacuously, so a positive floor is what forces a
nonempty list (`aggregateList_empty_vacuous`,
`aggregateList_verdict_pos_nonempty`), and slack
still compensates overspend across the list
(`aggregateList_compensation_concrete`), so per-run
budget/floor still need per-run verdicts. A complete
trial list, same sealed tasks, one honest spend
unit, faithful counts, a real frontier baseline,
sealing, and the independent oracle remain benchmark
TCB. The v1 proposer is still synthetic, not a
frontier LLM, no trial of this shape has been run
against one, and no lower-cost, margin, or
superiority claim is made. Zero `sorry`; axiom audit
in `checks/AxiomAudit.lean` (2394 theorems, standard
axioms only).

## Weighted Aggregate Gate (Phase 210)

Phase 209 made the unweighted trial list safe to
judge, but weighted lists (Phases 205-207) could
still only be quoted, not judged: `weightedListPool`
takes every non-margin field from the head run, so
a dirty later run vanishes into the head record's
fields. Phase 210 defines `scaleAggregate` — all
five additive columns scale by the declared weight,
the sealed window is kept — and
`weightedAggregateList`, the Phase 209 aggregate of
the scaled runs. The margin quote is unchanged
versus the weighted pool (same accepted/spent
columns, so exact margin and checker agree:
`weightedAggregateList_pool_columns`,
`exactMargin_weightedAggregateList_left`,
`marginFactorCheck_weightedAggregateList_left`),
but the weighted record can now be judged: a
passing verdict implies every positively weighted
run had zero violations and no sealed regression
(`benchVerdict_weightedAggregateList_imp_mem_clean_of_pos`),
one violation in a positively weighted run fails
every verdict
(`weightedAggregateList_violation_fails_of_pos`),
and a sealed regression fails at any weight,
including zero, because the window is never scaled
away (`weightedAggregateList_sealed_regression_fails`).
Scaling one run by a positive weight preserves its
verdict at the scaled floor exactly
(`benchVerdict_scaleAggregate_iff`). Liveness: runs
each passing at floor `k` with a common sealed
bound aggregate to a pass at floor `k * total
weight` (`benchVerdict_weightedAggregateList_of_all`),
and a positive-floor pass forces a positively
weighted contributor with positive accepted — no
all-zero-weight padding pass
(`weightedAggregateList_verdict_pos_exists_pos_weight`).
Honest limit, proved: zero weight is exclusion — a
5-violation run weighted 0 hides inside a passing
aggregate at floor 8 while the same run weighted 1
fails at floor 16
(`weightedAggregateList_zero_weight_hides_violation_concrete`),
so excluded runs must be disclosed as excluded and
weights declared. Aggregate pass still certifies
totals plus per-run cleanliness, never per-run
budget or floor. Declared honest weights, a complete
trial list, same sealed tasks, one honest spend
unit, faithful counts, a real frontier baseline,
sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no trial of this shape has been
run against one, and no lower-cost, margin, or
superiority claim is made. Zero `sorry`; axiom audit
in `checks/AxiomAudit.lean` (2411 theorems, standard
axioms only).

## Per-Run Verdict Gate (Phase 211)

Phases 208-210 made aggregates safe to judge for
cleanliness, but each carried the same proved limit:
an aggregate pass certifies totals plus per-run
cleanliness, never per-run budget or floor. Phase 211
bridges the Phase 129 per-run claim `allRunsVerdict`
(non-empty batch, every run passing at floor `k` on
its own record) to those aggregates. With a common
sealed bound, per-run pass implies the Phase 209
aggregate pass at `k * length`
(`allRunsVerdict_imp_aggregateList`), and the weighted
per-run claim `allWeightedRunsVerdict` — weights
deliberately ignored, so zero-weighting cannot launder
a run out of "every run passed" — implies the Phase
210 weighted pass at `k * total weight`
(`allWeightedRunsVerdict_imp_weightedAggregateList`)
and is exactly `allRunsVerdict` over the runs
(`allWeightedRunsVerdict_iff_map_snd`). Failure
localises exactly: empty batch or some listed run
failing its own verdict
(`not_allRunsVerdict_iff_empty_or_failing`); the claim
is reorder-invariant (`allRunsVerdict_perm`), splits
over append with both halves non-empty
(`allRunsVerdict_append_iff_of_nonempty`), and every
run inherits its exact cost-per-accepted bound
(`allRunsVerdict_cost_per_accepted`). Honest limits,
proved both ways: aggregate pass is not per-run pass
— the 150-of-100 overspender and a stalled partner
hide inside passing aggregates, and the zero-weight
dirty run passes the weighted aggregate, all while
failing the per-run claim
(`aggregate_pass_not_allRuns_concrete`,
`weighted_pass_not_allWeighted_concrete`) — and
per-run pass is not aggregate pass without a common
sealed bound: two runs passing over disjoint sealed
windows aggregate to a sealed regression
(`allRuns_pass_aggregate_sealed_fail_concrete`).
A complete trial list, same sealed tasks, one honest
spend unit, faithful counts, declared honest weights,
a real frontier baseline, sealing, and the independent
oracle remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no trial of this shape
has been run against one, and no lower-cost, margin,
or superiority claim is made. Zero `sorry`; axiom audit
in `checks/AxiomAudit.lean` (2421 theorems, standard
axioms only).

## Majority Runs Gate (Phase 212)

Phase 211 connected the per-run claim (every run
passes) to the aggregate claims (pooled totals),
but the claim quoted most often in repetition
reporting sat between them with no definition:
"passed in a majority of trials". Phase 212
defines it exactly. `passingRuns k l` is the
sublist of runs passing at floor `k` (via the
computable `verdictBool`, proved equivalent to
`benchVerdict`); `majorityRunsVerdict k l` is a
strict majority, `l.length < 2 * passing count`,
so a tie fails and the empty batch fails;
`quorumRunsVerdict m k l` generalises to at least
`m ≥ 1` passing runs. Proved: membership in
`passingRuns` is exactly listed-and-passing
(`mem_passingRuns`), the passing sublist itself
passes per-run iff non-empty
(`allRunsVerdict_passingRuns_iff`), every-run-pass
implies majority
(`allRunsVerdict_imp_majorityRunsVerdict`),
majority is witnessed by a listed passing run and
implies any quorum up to the passing count,
failure is exact (`not_majorityRunsVerdict_iff`),
the claim is reorder-invariant, majorities of both
halves compose, lowering the floor can only help,
and raising the quorum can only hurt. Honest
limits, proved concretely: majority is not
cleanliness — two clean passes plus one run with
5 violations is a majority pass at floor 8 while
failing the per-run claim and the aggregate
verdict (`majority_dirty_minority_concrete`); a
tie is not a majority (`tie_not_majority_concrete`);
and majority of the whole does not imply majority
of each half (`majority_append_not_each_concrete`),
so a weak segment cannot be laundered by splitting
after the fact. A majority claim must be quoted as
a majority claim, never upgraded to "the runs
passed". A complete trial list, same sealed tasks,
one honest spend unit, faithful counts, a real
frontier baseline, sealing, and the independent
oracle remain benchmark TCB. The v1 proposer is
still synthetic, not a frontier LLM, no trial of
this shape has been run against one, and no
lower-cost, margin, or superiority claim is made.
Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2439 theorems, standard
axioms only).

## Clean Majority Gate (Phase 213)

Phase 212 defined the majority claim and proved
its limit: a majority pass tolerates a dirty
minority, so "passed in a majority of trials" can
hide escaped violations or sealed regressions.
Phase 213 defines the strengthened claim:
`runClean` is the safety half of the verdict alone
(zero violations, no sealed regression), and
`cleanMajorityVerdict k l` is majority pass at
floor `k` with every listed run clean. Proved:
per-run pass implies clean majority
(`allRunsVerdict_imp_cleanMajorityVerdict`), clean
majority implies majority, non-emptiness, a
witnessed passing run and cleanliness of every
listed run, one dirty listed run kills the claim
(`dirty_member_kills_cleanMajority`), failure is
exact — not majority or some listed run dirty
(`not_cleanMajorityVerdict_iff`) — the claim is
reorder-invariant, both halves compose, lowering
the floor can only help, and the aggregate
violation total is exactly zero
(`cleanMajorityVerdict_aggregate_violations`).
Honest limits, proved concretely both ways: a
clean stalling minority is still tolerated, so
clean majority is weaker than per-run pass
(`cleanMajority_stall_minority_concrete`); the
dirty and sealed-regression minorities pass plain
majority and fail clean majority
(`majority_not_cleanMajority_concrete`,
`sealed_regression_minority_concrete`); and clean
majority is incomparable with the aggregate claim
— a clean overspending minority busts the pooled
budget, while one big pass carrying two clean
stalls passes the aggregate with no majority
(`cleanMajority_not_aggregate_concrete`,
`aggregate_not_cleanMajority_concrete`). Clean
majority certifies majority liveness plus total
cleanliness, never per-run budget or floor, never
pooled totals. A complete trial list, same sealed
tasks, one honest spend unit, faithful counts, a
real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1
proposer is still synthetic, not a frontier LLM,
no trial of this shape has been run against one,
and no lower-cost, margin, or superiority claim
is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2457 theorems, standard
axioms only).

## Supermajority Runs Gate (Phase 214)

Phases 211-213 fixed per-run pass, majority
pass, and clean majority pass, but the strength
level quoted between majority and unanimity —
"passed in over two-thirds of trials" — had no
definition, so a bare majority could be quoted
in supermajority language unchecked. Phase 214
defines it exactly: `supermajorityRunsVerdict k l`
is `2 * l.length < 3 * passing count` (strictly
over two-thirds; an exact two-thirds split and
the empty batch fail), and
`cleanSupermajorityVerdict k l` adds the
Phase 213 clause that every listed run is clean.
Proved: the ladder is exact — per-run pass
implies clean supermajority
(`allRunsVerdict_imp_cleanSupermajorityVerdict`),
clean supermajority implies clean majority and
plain supermajority, supermajority implies
majority, non-emptiness and a witnessed passing
run; the failing minority is outnumbered more
than two-to-one (`supermajority_failures_bound`);
failure is exact on both claims
(`not_supermajorityRunsVerdict_iff`,
`not_cleanSupermajorityVerdict_iff`); both claims
are reorder-invariant, compose over both halves,
and lowering the floor can only help; and clean
supermajority makes the aggregate violation
total exactly zero
(`cleanSupermajorityVerdict_aggregate_violations`).
Honest limits, proved concretely: exact
two-thirds (two passes plus a clean stall) is a
clean majority that fails clean supermajority
(`cleanMajority_not_cleanSupermajority_concrete`),
so majority language cannot be upgraded; plain
supermajority tolerates a dirty minority
(`supermajority_dirty_minority_concrete`); clean
supermajority tolerates a clean stalling
minority, so it is weaker than per-run pass
(`cleanSupermajority_stall_minority_concrete`);
and it is not a budget claim — a clean
overspending minority keeps it while the pooled
aggregate busts its budget
(`cleanSupermajority_not_aggregate_concrete`).
A complete trial list, same sealed tasks, one
honest spend unit, faithful counts, a real
frontier baseline, sealing, and the independent
oracle remain benchmark TCB. The v1 proposer is
still synthetic, not a frontier LLM, no trial of
this shape has been run against one, and no
lower-cost, margin, or superiority claim is
made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2480 theorems, standard
axioms only).

## Threshold Runs Gate (Phase 215)

Phases 212-214 fixed majority (over 1/2) and
supermajority (over 2/3) as separate definitions,
leaving every other quoted strength — three
quarters, nine tenths, 99% — needing its own
ad-hoc definition. Phase 215 defines the general
claim once: `thresholdRunsVerdict p q k l` is
`p * l.length < q * passing count`, the passing
fraction strictly exceeding `p / q` with no
division and no rounding, and
`cleanThresholdVerdict` adds the Phase 213
cleanliness clause. Proved: majority and
supermajority are exactly the `1/2` and `2/3`
instances (`threshold12_iff_majority`,
`threshold23_iff_supermajority`); per-run pass
implies every threshold with `p < q`; thresholds
are ordered by their fraction — meeting a higher
fraction meets every lower one
(`thresholdRunsVerdict_mono`), so fraction
language cannot be upgraded; a threshold at or
above 100% (`q ≤ p`) and a zero denominator are
unattainable by any batch
(`thresholdRunsVerdict_impossible`), so unanimity
stays the per-run claim, not a fraction; every
threshold claim is non-empty with a witnessed
passing run; failure is exact on both claims;
both are reorder-invariant, compose over both
halves, and lowering the floor can only help; and
clean threshold makes the aggregate violation
total exactly zero
(`cleanThresholdVerdict_aggregate_violations`).
Honest limits, proved concretely: clean
supermajority is not three-quarters — three
passes plus a clean stall fails the `3/4`
threshold
(`cleanSupermajority_not_threshold34_concrete`);
and a clean `3/4` threshold tolerates a clean
stalling minority, so it is weaker than per-run
pass (`cleanThreshold34_stall_minority_concrete`).
A complete trial list, same sealed tasks, one
honest spend unit, faithful counts, a real
frontier baseline, sealing, and the independent
oracle remain benchmark TCB. The v1 proposer is
still synthetic, not a frontier LLM, no trial of
this shape has been run against one, and no
lower-cost, margin, or superiority claim is
made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2502 theorems, standard
axioms only).

## At-Least Threshold Gate (Phase 216)

Phase 215 fixed the strict claim — strictly more
than `p / q` of listed runs pass. Phase 216 defines
the non-strict claim real benchmark language also
uses, "at least `p / q`":
`atLeastThresholdVerdict p q k l` is a non-empty
batch (without that clause the empty batch satisfies
every at-least claim vacuously) with
`p * l.length ≤ q * passing count`, cross-multiplied,
no division, no rounding; `cleanAtLeastThresholdVerdict`
adds the Phase 213 cleanliness clause. Proved: the
boundary between the two claims is exact — at-least
holds iff strict holds or the batch sits exactly on
the fraction
(`atLeastThresholdVerdict_iff_strict_or_boundary`);
strict and clean strict imply their at-least forms;
at-least fractions are ordered by their fraction
(`atLeastThresholdVerdict_mono`), invariant under
positive rescaling (`atLeastThresholdVerdict_scale_iff`),
reorder-invariant, compose over both halves, and only
get easier as the floor drops; above 100% (`q < p`)
and a zero denominator with positive numerator are
unattainable; "at least 0" is exactly non-emptiness,
a vacuous claim fenced as one; a positive at-least
claim is witnessed by a passing run; failure is exact
on both forms; and clean at-least makes the aggregate
violation total exactly zero. Unlike strict 100%,
at-least 100% is attainable and is exactly the
per-run claim (`atLeast11_iff_allRunsVerdict`).
Honest limits, proved concretely: three passes plus
a clean stall is clean at-least three-quarters but
not clean over three-quarters
(`cleanAtLeast34_not_cleanThreshold_concrete`), so
at-least language cannot be quoted as strict; a tie
is at-least half, never a majority
(`atLeast12_tie_not_majority_concrete`); and two
passes meet at-least `1 / 1` while strict `1 / 1`
remains impossible
(`atLeast11_not_threshold11_concrete`). A complete
trial list, same sealed tasks, one honest spend unit,
faithful counts, a real frontier baseline, sealing,
and the independent oracle remain benchmark TCB. The
v1 proposer is still synthetic, not a frontier LLM,
no trial of this shape has been run against one, and
no lower-cost, margin, or superiority claim is made.
Zero `sorry`; axiom audit in `checks/AxiomAudit.lean`
(2528 theorems, standard axioms only).

## Paired Fraction Gate (Phase 217)

Phase 130's paired claim — every trial a held-out
pass strictly beating its baseline, no task reused —
and Phases 212-216's fraction language over system
runs alone were never connected, so a paired result
could be quoted as a fraction, or a system-only
fraction quoted as if comparative, with nothing
stating what either move keeps or drops. Phase 217
defines the comparative fraction directly:
`pairedFractionVerdict p q k tuning heldout trials`
keeps the Phase 130 hygiene clauses over the whole
batch (non-empty, disjoint tuning/held-out, no
accepted task reused anywhere, every system run
clean) and requires a winning sublist — trials that
are held-out passes strictly beating their
baselines — of length at least `p / q` of the batch,
cross-multiplied; the sublist counts wins with
multiplicity, so one win cannot be double-counted.
Proved: at 100% the claim is exactly the paired
claim (`pairedFraction11_iff_paired`), a paired
result meets every fraction up to 100%, fractions
are ordered by their fraction
(`pairedFractionVerdict_mono`), invariant under
positive rescaling, above 100% and a zero
denominator with positive numerator are
unattainable, "at least 0" is exactly the hygiene
clauses with no win required
(`pairedFraction_zero_numerator_iff`), a positive
fraction is witnessed by an actual winning trial,
lowering the floor can only help, and one dirty
system run, one tuning/held-out overlap, or one
reused task kills the claim at every fraction. The
comparative fraction implies the system-only clean
at-least fraction over the same batch
(`pairedFraction_imp_cleanAtLeast_systemRuns`), and
a paired result implies clean strict threshold at
every fraction below 100%.
Honest limits, proved concretely: three winning
trials plus a clean stall meet paired three-quarters
but are not a paired result
(`pairedFraction34_not_paired_concrete`), so fraction
language tolerates a non-winning minority; and a
system run passing cleanly at at-least 100% against
a stronger baseline meets no positive paired
fraction (`cleanAtLeast11_not_pairedFraction_concrete`),
so system-only language certifies nothing
comparative. A complete trial list, same sealed
tasks per pairing, one honest spend unit, faithful
counts, a real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1
proposer is still synthetic, not a frontier LLM, no
trial of this shape has been run against one, and no
lower-cost, margin, or superiority claim is made.
Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2545 theorems, standard
axioms only).

## Paired Strict Fraction Gate (Phase 218)

Phase 217 defined the at-least comparative fraction
but not the strict one real benchmark language also
uses — "over `p / q` of trials beat the baseline" —
so an at-least result sitting exactly on the
fraction could be quoted as strict. Phase 218
defines `pairedStrictFractionVerdict p q k tuning
heldout trials` with the Phase 217 hygiene clauses
kept over the whole batch and a winning sublist
strictly over the fraction, cross-multiplied, plus
the exact-boundary claim `pairedFractionBoundary`.
Proved: the boundary is exact — at-least holds iff
strict holds or the batch sits exactly on the
fraction (`pairedFraction_iff_strict_or_boundary`);
strict implies at-least, and at-least at a strictly
higher fraction implies strict at the lower one
(`pairedFraction_imp_pairedStrict_of_lt`), the only
sound upgrade and it costs fraction; strict
fractions are ordered by their fraction
(`pairedStrictFractionVerdict_mono`), invariant
under positive rescaling, and a paired result meets
strict at every fraction below 100%
(`paired_imp_pairedStrict`); strict at or above
100% and a zero denominator at any numerator are
unattainable; unlike at-least zero, strict zero is
not vacuous — it is exactly the hygiene clauses
plus an actual winning trial
(`pairedStrictFraction_zero_numerator_iff`); every
strict claim is witnessed by a winning trial;
lowering the floor can only help; one dirty system
run, one tuning/held-out overlap, or one reused
task kills strict at every fraction; and strict
comparative implies strict system-only over the
same batch
(`pairedStrict_imp_cleanThreshold_systemRuns`).
Honest limits, proved concretely: three winning
trials plus a clean stall meet strict one-half but
are not a paired result
(`pairedStrict12_not_paired_concrete`), so strict
fraction language still tolerates a non-winning
minority; and a single winning trial is a paired
result while strict 100% remains impossible for it
(`paired_not_pairedStrict11_concrete`), so strict
language can never be quoted at 100%. A complete
trial list, same sealed tasks per pairing, one
honest spend unit, faithful counts, a real frontier
baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no trial of this
shape has been run against one, and no lower-cost,
margin, or superiority claim is made. Zero `sorry`;
axiom audit in `checks/AxiomAudit.lean` (2563
theorems, standard axioms only).

## Paired Pool Gate (Phase 219)

Phases 217-218 gave at-least and strict comparative
fractions for one batch, but reporting runs several
batches and quotes one number, so the best batch
could be quoted while the pooled result says less,
and accepted tasks reused across batches — invisible
inside each batch alone — could double-count. Phase
219 proves pooling is exact bookkeeping: two batches
meeting the same at-least fraction, with no accepted
task in both, pool to that fraction
(`pairedFraction_pool`); different fractions pool to
any fraction at or below both
(`pairedFraction_pool_of_le`), never above the
weaker part by this route; strict fractions and
exact-boundary batches pool likewise, boundary
staying boundary; and two paired results pool to a
paired result (`paired_pool`). Hygiene splits back
out of a pooled claim
(`pairedFraction_pool_hygiene_parts`): each part is
duplicate-free and clean with no task shared, so a
pooled claim cannot launder a dirty or reusing part.
Honest limits, proved concretely: one winning trial
pooled with one clean stall meets at-least one-half
while the stall batch alone meets no positive
fraction at denominator one
(`pool_hides_weak_part_concrete`), so the pooled
number must never be quoted as if every batch met
it; and the same winning trial pooled with itself
meets no fraction at all
(`pool_reused_task_concrete`), so pooling cannot
count one win twice. A complete list of batches
actually run, same sealed tasks per pairing, one
honest spend unit, faithful counts, a real frontier
baseline, sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no trial of this shape has been
run against one, and no lower-cost, margin, or
superiority claim is made. Zero `sorry`; axiom audit
in `checks/AxiomAudit.lean` (2572 theorems, standard
axioms only).

## Paired List Pool Gate (Phase 220)

Phase 219 pooled exactly two batches, but reporting
runs a list of batches — seeds, days, task shards —
and quotes one number, so quoting the best batch, or
pooling a chosen pair while a third batch sits
unquoted, was still unguarded. Phase 220 lifts
pooling to a finite list: `poolTrials` flattens the
batch list, and `pairwiseAcceptedDisjoint` is the
occurrence-aware cross-batch condition, so listing
the same winning batch twice is caught even though
the occurrences are equal as values. Every listed
batch meeting the same at-least comparative fraction,
pairwise disjoint, pools to that fraction over the
whole list (`pairedFraction_pool_list`); strict
fractions, exact-boundary batches and paired results
pool over a list likewise, and two already-pooled
groups regroup into one pool
(`pairedFraction_pool_append`), so shard boundaries
cannot change the claim. Hygiene splits back out of
a pooled list claim
(`pairedFraction_pool_list_hygiene`): every listed
batch is duplicate-free and clean and the list is
pairwise disjoint, so no dirty or reusing batch can
hide inside a long pool. Honest limits, proved
concretely: the empty batch list meets no fraction
at all (`pool_list_empty_fails`), zero batches run
is not a result; a winning batch listed with a clean
stall pools to at-least one-half while the stall
alone meets no positive fraction at denominator one
(`pool_list_hides_weak_batch_concrete`), so the
pooled number must never be quoted as if every
batch met it; and the same winning batch listed
twice meets no fraction at all
(`pool_list_reused_batch_concrete`). That the batch
list is complete — every batch actually run listed,
none omitted — same sealed tasks per pairing, one
honest spend unit, faithful counts, a real frontier
baseline, sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no trial of this shape has been
run against one, and no lower-cost, margin, or
superiority claim is made. Zero `sorry`; axiom audit
in `checks/AxiomAudit.lean` (2589 theorems, standard
axioms only).

## Heterogeneous Pool Gate (Phase 221)

Phase 220 pooled a list of batches only when every
batch met the same fraction, but real reporting is
heterogeneous: one seed clears three-quarters,
another only two-thirds, a third is quoted strictly
while the rest are at-least. Phase 221 proves the
exact bookkeeping. One strict batch pooled with an
at-least batch at the same fraction is strict over
the pool (`pairedStrict_pool_atLeast`, symmetrically
`pairedAtLeast_pool_strict`); a list of batches each
meeting some fraction at or above a target pools to
that target (`pairedFraction_pool_list_of_ge`), and
likewise for strict fractions
(`pairedStrictFraction_pool_list_of_ge`), so the
weakest batch caps the pooled claim; and a strict
head batch carries a list of at-least batches to a
strict pooled claim (`pairedStrict_pool_list_mixed`).
Honest limit, proved concretely: a winning batch
pooled with a clean stall meets at-least one-half
but not at-least 100%
(`hetero_pool_not_upgrade_concrete`), so the
strongest part's fraction can never be quoted for
the pool. That the batch list is complete — every
batch actually run listed, none omitted — same
sealed tasks per pairing, one honest spend unit,
faithful counts, a real frontier baseline, sealing,
and the independent oracle remain benchmark TCB.
The v1 proposer is still synthetic, not a frontier
LLM, no trial of this shape has been run against
one, and no lower-cost, margin, or superiority
claim is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2595 theorems, standard
axioms only).

## Complete Report Gate (Phase 222)

Phases 219-221 pooled listed batches honestly but
carried completeness as a prose TCB sentence.
Phase 222 makes it a definition: `CompleteReport
reported omitted complete` says the complete run
is exactly the reported trials followed by the
omitted trials. With no omission, reported and
complete claims are the same claim
(`pairedFraction_complete_iff_reported_of_no_omission`);
if both parts meet the same fraction and share no
accepted task, the complete run meets it
(`pairedFraction_complete_of_parts`, strict likewise
`pairedStrict_complete_of_parts`); hygiene splits
back out of a complete claim
(`pairedFraction_complete_hygiene_parts`), so a
dirty or reusing omitted part cannot hide behind a
clean reported part; and denominator accounting is
exact (`completeReport_length`,
`completeReport_reported_length_lt`), so omitting
anything always shrinks the quoted denominator.
Honest limit, proved concretely: omission can
inflate — one winning trial reported alone meets
at-least 100%, while the complete run with one
omitted clean stall restored meets at-least
one-half but not 100%
(`omission_can_inflate_concrete`). A reported claim
with a non-empty omitted part therefore implies
nothing about the complete claim at the same
fraction. That the declared split really is every
trial run, same sealed tasks per pairing, one
honest spend unit, faithful counts, a real frontier
baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no trial of this
shape has been run against one, and no lower-cost,
margin, or superiority claim is made. Zero `sorry`;
axiom audit in `checks/AxiomAudit.lean` (2602
theorems, standard axioms only). Local build:
433 jobs, passed.

## Omission Bound Gate (Phase 223)

Phase 222 proved omission can inflate but left the
size unquantified. Phase 223 quantifies it. Restoring
a hygienic omitted part (duplicate-free, clean, no
accepted task shared with the reported part) dilutes
exactly: a reported at-least `p / q` becomes a
complete at-least
`(p * reported.length) / (q * complete.length)`
(`pairedFraction_complete_diluted_exact`, strict
likewise `pairedStrict_complete_diluted_exact`). If
the omitted part is at most `m` times the reported
part, the complete run meets at-least
`p / (q * (m + 1))`
(`pairedFraction_complete_of_omission_le`, strict
likewise); omitting no more than was reported at
worst halves the quoted fraction, `p / (2 * q)`
(`pairedFraction_complete_of_omission_le_reported`).
Honest limit, proved concretely: the bound is sharp
— one winning trial reported, one clean stall
omitted, meets at-least one-half over the complete
run but not strict one-half and not at-least 100%
(`omission_bound_sharp_concrete`), so no better
floor exists without judging the omitted trials.
Without a size bound there is no floor beyond the
exact dilution formula. That the declared split
really is every trial run, the omitted count is
honest, same sealed tasks per pairing, one honest
spend unit, faithful counts, a real frontier
baseline, sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no trial of this shape has been
run against one, and no lower-cost, margin, or
superiority claim is made. Zero `sorry`; axiom audit
in `checks/AxiomAudit.lean` (2608 theorems, standard
axioms only; the audit now also imports
`CompleteReportGate`, which Phase 222 had left out).
Local build: 435 jobs, passed.

## Judged Omission Gate (Phase 224)

Phase 222 judged the omitted part only at the same
fraction as the reported part; Phase 223 did not
judge it at all and paid exact dilution. Phase 224
is the interpolation. A reported at-least `p / q`
and an omitted part judged at-least `r / s`, sharing
no accepted task, pool to the exact length-weighted
average
`(p * s * reported.length + r * q * omitted.length)
/ (q * s * complete.length)` over the complete run
(`pairedFraction_complete_weighted`): an omitted part
judged at zero reproduces Phase 223's dilution, one
judged at the reported fraction pays no dilution, and
nothing between is lost or invented. Strictness
interpolates too — both parts strict give a strict
weighted claim (`pairedStrict_complete_weighted`),
and one strict part beside an at-least part already
does (`pairedStrict_complete_weighted_of_reported_strict`,
symmetrically
`pairedStrict_complete_weighted_of_omitted_strict`),
so judging the omitted part cannot wash out earned
strictness on either side. Honest limit, proved
concretely: the weighted average is sharp — one
winning trial reported at 1/1 and one clean stall
omitted and judged at 0/1 give exactly at-least
one-half over the complete run, not strict one-half
and not 100% (`judged_omission_weighted_sharp_concrete`),
so judging recovers the omitted part's own fraction
and not a trial more. That the declared split really
is every trial run, the omitted part was judged on
the same sealed tasks, one honest spend unit,
faithful counts, a real frontier baseline, sealing,
and the independent oracle remain benchmark TCB. The
v1 proposer is still synthetic, not a frontier LLM,
no trial of this shape has been run against one, and
no lower-cost, margin, or superiority claim is made.
Zero `sorry`; axiom audit in `checks/AxiomAudit.lean`
(2613 theorems, standard axioms only).
Local build: 437 jobs, passed.

## Staged Omission Gate (Phase 225)

Phase 224 judged one omitted part beside the
reported part, but real cherry-picking is staged:
a first cut drops the worst batch, a second cut
reports a subset of what remains, and each stage
quotes its own fraction. Phase 225 proves the
three-part bookkeeping directly. A reported part
meeting at-least `p / q`, a first omitted part
meeting at-least `r / s` and a second omitted
part meeting at-least `t / u`, pairwise sharing
no accepted task, pool to the exact
length-weighted average of all three fractions
over the complete run
(`pairedFraction_staged_weighted`), with hygiene
assembled from the two-part pool
(`staged_hygiene`). The formula only sums what
each part earned, rescaled, so no staging order
changes the complete claim; an omitted stage
judged at zero pays Phase 223-style dilution, one
judged at the reported fraction pays none.
Strictness survives staging: all three parts
strict give a strict three-part claim
(`pairedStrict_staged_weighted`), and one strict
reported part beside two at-least omitted parts
already does
(`pairedStrict_staged_weighted_of_reported_strict`),
so later cuts cannot wash out earned strictness.
Honest limit, proved concretely: the average is
sharp — one winning trial reported at 1/1, one
clean stall dropped at the first stage and judged
at 0/1, and a second clean stall dropped at the
second stage and judged at 0/1 give exactly
at-least one-third over the complete run, not
strict one-third and not at-least one-half
(`staged_omission_weighted_sharp_concrete`), so
two stages dilute exactly as much as the dropped
trials earned. That the three parts really are
every trial run, each part was judged on the same
sealed tasks, one honest spend unit, faithful
counts, a real frontier baseline, sealing, and
the independent oracle remain benchmark TCB. The
v1 proposer is still synthetic, not a frontier
LLM, no trial of this shape has been run against
one, and no lower-cost, margin, or superiority
claim is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2618 theorems, standard
axioms only). Local build: 439 jobs, passed.

## Arbitrary Staged Omission Gate (Phase 226)

Phase 225 closed staged omission at three parts,
but real cherry-picking has no fixed number of
cuts. Phase 226 removes the bound. A stage list
is any finite list of parts, each a numerator, a
denominator and its trial list; `stageTrials`
concatenates the parts, `stageDen` is the product
of the denominators, and `stageNum` is the earned
numerator rescaled to that common denominator.
If every part meets its own at-least fraction and
no two stage occurrences share an accepted task
(`stageDisjoint`, occurrence-aware via
`List.Pairwise`, so listing the same part twice
cannot hide reuse), the complete run meets
exactly `stageNum / (stageDen * total.length)`
(`pairedFraction_stage_list`) — the length-weighted
average of however many stage fractions there
were. No number of stages and no staging order
changes what the complete run earned. Strictness
survives any number of stages: every part strict
with a positive denominator gives a strict
complete claim (`pairedStrict_stage_list`), and
the empty stage list meets nothing
(`stage_list_empty_fails`). Honest limit, proved
concretely: the average is sharp at four stages —
one winning trial reported at 1/1 and three clean
stalls dropped in three stages, each judged at
0/1, give exactly at-least one-quarter over the
complete run, not strict one-quarter and not
at-least one-third
(`arbitrary_staged_omission_sharp_concrete`), so
more stages dilute exactly as much as the dropped
trials earned. That the stage list really is
every trial run, each part was judged on the same
sealed tasks, one honest spend unit, faithful
counts, a real frontier baseline, sealing, and
the independent oracle remain benchmark TCB. The
v1 proposer is still synthetic, not a frontier
LLM, no trial of this shape has been run against
one, and no lower-cost, margin, or superiority
claim is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2626 theorems, standard
axioms only). Local build: 441 jobs, passed.

## Stage Order Gate (Phase 227)

Phase 226 pooled any finite stage list to the
exact length-weighted average and said in prose
that no staging order changes what the complete
run earned, but that order claim was not itself
a theorem: `stageNum` and `stageDen` recurse
down the list, so reporting the same stages in
a different order could still, for all that was
proved, quote a different numerator or
denominator. Phase 227 closes that gap. A
winning sublist survives any permutation of the
batch (`exists_sublist_perm_of_perm`), so both
the at-least and strict paired fraction verdicts
are invariant under permuting the trial list
(`pairedFractionVerdict_perm_iff`,
`pairedStrictFractionVerdict_perm_iff`).
Permuting the stages permutes the pooled trials
(`stageTrials_perm`), leaves the common
denominator and earned numerator exactly
unchanged (`stageDen_perm`, `stageNum_perm`),
and preserves pairwise disjointness of accepted
tasks (`stageDisjoint_perm`). Hence the complete
claim from any ordering of the same stages is
the same claim — same numerator, denominator
and trial count (`pairedFraction_stage_list_perm`,
`pairedStrict_stage_list_perm`), reversing the
stage list included
(`pairedFraction_stage_list_reverse`). Honest
limit, proved concretely: order invariance is
not omission invariance — one winning trial
reported at 1/1 with three clean stalls dropped
in three stages judged at 0/1 still meets
exactly at-least one-quarter in reverse order,
neither strict one-quarter nor at-least
one-third (`stage_order_cannot_inflate_concrete`),
so reordering cannot launder a diluted claim
into a stronger one; and a stage list with an
extra stage is never a permutation of the
original (`stage_list_extra_not_perm`), so
dropping or adding a stage remains a different
complete run under Phase 223 dilution. That the
stage list really is every trial run, each part
was judged on the same sealed tasks, one honest
spend unit, faithful counts, a real frontier
baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no trial of this
shape has been run against one, and no
lower-cost, margin, or superiority claim is
made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2642 theorems, standard
axioms only). Local build: 443 jobs, passed.

## Stage Refinement Gate (Phase 228)

Phase 226 pooled any finite stage list and Phase
227 showed reporting order is irrelevant, but a
reporter could still try granularity: cut one stage
into two stages judged at the same fraction, or
merge two separately staged reports, hoping the
rescaling quotes something stronger. Phase 228
closes that. Merging is exact composition — pooled
trials, common denominator and earned numerator of
an appended stage list are determined by the two
halves (`stageTrials_append`, `stageDen_append`,
`stageNum_append`), disjointness of a merge needs
disjointness inside each half plus no accepted task
shared across halves (`stageDisjoint_append`), and
a disjoint merge really had no cross-half reuse to
hide (`stageDisjoint_append_cross`). The merged
complete claim is the cross-rescaled combination of
the halves, at-least and strict
(`pairedFraction_stage_list_append`,
`pairedStrict_stage_list_append`). Splitting is
exact refinement: cutting the head stage
`(p, q, a ++ b)` into `(p, q, a)` and `(p, q, b)`
leaves the pooled trials identical
(`stageTrials_split_head`) and the quoted fraction
cross-multiplicatively identical
(`stage_split_cross`), so with positive denominators
the complete at-least and strict verdicts before
and after the cut are equivalent
(`pairedFraction_stage_split_head_iff`,
`pairedStrict_stage_split_head_iff`) — finer cuts
quote the same claim, never a stronger one. Honest
limit, proved: refinement does not create the
hypotheses — if the two halves of a cut share an
accepted task, the split stage list is not disjoint
(`stage_split_shared_task_not_disjoint`), so a cut
cannot launder task reuse into two apparently
separate stages. Whether each sub-stage meets its
own fraction, that the stage list really is every
trial run, each part was judged on the same sealed
tasks, one honest spend unit, faithful counts, a
real frontier baseline, sealing, and the independent
oracle remain benchmark TCB. The v1 proposer is
still synthetic, not a frontier LLM, no trial of
this shape has been run against one, and no
lower-cost, margin, or superiority claim is made.
Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2654 theorems, standard
axioms only). Local build: 445 jobs, passed.

## Stage Padding Gate (Phase 229)

Phases 226-228 pooled any finite stage list and
showed reporting order and granularity do not
matter, but a reporter could still try padding:
an empty stage judged at a high fraction, the
same winning stage listed twice, or a stage
judged at a zero denominator. Phase 229 closes
all three. An empty stage meets no fraction,
at-least or strict
(`stage_part_trials_nonempty`,
`stage_part_trials_nonempty_strict`), so every
stage meeting its fraction contributes at least
one real trial and the pooled run is at least as
long as the stage list
(`stageTrials_length_ge_parts`). Duplication is
blocked by occurrence-aware disjointness: the
same stage twice is not disjoint once it accepted
any task (`stage_duplicate_not_disjoint`), and a
stage list still disjoint when appended to itself
accepted nothing anywhere
(`stageDisjoint_append_self_no_accepted`), so a
winning stage cannot be counted twice. A zero
denominator poisons rather than inflates: one
zero-denominator part makes the common
denominator zero (`stageDen_eq_zero_of_mem`),
such a part meeting its fraction has numerator
zero (`stage_part_num_eq_zero_of_den_zero`), and
the whole earned numerator then collapses to
zero (`stageNum_eq_zero_of_zero_den_part`); at
zero denominator no positive numerator is
quotable at-least
(`pairedFraction_pos_num_zero_den_fails`) and
nothing is quotable strict
(`pairedStrict_zero_den_fails`). Honest limits,
proved concretely: duplicating the concrete
winning stage is not disjoint
(`stage_duplicate_winning_concrete`), and padding
it with a clean stall stage judged at 0/0 keeps
every part meeting its fraction and the list
disjoint, yet the quoted numerator and
denominator are both zero and the complete run
meets neither at-least 1/1 nor strict 0/0
(`stage_padding_zero_den_concrete`) — padding
destroyed the quotable fraction instead of
inflating it. That the stage list really is
every trial run, each part was judged on the
same sealed tasks, one honest spend unit,
faithful counts, a real frontier baseline,
sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no trial of this
shape has been run against one, and no
lower-cost, margin, or superiority claim is made.
Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2666 theorems, standard
axioms only). Local build: 447 jobs, passed.

## Stage Coverage Gate (Phase 230)

Phases 226-229 pooled any stage list and closed
order, granularity, empty, duplicated, and
zero-denominator padding, but each carried the
same TCB sentence: that the stage list really is
every trial run. Phase 230 makes that sentence a
definition. `StageCoverage parts complete` says
the complete run is a permutation of the pooled
stage trials — same trials, same multiplicities,
order free. It cannot prove a real run had no
other trials; that stays benchmark TCB. It proves
the bookkeeping once coverage is declared, and
that coverage cannot be declared over a different
trial multiset.

Under coverage the pooled verdict is a verdict
over the complete run itself, at-least
(`pairedFraction_stage_coverage`) and strict
(`pairedStrict_stage_coverage`), denominator
quoted over `complete.length`. Coverage fixes
length, trial set, and accepted-task multiset
exactly (`stageCoverage_length`,
`stageCoverage_mem_iff`,
`stageCoverage_accepted_perm`), and two stage
lists covering the same complete run pool to
permutations of each other
(`stageCoverage_unique_perm`). Coverage fails
closed on any mismatch: one extra trial breaks it
(`stageCoverage_extra_trial_fails`), dropping a
non-empty stage breaks it
(`stageCoverage_dropped_stage_fails`), the empty
stage list covers only the empty run
(`stageCoverage_nil_iff`), and appending a stage
extends coverage exactly by that stage's trials
(`stageCoverage_append_stage`).

Honest limit, proved concretely: the winning
stage alone covers the winning trial and meets
at-least 1/1, but once a clean stall also ran it
no longer covers the complete run, and that
complete run fails at-least 1/1
(`stage_coverage_selective_concrete`) — selective
stage reporting is a coverage failure, not a
quotable fraction. That a declared coverage
really is every trial run, each part was judged
on the same sealed tasks, one honest spend unit,
faithful counts, a real frontier baseline,
sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no trial of this
shape has been run against one, and no
lower-cost, margin, or superiority claim is made.
Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2677 theorems, standard
axioms only). Local build: 449 jobs, passed.

## Stage Cost Coverage Gate (Phase 231)

Phase 230 made coverage a definition and proved
the pooled fraction is a fraction over the
complete run, but the headline claim is cost per
accepted change, and a fraction alone does not
quote it: cover the winning stage, omit an
expensive stall, and the quoted spend understates
the complete run. Phase 231 closes the cost
columns. Under `StageCoverage parts complete`,
every additive column of the complete run equals
the pooled stage column exactly — system spend,
accepted, violations and budget, baseline spend
and accepted (`stageCoverage_system_spent` and
companions, through `stageCoverage_sum`). Two
stage lists covering the same complete run quote
the same spend for the same accepted total
(`stageCoverage_cost_pair_unique`), so no second
accounting of one run is cheaper. Appending a
stage adds exactly that stage's spend
(`stageCoverage_append_stage_spent`), and an
extra positive-spend trial both raises the
complete spend strictly above the quoted spend
and breaks coverage (`extra_trial_spend_hidden`).

Honest limit, proved concretely: the winning
stage alone spends 8 for 8 accepted and covers
the winning trial, but once an expensive clean
stall also ran it no longer covers the complete
run, which spends 100 for the same 8 accepted,
and the quoted cost per accepted cross-multiplies
strictly below the complete one
(`stage_cost_selective_concrete`) — selective
stage reporting understates cost exactly where it
understates the fraction. That a declared
coverage really is every trial run, spend is one
honest unit, counts are faithful, each part was
judged on the same sealed tasks, a real frontier
baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no trial of this
shape has been run against one, and no
lower-cost, margin, or superiority claim is made.
Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2689 theorems, standard
axioms only). Local build: 451 jobs, passed.

## Stage Aggregate Coverage Gate (Phase 232)

Phase 231 fixed every additive column under
coverage, but the quotable claim is not a column:
it is `headlineWin` over the aggregated system
and baseline records, whose sealed window is the
conservative intersection (latest start, earliest
final), not a sum. Phase 232 proves
`aggregateList` is permutation-invariant as a
whole record (`aggregateList_perm`) — columns by
`perm_map_sum`, sealed start as a `max` fold,
sealed final as the attained minimum of the
listed finals. Under `StageCoverage` the
aggregated system and baseline records of the
complete run therefore equal the staged records
field for field (`stageCoverage_aggregate_system`,
`stageCoverage_aggregate_baseline`), the headline
verdict transfers both ways
(`headlineWin_stage_coverage_iff`), as does the
plain bench verdict
(`benchVerdict_stage_coverage_iff`), and two
stage lists covering the same complete run quote
the identical pair of records
(`stageCoverage_aggregate_pair_unique`).

Honest limit, proved concretely: the winning
stage alone headlines at floor 7, but once a
stall trial also ran — system spent 92 more for
nothing while the baseline kept winning —
coverage fails and the complete run does not
headline (`stage_aggregate_selective_concrete`).
Selective stage reporting manufactures a headline
exactly where it understates cost. That a declared
coverage really is every trial run, spend is one
honest unit, counts are faithful, each part was
judged on the same sealed tasks, a real frontier
baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no trial of this
shape has been run against one, and no lower-cost,
margin, or superiority claim is made.
Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2707 theorems, standard
axioms only). Local build: 453 jobs, passed.

## Stage Paired Coverage Gate (Phase 233)

Phase 232 transferred the aggregate headline
under coverage, but the headline alone is not
the whole quotable claim: an aggregate can pass
while one pooled trial never beat its baseline,
reused an accepted task, or accepted work off
the held-out list. Those per-trial clauses live
in `pairedVerdict`, and Phase 233 transfers
that predicate too — first across any
permutation of the trial list
(`pairedVerdict_of_perm`, `pairedVerdict_perm_iff`),
then across declared stage coverage
(`pairedVerdict_stage_coverage_iff`), with two
stage lists covering the same complete run
agreeing on it (`stageCoverage_paired_unique`).
The transfers are bundled into the one quotable
predicate, `coveredHeadlineClaim` — declared
coverage, the per-trial paired verdict over the
complete run, and the aggregate headline over
the complete run — which is equivalent to the
same three clauses read off the staged
accounting (`coveredHeadlineClaim_stage_iff`),
unpacks to non-empty complete run, no accepted
task reused anywhere in it, every complete
trial a held-out pass strictly beating its
baseline, and the headline
(`coveredHeadlineClaim_unpack`), and can never
be carried by the empty stage list
(`coveredHeadlineClaim_nil_stage_fails`).

Honest limit, proved concretely: the winning
stage alone satisfies both the paired verdict
and the headline at floor 7, but once a clean
stall trial also ran — system accepted nothing,
baseline accepted everything — coverage fails,
the complete run fails the paired verdict, and
it fails the headline
(`stage_paired_selective_concrete`). Selective
stage reporting manufactures the full claim, not
only its cost column, and coverage is the clause
that refuses it. That a declared coverage really
is every trial run, each trial was judged on the
same sealed tasks, spend is one honest unit,
counts are faithful, a real frontier baseline,
sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no trial of this
shape has been run against one, and no
lower-cost, margin, or superiority claim is
made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2715 theorems, standard
axioms only). Local build: 455 jobs, passed.

## Covered Claim Floor Gate (Phase 234)

Phase 233 bundled coverage, the per-trial paired
verdict, and the aggregate headline into
`coveredHeadlineClaim`, but left its floor `k`
unexamined: a report could quote the claim at a
floor higher than the trials earned, or present
two stage accountings of one complete run as two
different claims. Phase 234 closes both gaps.
Weakening the floor preserves the whole claim
(`coveredHeadlineClaim_floor_mono`), so an easier
floor is always honestly quotable. The floor is
bounded by the held-out list itself
(`coveredHeadlineClaim_floor_le_heldout`) and by
the aggregate baseline's accepted count
(`coveredHeadlineClaim_floor_le_baseline`): a
floor-1000 claim needs 1,000 distinct held-out
tasks and a baseline that also accepted 1,000.
The claim carries tuning/held-out disjointness
(`coveredHeadlineClaim_disjoint`), and two stage
lists covering the same complete run carry
exactly the same claim
(`coveredHeadlineClaim_stage_unique`) — restaging
one run is not a second result.

Honest limit, proved concretely and sharply: the
single winning trial of Phase 233 carries the
full covered claim at floor 7, and the identical
parts and complete run fail it at floor 8
(`covered_claim_floor_sharp_concrete`), because
the aggregate baseline accepted only 7. The
quoted floor is a proved quantity, not a dial.
That a declared coverage really is every trial
run, each trial was judged on the same sealed
tasks, spend is one honest unit, counts are
faithful, a real frontier baseline, sealing, and
the independent oracle remain benchmark TCB. The
v1 proposer is still synthetic, not a frontier
LLM, no trial of this shape has been run against
one, and no lower-cost, margin, or superiority
claim is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2721 theorems, standard
axioms only). Local build: 457 jobs, passed.

## Earned Floor Gate (Phase 235)

Phase 234 showed the covered claim's floor is
monotone downward and bounded, but a report could
still quote any weaker floor, or argue about which
floor the run really earned. Phase 235 removes
that choice: `earnedFloor complete` is the minimum
of every trial's system accepted count and the
aggregate system and baseline accepted counts —
exactly the floor constraints the covered claim
imposes. It sits under every trial
(`earnedFloor_le_trial`) and both aggregates
(`earnedFloor_le_aggregate_system`,
`earnedFloor_le_aggregate_baseline`); no quotable
floor exceeds it
(`coveredHeadlineClaim_floor_le_earned`); and it
is attained whenever any floor is quotable
(`coveredHeadlineClaim_earned_of_any`, by weakening
to floor 0 and upgrading each verdict clause via
`benchVerdict_upgrade`). So quotable floors are
exactly `0 .. earnedFloor`
(`coveredHeadlineClaim_floor_iff_le_earned`), the
strongest honest quote is computed from the run
alone, and `earnedFloor + 1` is never quotable,
unconditionally
(`coveredHeadlineClaim_earned_succ_fails`).

Honest limit, proved concretely: on the Phase 234
winning trial the earned floor computes to exactly
7, the claim holds there, and floor 8 fails
(`earned_floor_concrete`). This canonicalises
reporting of a score record; it does not make the
record true. That a declared coverage really is
every trial run, each trial was judged on the
same sealed tasks, spend is one honest unit,
counts are faithful, a real frontier baseline,
sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no trial of this
shape has been run against one, and no
lower-cost, margin, or superiority claim is
made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2733 theorems, standard
axioms only). Local build: 459 jobs, passed.

## Earned Floor Bottleneck Gate (Phase 236)

Phase 235 computed the canonical greatest quotable
floor, but left two reporting loopholes: reordering
trials might move it, and a minimum of many
quantities might be set by no named constraint.
Phase 236 closes both. The trial fold of minima is
permutation-invariant (`trialFoldMin_perm`) and
both aggregates already were, so the earned floor
itself is (`earnedFloor_perm`) — accounting order
is not a degree of freedom in the quote. The fold
returns its seed or some member's count
(`trialFoldMin_mem_or_seed`), so the earned floor
is always exactly one of a trial's system accepted
count, the aggregate system's, or the aggregate
baseline's (`earnedFloor_bottleneck`): every
canonical quote names its bottleneck. Positivity is
exact (`earnedFloor_pos_iff`), the empty run earns
exactly 0 (`earnedFloor_nil`), and it carries no
covered claim at any floor
(`coveredHeadlineClaim_nil_complete_fails`).

Honest limit, proved concretely: two winning trials
(system 8/baseline 7 and system 9/baseline 8) earn
floor 8 in either order, bottlenecked by the weaker
trial's system count against aggregates 17 and 15
(`earned_floor_bottleneck_concrete`). This
canonicalises reporting of a score record; it does
not make the record true. That a declared coverage
really is every trial run, each trial was judged on
the same sealed tasks, spend is one honest unit,
counts are faithful, a real frontier baseline,
sealing, and the independent oracle remain benchmark
TCB. The v1 proposer is still synthetic, not a
frontier LLM, no trial of this shape has been run
against one, and no lower-cost, margin, or
superiority claim is made. Zero `sorry`; axiom audit
in `checks/AxiomAudit.lean` (2741 theorems, standard
axioms only). Local build: 461 jobs, passed.

## Earned Floor Padding Gate (Phase 237)

Phase 236 showed the earned floor is
order-invariant and bottleneck-attained, but left
the gaming question: aggregates are sums, so can
appending or duplicating trials buy a higher quote?
Phase 237 proves exactly where padding stops. The
padded floor stays under every original trial's
system accepted count
(`earnedFloor_append_le_trial_left`) and every
appended trial's
(`earnedFloor_append_le_trial_right`); duplication
(`earnedFloor_duplicate_le_trial`) and replication
(`earnedFloor_replicate_le_trial`) are capped the
same way. A single trial earns exactly
`min system baseline` (`earnedFloor_singleton`),
and a weakest present trial under both aggregates
is exactly the floor
(`earnedFloor_eq_of_weakest_trial`).

Honest limit, proved concretely: one winning trial
(system 8/baseline 7) earns floor 7, duplicating it
raises the floor to 8, and triplicating still earns
exactly 8 (`earned_floor_padding_concrete`) —
padding is capped by the weakest trial, not
neutralised. That a declared coverage really is
every trial run, with no duplicated or padded
trials smuggled in, each trial judged on the same
sealed tasks, spend is one honest unit, counts are
faithful, a real frontier baseline, sealing, and
the independent oracle remain benchmark TCB. The
v1 proposer is still synthetic, not a frontier LLM,
no trial of this shape has been run against one,
and no lower-cost, margin, or superiority claim is
made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2748 theorems, standard
axioms only). Local build: 463 jobs, passed.

## Dedup Floor Gate (Phase 238)

Phase 237 showed duplication can raise the raw
earned floor (7 to 8 on one winning trial).
Phase 238 removes that gain by construction:
`dedupEarnedFloor` is the earned floor of the run
with exact trial repeats removed. Runs with the
same distinct trials earn the same deduplicated
floor regardless of repetition or order
(`dedupEarnedFloor_eq_of_mem_iff`), so duplicating
the whole run (`dedupEarnedFloor_duplicate`),
appending only trials already present
(`dedupEarnedFloor_append_subset`), and replicating
one trial (`dedupEarnedFloor_replicate`) all buy
exactly nothing. Deduplication never inflates the
quote (`dedupEarnedFloor_le_raw`) and agrees with
the raw floor on already-distinct runs
(`dedupEarnedFloor_of_nodup`).

Honest limit, proved concretely: the Phase 237
trial earns deduplicated floor 7 once, duplicated,
and triplicated, while its raw duplicated floor is
8 (`dedup_floor_concrete`). Trial records carry no
identity beyond scores and accepted tasks, so
genuinely distinct but identically recorded trials
collapse too — a conservative quote, not a
reconstruction of how many trials ran, and no
covered-claim transfer is proved. Coverage truth,
sealed tasks, honest spend, faithful counts, a real
frontier baseline, sealing, and the independent
oracle remain benchmark TCB. The v1 proposer is
still synthetic, not a frontier LLM, no such trial
has run against one, and no lower-cost, margin, or
superiority claim is made. Zero `sorry`; axiom audit
in `checks/AxiomAudit.lean` (2759 theorems, standard
axioms only). Local build: 465 jobs, passed.

## Dedup Claim Gate (Phase 239)

Phase 238 made the deduplicated floor immune to
duplicate padding but left it a conservative quote
with no covered-claim transfer. Phase 239 closes
that gap: a covered claim at a positive floor
forces every trial's accepted-task list non-empty
and all accepted tasks distinct, so the complete
run itself has no repeated trial
(`coveredHeadlineClaim_pos_nodup_complete`) —
duplicate padding cannot enter a quotable claim at
all. Hence under a positive claim the deduplicated
floor equals the raw earned floor
(`dedupEarnedFloor_eq_earned_of_pos_claim`), the
claim holds at exactly the deduplicated floor, its
successor fails, and quotable floors are exactly
those at most the deduplicated floor
(`coveredHeadlineClaim_floor_iff_le_dedup_of_pos`).
Without positivity, any covered claim still
weakens safely to the deduplicated floor
(`coveredHeadlineClaim_dedup_of_any`).

Honest limit, proved concretely: duplicating the
Phase 237 winning trial carries no covered claim
at any floor or staging
(`duplicate_winning_trial_claim_fails`), because
its accepted tasks would be reused — the raw
padding gain lives outside the quotable claim,
while the singleton carries the claim at its
deduplicated floor 7 and fails at 8
(`dedup_claim_concrete`). Coverage truth, sealed
tasks, honest spend, faithful counts, a real
frontier baseline, sealing, and the independent
oracle remain benchmark TCB. The v1 proposer is
still synthetic, not a frontier LLM, no such trial
has run against one, and no lower-cost, margin, or
superiority claim is made. Zero `sorry`; axiom
audit in `checks/AxiomAudit.lean` (2767 theorems,
standard axioms only). Local build: 467 jobs,
passed.

## Identity-Tagged Floor Gate (Phase 240)

Phase 238's record deduplication collapsed
genuinely distinct trials that record identically.
Phase 240 tags each trial with an identity
(`Nat × Trial`) and deduplicates by tag, first
occurrence wins (`dedupById`): kept tags are
distinct (`dedupById_ids_nodup`), appending only
already-seen tags buys nothing
(`taggedEarnedFloor_append_seen`), so whole-run
duplication and single-trial replication are
neutral, and a later record reusing a tag cannot
replace the first (`taggedEarnedFloor_first_wins`).
With distinct tags nothing is dropped, so the
tagged floor dominates the record-deduplicated
quote (`dedupEarnedFloor_le_tagged_of_nodup_ids`).

Honest limit, proved concretely: two distinct tags
carrying the identical winning record earn tagged
floor 8 where record deduplication quotes 7; the
same tag twice earns 7 (`tagged_floor_concrete`).
The tag is only as honest as whoever assigns it —
one-tag-per-real-trial assignment, coverage truth,
sealed tasks, honest spend, faithful counts, a real
frontier baseline, sealing, and the independent
oracle remain benchmark TCB. The v1 proposer is
still synthetic, not a frontier LLM, no such trial
has run against one, and no lower-cost, margin, or
superiority claim is made. Zero `sorry`; axiom
audit in `checks/AxiomAudit.lean` (2778 theorems,
standard axioms only). Local build: 469 jobs,
passed.

## Tagged Claim Gate (Phase 241)

Phase 240 left tag assignment in the TCB: forging a
second distinct tag for the identical winning record
raises the tagged floor from 7 to 8. Phase 241
closes the quotable side. With distinct tags the
tagged floor is exactly the earned floor of the
underlying records
(`taggedEarnedFloor_eq_earned_of_nodup_ids`), so a
covered claim over those records is attained at
exactly the tagged floor, its successor fails, and
quotable floors are exactly those at most the
tagged floor
(`coveredHeadlineClaim_floor_iff_le_tagged`).
Under a positive claim the tagged floor equals the
record-deduplicated floor
(`taggedEarnedFloor_eq_dedup_of_pos_claim`): inside
a quotable claim, identity tags buy nothing.

Honest limit, proved concretely: the forged pair
still computes tagged floor 8 yet carries no
covered claim at any floor or staging
(`forged_tags_claim_fails`), because its accepted
tasks would be reused; the honest singleton carries
the claim at 7 and fails at 8
(`tagged_claim_concrete`). A tagged floor quoted
without a covered claim over the same records
proves nothing. Tag assignment, coverage truth,
sealed tasks, honest spend, faithful counts, a
real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1
proposer is still synthetic, not a frontier LLM, no
such trial has run against one, and no lower-cost,
margin, or superiority claim is made. Zero `sorry`;
axiom audit in `checks/AxiomAudit.lean` (2785
theorems, standard axioms only). Local build: 471
jobs, passed.

## Order-Free Floor Gate (Phase 242)

Phases 240-241's tagged quote is
first-occurrence-wins, so under tag reuse it is
order-sensitive: the same records quote 7
strong-first and 2 weak-first. Phase 242 adds
`orderFreeFloor`, the minimum over every record
presented of its own score
`min system.accepted baseline.accepted`, ignoring
tags and order. It is permutation-invariant
(`orderFreeFloor_perm`), appending records never
raises it (`orderFreeFloor_append_le`), it is the
greatest bound under every presented score
(`le_orderFreeFloor`), and it sits under the
tagged and record-deduplicated floors with no
distinct-tag assumption
(`orderFreeFloor_le_tagged`,
`orderFreeFloor_le_dedup`). Whenever a covered
claim holds at any floor over the presented
records, it holds at exactly the order-free floor
(`coveredHeadlineClaim_orderFree_of_any`).

Honest limit, proved concretely: the forged pair
of Phase 241 quotes order-free 7 where the tagged
floor quotes 8, and reordering a tag-reused pair
moves the tagged quote 7 to 2 while the
order-free quote stays 2
(`order_free_floor_concrete`). The price is
conservatism: aggregates are ignored, so two
genuinely distinct winning trials also quote 7
here. Tag assignment, coverage truth, sealed
tasks, honest spend, faithful counts, a real
frontier baseline, sealing, and the independent
oracle remain benchmark TCB. The v1 proposer is
still synthetic, not a frontier LLM, no such
trial has run against one, and no lower-cost,
margin, or superiority claim is made. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean`
(2804 theorems, standard axioms only). Local
build: 473 jobs, passed.

## Omission Floor Gate (Phase 243)

Phase 242's order-free quote cannot be moved by
reordering, duplication, or tag forgery, but it
can be moved by omission: dropping the weakest
record raises it. Phase 243 makes that the only
lever and quantifies it exactly. Appending two
non-empty reports quotes the minimum of their
quotes (`orderFreeFloor_append_eq_min`), so a
superset report never quotes above a non-empty
subset (`orderFreeFloor_le_of_subset`), padding
with records at least as strong as the quote
changes nothing (`orderFreeFloor_append_ge_eq`),
duplicating a presented record changes nothing
(`orderFreeFloor_duplicate_eq`), and appending a
weaker report sets the quote to exactly that
report's quote
(`orderFreeFloor_append_weaker_eq`). Any rise in
the quoted floor between two reports over the
same run must come from records present in one
and absent in the other.

Honest limit, proved concretely: omitting the
weak record raises the quote from 2 to 7, and the
strong-only report is internally consistent —
omission is undetectable from inside the report
(`omission_floor_concrete`). Report completeness,
tag assignment, coverage truth, sealed tasks,
honest spend, faithful counts, a real frontier
baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no such trial has
run against one, and no lower-cost, margin, or
superiority claim is made. Zero `sorry`; axiom
audit in `checks/AxiomAudit.lean` (2813 theorems,
standard axioms only). Local build: 475 jobs,
passed.

## Committed Roster Floor Gate (Phase 244)

Phase 243 proved omission is the only lever left
on the order-free quote, and that it is
undetectable from inside the report. Phase 244
moves the check outside: `committedFloor` quotes
the order-free floor only when a non-empty
pre-committed roster of trial identities is fully
presented (`committedFloor_of_covered`); any
missing identity collapses the quote to 0
(`committedFloor_eq_zero_of_missing`), an empty
roster quotes 0 (`committedFloor_empty_roster`),
once covered appending records never raises the
quote (`committedFloor_append_le_of_covered`),
and reordering report or roster cannot move it
(`committedFloor_perm_l`,
`committedFloor_perm_roster`).

Honest limits, proved concretely: the full
roster quotes 2, omitting the weak record quotes
0 (Phase 243 quoted 7), duplicating the strong
record under its own tag still quotes 0, but
relabelling that copy with the weak trial's tag
quotes 7 — the roster binds tags, not contents,
so content binding lodged before results are
known remains necessary. A duplicated roster
identity is covered by one record, so the roster
itself must be distinct and honestly lodged
(`committed_roster_floor_concrete`). Roster
commitment, tag assignment, content binding,
coverage truth, sealed tasks, honest spend,
faithful counts, a real frontier baseline,
sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no such trial has
run against one, and no lower-cost, margin, or
superiority claim is made. Zero `sorry`; axiom
audit in `checks/AxiomAudit.lean` (2824 theorems,
standard axioms only). Local build: 477 jobs,
passed.

## Content-Bound Floor Gate (Phase 245)

Phase 244's committed roster binds tags, not
contents: relabelling a strong copy with the weak
trial's tag quoted 7. Phase 245 binds contents:
the committed roster lists exact expected records,
and `contentBoundFloor` quotes the order-free
floor only when every expected record is
presented verbatim (`contentBoundFloor_of_covered`);
any missing or altered record collapses the quote
to 0 (`contentBoundFloor_eq_zero_of_missing`), an
empty roster quotes 0, appending never raises a
covered quote, reordering report or roster cannot
move it, and the content-bound quote never
exceeds Phase 244's tag-only quote
(`contentBoundFloor_le_committed`) — binding
contents only tightens.

Honest limits, proved concretely: the full roster
quotes 2, omission quotes 0, and Phase 244's
relabelling forgery now quotes 0, not 7; but a
duplicated expected record is covered by one copy,
and a roster listing only the strong record quotes
7, so roster distinctness and lodgement before
results are known remain outside this gate
(`content_bound_floor_concrete`). Lodgement
timing, roster distinctness, coverage truth,
sealed tasks, honest spend, faithful counts, a
real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1
proposer is still synthetic, not a frontier LLM,
no such trial has run against one, and no
lower-cost, margin, or superiority claim is made.
Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2836 theorems, standard
axioms only). Local build: 479 jobs, passed.

## Distinct Roster Floor Gate (Phase 246)

Phase 245 binds contents, but a duplicated
expected record was covered by one presented
copy. Phase 246 requires the committed roster
itself to be duplicate-free (`List.Nodup`):
`distinctFloor` quotes the content-bound floor
only for a duplicate-free roster, any duplicated
expected record collapses the quote to 0
(`distinctFloor_eq_zero_of_dup`), and the
distinct quote never exceeds Phase 245's
content-bound quote
(`distinctFloor_le_contentBound`) — distinctness
only tightens. Omission still quotes 0,
appending never raises a covered quote, and
reordering report or roster cannot move it.

Honest limits, proved concretely: the full
distinct roster quotes 2, omission quotes 0, the
duplicated strong roster that quoted 7 under
Phase 245 now quotes 0, but a roster listing
only the strong record is duplicate-free and
still quotes 7, so lodgement before results are
known remains outside this gate
(`distinct_roster_floor_concrete`). Lodgement
timing, coverage truth, sealed tasks, honest
spend, faithful counts, a real frontier
baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no such trial has
run against one, and no lower-cost, margin, or
superiority claim is made. Zero `sorry`; axiom
audit in `checks/AxiomAudit.lean` (2848 theorems,
standard axioms only). Local build: 481 jobs,
passed.

## Lodged Roster Floor Gate (Phase 247)

Phase 246 requires a duplicate-free, content-bound
roster, but a roster listing only the strong record
still quotes 7 if chosen after seeing outcomes.
Phase 247 adds lodgement timing: `lodgedFloor`
quotes the distinct floor only when the roster was
lodged strictly before results
(`lodgedFloor_of_early`); lodged at or after results
collapses to 0 (`lodgedFloor_eq_zero_of_late`,
`lodgedFloor_at_results`), and the lodged quote
never exceeds Phase 246's distinct quote
(`lodgedFloor_le_distinct`) — timing only tightens.
Early, covered, duplicate-free rosters still quote
exactly the order-free floor (liveness), omission
quotes 0, appending never raises a covered quote,
and reordering report or roster cannot move it.

Honest limits, proved concretely: the full roster
lodged early quotes 2, the strong-only roster lodged
late or exactly at results quotes 0 (Phase 246
quoted 7), but that same strong-only roster lodged
early still quotes 7 — this gate proves ordering of
the two supplied timestamps, not their authenticity
or roster completeness
(`lodged_roster_floor_concrete`). Timestamp
authenticity, roster completeness, coverage truth,
sealed tasks, honest spend, faithful counts, a real
frontier baseline, sealing, and the independent
oracle remain benchmark TCB. The v1 proposer is
still synthetic, not a frontier LLM, no such trial
has run against one, and no lower-cost, margin, or
superiority claim is made. Zero `sorry`; axiom audit
in `checks/AxiomAudit.lean` (2860 theorems, standard
axioms only). Local build: 483 jobs, passed.

## Complete Roster Floor Gate (Phase 248)

Phase 247 requires early lodgement, but a roster
listing only the strong record lodged early still
quotes 7. Phase 248 adds roster completeness
against a declared universe: `completeFloor`
quotes the lodged floor only when the universe is
non-empty and every universe record is in the
roster; a universe record missing from the roster
collapses the quote to 0
(`completeFloor_eq_zero_of_missing_universe`), as
does an empty universe, and the complete quote
never exceeds Phase 247's lodged quote
(`completeFloor_le_lodged`) — completeness only
tightens. Early, complete, covered, duplicate-free
rosters still quote exactly the order-free floor
(liveness), a report omission quotes 0, appending
never raises a covered quote, and reordering the
report, roster, or declared universe cannot move
it.

Honest limits, proved concretely: the full
universe and roster lodged early quotes 2, the
strong-only roster lodged early against the full
universe now quotes 0 (Phase 247 quoted 7), but a
declared universe listing only the strong record
still quotes 7, so this gate proves roster ⊇
declared universe, not that the declared universe
was honestly or completely chosen
(`complete_roster_floor_concrete`). Universe
authenticity/completeness, timestamp authenticity,
coverage truth, sealed tasks, honest spend,
faithful counts, a real frontier baseline,
sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no such trial has run against
one, and no lower-cost, margin, or superiority
claim is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2872 theorems, standard
axioms only). Local build: 485 jobs, passed.

## Anchored Universe Floor Gate (Phase 249)

Phase 248 requires roster ⊇ declared universe,
but a declared universe listing only the strong
record still quotes 7, because the declarer
chooses the universe. Phase 249 anchors it:
`anchoredFloor` quotes the complete floor only
when a separately supplied anchored universe is
non-empty and every anchored record is declared;
an anchored record missing from the declaration
collapses the quote to 0
(`anchoredFloor_eq_zero_of_missing_anchor`), as
does an empty anchor, and the anchored quote
never exceeds Phase 248's complete quote
(`anchoredFloor_le_complete`) — anchoring only
tightens. Early, anchored, complete, covered,
duplicate-free rosters still quote exactly the
order-free floor (liveness), a report omission
quotes 0, appending never raises a covered quote,
and reordering the report, roster, or declaration
cannot move it.

Honest limits, proved concretely: full anchor,
declaration and roster lodged early quotes 2, a
strong-only declaration against the full anchor
now quotes 0 (Phase 248 quoted 7), but an anchor
itself listing only the strong record still
quotes 7, so this gate proves declared ⊇
anchored, not that the anchor was honestly or
completely chosen
(`anchored_universe_floor_concrete`). Anchor
authenticity/completeness, timestamp authenticity,
coverage truth, sealed tasks, honest spend,
faithful counts, a real frontier baseline,
sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no such trial has
run against one, and no lower-cost, margin, or
superiority claim is made. Zero `sorry`; axiom
audit in `checks/AxiomAudit.lean` (2884 theorems,
standard axioms only). Local build: 487 jobs,
passed.

## Timed Anchor Floor Gate (Phase 250)

Phase 249 anchors the declared universe, but an
anchor chosen after seeing outcomes can still be
the strong-only list quoting 7. Phase 250 adds
anchor timing: `timedAnchoredFloor` quotes the
anchored floor only when the anchor was lodged
strictly before results (`timedAnchoredFloor_of_early`);
an anchor lodged at or after results collapses
to 0 (`timedAnchoredFloor_eq_zero_of_late`,
`timedAnchoredFloor_at_results`), and the timed
quote never exceeds Phase 249's anchored quote
(`timedAnchoredFloor_le_anchored`) — timing only
tightens. Early anchor, early lodgement, anchored,
complete, covered, duplicate-free rosters still
quote exactly the order-free floor (liveness),
a report omission quotes 0, appending never
raises a covered quote, and reordering the
report, roster, or declaration cannot move it.

Honest limits, proved concretely: the full
anchor lodged early quotes 2, the same full
anchor lodged late or exactly at results quotes
0, but a strong-only anchor lodged early still
quotes 7, so this gate proves ordering of the
supplied anchor timestamp, not its authenticity
or the anchor's completeness
(`timed_anchor_floor_concrete`). Anchor/timestamp
authenticity and completeness, coverage truth,
sealed tasks, honest spend, faithful counts, a
real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1
proposer is still synthetic, not a frontier LLM,
no such trial has run against one, and no
lower-cost, margin, or superiority claim is made.
Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2896 theorems, standard
axioms only). Local build: 489 jobs, passed.

## Sequenced Anchor Floor Gate (Phase 251)

Phase 250 requires the anchor lodged before
results and the roster lodged before results,
but independently: an anchor created after the
roster was lodged, yet before results, can be
fitted to the already-lodged roster and still
quotes. Phase 251 sequences them:
`sequencedAnchoredFloor` quotes the timed-anchor
floor only when the anchor strictly precedes
roster lodgement
(`sequencedAnchoredFloor_of_sequenced`); an
anchor at or after lodgement collapses to 0
(`sequencedAnchoredFloor_eq_zero_of_unsequenced`,
`sequencedAnchoredFloor_at_lodgement`), and the
sequenced quote never exceeds Phase 250's timed
quote (`sequencedAnchoredFloor_le_timed`) —
sequencing only tightens. Anchor before
lodgement before results, anchored, complete,
covered, duplicate-free rosters still quote
exactly the order-free floor (liveness), a report
omission quotes 0, appending never raises a
covered quote, and reordering the report, roster,
or declaration cannot move it.

Honest limits, proved concretely: correctly
sequenced full anchor quotes 2, an anchor after
lodgement (still before results) or exactly at
lodgement quotes 0, but a strong-only anchor
correctly sequenced still quotes 7, so this gate
proves ordering of the supplied timestamps, not
their authenticity or the anchor's completeness
(`sequenced_anchor_floor_concrete`).
Anchor/timestamp authenticity and completeness,
coverage truth, sealed tasks, honest spend,
faithful counts, a real frontier baseline,
sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no such trial has
run against one, and no lower-cost, margin, or
superiority claim is made. Zero `sorry`; axiom
audit in `checks/AxiomAudit.lean` (2908 theorems,
standard axioms only). Local build: 491 jobs,
passed.

## Dual Anchor Floor Gate (Phase 252)

Phase 251 sequences one anchor before roster
lodgement, but that single anchor can itself list
only the strong record and still quote 7. Phase 252
requires a second, separately supplied anchor, also
sequenced strictly before lodgement, non-empty, and
fully contained in the declaration:
`dualAnchoredFloor` quotes the sequenced-anchor
floor only then
(`dualAnchoredFloor_of_dual`); a second anchor that
is late, empty, or missing from the declaration
collapses the quote to 0, and the dual quote never
exceeds Phase 251's sequenced quote
(`dualAnchoredFloor_le_sequenced`) — a second anchor
only tightens. Both anchors before lodgement before
results, anchored, complete, covered,
duplicate-free rosters still quote exactly the
order-free floor (liveness), a report omission
quotes 0, appending never raises a covered quote,
and reordering the report, roster, or declaration
cannot move it.

Honest limits, proved concretely: two full anchors
quote 2, a strong-only first anchor and declaration
against a full second anchor now quote 0 (Phase 251
quoted 7), a second anchor at lodgement quotes 0,
but two strong-only anchors still quote 7, so this
gate proves the declaration covers both supplied
anchors, not that either anchor was honestly,
independently, or completely chosen
(`dual_anchor_floor_concrete`). Anchor independence,
authenticity and completeness, timestamp
authenticity, coverage truth, sealed tasks, honest
spend, faithful counts, a real frontier baseline,
sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no such trial has run against
one, and no lower-cost, margin, or superiority
claim is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2921 theorems, standard
axioms only). Local build: 493 jobs, passed.

## Minimum Universe Floor Gate (Phase 253)

Phase 252's two anchors can both list only the
single strong record, and a one-record universe
still quotes 7: a tiny declared universe games
the floor. Phase 253 adds a supplied minimum
universe size: `minUniverseFloor` quotes the
dual-anchor floor only when the declaration has
at least `minSize` records and is duplicate-free
(`minUniverseFloor_of_min`), so padding with
copies of the strong record cannot reach the
minimum; a smaller declaration
(`minUniverseFloor_eq_zero_of_small`) or a
duplicate-padded one
(`minUniverseFloor_eq_zero_of_dup`) collapses to
0, and the quote never exceeds Phase 252's
(`minUniverseFloor_le_dual`) — a minimum size
only tightens. At minimum size, both anchors
before lodgement before results, anchored,
complete, covered, duplicate-free rosters still
quote exactly the order-free floor (liveness), a
report omission quotes 0, appending never raises
a covered quote, and reordering the report,
roster, or declaration cannot move it.

Honest limits, proved concretely: the full
two-record universe at minimum 2 quotes 2, the
strong-only universe at minimum 2 now quotes 0
(Phase 252 quoted 7), and a duplicate-padded
`[strong, strong]` declaration at minimum 2
quotes 0, but the strong-only universe at
minimum 1 still quotes 7, so this gate enforces
the supplied minimum, not that the minimum was
honestly chosen or that the universe is complete
(`min_universe_floor_concrete`). Minimum choice,
anchor independence, authenticity and
completeness, timestamp authenticity, coverage
truth, sealed tasks, honest spend, faithful
counts, a real frontier baseline, sealing, and
the independent oracle remain benchmark TCB. The
v1 proposer is still synthetic, not a frontier
LLM, no such trial has run against one, and no
lower-cost, margin, or superiority claim is made.
Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2933 theorems, standard
axioms only; missing Phase 251-252 imports in the
audit file were also restored and the full audit
re-run clean). Local build: 495 jobs, passed.

## Identity-Distinct Universe Floor Gate (Phase 254)

Phase 253 counts declared records and rejects exact
duplicates, but two different records carrying the
same trial identity still count as two universe
members: a strong record plus a cost-tweaked variant
of itself reaches minimum 2 and quotes 7, although
only one trial identity was declared. Phase 254
requires the declared identities themselves to be
duplicate-free (`(declared.map Prod.fst).Nodup`), so
the minimum universe size counts distinct trials,
not record variants: `identityUniverseFloor` quotes
the Phase 253 floor only then
(`identityUniverseFloor_of_distinct`); an
identity-padded declaration collapses to 0
(`identityUniverseFloor_eq_zero_of_id_dup`), and the
quote never exceeds Phase 253's
(`identityUniverseFloor_le_min`) — identity
distinctness only tightens. Identity-distinct, at
minimum size, both anchors before lodgement before
results, anchored, complete, covered,
duplicate-free rosters still quote exactly the
order-free floor (liveness), a report omission
quotes 0, appending never raises a covered quote,
and reordering the report, roster, or declaration
cannot move it.

Honest limits, proved concretely: the full
two-identity universe at minimum 2 quotes 2, the
strong record plus its same-identity variant at
minimum 2 now quotes 0 (Phase 253 quoted 7), but a
single strong identity at minimum 1 still quotes 7,
so this gate proves declared identities are
distinct, not that the minimum was honestly chosen,
the universe is complete, or the identities
correspond to honestly distinct real trials
(`identity_universe_floor_concrete`). Identity
authenticity, minimum choice, anchor independence,
authenticity and completeness, timestamp
authenticity, coverage truth, sealed tasks, honest
spend, faithful counts, a real frontier baseline,
sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no such trial has run against
one, and no lower-cost, margin, or superiority
claim is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2944 theorems, standard
axioms only). Local build: 497 jobs, passed.

## Full-Anchor Identity Floor Gate (Phase 255)

Phase 254 counts distinct declared identities, but
each anchor only had to be a subset of the
declaration, so a universe anchored as one strong
trial could be expanded afterwards with a second
strong trial and still quote 7 at minimum 2,
although only one trial was anchored before
lodgement. Phase 255 requires both anchors to
cover the whole declared universe
(`declared ⊆ anchored` and `declared ⊆ anchored₂`),
so every trial counted toward the minimum was
anchored, not appended later:
`fullAnchorIdentityFloor` quotes the Phase 254
floor only then (`fullAnchorIdentityFloor_of_full`);
a declared record missing from either anchor
collapses to 0
(`fullAnchorIdentityFloor_eq_zero_of_unanchored`),
and the quote never exceeds Phase 254's
(`fullAnchorIdentityFloor_le_identity`) — full
anchoring only tightens. Fully anchored,
identity-distinct, at minimum size, both anchors
before lodgement before results, anchored,
complete, covered, duplicate-free rosters still
quote exactly the order-free floor (liveness), a
report omission quotes 0, appending never raises a
covered quote, and reordering the report, roster,
or declaration cannot move it.

Honest limits, proved concretely: the full
two-identity universe with full anchors at minimum
2 quotes 2, two strong identities with only one
anchored now quote 0 (Phase 254 quoted 7), but two
strong identities both fully anchored still quote
7, so this gate proves the declared universe was
covered by the supplied anchors, not that the
anchors are authentic, independent, or honestly
timestamped, or that the universe is complete
(`full_anchor_identity_floor_concrete`). Anchor
independence, authenticity and completeness,
timestamp authenticity, identity authenticity,
minimum choice, coverage truth, sealed tasks,
honest spend, faithful counts, a real frontier
baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no such trial has
run against one, and no lower-cost, margin, or
superiority claim is made. Zero `sorry`; axiom
audit in `checks/AxiomAudit.lean` (2955 theorems,
standard axioms only). Local build: 499 jobs,
passed.

## Exact-Report Floor Gate (Phase 256)

Phase 255 anchors the whole declared universe and
coverage requires every roster record to appear in
the report, but the report could also carry records
never on the roster. Padding cannot raise the
minimum-score floor, yet it breaks attribution: the
quote no longer describes exactly the lodged roster.
Phase 256 requires the report to be exact in the
other direction too (`l ⊆ roster`), so with coverage
report and roster agree as sets:
`exactReportFloor` quotes the Phase 255 floor only
then (`exactReportFloor_of_exact`); a padded,
unrostered report record collapses to 0
(`exactReportFloor_eq_zero_of_unrostered`), and the
quote never exceeds Phase 255's
(`exactReportFloor_le_full`) — exactness only
tightens. Exact, fully anchored, identity-distinct,
at minimum size, both anchors before lodgement
before results, anchored, complete, covered,
duplicate-free rosters still quote exactly the
order-free floor (liveness), a report omission
quotes 0, appending rostered records never raises a
covered quote (appending unrostered records
collapses it), and reordering the report, roster,
or declaration cannot move it.

Honest limits, proved concretely: the full
two-identity universe with an exact report at
minimum 2 quotes 2, padding the report with an
unrostered strong record now quotes 0 (Phase 255
quoted 2), but two strong identities with an exact
report still quote 7, so this gate proves the report
matches the supplied roster, not that the roster,
anchors, or identities are authentic, independent,
or honestly timestamped, or that the universe is
complete (`exact_report_floor_concrete`). Anchor
independence, authenticity and completeness,
timestamp authenticity, identity authenticity,
minimum choice, coverage truth, sealed tasks, honest
spend, faithful counts, a real frontier baseline,
sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no such trial has run against
one, and no lower-cost, margin, or superiority
claim is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2966 theorems, standard
axioms only). Local build: 501 jobs, passed.

## Permutation-Report Floor Gate (Phase 257)

Phase 256 makes the report exact as a set, but a
record could still be reported twice, inflating any
count derived from the presented evidence. Phase 257
additionally requires the report to be duplicate-free
(`l.Nodup`): `permutationReportFloor` quotes the
Phase 256 floor only then
(`permutationReportFloor_of_nodup`); a duplicated
report record collapses to 0
(`permutationReportFloor_eq_zero_of_dup`), including
appending a record already reported, and the quote
never exceeds Phase 256's — duplicate-freeness only
tightens. The new content: an exact, covered,
duplicate-free report over a duplicate-free roster is
a permutation of that roster
(`permutationReport_perm_roster_of_covered`), with
exactly the same length
(`permutationReport_length_eq_of_covered`) — the
presented evidence is the lodged roster itself, order
aside. Duplicate-free, exact, fully anchored,
identity-distinct, at minimum size, both anchors
before lodgement before results, anchored, complete,
covered rosters still quote exactly the order-free
floor (liveness), a report omission quotes 0,
appending rostered records while staying
duplicate-free never raises a covered quote, and
reordering the report, roster, or declaration cannot
move it.

Honest limits, proved concretely: the full
two-identity universe with an exact duplicate-free
report at minimum 2 quotes 2, repeating a rostered
record in the report now quotes 0 (Phase 256 quoted
2), but two strong identities with an exact
duplicate-free report still quote 7, so this gate
proves the report is a permutation of the supplied
roster, not that the roster, anchors, or identities
are authentic, independent, or honestly timestamped,
or that the universe is complete
(`permutation_report_floor_concrete`). Anchor
independence, authenticity and completeness,
timestamp authenticity, identity authenticity,
minimum choice, coverage truth, sealed tasks, honest
spend, faithful counts, a real frontier baseline,
sealing, and the independent oracle remain benchmark
TCB. The v1 proposer is still synthetic, not a
frontier LLM, no such trial has run against one, and
no lower-cost, margin, or superiority claim is made.
Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2980 theorems, standard
axioms only). Local build: 503 jobs, passed.

## Exact-Roster Floor Gate (Phase 258)

Phase 257 makes the report a permutation of the
roster and earlier phases require the declared
universe inside the roster, but the roster could
also carry records never declared. Padding cannot
raise the minimum-score floor, yet the quote then
describes a larger set than the anchored,
identity-distinct declared universe. Phase 258
additionally requires the roster exact against the
declaration (`roster ⊆ declared`):
`exactRosterFloor` quotes the Phase 257 floor only
then (`exactRosterFloor_of_exact`); a rostered but
undeclared record collapses to 0
(`exactRosterFloor_eq_zero_of_undeclared`), and the
quote never exceeds Phase 257's — exactness only
tightens. The new content: with completeness,
coverage, exact duplicate-free report and
duplicate-free roster/declaration, declared, roster
and report are all permutations of each other
(`exactRoster_perm_declared_of_covered`,
`exactRoster_report_perm_declared_of_covered`) with
all lengths equal
(`exactRoster_lengths_eq_of_covered`) — no count
inflation at any stage. Exact roster/report, fully
anchored, identity-distinct, at minimum size, both
anchors before lodgement before results, anchored,
complete, covered rosters still quote exactly the
order-free floor (liveness), a report omission
quotes 0, appending rostered records while staying
duplicate-free never raises a covered quote, and
reordering the report, roster, or declaration cannot
move it.

Honest limits, proved concretely: the full
two-identity universe with exact roster and report
at minimum 2 quotes 2, padding roster and report
with an undeclared strong record now quotes 0
(Phase 257 quoted 2), but two strong identities
with exact roster and report still quote 7, so this
gate proves declared, roster and report agree as
supplied, not that any of them, the anchors, or the
identities are authentic, independent, or honestly
timestamped, or that the universe is complete
(`exact_roster_floor_concrete`). Anchor
independence, authenticity and completeness,
timestamp authenticity, identity authenticity,
minimum choice, coverage truth, sealed tasks, honest
spend, faithful counts, a real frontier baseline,
sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no such trial has run against
one, and no lower-cost, margin, or superiority
claim is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (2994 theorems, standard
axioms only). Local build: 505 jobs, passed.

## Distinct-Anchor Floor Gate (Phase 259)

Phase 258 makes declared, roster and report
permutations of each other, and both anchors agree
with the declaration as sets (full coverage plus
subset), but neither anchor was required
duplicate-free: a repeated anchor record inflated
anchor length beyond the declared universe, so
anchor length was not evidence of universe size.
Phase 259 additionally requires both anchors
duplicate-free: `distinctAnchorFloor` quotes the
Phase 258 floor only then
(`distinctAnchorFloor_of_nodup`); a duplicated
anchor record collapses to 0
(`distinctAnchorFloor_eq_zero_of_dup`), and the
quote never exceeds Phase 258's — distinctness
only tightens. The new content: each full, exact,
duplicate-free anchor is a permutation of the
declared universe
(`distinctAnchor_perm_declared_of_covered`,
`distinctAnchor₂_perm_declared_of_covered`), and
all five lengths — both anchors, declaration,
roster, report — agree
(`distinctAnchor_lengths_eq_of_covered`), so no
count inflation at any stage. Distinct anchors,
exact roster/report, fully anchored,
identity-distinct, at minimum size, both anchors
before lodgement before results, anchored,
complete, covered rosters still quote exactly the
order-free floor (liveness), a report omission
quotes 0, appending rostered records while staying
duplicate-free never raises a covered quote, and
reordering the report, roster, or declaration
cannot move it.

Honest limits, proved concretely: the full
two-identity universe with distinct anchors at
minimum 2 quotes 2, repeating a record in one
anchor now quotes 0 (Phase 258 quoted 2), but two
strong identities with distinct anchors still
quote 7, so this gate proves the supplied anchors
are duplicate-free permutations of the
declaration, not that the anchors or identities
are authentic, independent, or honestly
timestamped, or that the universe is complete
(`distinct_anchor_floor_concrete`). Anchor
independence, authenticity and completeness,
timestamp authenticity, identity authenticity,
minimum choice, coverage truth, sealed tasks,
honest spend, faithful counts, a real frontier
baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no such trial has
run against one, and no lower-cost, margin, or
superiority claim is made. Zero `sorry`; axiom
audit in `checks/AxiomAudit.lean` (3008 theorems,
standard axioms only). Local build: 507 jobs,
passed.

## Separated-Anchor Floor Gate (Phase 260)

Phase 259 requires both anchors duplicate-free, so
each is a permutation of the declared universe, but
both anchors could carry the same timestamp: two
lodgements stamped at one instant are one event
recorded twice, not two separated anchorings, and
the Phase 259 concrete example quoted with both
anchor times 0. Phase 260 additionally requires
strict separation, `anchorTime < anchorTime₂`:
`separatedAnchorFloor` quotes the Phase 259 floor
only then (`separatedAnchorFloor_of_separated`);
equal or reversed anchor times collapse to 0
(`separatedAnchorFloor_eq_zero_of_unseparated`),
swapping a separated pair's anchor times collapses
to 0, and the quote never exceeds Phase 259's —
separation only tightens. The new content: under
separation and the covered conditions the four
stamps form a strict chain, first anchor, second
anchor, lodgement, results
(`separatedAnchor_chain_of_covered`), with a gap
of at least one tick (`separatedAnchor_gap`).
Separated, distinct anchors, exact roster/report,
fully anchored, identity-distinct, at minimum
size, both anchors before lodgement before
results, anchored, complete, covered rosters still
quote exactly the order-free floor (liveness), a
report omission quotes 0, appending rostered
records while staying duplicate-free never raises
a covered quote, and reordering the report,
roster, or declaration cannot move it.

Honest limits, proved concretely: the full
two-identity universe with separated anchors (0
then 1, lodged 2, results 3) at minimum 2 quotes
2, stamping both anchors at 0 now quotes 0 (Phase
259 quoted 2), but two strong identities with
separated anchors still quote 7, so this gate
proves the supplied timestamps are strictly
ordered, not that they are authentic, independent,
or honestly recorded, or that the universe is
complete (`separated_anchor_floor_concrete`).
Anchor independence, authenticity and
completeness, timestamp authenticity, identity
authenticity, minimum choice, coverage truth,
sealed tasks, honest spend, faithful counts, a
real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1
proposer is still synthetic, not a frontier LLM,
no such trial has run against one, and no
lower-cost, margin, or superiority claim is made.
Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (3022 theorems, standard
axioms only). Local build: 509 jobs, passed.

## Triple-Anchor Floor Gate (Phase 261)

Phase 260 requires two duplicate-free anchors at
strictly separated times, each a permutation of
the declared universe, but two anchorings can be
one operator lodging the same manifest twice.
Phase 261 adds a third anchor stamped strictly
after the second and strictly before lodgement,
itself duplicate-free, non-empty, covering the
declaration and contained in it:
`tripleAnchorFloor` quotes the Phase 260 floor
only then (`tripleAnchorFloor_of_triple`); a
mistimed, duplicated, incomplete, overfull, or
empty third anchor collapses to 0
(`tripleAnchorFloor_eq_zero_of_bad_third`), and
the quote never exceeds Phase 260's — the third
anchor only tightens. The new content: under the
covered conditions the third anchor is also a
permutation of the declaration
(`tripleAnchor₃_perm_declared_of_covered`, so its
length is the universe size, not an inflated
count), and the five stamps form a strict chain,
three anchors, lodgement, results
(`tripleAnchor_chain_of_covered`), each gap at
least one tick (`tripleAnchor_gap`).
Triple-anchored, exact, covered rosters still
quote exactly the order-free floor (liveness), a
report omission quotes 0, appending rostered
records while staying duplicate-free never raises
a covered quote, and reordering the report,
roster, or third anchor cannot move it.

Honest limits, proved concretely: the full
two-identity universe with three separated
anchors (0, 1, 2; lodged 3, results 4) at
minimum 2 quotes 2, a duplicated third anchor
now quotes 0 (Phase 260 quoted 2), as does a
third anchor stamped at the second anchor's
instant, but two strong identities with three
anchors still quote 7, so this gate proves three
supplied lists agree with the declaration at
three strictly ordered supplied times, not that
the anchors are independent, authentic, or
honestly timestamped, or that the universe is
complete (`triple_anchor_floor_concrete`). Anchor
independence, authenticity and completeness,
timestamp authenticity, identity authenticity,
minimum choice, coverage truth, sealed tasks,
honest spend, faithful counts, a real frontier
baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no such trial has
run against one, and no lower-cost, margin, or
superiority claim is made. Zero `sorry`; axiom
audit in `checks/AxiomAudit.lean` (3037 theorems,
standard axioms only). Local build: 511 jobs,
passed.

## Non-Copy Anchor Floor Gate (Phase 262)

Phase 261 requires three duplicate-free anchors at
strictly separated times, each a permutation of the
declared universe, but the third anchor can be a
verbatim copy of the first or second list — the same
operator re-lodging byte-identical content at a later
supplied time. Phase 262 additionally requires the
third anchor list to differ, as a list, from both
earlier anchor lists: `nonCopyAnchorFloor` quotes
the Phase 261 floor only then
(`nonCopyAnchorFloor_of_noncopy`); a verbatim copy
of either earlier anchor collapses to 0
(`nonCopyAnchorFloor_eq_zero_of_copy`), and the
quote never exceeds Phase 261's — the check only
tightens. The new content: a positive quote
certifies the third list was not a verbatim copy of
either earlier anchor (`nonCopy_of_pos`).
Non-copy, triple-anchored, exact, covered rosters
still quote exactly the order-free floor (liveness),
a report omission quotes 0, appending rostered
records while staying duplicate-free never raises a
covered quote, and reordering the report or roster
cannot move it — reordering the third anchor can,
since order is exactly what this check reads.

Honest limits, proved concretely: the full
two-identity universe with anchors at 0, 1, 2
(lodged 3, results 4) and the third anchor listing
the same records in reverse order at minimum 2
quotes 2, a verbatim-copy third anchor now quotes 0
(Phase 261 quoted 2), but two strong identities with
a reordered third anchor still quote 7, so this gate
proves only that the third supplied list is not
byte-identical to an earlier one — reordering a copy
evades it entirely, and it does not prove the
anchors are independent, authentic, or honestly
timestamped, or that the universe is complete
(`non_copy_anchor_floor_concrete`). Anchor
independence, authenticity and completeness,
timestamp authenticity, identity authenticity,
minimum choice, coverage truth, sealed tasks, honest
spend, faithful counts, a real frontier baseline,
sealing, and the independent oracle remain benchmark
TCB. The v1 proposer is still synthetic, not a
frontier LLM, no such trial has run against one, and
no lower-cost, margin, or superiority claim is made.
Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (3048 theorems, standard
axioms only). Local build: 513 jobs, passed.

## Pairwise Non-Copy Anchor Floor Gate (Phase 263)

Phase 262 requires the third anchor list to
differ from both earlier anchor lists, but the
first two anchors can still be verbatim copies
of each other — one operator lodging the same
list twice, then a reordering, passes. Phase
263 additionally requires the first two anchor
lists to differ, so all three are pairwise
distinct as lists:
`pairwiseNonCopyAnchorFloor` quotes the Phase
262 floor only then
(`pairwiseNonCopyAnchorFloor_of_pairwise`); a
verbatim copy in any of the three pairs
collapses to 0
(`pairwiseNonCopyAnchorFloor_eq_zero_of_copy`),
and the quote never exceeds Phase 262's — the
check only tightens. The new content: a
positive quote certifies all three lists
pairwise distinct (`pairwiseNonCopy_of_pos`),
including the first pair Phase 262 left
unchecked. Pairwise non-copy, triple-anchored,
exact, covered rosters still quote exactly the
order-free floor (liveness), a report omission
quotes 0, appending rostered records while
staying duplicate-free never raises a covered
quote, and reordering the report or roster
cannot move it — reordering an anchor can,
since order is exactly what this check reads.

Honest limits, proved concretely: the full
three-identity universe with anchors at 0, 1, 2
(lodged 3, results 4), three pairwise distinct
reorderings, at minimum 3 quotes 2; the first
two anchors as verbatim copies now quote 0
(Phase 262 quoted 2), but three strong
identities with pairwise distinct reorderings
still quote 7, so this gate proves only that no
two supplied anchor lists are byte-identical —
one operator reordering the same records three
ways evades it entirely, and it does not prove
the anchors are independent, authentic, or
honestly timestamped, or that the universe is
complete
(`pairwise_non_copy_anchor_floor_concrete`).
Anchor independence, authenticity and
completeness, timestamp authenticity, identity
authenticity, minimum choice, coverage truth,
sealed tasks, honest spend, faithful counts, a
real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1
proposer is still synthetic, not a frontier
LLM, no such trial has run against one, and no
lower-cost, margin, or superiority claim is
made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (3059 theorems,
standard axioms only). Local build: 515 jobs,
passed.

## Signer-Bound Anchor Floor Gate (Phase 264)

Phase 263 requires the three anchor lists to be
pairwise distinct as lists, but nothing binds an
anchor to who lodged it — one operator lodging
all three reorderings under one identity passes.
Phase 264 additionally requires the three anchors
to carry pairwise distinct claimed signer ids:
`signerBoundAnchorFloor` quotes the Phase 263
floor only then
(`signerBoundAnchorFloor_of_signers`); a repeated
signer in any pair collapses to 0
(`signerBoundAnchorFloor_eq_zero_of_same_signer`),
and the quote never exceeds Phase 263's — the
check only tightens. The new content: a positive
quote certifies three pairwise distinct claimed
signer ids (`signers_of_pos`). Signer-bound,
pairwise non-copy, triple-anchored, exact,
covered rosters still quote exactly the order-free
floor (liveness), a report omission quotes 0,
appending rostered records while staying
duplicate-free never raises a covered quote, and
reordering the report or roster cannot move it.

Honest limits, proved concretely: the full
three-identity universe with anchors at 0, 1, 2
(lodged 3, results 4), three pairwise distinct
reorderings under signers 10, 20, 30, at minimum
3 quotes 2; the same lists with the first two
anchors under one signer now quote 0 (Phase 263
quoted 2), but three strong identities under
three distinct signer ids still quote 7, so this
gate proves only that the supplied signer ids
differ — one operator minting three ids evades it
entirely, and it does not prove the ids belong to
independent, authentic signers, that a signer
really attested to its anchor, or that the
universe is complete
(`signer_bound_anchor_floor_concrete`). Signer
authenticity and independence, signature binding,
anchor independence, authenticity and
completeness, timestamp authenticity, identity
authenticity, minimum choice, coverage truth,
sealed tasks, honest spend, faithful counts, a
real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1
proposer is still synthetic, not a frontier LLM,
no such trial has run against one, and no
lower-cost, margin, or superiority claim is
made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (3070 theorems, standard
axioms only). Local build: 517 jobs, passed.

## External-Signer Anchor Floor Gate (Phase 265)

Phase 264 requires three pairwise distinct claimed
signer ids, but a signer id may still be one of the
declared trial identities — the benchmarked parties
can anchor their own universe. Phase 265 additionally
requires each claimed signer id to lie outside the
declared identity set
(`externalSignerAnchorFloor_of_external`); a signer
drawn from the declared identities collapses the
quote to 0
(`externalSignerAnchorFloor_eq_zero_of_internal`),
and the quote never exceeds Phase 264's — the check
only tightens. A positive quote certifies three
pairwise distinct claimed signer ids, none a declared
identity (`external_signers_of_pos`). Liveness is
inherited from Phase 264's covered case, a report
omission quotes 0, appending records never raises the
quote beyond Phase 264's bound, and reordering the
report or roster cannot move it.

Honest limits, proved concretely
(`external_signer_anchor_floor_concrete`): the full
three-identity universe with anchors at 0, 1, 2
(lodged 3, results 4), three pairwise distinct
reorderings under external signers 10, 20, 30, at
minimum 3 quotes 2; replacing the first signer by
declared identity 1 now quotes 0 (Phase 264 quoted
2), but three strong identities under three external
signer ids still quote 7, so this gate proves only
that the supplied signer ids differ from each other
and from the declared identities — one operator
minting three external ids evades it entirely, and it
does not prove the ids belong to independent,
authentic signers, that a signer really attested to
its anchor, or that the universe is complete. Signer
authenticity and independence, signature binding,
anchor independence, authenticity and completeness,
timestamp authenticity, identity authenticity,
minimum choice, coverage truth, sealed tasks, honest
spend, faithful counts, a real frontier baseline,
sealing, and the independent oracle remain benchmark
TCB. The v1 proposer is still synthetic, not a
frontier LLM, no such trial has run against one, and
no lower-cost, margin, or superiority claim is made.
Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (3082 theorems, standard
axioms only). Local build: 519 jobs, passed.

## Signer Domain-Separation Anchor Floor Gate (Phase 266)

Phase 265 requires three pairwise distinct claimed
signer ids, none a declared identity, but a signer id
may still collide with a numeric parameter of the
certificate itself (minimum size, an anchor time, the
lodge time, or the result time), so one bare number
plays two roles and a parser or auditor can confuse a
signer with a timestamp. Phase 266 additionally
requires each claimed signer id to lie outside that
parameter set
(`signerDomainSeparationAnchorFloor_of_separated`); a
colliding signer collapses the quote to 0
(`signerDomainSeparationAnchorFloor_eq_zero_of_collision`),
and the quote never exceeds Phase 265's — the check
only tightens. A positive quote certifies three
pairwise distinct claimed signer ids, none a declared
identity and none a certificate parameter
(`separated_signers_of_pos`). Liveness is inherited
from Phase 265's covered case, a report omission
quotes 0, appending records never raises the quote
beyond Phase 265's bound, and reordering the report
or roster cannot move it.

Honest limits, proved concretely
(`signer_domain_separation_anchor_floor_concrete`):
the full three-identity universe with anchors at 0,
1, 2 (lodged 3, results 4), three pairwise distinct
reorderings under separated external signers 10, 20,
30, at minimum 3 quotes 2; replacing the first
signer by 4 — external to the declared identities
but equal to the result time — now quotes 0 (Phase
265 quoted 2), but three strong identities under
three separated external signer ids still quote 7, so
this gate proves only that the supplied signer ids
differ from each other, from the declared identities,
and from the certificate parameters — one operator
minting three separated external ids evades it
entirely, and it does not prove the ids belong to
independent, authentic signers, that a signer really
attested to its anchor, or that the universe is
complete. Signer authenticity and independence,
signature binding, anchor independence, authenticity
and completeness, timestamp authenticity, identity
authenticity, minimum choice, coverage truth, sealed
tasks, honest spend, faithful counts, a real frontier
baseline, sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no such trial has run against
one, and no lower-cost, margin, or superiority claim
is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (3094 theorems, standard
axioms only). Local build: 521 jobs, passed.

## Signer Task-Separation Anchor Floor Gate (Phase 267)

Phase 266 requires three pairwise distinct claimed
signer ids, none a declared identity and none a
certificate parameter, but a signer id may still equal
an accepted-task id inside a trial record, so one bare
number plays two roles — signer and task. Phase 267
additionally requires each claimed signer id to lie
outside every accepted-task id appearing anywhere in
the certificate
(`signerTaskSeparationAnchorFloor_of_separated`); a
colliding signer collapses the quote to 0
(`signerTaskSeparationAnchorFloor_eq_zero_of_collision`),
and the quote never exceeds Phase 266's — the check
only tightens. A positive quote certifies three
pairwise distinct claimed signer ids, none a declared
identity, none a certificate parameter, and none an
accepted-task id (`task_separated_signers_of_pos`).
Liveness is inherited from Phase 266's covered case, a
report omission quotes 0, appending records never
raises the quote beyond Phase 266's bound, and
reordering the report or roster cannot move it.

Honest limits, proved concretely
(`signer_task_separation_anchor_floor_concrete`): the
full three-identity universe with anchors at 0, 1, 2
(lodged 3, results 4), three pairwise distinct
reorderings under separated external signers 10, 20,
30, at minimum 3 quotes 2; replacing the first signer
by 8 — external to the declared identities and
separated from every parameter, but an accepted-task
id in the strong trials — now quotes 0 (Phase 266
quoted 2), but three strong identities under three
separated external signer ids still quote 7, so this
gate proves only that the supplied signer ids differ
from each other, from the declared identities, from
every accepted-task id in the certificate, and from
the certificate parameters — one operator minting
three separated external ids evades it entirely, and
it does not prove the ids belong to independent,
authentic signers, that a signer really attested to
its anchor, or that the universe is complete. Signer
authenticity and independence, signature binding,
anchor independence, authenticity and completeness,
timestamp authenticity, identity authenticity, minimum
choice, coverage truth, sealed tasks, honest spend,
faithful counts, a real frontier baseline, sealing,
and the independent oracle remain benchmark TCB. The
v1 proposer is still synthetic, not a frontier LLM, no
such trial has run against one, and no lower-cost,
margin, or superiority claim is made. Zero `sorry`;
axiom audit in `checks/AxiomAudit.lean` (3106 theorems,
standard axioms only). Local build: 523 jobs, passed.

## Signer Score-Separation Anchor Floor Gate (Phase 268)

Phase 267 requires three pairwise distinct claimed
signer ids, none a declared identity, none a
certificate parameter, and none an accepted-task id,
but a signer id may still equal a numeric field of a
trial score record — accepted, attempts, violations,
spent, budget, sealedStart, or sealedFinal, in either
the system or the baseline score — so one bare number
plays two roles, signer and score. Phase 268
additionally requires each claimed signer id to lie
outside every score-field value appearing anywhere in
the certificate
(`signerScoreSeparationAnchorFloor_of_separated`);
a colliding signer collapses the quote to 0
(`signerScoreSeparationAnchorFloor_eq_zero_of_collision`),
and the quote never exceeds Phase 267's — the check
only tightens. A positive quote certifies three
pairwise distinct claimed signer ids, none a declared
identity, none a certificate parameter, none an
accepted-task id, and none a score-field value
(`score_separated_signers_of_pos`). Liveness is
inherited from Phase 267's covered case, a report
omission quotes 0, appending records never raises the
quote beyond Phase 267's bound, and reordering the
report or roster cannot move it.

Honest limits, proved concretely
(`signer_score_separation_anchor_floor_concrete`):
the full three-identity universe with anchors at 0, 1,
2 (lodged 3, results 4), three pairwise distinct
reorderings under separated external signers 40, 50,
60, at minimum 3 quotes 2; replacing the first signer
by 100 — external to the declared identities and
separated from every parameter and accepted-task id,
but the budget field of every trial record — now
quotes 0 (Phase 267 quoted 2), but three strong
identities under three separated external signer ids
still quote 7, so this gate proves only that the
supplied signer ids differ from each other, from the
declared identities, from every accepted-task id and
score-field value in the certificate, and from the
certificate parameters — one operator minting three
separated external ids evades it entirely, and it does
not prove the ids belong to independent, authentic
signers, that a signer really attested to its anchor,
or that the universe is complete. Signer authenticity
and independence, signature binding, anchor
independence, authenticity and completeness, timestamp
authenticity, identity authenticity, minimum choice,
coverage truth, sealed tasks, honest spend, faithful
counts, a real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1
proposer is still synthetic, not a frontier LLM, no
such trial has run against one, and no lower-cost,
margin, or superiority claim is made. Zero `sorry`;
axiom audit in `checks/AxiomAudit.lean` (3118
theorems, standard axioms only). Local build: 525
jobs, passed.

## Signer Namespace Anchor Floor Gate (Phase 269)

Phases 265-268 stacked four separate separation
checks on the three claimed signer ids: external to
the declared identities (265), separated from the
certificate parameters (266), from every
accepted-task id (267), and from every score-field
value (268). Phase 269 collects every number that
already plays a role in the certificate into one
namespace list (`certNumbers`) and states the whole
stack as a single disjointness condition: no claimed
signer id lies in the certificate namespace. The new
content is the equivalence
(`signerNamespaceAnchorFloor_eq_score`): the one-check
gate quotes exactly Phase 268's four-check stack on
every input, so nothing is gained or lost by stating
it as one namespace. A positive quote certifies
pairwise distinct signer ids disjoint from the entire
certificate namespace (`namespace_signers_of_pos`),
which no single earlier phase stated in one place.
Liveness is inherited from Phase 268's covered case,
a report omission quotes 0, appending records never
raises the quote beyond Phase 268's bound, and
reordering the report or roster cannot move it.

Honest limits, proved concretely
(`signer_namespace_anchor_floor_concrete`): the full
three-identity universe with anchors at 0, 1, 2
(lodged 3, results 4), three pairwise distinct
reorderings under namespace-disjoint external signers
40, 50, 60, at minimum 3 quotes 2; a first signer of
1 (a declared identity), of 3 (the minimum-size
parameter), or of 100 (the budget score field) each
quote 0; but three strong identities under three
namespace-disjoint external signer ids still quote 7,
so this gate proves only that the supplied signer ids
differ from each other and from every number already
playing a role in the certificate — one operator
minting three namespace-disjoint ids evades it
entirely, and it does not prove the ids belong to
independent, authentic signers, that a signer really
attested to its anchor, or that the universe is
complete. Signer authenticity and independence,
signature binding, anchor independence, authenticity
and completeness, timestamp authenticity, identity
authenticity, minimum choice, coverage truth, sealed
tasks, honest spend, faithful counts, a real frontier
baseline, sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no such trial has run against
one, and no lower-cost, margin, or superiority claim
is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (3131 theorems, standard
axioms only). Local build: 527 jobs, passed.

## Fresh-Signer Namespace Anchor Floor Gate (Phase 270)

Phase 269 requires three claimed signer ids disjoint
from the certificate namespace, but left open whether
such ids always exist — a namespace covering every
natural would make the gate vacuous. Phase 270 closes
that: the namespace is a finite list, so
`freshSignerBase` (one more than the sum of every
namespace number, via `mem_le_sum`) and its two
successors are always pairwise distinct and outside it
(`fresh_signers_separated`). The gate instantiated at
those canonical fresh ids needs no operator-supplied
signer ids at all and quotes exactly Phase 268's stack
at the same ids
(`freshSignerNamespaceAnchorFloor_eq_score`), never
above the order-free floor; liveness is inherited and
a report omission still quotes 0.

Honest limits, proved concretely
(`fresh_signer_namespace_anchor_floor_concrete`): the
full three-identity universe at minimum 3 quotes 2
under the canonical fresh signers, and three strong
identities still quote 7. The fresh ids are computed
deterministically from the certificate itself, so
anyone can compute them — they carry no authenticity
at all, and this gate does not prove the ids belong to
independent, authentic signers, that a signer really
attested to its anchor, or that the universe is
complete. Signer authenticity and independence,
signature binding, anchor independence, authenticity
and completeness, timestamp authenticity, identity
authenticity, minimum choice, coverage truth, sealed
tasks, honest spend, faithful counts, a real frontier
baseline, sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still synthetic, not
a frontier LLM, no such trial has run against one, and
no lower-cost, margin, or superiority claim is made.
Zero `sorry`; axiom audit in `checks/AxiomAudit.lean`
(3139 theorems, standard axioms only). Local build:
529 jobs, passed.

## Fresh-Signer Block Gate (Phase 271)

Phase 270 showed three namespace-disjoint signer ids
always exist, as the canonical fresh base and its two
successors. Phase 271 generalises the count: for every
`n`, the block of `n` consecutive ids starting at the
fresh base (`freshSignerBlock`) has length `n`
(`freshSignerBlock_length`), is pairwise distinct
(`freshSignerBlock_nodup`), and is disjoint from the
whole certificate namespace
(`freshSignerBlock_disjoint`), with membership exactly
the half-open interval `[base, base + n)`
(`mem_freshBlockFrom`). A committee of any size can
therefore be assigned namespace-fresh ids with no
operator choice, and the Phase 270 triple is exactly
the `n = 3` block (`freshSignerBlock_three`).

Honest limits, proved concretely
(`fresh_signer_block_concrete`): on the empty
certificate at minimum 3 (anchors 0, 1, 2, lodged 3,
results 4) the fresh base is 14, the 3-block is
`[14, 15, 16]`, the 0-block is empty, and even a
100-block stays namespace-disjoint. The ids are
computed deterministically from the certificate
itself, so anyone can compute them — a larger block
adds seats, not authenticity, and this gate does not
prove the ids belong to independent, authentic
signers, that a signer really attested to its anchor,
or that the universe is complete. Signer authenticity
and independence, signature binding, anchor
independence, authenticity and completeness, timestamp
authenticity, identity authenticity, minimum choice,
coverage truth, sealed tasks, honest spend, faithful
counts, a real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1
proposer is still synthetic, not a frontier LLM, no
such trial has run against one, and no lower-cost,
margin, or superiority claim is made. Zero `sorry`;
axiom audit in `checks/AxiomAudit.lean` (3148
theorems, standard axioms only). Local build: 531
jobs, passed.

## Fresh-Signer Partition Gate (Phase 272)

Phase 271 gave one namespace-fresh committee of any
size. Phase 272 splits it: a block of `m + n` fresh
ids is exactly a first committee of `m` ids followed
by a second committee of `n` ids starting where the
first ends (`freshSignerBlock_split`), the two
committees share no id
(`freshSignerSecondBlock_disjoint_first`), and the
second committee is itself namespace-disjoint,
pairwise distinct, and of the requested size. Two
roles (e.g. signers and auditors) can therefore be
seated from one certificate with no id serving both,
and smaller committees nest inside larger ones
(`freshSignerBlock_subset_of_le`).

Honest limits, proved concretely
(`fresh_signer_partition_concrete`): on the empty
certificate at minimum 3 the 5-block splits as
`[14, 15] ++ [16, 17, 18]`. The ids are computed
deterministically from the certificate itself, so
anyone can compute both committees — disjoint ids are
separation of seats, not separation of people, and
this gate does not prove the ids belong to
independent, authentic signers, that a signer really
attested to its anchor, or that the universe is
complete. Signer authenticity and independence,
signature binding, anchor independence, authenticity
and completeness, timestamp authenticity, identity
authenticity, minimum choice, coverage truth, sealed
tasks, honest spend, faithful counts, a real frontier
baseline, sealing, and the independent oracle remain
benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no such trial has run against
one, and no lower-cost, margin, or superiority claim
is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (3157 theorems, standard
axioms only). Local build: 533 jobs, passed.

## Fresh-Signer Committee Gate (Phase 273)

Phase 272 split one fresh block into two committees.
Phase 273 generalises the seating rule: a committee
seated at any offset above the fresh base
(`freshSignerCommitteeAt`) has exactly the requested
size, is pairwise distinct, and is namespace-disjoint;
two committees whose offset intervals do not overlap
share no id (`freshSignerCommitteeAt_disjoint`), offset
0 and offset `m` recover the Phase 271 block and Phase
272 second committee, and three consecutive committees
exactly tile one fresh block
(`freshSignerBlock_split_three`). Any number of roles
can therefore be seated from one certificate by choosing
non-overlapping offsets, with no id serving two roles.

Honest limits, proved concretely
(`fresh_signer_committee_concrete`): on the empty
certificate at minimum 3 the committees at offsets
0/2/5 of sizes 2/3/1 are `[14, 15]`, `[16, 17, 18]`,
`[19]`, tiling the 6-block. The ids are computed
deterministically from the certificate itself, so anyone
can compute every committee — disjoint ids are
separation of seats, not separation of people, and this
gate does not prove the ids belong to independent,
authentic signers, that a signer really attested to its
anchor, or that the universe is complete. Signer
authenticity and independence, signature binding, anchor
independence, authenticity and completeness, timestamp
authenticity, identity authenticity, minimum choice,
coverage truth, sealed tasks, honest spend, faithful
counts, a real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1 proposer
is still synthetic, not a frontier LLM, no such trial
has run against one, and no lower-cost, margin, or
superiority claim is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (3164 theorems, standard axioms
only; the audit's missing Phase 272/273 imports were
also added and the audit re-run clean). Local build:
535 jobs, passed.

## Fresh-Signer Overlap Gate (Phase 274)

Phase 273 proved committees with non-overlapping offset
intervals share no id, but only in that direction.
Phase 274 closes the converse, so the seating rule is
exact, not one-way: overlapping nonempty committees
necessarily share an id
(`freshBlockFrom_overlap_shares`), disjointness holds
iff a committee is empty or the intervals are separated
(`freshBlockFrom_disjoint_iff`), containment holds iff
the inner committee is empty or its interval fits inside
the outer one (`freshBlockFrom_subset_iff`), and two
committees are equal iff both are empty or offset and
size both agree (`freshBlockFrom_eq_iff`). No choice of
offsets can seat two overlapping roles on disjoint ids,
and no distinct seating can masquerade as the same
committee.

Honest limits, proved concretely
(`fresh_signer_overlap_concrete`): on the empty
certificate at minimum 3 the size-3 committees at
offsets 0 and 2 are `[14, 15, 16]` and `[16, 17, 18]`,
sharing id 16. Exactness is about seat arithmetic only:
the ids are computed deterministically from the
certificate itself, so anyone can compute every
committee — disjoint ids are separation of seats, not
separation of people, and this gate does not prove the
ids belong to independent, authentic signers, that a
signer really attested to its anchor, or that the
universe is complete. Signer authenticity and
independence, signature binding, anchor independence,
authenticity and completeness, timestamp authenticity,
identity authenticity, minimum choice, coverage truth,
sealed tasks, honest spend, faithful counts, a real
frontier baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no such trial has run
against one, and no lower-cost, margin, or superiority
claim is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (3169 theorems, standard
axioms only). Local build: 537 jobs, passed.

## Fresh-Signer Intersection Gate (Phase 275)

Phase 274 proved overlapping committees share an id, but
not how many seats are shared. Phase 275 gives the exact
count: shared ids are precisely one fresh block
(`mem_freshBlockFrom_inter_iff`) of length
`freshOverlapCount o₁ n₁ o₂ n₂`, zero overlap iff the
Phase 274 disjointness condition holds
(`freshOverlapCount_eq_zero_iff`), overlap never exceeds
either committee and is symmetric, a contained committee
shares all its seats, and for touching/overlapping
committees span + overlap = n₁ + n₂
(`fresh_span_add_overlap`) — summing sizes double-counts
exactly the overlap.

Honest limits, proved concretely
(`fresh_signer_intersection_concrete`): on the empty
certificate at minimum 3 the size-3 committees at offsets
0 and 2 share exactly `[16]`, and 5 + 1 = 3 + 3. Exact
seat arithmetic only: ids are deterministic from the
certificate, so disjoint ids are separation of seats, not
people; signer authenticity/independence, signature
binding, anchor independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice, coverage
truth, sealed tasks, honest spend, faithful counts, a real
frontier baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no such trial has run, and no
lower-cost, margin, or superiority claim is made. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean` (3177
theorems, standard axioms only). Local build: 539 jobs,
passed.

## Fresh-Signer Union Gate (Phase 276)

Phase 275 gave the exact shared-seat count; a quorum
claim needs the opposite number — distinct seats.
Phase 276 defines `freshUnionCount` (sizes summed minus
the Phase 275 overlap) and proves it exact:
union + overlap = sum of sizes
(`freshUnionCount_add_overlap`), the union is trapped
between the larger committee and the sum
(`freshUnionCount_bounds`), it equals the sum iff the
Phase 274 disjointness condition holds
(`freshUnionCount_eq_sum_iff`), it equals the larger
committee iff one committee is empty or contained in
the other (`freshUnionCount_eq_max_iff`), and with the
gap between separated committees span = union + gap
always (`fresh_span_eq_union_add_gap`), gap zero iff
the committees touch or overlap
(`freshGapCount_eq_zero_iff`).

Honest limits, proved concretely
(`fresh_signer_union_concrete`): on the empty
certificate at minimum 3 the size-3 committees at
offsets 0 and 2 are `[14, 15, 16]` and `[16, 17, 18]`,
holding 5 distinct seats, not 6; separated size-2
committees at offsets 0 and 5 hold 4 distinct seats
across span 7 with gap 3. Exact seat arithmetic only:
ids are deterministic from the certificate, so distinct
ids are separation of seats, not people; signer
authenticity/independence, signature binding, anchor
independence/authenticity/completeness, timestamp/
identity authenticity, minimum choice, coverage truth,
sealed tasks, honest spend, faithful counts, a real
frontier baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no such trial has run,
and no lower-cost, margin, or superiority claim is
made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (3185 theorems, standard axioms
only). Local build: 541 jobs, passed.

## Fresh-Signer Triple-Union Gate (Phase 277)

Phase 276 counted distinct seats for two committees; a
three-committee quorum claim needs the same for three, and
naive pairwise subtraction double-subtracts the seats all
three share. Phase 277 defines `freshTripleOverlapCount`
(seats in all three) and `freshTripleUnionCount`
(inclusion-exclusion: sizes summed, pairwise overlaps
subtracted, triple overlap added back exactly once) and
proves it exact: distinct + pairwise overlaps = sum +
triple overlap (`freshTripleUnionCount_add_pairwise`), the
triple overlap never exceeds any pairwise overlap
(`freshTripleOverlapCount_le_pairwise`), the count is
trapped between the largest committee and the sum
(`freshTripleUnionCount_bounds`), it equals the sum iff
every pair is disjoint (`freshTripleUnionCount_eq_sum_iff`),
the third committee's exact marginal seats over the Phase
276 union, trapped between 0 and its own size
(`freshTripleUnionCount_marginal`), and permutation
symmetry (`freshTripleUnionCount_perm`).

Honest limits, proved concretely
(`fresh_signer_triple_union_concrete`): size-3 committees
at offsets 0, 2, 4 hold 7 distinct seats, not 9; nested
committees of sizes 5, 3, 1 at offsets 0, 1, 2 hold 5
distinct seats, not 9 — inner committees add nothing.
Exact seat arithmetic only: ids are deterministic from the
certificate, so distinct ids are separation of seats, not
people; signer authenticity/independence, signature
binding, anchor independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice, coverage
truth, sealed tasks, honest spend, faithful counts, a real
frontier baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no such trial has run, and no
lower-cost, margin, or superiority claim is made. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean` (3192
theorems, standard axioms only). Local build: 543 jobs,
passed.

## Fresh-Signer Helly Gate (Phase 278)

Phase 277 counted the seats all three committees share; a
quorum claim usually checks committees pairwise. For
arbitrary sets pairwise sharing gives no seat common to
all three, but for seat intervals it does. Phase 278
proves the quantitative Helly property: the triple overlap
equals the smallest pairwise overlap
(`freshTripleOverlapCount_eq_min_pairwise`), so every pair
sharing at least `t` seats is the same statement as all
three sharing at least `t`
(`freshTripleOverlapCount_ge_iff_pairwise`,
`freshTripleOverlapCount_pos_iff_pairwise`), a single seat
sits in all three committees iff every pair shares a seat
(`freshBlockFrom_common_iff_pairwise`), and the Phase 277
distinct count restates through pairwise numbers alone
(`freshTripleUnionCount_eq_min_pairwise`). No pairwise
audit can pass while the three-way quorum is empty.

Honest limits, proved concretely
(`fresh_signer_helly_concrete`): size-4 committees at
offsets 0, 2, 3 overlap pairwise by 2, 1, 3 with exactly
1 seat in all three — the smallest pairwise number, not
the largest; a chain at offsets 0, 3, 6 overlaps its
neighbours by 1 each but its ends by 0, with no common
seat, so neighbouring-pair checks alone are not enough.
Exact seat arithmetic only: ids are deterministic from the
certificate, so a common id is a shared seat, not a shared
person; signer authenticity/independence, signature
binding, anchor independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice, coverage
truth, sealed tasks, honest spend, faithful counts, a real
frontier baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no such trial has run, and no
lower-cost, margin, or superiority claim is made. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean` (3198
theorems, standard axioms only). Local build: 545 jobs,
passed.

## Fresh-Signer Quad Gate (Phase 279)

Phase 278 proved Helly for three committees; a
four-committee quorum claim checks six pairs. Phase 279
generalises: every pair sharing at least `t` seats is the
same statement as all four sharing at least `t`
(`freshQuadOverlapCount_ge_iff_pairwise`), the seats common
to all four equal the smallest of the six pairwise overlaps
(`freshQuadOverlapCount_eq_min_pairwise`), and a single seat
sits in all four iff every pair shares a seat
(`freshBlockFrom_common4_iff_pairwise`). Distinct seats
across four committees are counted by inclusion-exclusion
(`freshQuadUnionCount`, triple overlaps added back before
pairwise/quadruple subtraction so truncated subtraction
never bites), proved exact
(`freshQuadUnionCount_add_pairwise`), trapped between the
largest committee and the sum
(`freshQuadUnionCount_bounds`), reaching the sum iff every
pair is disjoint (`freshQuadUnionCount_eq_sum_iff`), and
rotation-invariant (`freshQuadUnionCount_rotate`). The union
proof counts the parts of the first three committees inside
the fourth — three intervals whose pairwise overlaps are the
triple overlaps with the fourth and whose triple overlap is
the quadruple overlap.

Honest limits, proved concretely
(`fresh_signer_quad_concrete`): size-4 committees at offsets
0, 1, 2, 3 hold 7 distinct seats with exactly 1 seat in all
four; a chain at offsets 0, 3, 6, 9 overlaps neighbours by 1
each but has no seat common to all four, so
neighbouring-pair checks alone are not enough; four
identical size-2 committees hold 2 distinct seats, not 6.
Exact seat arithmetic only: ids are deterministic from the
certificate, so a common id is a shared seat, not a shared
person; signer authenticity/independence, signature binding,
anchor independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice, coverage
truth, sealed tasks, honest spend, faithful counts, a real
frontier baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no such trial has run, and no
lower-cost, margin, or superiority claim is made. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean` (3207
theorems, standard axioms only). Local build: 547 jobs,
passed.

## Fresh-Signer List Helly Gate (Phase 280)

Phases 278-279 proved Helly for three and four
committees; Phase 280 generalises to an arbitrary
nonempty list of committees `(offset, size)`. The seats
common to every committee are the interval from the
latest start (`freshListStart`) to the earliest end
(`freshListEnd`), counted by `freshListOverlapCount`,
and every pair sharing at least `t` seats is exactly
the same statement as all committees together sharing
at least `t` seats
(`freshListOverlapCount_ge_iff_pairwise`) — the pair
formed by the latest-start and earliest-end committees
already decides the threshold. Pairwise sharing holds
iff one seat sits in every committee
(`freshBlockFrom_commonList_iff_pairwise`), and the
common count never exceeds any single committee
(`freshListOverlapCount_le_of_mem`).

Honest limits, proved concretely
(`fresh_signer_list_helly_concrete`): five size-5
committees at offsets 0-4 share exactly 1 seat; five
size-4 committees at the same offsets share 0 although
neighbours overlap by 3, so neighbouring-pair checks
alone are not enough; and the empty list has overlap 0
with a vacuous pairwise condition, so the nonempty
hypothesis cannot be dropped. Exact seat arithmetic
only: ids are deterministic from the certificate, so a
common id is a shared seat, not a shared person; signer
authenticity/independence, signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice,
coverage truth, sealed tasks, honest spend, faithful
counts, a real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1 proposer
is still synthetic, not a frontier LLM, no such trial
has run, and no lower-cost, margin, or superiority
claim is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (3212 theorems, standard
axioms only). Local build: 549 jobs, passed.

## Fresh-Signer List Witness Gate (Phase 281)

Phase 280 counted the seats common to a whole list of
committees; Phase 281 names them and shows the count
only shrinks as committees are added. If `t` seats are
common to the whole list, the explicit block of `t`
consecutive seats from `base + freshListStart xs` lies
inside every committee (`freshList_common_block`), and
for a nonempty list a seat is in every committee iff it
lies in the explicit common interval from the latest
start to the earliest end (`freshList_mem_all_iff`).
Adding one committee to a nonempty list never increases
the common count (`freshListOverlapCount_cons_le`), and
neither does enlarging the list to any superset
(`freshListOverlapCount_le_of_subset`) — a quorum for a
larger committee set is automatically a quorum for any
subcollection, and a failure for a subcollection is a
failure for every larger set containing it.

Honest limits, proved concretely
(`fresh_signer_list_witness_concrete`): size-5
committees at offsets 0, 1, 2 share exactly 3 seats and
the explicit common block at base 0 is seats 2, 3, 4;
adding a committee at offset 10 drops the common count
to 0; and adding to the empty list increases the count
from 0 to 5, so the nonempty hypotheses cannot be
dropped. Exact seat arithmetic only: ids are
deterministic from the certificate, so a common id is a
shared seat, not a shared person; signer
authenticity/independence, signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice,
coverage truth, sealed tasks, honest spend, faithful
counts, a real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1 proposer
is still synthetic, not a frontier LLM, no such trial
has run, and no lower-cost, margin, or superiority
claim is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (3217 theorems, standard
axioms only). Local build: 551 jobs, passed.

## Fresh-Signer List Span Gate (Phase 282)

Phases 280-281 characterised the seats common to every
committee in a list; Phase 282 proves the dual bound.
The span from the earliest start
(`freshListFirstStart`) to the latest end
(`freshListLastEnd`), counted by `freshListSpanCount`,
contains every seat of every committee
(`freshList_mem_span`), so no committee reaches outside
the audited span, and the span is at least as large as
any single committee (`freshListSpanCount_ge_of_mem`).
Adding a committee never shrinks the span
(`freshListSpanCount_cons_ge`), neither does enlarging
the list to a superset
(`freshListSpanCount_le_of_subset`), and the common-seat
count never exceeds the span
(`freshListOverlapCount_le_span`).

Honest limits, proved concretely
(`fresh_signer_list_span_concrete`): offsets 0, 1, 2 of
size 5 have span 7 and common count 3; offsets 0 and 10
of size 5 have span 15 although only 10 seats are
covered and 0 are common, so the span counts the gap
between disjoint committees and alone proves neither
coverage nor overlap. Exact seat arithmetic only: ids
are deterministic from the certificate, so a common id
is a shared seat, not a shared person; signer
authenticity/independence, signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice,
coverage truth, sealed tasks, honest spend, faithful
counts, a real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1 proposer
is still synthetic, not a frontier LLM, no such trial
has run, and no lower-cost, margin, or superiority
claim is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (3227 theorems, standard
axioms only). Local build: 553 jobs, passed.

## Fresh-Signer List Order Gate (Phase 283)

Phases 280-282 characterised the common seats and the
span of a list of committees; Phase 283 proves a roster
audit does not depend on listing order or duplicate
listings. If two nonempty lists contain the same
committees (`∀ c, c ∈ xs ↔ c ∈ ys`), latest start,
earliest end, earliest start and latest end all agree, so
the common-seat count and span count agree
(`freshListOverlapCount_eq_of_mem_iff`,
`freshListSpanCount_eq_of_mem_iff`). Listing a committee
twice changes neither count (`freshListOverlapCount_dup`,
`freshListSpanCount_dup`), and swapping two roster blocks
changes neither (`freshListOverlapCount_append_comm`,
`freshListSpanCount_append_comm`).

Honest limits, proved concretely
(`fresh_signer_list_order_concrete`): reordering offsets
0, 1, 2 of size 5 keeps overlap 3 and span 7, but equal
counts do not mean equal rosters — offsets 0 and 10 of
size 5 and offsets 0, 5, 10 of size 5 both have overlap 0
and span 15 although only the second covers the middle
seats, so these counts alone never prove coverage or
roster equality. Exact seat arithmetic only: ids are
deterministic from the certificate, so a common id is a
shared seat, not a shared person; signer
authenticity/independence, signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice, coverage
truth, sealed tasks, honest spend, faithful counts, a real
frontier baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no such trial has run, and no
lower-cost, margin, or superiority claim is made. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean` (3238
theorems, standard axioms only). Local build: 555 jobs,
passed.

## Fresh-Signer List Gap Gate (Phase 284)

Phases 280-283 gave the common-seat count, the containing
span, and order/duplicate invariance of both. Phase 284
names their difference, the disagreement gap
(`freshListGapCount = span - overlap`): overlap plus gap
is exactly the span (`freshListOverlap_add_gap`). Adding a
committee can only shrink the overlap and only grow the
span, so the gap never shrinks when a committee is added
(`freshListGapCount_cons_ge`) nor when the list is
enlarged to a superset (`freshListGapCount_le_of_subset`)
— more committees can never make the roster look more
unanimous than it is. The gap inherits order/duplicate
invariance (`freshListGapCount_eq_of_mem_iff`,
`freshListGapCount_dup`), every committee's size is
sandwiched between overlap and span
(`freshList_size_sandwich`), and a single committee has
zero gap (`freshListGapCount_singleton`).

Honest limits, proved concretely
(`fresh_signer_list_gap_concrete`): offsets 0, 1, 2 of
size 5 have gap 4 (span 7, overlap 3); offsets 0 and 10
of size 5 have gap 15 with overlap 0; zero gap does not
mean one committee — the same committee listed twice also
has gap 0 — and equal gaps do not mean equal rosters.
Exact seat arithmetic only: ids are deterministic from the
certificate, so a common id is a shared seat, not a shared
person; signer authenticity/independence, signature
binding, anchor independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice, coverage
truth, sealed tasks, honest spend, faithful counts, a real
frontier baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no such trial has run, and no
lower-cost, margin, or superiority claim is made. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean` (3246
theorems, standard axioms only). Local build: 557 jobs,
passed.

## Fresh-Signer List Unanimity Gate (Phase 285)

Phase 284 defined the disagreement gap (span minus
common-seat count); Phase 285 characterises its zero
exactly. For a nonempty list, gap zero iff every
committee in the list is identical
(`freshListGapCount_eq_zero_iff_all_eq`): each size is
sandwiched between overlap and span, which coincide, so
each offset is pinned to the earliest start. Dually, the
gap is strictly positive iff two listed committees differ
(`freshListGapCount_pos_iff_exists_ne`) — disagreement can
never hide behind a zero gap. Appending committees on
either side never shrinks the gap
(`freshListGapCount_le_append_left`,
`freshListGapCount_le_append_right`).

Honest limits, proved concretely
(`fresh_signer_list_unanimity_concrete`): the same
committee listed twice has gap 0, so zero gap certifies
identical committees, not a single listing; distinct
zero-size committees at offsets 0 and 1 already have
gap 1; the empty list has gap 0 vacuously, so the
nonempty hypothesis cannot be dropped. Exact seat
arithmetic only: ids are deterministic from the
certificate, so a common id is a shared seat, not a shared
person; signer authenticity/independence, signature
binding, anchor independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice, coverage
truth, sealed tasks, honest spend, faithful counts, a real
frontier baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no such trial has run, and no
lower-cost, margin, or superiority claim is made. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean` (3253
theorems, standard axioms only). Local build: 559 jobs,
passed.

## Fresh-Signer List Gap Decomposition Gate (Phase 286)

Phases 284-285 defined the disagreement gap (span minus
common-seat count) and characterised its zero. Phase 286
splits the gap into where the disagreement sits: left
shift from earliest start to latest start
(`freshListLeftGapCount`), right extension from earliest
end to latest end (`freshListRightGapCount`), and
separation, how far the latest start overshoots the
earliest end (`freshListSeparationCount`). The exact
identity `left + right = gap + separation`
(`freshListLeft_add_right`) holds for every list: overlap
or touching makes separation zero and the gap exactly
left plus right, while separated committees double-count
the separation. Each side alone never exceeds the gap
(`freshListLeftGapCount_le_gap`,
`freshListRightGapCount_le_gap`), the clean decomposition
holds iff separation is zero
(`freshListGapCount_eq_left_add_right_iff`), positive
separation means no common seat, and positive overlap
forces the clean decomposition
(`freshListGapCount_eq_left_add_right_of_overlap_pos`).

Honest limits, proved concretely
(`fresh_signer_list_gap_decomposition_concrete`): offsets
0, 1, 2 of size 5 split gap 4 as left 2 + right 2;
disjoint offsets 0 and 10 of size 5 have left 10 and
right 10 but gap only 15, the missing 5 being the
separation, so left plus right is not the gap in general;
touching offsets 0 and 5 of size 5 have separation 0 and
gap = left + right = 10 although their common-seat count
is 0, so the clean decomposition does not certify
overlap. Exact seat arithmetic only: ids are deterministic
from the certificate, so a common id is a shared seat, not
a shared person; signer authenticity/independence,
signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice, coverage
truth, sealed tasks, honest spend, faithful counts, a real
frontier baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no such trial has run, and no
lower-cost, margin, or superiority claim is made. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean` (3264
theorems, standard axioms only). Local build: 561 jobs,
passed.

## Fresh-Signer List Gap Monotonicity Gate (Phase 287)

Phase 286 split the disagreement gap into left shift,
right extension, and separation; Phase 287 proves each
component is monotone. Enlarging the committee list to a
superset can only grow the left shift
(`freshListLeftGapCount_le_of_subset`), the right
extension (`freshListRightGapCount_le_of_subset`), and
the separation (`freshListSeparationCount_le_of_subset`)
— adding committees can never hide disagreement on
either side, nor make separated committees look
touching. The underlying extremal bounds are proved
together (`freshList_extrema_le_of_subset`). Each
component inherits order/duplicate invariance
(`freshListLeftGapCount_eq_of_mem_iff` and siblings,
`freshList_gap_components_dup`), and a single committee
has all three components zero
(`freshList_gap_components_singleton`).

Honest limits, proved concretely
(`fresh_signer_list_gap_monotonicity_concrete`):
monotonicity is not strict — adding the interior
offset-1 committee to offsets 0 and 2 of size 5 leaves
left 2, right 2, separation 0 unchanged, so equal
components do not mean equal rosters; adding offset 10
grows left and right to 10 and separation to 5. Exact
seat arithmetic only: ids are deterministic from the
certificate, so a common id is a shared seat, not a
shared person; signer authenticity/independence,
signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice, coverage
truth, sealed tasks, honest spend, faithful counts, a
real frontier baseline, sealing, and the independent
oracle remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no such trial has run, and
no lower-cost, margin, or superiority claim is made. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean` (3274
theorems, standard axioms only). Local build: 563 jobs,
passed.

## Fresh-Signer List Gap Append Gate (Phase 288)

Phase 287 proved each gap component is monotone under
enlargement; Phase 288 gives the exact law for merging
two rosters. The extrema of an append are the max/min of
the two sides' extrema (`freshListStart_append`,
`freshListFirstStart_append`, `freshListEnd_append`,
`freshListLastEnd_append`), so the merged left shift,
right extension, and separation are determined exactly
by the two sides' extrema
(`freshListLeftGapCount_append`,
`freshListRightGapCount_append`,
`freshListSeparationCount_append`). Merging is
commutative for all three components
(`freshListLeftGapCount_append_comm` and siblings), and
each side's components never exceed the merged ones
(`freshList_gap_components_le_append_left`,
`freshList_gap_components_le_append_right`).

Honest limits, proved concretely
(`fresh_signer_list_gap_append_concrete`): merging the
unanimous singletons at offsets 0 and 10 of size 5, each
with all components zero, creates left 10, right 10,
separation 5 — the merged component is neither the max
nor the sum of the sides' components, so per-roster
component reports alone cannot certify merged
disagreement; the extrema are needed. Merging an
interior committee into offsets 0 and 2 changes nothing.
Exact seat arithmetic only: ids are deterministic from
the certificate, so a common id is a shared seat, not a
shared person; signer authenticity/independence,
signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice, coverage
truth, sealed tasks, honest spend, faithful counts, a
real frontier baseline, sealing, and the independent
oracle remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no such trial has run, and
no lower-cost, margin, or superiority claim is made. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean` (3287
theorems, standard axioms only). Local build: 565 jobs,
passed.

## Fresh-Signer List Total-Gap Append Gate (Phase 289)

Phase 288 gave exact merge laws for the three gap
components; Phase 289 does the same for the total
disagreement gap. The merged overlap is exactly
`min (end xs) (end ys) - max (start xs) (start ys)`
(`freshListOverlapCount_append`), the merged span is
exactly `max (lastEnd xs) (lastEnd ys)
- min (firstStart xs) (firstStart ys)`
(`freshListSpanCount_append`), and the merged gap is
determined exactly by the two sides' extrema
(`freshListGapCount_append`). Merging commutes for the
total gap (`freshListGapCount_append_comm`); each side's
gap and span never exceed the merged ones and the merged
overlap never exceeds either side's
(`freshList_gap_span_overlap_append_bounds`), so a merged
zero gap forces zero gap on both sides
(`freshListGapCount_append_eq_zero`), and merging a
roster with itself changes nothing
(`freshList_gap_append_self`).

Honest limits, proved concretely
(`fresh_signer_list_total_gap_append_concrete`): the
converse fails — merging the zero-gap singletons at
offsets 0 and 10 of size 5 creates gap 15 (overlap 0,
span 15), so per-roster zero-gap reports cannot certify
a unanimous merge; the extrema are needed. Merging an
interior committee into offsets 0 and 2 leaves gap 4,
as does merging that roster with itself. Exact seat
arithmetic only: ids are deterministic from the
certificate, so a common id is a shared seat, not a
shared person; signer authenticity/independence,
signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice,
coverage truth, sealed tasks, honest spend, faithful
counts, a real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1 proposer
is still synthetic, not a frontier LLM, no such trial
has run, and no lower-cost, margin, or superiority
claim is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (3295 theorems, standard axioms
only). Local build: 567 jobs, passed.

## Fresh-Signer List Triple-Merge Gate (Phase 290)

Phase 289 gave exact two-roster merge laws; Phase 290
extends them to three rosters. The triple extrema are
exactly the max/min of the three sides' extrema
(`freshList_extrema_append_append`), so the triple gap
is determined exactly by the three sides' extrema
(`freshListGapCount_append_append`). Grouping never
matters for overlap, span, or gap
(`freshList_gap_append_assoc`), swapping the last two
rosters never changes the gap
(`freshListGapCount_append_swap_last`), each side's gap
never exceeds the triple gap
(`freshList_gap_le_append_append`), and a zero triple
gap forces zero gap on every side
(`freshListGapCount_append_append_eq_zero`) — exactly,
it holds iff every committee in all three rosters is
identical (`freshListGapCount_append_append_eq_zero_iff`),
so per-roster unanimity without cross-roster agreement
is not enough.

Honest limits, proved concretely
(`fresh_signer_list_triple_merge_concrete`): three
zero-gap singletons at offsets 0, 1, 2 of size 5 merge
to gap 4, and offsets 0, 10, 20 merge to gap 25, so
per-roster zero-gap reports cannot certify a unanimous
triple merge; three copies of one committee merge to
gap 0. Exact seat arithmetic only: ids are deterministic
from the certificate, so a common id is a shared seat,
not a shared person; signer authenticity/independence,
signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice,
coverage truth, sealed tasks, honest spend, faithful
counts, a real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1 proposer
is still synthetic, not a frontier LLM, no such trial
has run, and no lower-cost, margin, or superiority
claim is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (3303 theorems, standard axioms
only). Local build: 569 jobs, passed.

## Fresh-Signer List Flatten Gate (Phase 291)

Phase 291 lifts the two- and three-roster merge laws to
any number of rosters merged at once (flatten of a list
of rosters). Membership in the flatten is exactly
membership in some roster (`freshList_mem_flatten`), so
the merged gap depends only on which committees appear
somewhere — never on grouping
(`freshListGapCount_flatten_eq_of_mem_iff`), roster order
(`freshListGapCount_flatten_perm`), or duplicate rosters
(`freshListGapCount_flatten_dup_roster`); batching two
roster lists flattens to the append of the flattens
(`freshList_flatten_append`). Every roster's gap never
exceeds the merged gap
(`freshListGapCount_le_flatten_of_mem`), a zero merged
gap forces zero gap on every roster
(`freshListGapCount_flatten_eq_zero`), and it holds iff
every committee in every roster is identical
(`freshListGapCount_flatten_eq_zero_iff`).

Honest limits, proved concretely
(`fresh_signer_list_flatten_concrete`): three zero-gap
singleton rosters at offsets 0, 1, 2 (size 5) flatten to
gap 4 in any roster order, offsets 0 and 10 flatten to
gap 15, and duplicating a roster changes nothing, so
per-roster zero-gap reports cannot certify a unanimous
merge at any scale. Exact seat arithmetic only: ids are
deterministic from the certificate, so a common id is a
shared seat, not a shared person; signer
authenticity/independence, signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice,
coverage truth, sealed tasks, honest spend, faithful
counts, a real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1 proposer
is still synthetic, not a frontier LLM, no such trial
has run, and no lower-cost, margin, or superiority claim
is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (3312 theorems, standard axioms
only). Local build: 571 jobs, passed.

## Fresh-Signer List Flatten Monotonicity Gate (Phase 292)

Phase 291 merged any number of rosters at once; Phase 292
proves the merged gap is monotone in the batch. Refining
a batch committee-wise
(`freshListGapCount_flatten_le_of_refines`), taking a
sub-batch (`freshListGapCount_flatten_le_of_subset`,
`freshListGapCount_flatten_le_of_sublist`), consing one
more roster on (`freshListGapCount_flatten_cons_ge`), or
appending a whole second batch on either side
(`freshListGapCount_flatten_append_ge`,
`freshListGapCount_flatten_append_ge_right`) can never
shrink the merged gap, so a zero gap for a combined batch
forces zero gap on each part
(`freshListGapCount_flatten_append_eq_zero`). The one
addition that provably changes nothing is a roster whose
committees are already present
(`freshListGapCount_flatten_cons_eq_of_present`).

Honest limits, proved concretely
(`fresh_signer_list_flatten_monotonicity_concrete`):
adding an offset-10 roster to an offset-0 roster grows
the gap from 0 to 15, adding an already-present roster
keeps it at 4, and a sub-batch chain runs 0 ≤ 4 ≤ 15, so
monotonicity is not equality in general and per-batch
zero-gap reports still cannot certify a unanimous merge.
Exact seat arithmetic only: ids are deterministic from
the certificate, so a common id is a shared seat, not a
shared person; signer authenticity/independence,
signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice,
coverage truth, sealed tasks, honest spend, faithful
counts, a real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1 proposer
is still synthetic, not a frontier LLM, no such trial
has run, and no lower-cost, margin, or superiority claim
is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (3321 theorems, standard axioms
only). Local build: 573 jobs, passed.

## Fresh-Signer List Flatten Sandwich Gate (Phase 293)

Phase 293 gives the two-sided sandwich for a whole batch
of rosters. Merging can only shrink the common-seat
overlap (`freshListOverlapCount_flatten_le_of_mem`), only
grow the span (`freshListSpanCount_flatten_ge_of_mem`),
and only grow the gap — all three at once
(`freshList_flatten_sandwich_of_mem`). Every committee in
every roster has its size sandwiched between the merged
overlap and the merged span
(`freshList_size_sandwich_flatten`), and merged overlap
plus merged gap is exactly the merged span
(`freshListOverlap_add_gap_flatten`). Each of the four
extrema determining the merged counts is attained by an
actual committee in an actual roster
(`exists_freshList_flatten_extrema`), and a zero merged
overlap is witnessed by two committees in the batch whose
intervals already fail to overlap
(`freshListOverlapCount_flatten_eq_zero_witness`).

Honest limits, proved concretely
(`fresh_signer_list_flatten_sandwich_concrete`): rosters
at offsets 0, 1, 2 (size 5) merge to overlap 3, span 7,
gap 4; adding an offset-10 roster drops overlap to 0 and
grows span/gap to 15, so the sandwich bounds are not
equalities in general and per-roster reports still cannot
certify a unanimous merge. Exact seat arithmetic only: ids
are deterministic from the certificate, so a common id is
a shared seat, not a shared person; signer
authenticity/independence, signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice, coverage
truth, sealed tasks, honest spend, faithful counts, a
real frontier baseline, sealing, and the independent
oracle remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no such trial has run, and
no lower-cost, margin, or superiority claim is made. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean` (3329
theorems, standard axioms only). Local build: 575 jobs,
passed.

## Fresh-Signer List Flatten Decomposition Gate (Phase 294)

Phase 294 lifts the Phase 286 gap decomposition to a
whole batch of rosters. The merged identity
`merged left + merged right = merged gap + merged
separation` holds for every batch
(`freshListLeft_add_right_flatten`), the clean form
`merged gap = merged left + merged right` holds iff
the merged separation is zero
(`freshListGapCount_flatten_eq_left_add_right_iff`),
and positive merged overlap forces that clean form
(`freshListGapCount_flatten_eq_left_add_right_of_overlap_pos`).
Merging never hides a roster's components: each
roster's left shift, right extension, and separation
sit below the merged ones
(`freshList_components_le_flatten_of_mem`), so zero
merged separation forces zero separation on every
roster (`freshListSeparationCount_flatten_eq_zero`),
and positive merged separation means no common seat
in the whole batch, witnessed by two committees,
possibly in different rosters, that do not even touch
(`freshListSeparationCount_flatten_pos_witness`).

Honest limits, proved concretely
(`fresh_signer_list_flatten_decomposition_concrete`):
rosters at offsets 0, 1, 2 (size 5) merge to left 2,
right 2, gap 4, separation 0; adding an offset-10
roster grows left and right to 10 each but gap only
to 15, the missing 5 being separation, so merged
left plus right overcounts the merged gap in general
and per-roster clean decompositions still cannot
certify a touching merge. Exact seat arithmetic only:
ids are deterministic from the certificate, so a
common id is a shared seat, not a shared person;
signer authenticity/independence, signature binding,
anchor independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice,
coverage truth, sealed tasks, honest spend, faithful
counts, a real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1
proposer is still synthetic, not a frontier LLM, no
such trial has run, and no lower-cost, margin, or
superiority claim is made. Zero `sorry`; axiom audit
in `checks/AxiomAudit.lean` (3336 theorems, standard
axioms only). Local build: 577 jobs, passed.

## Fresh-Signer List Flatten Invariance Gate (Phase 295)

Phase 295 proves the full invariance package for a batch
of rosters: all six merged counts — overlap, span, gap,
left shift, right extension, separation — depend only on
which committees appear somewhere in the batch
(`freshList_counts_flatten_eq_of_mem_iff`). Reordering
rosters (`freshList_counts_flatten_perm`), listing a
roster twice (`freshList_counts_flatten_dup_roster`),
splitting one roster into two or merging two into one
(`freshList_counts_flatten_split_roster`), and swapping
two sub-batches (`freshList_counts_flatten_append_comm`)
change none of the six counts, so no regrouping trick can
improve a batch report; only changing the actual set of
committees can.

Honest limits, proved concretely
(`fresh_signer_list_flatten_invariance_concrete`):
rosters over offsets 0, 1, 2 (size 5), regrouped,
reordered, or duplicated, all give overlap 3, span 7,
gap 4, left 2, right 2, separation 0, while adding a
genuinely new offset-10 committee moves gap to 15 and
separation to 5. Exact seat arithmetic only: ids are
deterministic from the certificate, so a common id is a
shared seat, not a shared person; signer
authenticity/independence, signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice,
coverage truth, sealed tasks, honest spend, faithful
counts, a real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1 proposer
is still synthetic, not a frontier LLM, no such trial
has run, and no lower-cost, margin, or superiority claim
is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (3342 theorems, standard axioms
only). Local build: 579 jobs, passed.

## Fresh-Signer List Flatten Subset Gate (Phase 296)

Phase 296 proves the direction package complementing
Phase 295's invariance: enlarging a batch committee-wise
moves all six merged counts the honest way and never the
flattering way (`freshList_counts_flatten_le_of_refines`)
— overlap never rises, while span, gap, left shift, right
extension, and separation never fall. A sub-batch
(`freshList_counts_flatten_le_of_subset`), consing one
more roster (`freshList_counts_flatten_cons`), and
appending a whole second batch
(`freshList_counts_flatten_append`) inherit the same
directions, so dropping rosters is the only way to
flatter a report, and regrouping what remains cannot
(Phase 295). Zero separation or zero gap for the enlarged
batch forces the same zero on the smaller batch
(`freshList_zero_flatten_of_refines`): touching and
unanimity cannot be manufactured by adding committees.

Honest limits, proved concretely
(`fresh_signer_list_flatten_subset_concrete`): offsets
0, 1 (size 5) give overlap 4, span 6, gap 2, left 1,
right 1, separation 0; adding an offset-10 committee
drops overlap to 0 and raises span and gap to 15, left
and right to 10 each, separation to 5. Exact seat
arithmetic only: ids are deterministic from the
certificate, so a common id is a shared seat, not a
shared person; signer authenticity/independence,
signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice,
coverage truth, sealed tasks, honest spend, faithful
counts, a real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1 proposer
is still synthetic, not a frontier LLM, no such trial
has run, and no lower-cost, margin, or superiority claim
is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (3348 theorems, standard axioms
only). Local build: 581 jobs, passed.

## Fresh-Signer List Flatten Squeeze Gate (Phase 297)

Phase 297 proves the equality side complementing Phases
295-296: mutual committee-wise refinement forces all six
merged counts equal
(`freshList_counts_flatten_eq_of_mutual`), a middle batch
sandwiched committee-wise between two batches whose six
counts already agree is squeezed to exactly those counts
(`freshList_counts_flatten_squeeze`), and appending or
consing only committees already present changes none of
the six counts
(`freshList_counts_flatten_append_eq_of_present`,
`freshList_counts_flatten_cons_eq_of_present`). No
intermediate report can hide between two equal endpoints.

Honest limits, proved concretely
(`fresh_signer_list_flatten_squeeze_concrete`): equality
of all six counts does not imply no new committee was
added — offsets 0, 2 (size 5) and offsets 0, 1, 2 both
give overlap 3, span 7, gap 4, left 2, right 2,
separation 0, although offset 1 is genuinely new, so a
committee strictly inside the existing envelope is
invisible to these counts and the squeeze certifies the
counts, never the roster contents. Exact seat arithmetic
only: ids are deterministic from the certificate, so a
common id is a shared seat, not a shared person; signer
authenticity/independence, signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice,
coverage truth, sealed tasks, honest spend, faithful
counts, a real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1 proposer
is still synthetic, not a frontier LLM, no such trial
has run, and no lower-cost, margin, or superiority claim
is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (3353 theorems, standard axioms
only). Local build: 583 jobs, passed.

## Fresh-Signer List Flatten Normalisation Gate (Phase 298)

Phase 298 proves the normalisation laws for the six
merged counts: appending the whole batch to itself
(`freshList_counts_flatten_append_self_eq`), consing an
empty roster (`freshList_counts_flatten_cons_nil_eq`),
reversing the batch order
(`freshList_counts_flatten_reverse_eq`), and reversing
every roster internally
(`freshList_counts_flatten_map_reverse_eq`) all leave
overlap, span, gap, left, right, and separation exactly
unchanged. Duplicate submissions, empty reports, and
order shuffles cannot inflate or deflate a merged
report.

Honest limits, proved concretely
(`fresh_signer_list_flatten_normalisation_concrete`):
the same invariance means the counts cannot certify how
many reports were submitted — offsets 0, 2 (size 5) as
two rosters and the same batch doubled with an empty
roster added (five rosters) both give overlap 3, span
7, gap 4, left 2, right 2, separation 0, so report
multiplicity and empty submissions are invisible to
these counts and must be audited separately. Exact seat
arithmetic only: ids are deterministic from the
certificate, so a common id is a shared seat, not a
shared person; signer authenticity/independence,
signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice,
coverage truth, sealed tasks, honest spend, faithful
counts, a real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1 proposer
is still synthetic, not a frontier LLM, no such trial
has run, and no lower-cost, margin, or superiority claim
is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (3358 theorems, standard axioms
only). Local build: 585 jobs, passed.

## Fresh-Signer List Flatten Translation Gate (Phase 299)

Phase 299 proves translation invariance: shifting every
committee's offset by the same amount moves all four
endpoints (earliest/latest start, earliest/latest end)
by exactly that amount, so all six merged counts —
overlap, span, gap, left, right, separation — are
exactly unchanged, for one roster
(`freshList_counts_map_shift`) and for a whole flattened
batch (`freshList_counts_flatten_map_shift`). The counts
measure only relative disagreement; no choice of origin
or epoch can inflate or deflate a merged report.

Honest limits, proved concretely
(`fresh_signer_list_flatten_translation_concrete`):
offsets 0, 2 (size 5) and offsets 100, 102 (size 5) both
give overlap 3, span 7, gap 4, left 2, right 2,
separation 0, although their earliest starts are 0 and
100, so the counts cannot certify absolute position or
epoch and that must be audited separately. Exact seat
arithmetic only: ids are deterministic from the
certificate, so a common id is a shared seat, not a
shared person; signer authenticity/independence,
signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice,
coverage truth, sealed tasks, honest spend, faithful
counts, a real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1 proposer
is still synthetic, not a frontier LLM, no such trial
has run, and no lower-cost, margin, or superiority claim
is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (3365 theorems, standard axioms
only). Local build: 587 jobs, passed.

## Fresh-Signer List Flatten Dilation Gate (Phase 300)

Phase 300 proves the dilation law: scaling every
committee's offset and size by the same factor `m`
(a change of seat unit) scales all four endpoints by
exactly `m`, so each of the six merged counts —
overlap, span, gap, left, right, separation — is scaled
by exactly `m`, for one roster
(`freshList_counts_map_scale`) and for a whole flattened
batch (`freshList_counts_flatten_map_scale`). A positive
unit change cannot create or destroy a verdict: scaled
overlap is zero iff the original overlap is zero, and
likewise for separation
(`freshListOverlapCount_map_scale_eq_zero_iff`,
`freshListSeparationCount_map_scale_eq_zero_iff`).

Honest limits, proved concretely
(`fresh_signer_list_flatten_dilation_concrete`): the
counts themselves are not unit-invariant — offsets 0, 2
(size 5) give overlap 3, span 7, gap 4, left 2, right 2,
separation 0, while the same batch scaled by 3 gives
exactly triple, 9, 21, 12, 6, 6, 0, so raw counts from
different units are never comparable without dividing
out the unit; and scaling by 0 collapses overlap and
span to 0, destroying all information, so a zero unit
certifies nothing. Exact seat arithmetic only: ids are
deterministic from the certificate, so a common id is a
shared seat, not a shared person; signer
authenticity/independence, signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice,
coverage truth, sealed tasks, honest spend, faithful
counts, a real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1 proposer
is still synthetic, not a frontier LLM, no such trial
has run, and no lower-cost, margin, or superiority claim
is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (3374 theorems, standard axioms
only). Local build: 589 jobs, passed.

## Fresh-Signer List Flatten Affine Gate (Phase 301)

Phase 301 composes Phase 299's translation invariance
with Phase 300's dilation law: the affine
reparameterisation `freshAffine m k` (offset
`o ↦ m*o + k`, size `n ↦ m*n` — a change of seat unit
together with a change of origin) moves all four
endpoints to `m * endpoint + k`, so each of the six
merged counts — overlap, span, gap, left, right,
separation — is scaled by exactly `m` and the shift `k`
is invisible to them, for one roster
(`freshList_counts_map_affine`) and for a whole
flattened batch (`freshList_counts_flatten_map_affine`).
For `m > 0` an affine change cannot create or destroy
an overlap or separation verdict
(`freshListOverlapCount_map_affine_eq_zero_iff`,
`freshListSeparationCount_map_affine_eq_zero_iff`).

Honest limits, proved concretely
(`fresh_signer_list_flatten_affine_concrete`): offsets
0, 2 (size 5) under `m = 3, k = 100` give exactly triple
the original counts (9, 21, 12, 6, 6, 0) although the
batch now sits at offset 100; composition order matters
— scaling after shifting lands at 300 with the same
overlap 9, so absolute position is still not certified
and must be audited separately; and `m = 0` collapses
the batch to a single point at `k`, overlap and span 0,
destroying all information. Exact seat arithmetic only:
ids are deterministic from the certificate, so a common
id is a shared seat, not a shared person; signer
authenticity/independence, signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice,
coverage truth, sealed tasks, honest spend, faithful
counts, a real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1 proposer
is still synthetic, not a frontier LLM, no such trial
has run, and no lower-cost, margin, or superiority claim
is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (3385 theorems, standard axioms
only). Local build: 591 jobs, passed.

## Fresh-Signer List Flatten Affine Composition Gate (Phase 302)

Phase 302 proves affine changes compose into a single
affine change: `freshAffine m₂ k₂ ∘ freshAffine m₁ k₁`
equals `freshAffine (m₂*m₁) (m₂*k₁ + k₂)`
(`freshAffine_comp`, `map_map_freshAffine`), so a chain
of unit/origin changes is itself one unit/origin change.
Endpoints move by the composed parameters
(`freshListStart_map_affine_comp` and siblings), each of
the six merged counts — overlap, span, gap, left, right,
separation — is scaled by exactly the product `m₂*m₁`
with both shifts invisible, for one roster
(`freshList_counts_map_affine_comp`) and for a whole
flattened batch
(`freshList_counts_flatten_map_affine_comp`). The
identity change `freshAffine 1 0` changes nothing
(`freshAffine_one_zero`, `map_freshAffine_one_zero`), and
with both factors positive a composed change cannot
create or destroy an overlap or separation verdict
(`freshListOverlapCount_map_affine_comp_eq_zero_iff`,
`freshListSeparationCount_map_affine_comp_eq_zero_iff`).

Honest limits, proved concretely
(`fresh_signer_list_flatten_affine_composition_concrete`):
composition order matters for absolute position —
`(m=3, k=100)` after `(m=2, k=10)` lands at offset 130
while the reverse order lands at 210, although both
scale overlap by the same product 6 (overlap 18 either
way), so counts certify the total unit factor but never
the order or the absolute position; and one zero factor
anywhere in the chain collapses overlap and span to 0
even if the other factor is positive, destroying all
information. Exact seat arithmetic only: ids are
deterministic from the certificate, so a common id is a
shared seat, not a shared person; signer
authenticity/independence, signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice,
coverage truth, sealed tasks, honest spend, faithful
counts, a real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1 proposer
is still synthetic, not a frontier LLM, no such trial
has run, and no lower-cost, margin, or superiority claim
is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (3398 theorems, standard axioms
only). Local build: 593 jobs, passed.

## Fresh-Signer List Flatten Affine Monoid Gate (Phase 303)

Phase 303 proves affine composition is a monoid action:
grouping a chain of three affine changes either way gives
the same change (`freshAffine_comp_assoc`), the identity
change `freshAffine 1 0` is a left and right identity
(`freshAffine_id_comp`, `freshAffine_comp_id`), a triple
chain scales each of the six merged counts by exactly the
product `m₃*m₂*m₁` with all three shifts invisible, for one
roster (`freshList_counts_map_affine_triple`) and for a
whole flattened batch
(`freshList_counts_flatten_map_affine_triple`), one zero
factor anywhere in the chain annihilates overlap and span
(`freshList_counts_map_affine_triple_zero`), and with all
three factors positive the chain cannot create or destroy
an overlap verdict
(`freshListOverlapCount_map_affine_triple_eq_zero_iff`).

Honest limits, proved concretely
(`fresh_signer_list_flatten_affine_monoid_concrete`):
both groupings of (2,10) then (3,100) then (5,7) land at
first start 657 with overlap 90, and a zero middle factor
collapses overlap and span to 0. A zero factor is not
injective — distinct committees collapse to the same image
(`freshAffine_zero_not_injective`) — and even a positive
factor need not be invertible over the naturals: doubling
never reaches offset 1 (`freshAffine_two_zero_ne_one`), so
no affine inverse recovers the original seats. Exact seat
arithmetic only: ids are deterministic from the
certificate, so a common id is a shared seat, not a shared
person; signer authenticity/independence, signature
binding, anchor independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice, coverage
truth, sealed tasks, honest spend, faithful counts, a real
frontier baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no such trial has run, and no
lower-cost, margin, or superiority claim is made. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean` (3409
theorems, standard axioms only). Local build: 595 jobs,
passed.

## Fresh-Signer List Flatten Affine Chain Gate (Phase 304)

Phase 304 closes the induction Phases 301-303 started:
a chain of affine changes of *arbitrary* length
(`freshChain`, applied in list order) is exactly one
affine change (`freshChain_eq_affine`) whose scale is
the product of all factors (`freshChainScale`) and whose
shift is the accumulated, later-scaled shifts
(`freshChainShift`). So a chain on one roster or a whole
flattened batch scales each of the six merged counts by
exactly the total product, every shift invisible
(`freshList_counts_map_chain`,
`freshList_counts_flatten_map_chain`); the empty chain
is the identity (`freshChain_nil`). Total scale is zero
iff some factor is zero (`freshChainScale_eq_zero_iff`),
and then overlap and span are annihilated wherever that
factor sits
(`freshList_counts_map_chain_zero_of_mem`); total scale
is positive iff every factor is positive
(`freshChainScale_pos_iff`), and then no overlap verdict
is created or destroyed
(`freshListOverlapCount_map_chain_eq_zero_iff`).
Appending chains composes them (`freshChain_append`),
total scales multiply in application order
(`freshChainScale_append`), and shifts compose the same
way (`freshChainShift_append`).

Honest limits, proved concretely
(`fresh_signer_list_flatten_affine_chain_concrete`): the
chain (2,10), (3,100), (5,7) has total scale 30 and
accumulated shift 657, landing first start at 657 with
overlap 90; the empty chain leaves overlap at the base
3; and one zero factor buried in a four-change chain
still collapses overlap and span to 0. The law certifies
only the total product and final position — different
chains with the same product and accumulated shift are
indistinguishable in the counts. Exact seat arithmetic
only: ids are deterministic from the certificate, so a
common id is a shared seat, not a shared person; signer
authenticity/independence, signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice,
coverage truth, sealed tasks, honest spend, faithful
counts, a real frontier baseline, sealing, and the
independent oracle remain benchmark TCB. The v1 proposer
is still synthetic, not a frontier LLM, no such trial
has run, and no lower-cost, margin, or superiority claim
is made. Zero `sorry`; axiom audit in
`checks/AxiomAudit.lean` (3422 theorems, standard axioms
only). Local build: 597 jobs, passed.

## Fresh-Signer List Flatten Affine Chain Repeat Gate (Phase 305)

Phase 305 iterates one fixed affine chain `n` times
(`freshRepeatChain n cs`; zero repeats is the empty
chain). Total scale is exactly the `n`-th power of the
chain's total scale (`freshChainScale_repeat`), the
accumulated shift obeys the exact recurrence
`shift (n+1) = scale^n * shift cs + shift n`
(`freshChainShift_repeat_succ`), and repeats add
(`freshRepeatChain_add`). So `n` repeats on one roster
or a whole flattened batch scale each of the six merged
counts by exactly `(freshChainScale cs)^n`, every shift
invisible (`freshList_counts_map_chain_repeat`,
`freshList_counts_flatten_map_chain_repeat`). With every
factor positive the power stays positive at every repeat
count, so no number of repeats can create or destroy an
overlap verdict
(`freshListOverlapCount_map_chain_repeat_eq_zero_iff`);
one zero factor annihilates overlap and span from the
first repeat onward
(`freshList_counts_map_chain_repeat_succ_zero_of_mem`).

Honest limits, proved concretely
(`fresh_signer_list_flatten_affine_chain_repeat_concrete`):
the chain (2,10), (3,100) has total scale 6 and shift
130; two repeats have scale 36 and shift 910, landing
first start at 910 with overlap 108; zero repeats change
nothing; and a zero-factor chain repeated three times
still collapses overlap and span to 0. Repeating
amplifies the scale exponentially but certifies nothing
new — the counts see only the total power, never the
repeat count or the chain behind it. Exact seat
arithmetic only: ids are deterministic from the
certificate, so a common id is a shared seat, not a
shared person; signer authenticity/independence,
signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice, coverage
truth, sealed tasks, honest spend, faithful counts, a
real frontier baseline, sealing, and the independent
oracle remain benchmark TCB. The v1 proposer is still
synthetic, not a frontier LLM, no such trial has run, and
no lower-cost, margin, or superiority claim is made.
Zero `sorry`; axiom audit in `checks/AxiomAudit.lean`
(3434 theorems, standard axioms only). Local build:
599 jobs, passed.

## Fresh-Signer List Flatten Affine Chain Repeat Nest Gate (Phase 306)

Phase 306 closes Phase 305's shift recurrence: the
accumulated shift of `n` repeats is exactly the chain's
shift times a geometric sum `freshGeom s n` in the total
scale `s` (`freshChainShift_repeat`), the sum splits over
added counts (`freshGeom_add`), repeats of one chain
commute under append, and nesting multiplies: `m` repeats
of `n` repeats is exactly `m * n` flat repeats
(`freshRepeatChain_mul`), with total scale `s^(n*m)` and
shift `K * freshGeom s n * freshGeom (s^n) m`. A nested
repeat on a whole flattened batch scales each of the six
merged counts by exactly `s^(n*m)`
(`freshList_counts_flatten_map_chain_repeat_repeat`).
Degenerate scales are exact: `freshGeom 1 n = n` (shift
grows only linearly) and `freshGeom 0 (n+1) = 1` (only the
last repeat's shift survives).

Honest limits, proved concretely
(`fresh_signer_list_flatten_affine_chain_repeat_nest_concrete`):
the chain (2,10), (3,100) has scale 6 and shift 130; two
repeats shift by 130 * 7 = 910; two repeats nested in two
repeats is four flat repeats with scale 1296, shift 33670
and overlap 3888. Nesting certifies nothing a flat repeat
does not — the counts see only the total power, never how
repeats were grouped. Exact seat arithmetic only: ids are
deterministic from the certificate, so a common id is a
shared seat, not a shared person; signer
authenticity/independence, signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice, coverage
truth, sealed tasks, honest spend, faithful counts, a real
frontier baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no such trial has run, and no
lower-cost, margin, or superiority claim is made.
Zero `sorry`; axiom audit in `checks/AxiomAudit.lean`
(3444 theorems, standard axioms only). Local build:
601 jobs, passed.

## Fresh-Signer List Flatten Affine Chain Repeat Geom Gate (Phase 307)

Phase 307 characterises Phase 306's geometric sum itself:
it is positive exactly at positive counts
(`freshGeom_pos_iff`), monotone in scale and count
(`freshGeom_mono_scale`, `freshGeom_mono_count`), trapped
between `n` and `n * s ^ n` at scale at least 1
(`le_freshGeom`, `freshGeom_le`), and factorises over
multiplied counts, `freshGeom s (m * n) = freshGeom s m *
freshGeom (s ^ m) n` (`freshGeom_mul`). So the shift of
`m * n` flat repeats factorises through either grouping
(`freshChainShift_repeat_mul`), and at scale at least 1
the accumulated shift lies between the linear floor
`K * n` and the ceiling `K * (n * s ^ n)`
(`freshChainShift_repeat_bounds`).

Honest limits, proved concretely
(`fresh_signer_list_flatten_affine_chain_repeat_geom_concrete`):
`freshGeom 6 6 = 9331 = 7 * 1333`, six-repeat shift
1213030 between `130 * 6` and `130 * (6 * 6 ^ 6)` —
grouping certifies only the total sum, nothing new.
Exact seat arithmetic only: ids are deterministic from the
certificate, so a common id is a shared seat, not a shared
person; signer authenticity/independence, signature
binding, anchor independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice, coverage
truth, sealed tasks, honest spend, faithful counts, a real
frontier baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no such trial has run, and no
lower-cost, margin, or superiority claim is made. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean` (3453
theorems, standard axioms only). Local build: 603 jobs,
passed.

## Fresh-Signer List Flatten Affine Chain Repeat Geom Injective Gate (Phase 308)

Phase 308 asks what the geometric sum identifies. In head
form `freshGeom s (n+1) = 1 + s * freshGeom s n`
(`freshGeom_succ_head`), so any common divisor of the
scale and a nonempty sum divides 1
(`freshGeom_common_dvd_one`): the sum is coprime to its
own scale. At scale at least 1 the sum is strictly
increasing in the count (`freshGeom_lt_of_lt`), so the
count is recoverable from the sum
(`freshGeom_injective_count`), and with a positive base
shift the repeat count is recoverable from the
accumulated shift alone
(`freshChainShift_repeat_injective`). A block's sum
divides the total's, `freshGeom s m ∣ freshGeom s (m*n)`
(`freshGeom_dvd_mul`), and the value 1 is characterised
exactly (`freshGeom_eq_one_iff`): one repeat at any
scale, or any positive count at scale 0.

Honest limits, proved concretely
(`fresh_signer_list_flatten_affine_chain_repeat_geom_injective_concrete`):
at scale 0 counts 2 and 5 both give sum 1, so no count
is recoverable there, and a zero-shift chain keeps shift
0 at every count; while at scale 6 the count behind 9331
is forced to be 6 and `freshGeom 6 2 = 7` divides
`freshGeom 6 6`. Recoverability is arithmetic, not
evidence about who signed. Exact seat arithmetic only:
ids are deterministic from the certificate, so a common
id is a shared seat, not a shared person; signer
authenticity/independence, signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice, coverage
truth, sealed tasks, honest spend, faithful counts, a real
frontier baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no such trial has run, and no
lower-cost, margin, or superiority claim is made. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean` (3461
theorems, standard axioms only). Local build: 605 jobs,
passed.

## Fresh-Signer List Flatten Affine Chain Repeat Geom Scale Gate (Phase 309)

Phase 309 recovers the scale where Phase 308 recovered
the count. Two repeats identify it exactly,
`freshGeom s 2 = 1 + s` (`freshGeom_two`), and at any
count at least 2 the sum is strictly increasing in the
scale (`freshGeom_lt_of_scale_lt`), so equal sums at a
fixed count at least 2 force equal scales
(`freshGeom_injective_scale`); with a common positive
base shift, equal accumulated shifts force equal chain
scales (`freshChainShift_repeat_scale_injective`). A
nonempty sum is 1 modulo its own scale
(`freshGeom_mod_scale`), and at scale `t + 1` the sum is
the count plus a multiple of `t`
(`freshGeom_succ_scale_eq_count_add_mul`).

Honest limits, proved concretely
(`fresh_signer_list_flatten_affine_chain_repeat_geom_scale_concrete`):
at counts 0 and 1 every scale gives the same sum, so no
scale is recoverable there; while at count 3 the sum 43
forces scale 6 and `freshGeom 6 6 = 9331 = 6 + 5*1865`.
Recoverability is arithmetic, not evidence about who
signed. Exact seat arithmetic only: ids are deterministic
from the certificate, so a common id is a shared seat, not
a shared person; signer authenticity/independence,
signature binding, anchor
independence/authenticity/completeness,
timestamp/identity authenticity, minimum choice, coverage
truth, sealed tasks, honest spend, faithful counts, a real
frontier baseline, sealing, and the independent oracle
remain benchmark TCB. The v1 proposer is still synthetic,
not a frontier LLM, no such trial has run, and no
lower-cost, margin, or superiority claim is made. Zero
`sorry`; axiom audit in `checks/AxiomAudit.lean` (3468
theorems, standard axioms only). Local build: 607 jobs,
passed.
