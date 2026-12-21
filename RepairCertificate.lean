import RepairGate

/-! Phase 35: repair-aware certificates.

Phase 33 certificates replay a plain gated run, but Phase 34 left a
gap: a repaired step cannot be replayed from that certificate,
because it records proposals, not repairs — and no proposal
necessarily reaches the repaired state (repair acts on states).
This phase closes the gap. The certificate now has one entry per
proposal, tagged with its outcome:

* `accepted p`    — raw step was safe, taken verbatim;
* `repaired p s'` — raw step was unsafe, `s'` is the repaired
  state that was taken instead;
* `rejected p`    — raw step and repair both unsafe, state kept.

A third party verifies by walking the certificate and checking
each entry against the definitions: an `accepted` entry's raw
result must satisfy the invariant, a `repaired` entry must record
exactly `repair (step s p)` (and that state must be safe), a
`rejected` entry must be genuinely unrepairable. Replay then needs
no gate and no repair execution — the recorded states are the
trace. Headlines:

* `replayCert_repairCert`: replaying the certificate reproduces
  the repair-gated run's final state, any proposals, any repair.
* `certValid_repairCert` / `verifyRepairCertificate_complete`:
  the emitted certificate always verifies.
* `repairCert_proposals`: the certificate's proposal projection is
  exactly the proposal list — nothing invented, dropped, or
  reordered, so rejected proposals are accounted for too (Phase 33
  could only promise a sublist).
* `certCounts_repairCert`: entry counts equal the Phase 34
  benchmark stats, so reported accepted/repaired/rejected numbers
  are themselves certified.
* `replayCert_repairCert_id`: with identity repair this collapses
  to the Phase 29 gated run, as Phase 34 promised.

Honest scope: like Phase 33 this is a replay certificate, not a
cryptographic signature — it does not prove who proposed what.
The verifier trusts the invariant, step, and repair *definitions*
(the frozen root of trust); what it no longer trusts is the
proposer, the repair's safety, or that the gate actually ran. A
tampered repaired state fails verification, because the entry must
match `repair (step s p)` exactly, not merely be some safe state.
-/

/-- One certificate entry per proposal, tagged with its outcome.
    Only a repaired entry records a state, because only there is
    the taken state not derivable from the proposal alone. -/
inductive CertEntry (α P : Type) where
  | accepted (p : P)
  | repaired (p : P) (s' : α)
  | rejected (p : P)
deriving Repr, DecidableEq

/-- The proposal an entry accounts for. -/
def entryProposal {α P : Type} : CertEntry α P -> P
  | .accepted p => p
  | .repaired p _ => p
  | .rejected p => p

/-- The certificate of a repair-gated run: every proposal, in
    order, tagged accepted / repaired (with the state taken) /
    rejected. -/
def repairCert {α P : Type} (sys : GateSystem α P)
    (repair : α -> α) : α -> List P -> List (CertEntry α P)
  | _, [] => []
  | s, p :: rest =>
      if sys.invariant (sys.step s p) then
        .accepted p :: repairCert sys repair (sys.step s p) rest
      else if sys.invariant (repair (sys.step s p)) then
        .repaired p (repair (sys.step s p)) ::
          repairCert sys repair (repair (sys.step s p)) rest
      else
        .rejected p :: repairCert sys repair s rest

/-- State after an entry, for replay. No gate, no repair
    execution: accepted steps apply raw, repaired entries land on
    their recorded state, rejected entries keep the state. -/
def certNext {α P : Type} (sys : GateSystem α P) (s : α) :
    CertEntry α P -> α
  | .accepted p => sys.step s p
  | .repaired _ s' => s'
  | .rejected _ => s

/-- Is this entry honest at state `s`? Accepted: raw result safe.
    Repaired: raw result unsafe, recorded state is exactly the
    repair of it, and safe. Rejected: raw result and repair both
    unsafe, so rejection was forced, not chosen. -/
def entryValid {α P : Type} [DecidableEq α] (sys : GateSystem α P)
    (repair : α -> α) (s : α) : CertEntry α P -> Bool
  | .accepted p => sys.invariant (sys.step s p)
  | .repaired p s' =>
      !sys.invariant (sys.step s p) && sys.invariant s' &&
        decide (s' = repair (sys.step s p))
  | .rejected p =>
      !sys.invariant (sys.step s p) &&
        !sys.invariant (repair (sys.step s p))

/-- Every entry of the certificate is honest, walking the state
    the entries themselves produce. -/
def certValid {α P : Type} [DecidableEq α] (sys : GateSystem α P)
    (repair : α -> α) : α -> List (CertEntry α P) -> Bool
  | _, [] => true
  | s, e :: rest =>
      entryValid sys repair s e &&
        certValid sys repair (certNext sys s e) rest

/-- Raw replay of a certificate: fold the recorded trace. -/
def replayCert {α P : Type} (sys : GateSystem α P) (s : α)
    (cert : List (CertEntry α P)) : α :=
  cert.foldl (certNext sys) s

/-- Certificate verification: every entry honest and replay
    reaches exactly the claimed final state. -/
def verifyRepairCertificate {α P : Type} [DecidableEq α]
    (sys : GateSystem α P) (repair : α -> α) (s : α)
    (cert : List (CertEntry α P)) (final : α) : Bool :=
  certValid sys repair s cert && decide (replayCert sys s cert = final)

/-- Headline: replaying the certificate (no gate, no repair
    execution) reproduces the repair-gated run's final state
    exactly, for any proposal list and any repair function. -/
theorem replayCert_repairCert {α P : Type} (sys : GateSystem α P)
    (repair : α -> α) :
    ∀ (ps : List P) (s : α),
    replayCert sys s (repairCert sys repair s ps)
      = runRepaired sys repair s ps := by
  intro ps
  induction ps with
  | nil => intro s; rfl
  | cons p rest ih =>
      intro s
      by_cases h1 : sys.invariant (sys.step s p) = true
      · have hc : repairCert sys repair s (p :: rest)
            = .accepted p :: repairCert sys repair (sys.step s p) rest := by
          simp [repairCert, h1]
        have hr : runRepaired sys repair s (p :: rest)
            = runRepaired sys repair (sys.step s p) rest := by
          show runRepaired sys repair (stepRepaired sys repair s p) rest = _
          rw [stepRepaired_of_safe sys repair s p h1]
        rw [hc, hr]
        show replayCert sys (sys.step s p)
            (repairCert sys repair (sys.step s p) rest) = _
        exact ih _
      · have hf1 : sys.invariant (sys.step s p) = false :=
          Bool.not_eq_true _ |>.mp h1
        by_cases h2 : sys.invariant (repair (sys.step s p)) = true
        · have hc : repairCert sys repair s (p :: rest)
              = .repaired p (repair (sys.step s p)) ::
                  repairCert sys repair (repair (sys.step s p)) rest := by
            simp [repairCert, hf1, h2]
          have hr : runRepaired sys repair s (p :: rest)
              = runRepaired sys repair (repair (sys.step s p)) rest := by
            show runRepaired sys repair (stepRepaired sys repair s p) rest = _
            rw [stepRepaired_of_unsafe_repaired sys repair s p hf1 h2]
          rw [hc, hr]
          show replayCert sys (repair (sys.step s p))
              (repairCert sys repair (repair (sys.step s p)) rest) = _
          exact ih _
        · have hf2 : sys.invariant (repair (sys.step s p)) = false :=
            Bool.not_eq_true _ |>.mp h2
          have hc : repairCert sys repair s (p :: rest)
              = .rejected p :: repairCert sys repair s rest := by
            simp [repairCert, hf1, hf2]
          have hr : runRepaired sys repair s (p :: rest)
              = runRepaired sys repair s rest := by
            show runRepaired sys repair (stepRepaired sys repair s p) rest = _
            rw [stepRepaired_of_unrepairable sys repair s p hf1 hf2]
          rw [hc, hr]
          show replayCert sys s (repairCert sys repair s rest) = _
          exact ih s

/-- The emitted certificate is honest at every entry. -/
theorem certValid_repairCert {α P : Type} [DecidableEq α]
    (sys : GateSystem α P) (repair : α -> α) :
    ∀ (ps : List P) (s : α),
    certValid sys repair s (repairCert sys repair s ps) = true := by
  intro ps
  induction ps with
  | nil => intro s; rfl
  | cons p rest ih =>
      intro s
      by_cases h1 : sys.invariant (sys.step s p) = true
      · have hc : repairCert sys repair s (p :: rest)
            = .accepted p :: repairCert sys repair (sys.step s p) rest := by
          simp [repairCert, h1]
        rw [hc]
        simp [certValid, entryValid, certNext, h1, ih]
      · have hf1 : sys.invariant (sys.step s p) = false :=
          Bool.not_eq_true _ |>.mp h1
        by_cases h2 : sys.invariant (repair (sys.step s p)) = true
        · have hc : repairCert sys repair s (p :: rest)
              = .repaired p (repair (sys.step s p)) ::
                  repairCert sys repair (repair (sys.step s p)) rest := by
            simp [repairCert, hf1, h2]
          rw [hc]
          simp [certValid, entryValid, certNext, hf1, h2, ih]
        · have hf2 : sys.invariant (repair (sys.step s p)) = false :=
            Bool.not_eq_true _ |>.mp h2
          have hc : repairCert sys repair s (p :: rest)
              = .rejected p :: repairCert sys repair s rest := by
            simp [repairCert, hf1, hf2]
          rw [hc]
          simp [certValid, entryValid, certNext, hf1, hf2, ih]

/-- Completeness: the certificate a repair-gated run emits always
    verifies against that run's final state. -/
theorem verifyRepairCertificate_complete {α P : Type} [DecidableEq α]
    (sys : GateSystem α P) (repair : α -> α) (ps : List P) (s : α) :
    verifyRepairCertificate sys repair s (repairCert sys repair s ps)
      (runRepaired sys repair s ps) = true := by
  simp [verifyRepairCertificate, certValid_repairCert,
    replayCert_repairCert]

/-- Soundness: a verifying certificate really is entry-by-entry
    honest and really reaches the claimed final state. -/
theorem verifyRepairCertificate_sound {α P : Type} [DecidableEq α]
    (sys : GateSystem α P) (repair : α -> α) (s : α)
    (cert : List (CertEntry α P)) (final : α)
    (h : verifyRepairCertificate sys repair s cert final = true) :
    certValid sys repair s cert = true ∧
      replayCert sys s cert = final := by
  simp [verifyRepairCertificate] at h
  exact h

/-- Nothing invented, dropped, or reordered: the certificate
    accounts for exactly the proposals made, in order — including
    the rejected ones Phase 33's certificate silently omitted. -/
theorem repairCert_proposals {α P : Type} (sys : GateSystem α P)
    (repair : α -> α) :
    ∀ (ps : List P) (s : α),
    (repairCert sys repair s ps).map entryProposal = ps := by
  intro ps
  induction ps with
  | nil => intro s; rfl
  | cons p rest ih =>
      intro s
      by_cases h1 : sys.invariant (sys.step s p) = true
      · have hc : repairCert sys repair s (p :: rest)
            = .accepted p :: repairCert sys repair (sys.step s p) rest := by
          simp [repairCert, h1]
        rw [hc]
        simp [entryProposal, ih]
      · have hf1 : sys.invariant (sys.step s p) = false :=
          Bool.not_eq_true _ |>.mp h1
        by_cases h2 : sys.invariant (repair (sys.step s p)) = true
        · have hc : repairCert sys repair s (p :: rest)
              = .repaired p (repair (sys.step s p)) ::
                  repairCert sys repair (repair (sys.step s p)) rest := by
            simp [repairCert, hf1, h2]
          rw [hc]
          simp [entryProposal, ih]
        · have hf2 : sys.invariant (repair (sys.step s p)) = false :=
            Bool.not_eq_true _ |>.mp h2
          have hc : repairCert sys repair s (p :: rest)
              = .rejected p :: repairCert sys repair s rest := by
            simp [repairCert, hf1, hf2]
          rw [hc]
          simp [entryProposal, ih]

/-- One entry per proposal, so certificate length is the proposal
    count the benchmark divides by. -/
theorem repairCert_length {α P : Type} (sys : GateSystem α P)
    (repair : α -> α) (ps : List P) (s : α) :
    (repairCert sys repair s ps).length = ps.length := by
  have h := repairCert_proposals sys repair ps s
  have := congrArg List.length h
  simpa using this

/-! ### Certified benchmark stats -/

/-- Accepted / repaired / rejected counts read off a certificate. -/
def certCounts {α P : Type} : List (CertEntry α P) -> RepairStats
  | [] => ⟨0, 0, 0⟩
  | .accepted _ :: rest =>
      let st := certCounts rest
      ⟨st.accepted + 1, st.repaired, st.rejected⟩
  | .repaired _ _ :: rest =>
      let st := certCounts rest
      ⟨st.accepted, st.repaired + 1, st.rejected⟩
  | .rejected _ :: rest =>
      let st := certCounts rest
      ⟨st.accepted, st.repaired, st.rejected + 1⟩

/-- The counts in the certificate are exactly the Phase 34 counted
    run's stats: reported benchmark numbers are certified, not
    merely asserted. -/
theorem certCounts_repairCert {α P : Type} (sys : GateSystem α P)
    (repair : α -> α) :
    ∀ (ps : List P) (s : α),
    certCounts (repairCert sys repair s ps)
      = (runRepairedCounted sys repair s ps).2 := by
  intro ps
  induction ps with
  | nil => intro s; rfl
  | cons p rest ih =>
      intro s
      by_cases h1 : sys.invariant (sys.step s p) = true
      · have hc : repairCert sys repair s (p :: rest)
            = .accepted p :: repairCert sys repair (sys.step s p) rest := by
          simp [repairCert, h1]
        have hstep : stepRepaired sys repair s p = sys.step s p :=
          stepRepaired_of_safe sys repair s p h1
        rw [hc]
        simp [certCounts, runRepairedCounted, h1, hstep, ih]
      · have hf1 : sys.invariant (sys.step s p) = false :=
          Bool.not_eq_true _ |>.mp h1
        by_cases h2 : sys.invariant (repair (sys.step s p)) = true
        · have hc : repairCert sys repair s (p :: rest)
              = .repaired p (repair (sys.step s p)) ::
                  repairCert sys repair (repair (sys.step s p)) rest := by
            simp [repairCert, hf1, h2]
          have hstep : stepRepaired sys repair s p
              = repair (sys.step s p) :=
            stepRepaired_of_unsafe_repaired sys repair s p hf1 h2
          rw [hc]
          simp [certCounts, runRepairedCounted, hf1, h2, hstep, ih]
        · have hf2 : sys.invariant (repair (sys.step s p)) = false :=
            Bool.not_eq_true _ |>.mp h2
          have hc : repairCert sys repair s (p :: rest)
              = .rejected p :: repairCert sys repair s rest := by
            simp [repairCert, hf1, hf2]
          have hstep : stepRepaired sys repair s p = s :=
            stepRepaired_of_unrepairable sys repair s p hf1 hf2
          rw [hc]
          simp [certCounts, runRepairedCounted, hf1, hf2, hstep, ih]

/-- Identity repair collapses to the plain Phase 29 gate, so the
    repair certificate replays the gated run there. -/
theorem replayCert_repairCert_id {α P : Type} (sys : GateSystem α P)
    (ps : List P) (s : α) :
    replayCert sys s (repairCert sys id s ps) = runGated sys s ps := by
  rw [replayCert_repairCert, runRepaired_id_eq_runGated]

/-! ### Concrete instance: the Phase 34 elevator stream -/

/-- The Phase 34 stream: door-open mid-motion, `goTo 99`, and
    `board 100` are repaired; the rest accepted. The certificate
    records the exact repaired states taken. -/
example :
    repairCert elevatorSystem elevatorRepair elevatorInit
        [.board 2, .goTo 5, .openDoor, .goTo 99, .board 100,
         .stop, .openDoor, .alight 2]
      = [.accepted (.board 2), .accepted (.goTo 5),
         .repaired .openDoor ⟨5, 2, true, false, false⟩,
         .repaired (.goTo 99) ⟨20, 2, true, false, false⟩,
         .repaired (.board 100) ⟨20, 8, true, false, false⟩,
         .accepted .stop, .accepted .openDoor,
         .accepted (.alight 2)] := by
  decide

/-- And it verifies against the repair-gated final state. -/
example :
    verifyRepairCertificate elevatorSystem elevatorRepair elevatorInit
      (repairCert elevatorSystem elevatorRepair elevatorInit
        [.board 2, .goTo 5, .openDoor, .goTo 99, .board 100,
         .stop, .openDoor, .alight 2])
      ⟨20, 6, true, false, false⟩ = true := by
  decide

/-- Tampering is caught: quietly changing the `goTo 99` repair
    from floor 20 to floor 19 — still a safe state — fails
    verification, because the entry must match the repair exactly. -/
example :
    verifyRepairCertificate elevatorSystem elevatorRepair elevatorInit
      [.accepted (.board 2), .accepted (.goTo 5),
       .repaired .openDoor ⟨5, 2, true, false, false⟩,
       .repaired (.goTo 99) ⟨19, 2, true, false, false⟩,
       .repaired (.board 100) ⟨20, 8, true, false, false⟩,
       .accepted .stop, .accepted .openDoor, .accepted (.alight 2)]
      ⟨20, 6, true, false, false⟩ = false := by
  decide

/-- Relabelling a repair as an acceptance is caught too: the raw
    `goTo 99` step is unsafe, so an `accepted` entry for it is
    dishonest on its face. -/
example :
    verifyRepairCertificate elevatorSystem elevatorRepair elevatorInit
      [.accepted (.board 2), .accepted (.goTo 5),
       .repaired .openDoor ⟨5, 2, true, false, false⟩,
       .accepted (.goTo 99),
       .repaired (.board 100) ⟨20, 8, true, false, false⟩,
       .accepted .stop, .accepted .openDoor, .accepted (.alight 2)]
      ⟨20, 6, true, false, false⟩ = false := by
  decide

#check replayCert_repairCert
#check verifyRepairCertificate_complete
#check repairCert_proposals
#check certCounts_repairCert
#check replayCert_repairCert_id
