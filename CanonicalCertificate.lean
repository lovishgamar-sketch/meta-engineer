import Checkpoint

/-! Phase 37: certificate canonicality and prefix safety.

Phases 35/36 show the emitted repair certificate verifies and
that chunk certificates stitch. They do not yet rule out a second,
different certificate for the *same* proposal stream — one that
relables outcomes, records different repaired states, or lands
somewhere else while still passing `certValid`. This phase closes
that gap:

* `certValid_replay_invariant`: a valid certificate replayed from
  a safe state ends safe — the verifier needs no gate to know the
  recorded trace never leaves the invariant at its endpoint.
* `certValid_prefix_invariant`: stronger, every prefix of a valid
  certificate replays to a safe state, so safety holds at every
  intermediate checkpoint, not only at the end.
* `certValid_canonical`: a valid certificate whose proposal
  projection is `ps` *is* `repairCert sys repair s ps`, entry for
  entry. The tags and recorded repaired states are forced by the
  definitions; there is no alternative valid telling of the same
  stream.
* `verifyRepairCertificate_canonical`: consequently a verifying
  certificate for stream `ps` is the emitted one and its claimed
  final state is forced to be the repair-gated run's final state.
* `certCounts_canonical`: the accepted/repaired/rejected counts
  of any such certificate equal the counted run's stats, so the
  benchmark numbers cannot be forged by swapping certificates.

Honest scope: canonicality is relative to a fixed proposal stream,
initial state, invariant, step, and repair definition (the frozen
root of trust). A certificate for a *different* stream, or from a
different initial state, can of course verify to a different final
state. Like Phases 33/35/36 this is a replay certificate, not a
cryptographic signature: it still does not prove who proposed what.
-/

/-- Replay of a cons certificate steps once, then replays the rest. -/
theorem replayCert_cons {α P : Type} (sys : GateSystem α P)
    (s : α) (e : CertEntry α P) (rest : List (CertEntry α P)) :
    replayCert sys s (e :: rest)
      = replayCert sys (certNext sys s e) rest := rfl

/-- One honest entry from a safe state lands safe: accepted means
    the raw result was safe, repaired records a safe state, and
    rejected keeps the (safe) current state. -/
theorem entryValid_next_invariant {α P : Type} [DecidableEq α]
    (sys : GateSystem α P) (repair : α -> α) (s : α)
    (e : CertEntry α P)
    (hs : sys.invariant s = true)
    (he : entryValid sys repair s e = true) :
    sys.invariant (certNext sys s e) = true := by
  cases e with
  | accepted p => exact he
  | repaired p s' =>
      simp [entryValid] at he
      exact he.1.2
  | rejected p => exact hs

/-- A valid certificate replayed from a safe state ends safe. -/
theorem certValid_replay_invariant {α P : Type} [DecidableEq α]
    (sys : GateSystem α P) (repair : α -> α) :
    ∀ (cert : List (CertEntry α P)) (s : α),
    sys.invariant s = true ->
    certValid sys repair s cert = true ->
    sys.invariant (replayCert sys s cert) = true := by
  intro cert
  induction cert with
  | nil => intro s hs _; exact hs
  | cons e rest ih =>
      intro s hs hv
      simp [certValid] at hv
      rw [replayCert_cons]
      exact ih _ (entryValid_next_invariant sys repair s e hs hv.1) hv.2

/-- Every prefix of a valid certificate replays to a safe state:
    safety at every intermediate checkpoint, not just the end.
    Uses the Phase 36 composition law to split validity at the
    prefix seam. -/
theorem certValid_prefix_invariant {α P : Type} [DecidableEq α]
    (sys : GateSystem α P) (repair : α -> α)
    (c₁ c₂ : List (CertEntry α P)) (s : α)
    (hs : sys.invariant s = true)
    (hv : certValid sys repair s (c₁ ++ c₂) = true) :
    sys.invariant (replayCert sys s c₁) = true := by
  rw [certValid_append] at hv
  simp at hv
  exact certValid_replay_invariant sys repair c₁ s hs hv.1

/-- Canonicality: a valid certificate accounting for exactly the
    proposals `ps`, in order, from state `s` is entry-for-entry
    the certificate the repair-gated run emits. No relabelling,
    no alternative repaired state, no second telling. -/
theorem certValid_canonical {α P : Type} [DecidableEq α]
    (sys : GateSystem α P) (repair : α -> α) :
    ∀ (ps : List P) (cert : List (CertEntry α P)) (s : α),
    certValid sys repair s cert = true ->
    cert.map entryProposal = ps ->
    cert = repairCert sys repair s ps := by
  intro ps
  induction ps with
  | nil =>
      intro cert s _ hmap
      cases cert with
      | nil => rfl
      | cons e rest => simp at hmap
  | cons p rest ih =>
      intro cert s hv hmap
      cases cert with
      | nil => simp at hmap
      | cons e cert' =>
          simp only [List.map_cons, List.cons.injEq] at hmap
          obtain ⟨heq, hmap'⟩ := hmap
          simp [certValid] at hv
          obtain ⟨he, ht⟩ := hv
          cases e with
          | accepted q =>
              simp [entryProposal] at heq
              rw [← heq]
              have hc : repairCert sys repair s (q :: rest)
                  = .accepted q ::
                      repairCert sys repair (sys.step s q) rest := by
                simp only [entryValid] at he
                simp [repairCert, he]
              rw [hc]
              congr 1
              exact ih cert' _ ht hmap'
          | repaired q s' =>
              simp [entryProposal] at heq
              rw [← heq]
              simp [entryValid] at he
              obtain ⟨⟨hraw, hs'⟩, hseq⟩ := he
              have hstep : sys.invariant (sys.step s q) = false := by
                cases h : sys.invariant (sys.step s q) with
                | false => rfl
                | true => simp [h] at hraw
              have hrepair :
                  sys.invariant (repair (sys.step s q)) = true := by
                rw [← hseq]; exact hs'
              have hc : repairCert sys repair s (q :: rest)
                  = .repaired q (repair (sys.step s q)) ::
                      repairCert sys repair
                        (repair (sys.step s q)) rest := by
                simp [repairCert, hstep, hrepair]
              rw [hc, ← hseq]
              congr 1
              exact ih cert' _ ht hmap'
          | rejected q =>
              simp [entryProposal] at heq
              rw [← heq]
              simp [entryValid] at he
              obtain ⟨hraw, hrepair⟩ := he
              have hstep : sys.invariant (sys.step s q) = false := by
                cases h : sys.invariant (sys.step s q) with
                | false => rfl
                | true => simp [h] at hraw
              have hrep : sys.invariant (repair (sys.step s q)) = false := by
                cases h : sys.invariant (repair (sys.step s q)) with
                | false => rfl
                | true => simp [h] at hrepair
              have hc : repairCert sys repair s (q :: rest)
                  = .rejected q :: repairCert sys repair s rest := by
                simp [repairCert, hstep, hrep]
              rw [hc]
              congr 1
              exact ih cert' _ ht hmap'

/-- Two valid certificates for the same stream from the same state
    are the same certificate. -/
theorem certValid_unique {α P : Type} [DecidableEq α]
    (sys : GateSystem α P) (repair : α -> α)
    (ps : List P) (c₁ c₂ : List (CertEntry α P)) (s : α)
    (h₁ : certValid sys repair s c₁ = true)
    (h₂ : certValid sys repair s c₂ = true)
    (hm₁ : c₁.map entryProposal = ps)
    (hm₂ : c₂.map entryProposal = ps) :
    c₁ = c₂ := by
  rw [certValid_canonical sys repair ps c₁ s h₁ hm₁,
    certValid_canonical sys repair ps c₂ s h₂ hm₂]

/-- A verifying certificate for stream `ps` is forced: it is the
    emitted certificate, and the claimed final state is forced to
    be the repair-gated run's final state. -/
theorem verifyRepairCertificate_canonical {α P : Type} [DecidableEq α]
    (sys : GateSystem α P) (repair : α -> α)
    (ps : List P) (cert : List (CertEntry α P)) (s final : α)
    (hver : verifyRepairCertificate sys repair s cert final = true)
    (hmap : cert.map entryProposal = ps) :
    cert = repairCert sys repair s ps ∧
      final = runRepaired sys repair s ps := by
  obtain ⟨hv, hr⟩ :=
    verifyRepairCertificate_sound sys repair s cert final hver
  have hcert := certValid_canonical sys repair ps cert s hv hmap
  refine ⟨hcert, ?_⟩
  rw [← hr, hcert]
  exact replayCert_repairCert sys repair ps s

/-- The counts of any valid certificate for `ps` are the counted
    run's stats: benchmark numbers cannot be forged by presenting
    a different certificate for the same stream. -/
theorem certCounts_canonical {α P : Type} [DecidableEq α]
    (sys : GateSystem α P) (repair : α -> α)
    (ps : List P) (cert : List (CertEntry α P)) (s : α)
    (hv : certValid sys repair s cert = true)
    (hmap : cert.map entryProposal = ps) :
    certCounts cert = (runRepairedCounted sys repair s ps).2 := by
  rw [certValid_canonical sys repair ps cert s hv hmap]
  exact certCounts_repairCert sys repair ps s

/-! ### Concrete instance: the Phase 34/35 elevator stream

Canonicality applied, not just decided: *any* certificate that
verifies for this stream from `elevatorInit` — whatever entries it
claims — must claim the repair-gated final state. -/
example (cert : List (CertEntry Elevator ElevOp))
    (final : Elevator)
    (hver : verifyRepairCertificate elevatorSystem elevatorRepair
      elevatorInit cert final = true)
    (hmap : cert.map entryProposal
      = [.board 2, .goTo 5, .openDoor, .goTo 99, .board 100,
         .stop, .openDoor, .alight 2]) :
    final = ⟨20, 6, true, false, false⟩ := by
  have h := (verifyRepairCertificate_canonical elevatorSystem
    elevatorRepair _ cert elevatorInit final hver hmap).2
  rw [h]
  decide

#check certValid_replay_invariant
#check certValid_prefix_invariant
#check certValid_canonical
#check verifyRepairCertificate_canonical
#check certCounts_canonical
