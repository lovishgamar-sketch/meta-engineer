import RepairCertificate

/-! Phase 36: checkpoints — split, resume, and stitch certificates.

Phases 29/34/35 treat a proposal stream as one indivisible list.
A real long run (the 1,000+ dependent changes of the ProofGate
claim, or far more) needs checkpoints: stop after chunk 1, persist
the state and its certificate, resume later with chunk 2, and let a
verifier check the stitched certificate without trusting that the
two chunks were ever run by the same process. This phase proves
the stream algebra that makes that sound:

* `runGated_append` (Phase 31) / `runRepaired_append`: running `l₁ ++ l₂` is
  exactly resuming from the checkpoint state `run … l₁` with `l₂`.
  Checkpoint/resume changes nothing — not approximately, exactly.
* `repairCert_append`: the certificate of the whole run is the
  concatenation of the chunk certificates, where chunk 2's
  certificate is the one emitted from the checkpoint state.
* `certValid_append` / `replayCert_append` /
  `verifyRepairCertificate_append`: verification composes. If
  chunk 1's certificate verifies `s → mid` and chunk 2's verifies
  `mid → final`, the concatenated certificate verifies
  `s → final`. A verifier can therefore check a long run chunk by
  chunk (in parallel, or as chunks arrive) and stitch the verdicts.
* `certCounts_append`: accepted/repaired/rejected counts add over
  chunks, so benchmark stats over a checkpointed run are the sum
  of the per-chunk certified stats.
* `checkpoint_certificate_verifies`: the end-to-end statement —
  certificates emitted at a checkpoint and on resume concatenate
  into a certificate for the un-split run.

Honest scope: this proves split/resume/stitch is *semantically*
transparent. It does not prove anything about persisting the
checkpoint state to disk, crash recovery, or that the state a
resumed process loads is the state that was saved — if the loaded
checkpoint differs from `mid`, chunk 2's certificate simply will
not verify against chunk 1's final state, which is exactly the
tamper-evidence the composition theorem gives. Like Phases 33/35
this is a replay certificate, not a cryptographic signature.
-/

/-- Repair gate: a split run resumes exactly, for any repair. -/
theorem runRepaired_append {α P : Type} (sys : GateSystem α P)
    (repair : α -> α) :
    ∀ (l₁ l₂ : List P) (s : α),
    runRepaired sys repair s (l₁ ++ l₂)
      = runRepaired sys repair (runRepaired sys repair s l₁) l₂ := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ s; rfl
  | cons p rest ih =>
      intro l₂ s
      show runRepaired sys repair (stepRepaired sys repair s p)
          (rest ++ l₂) = _
      exact ih l₂ (stepRepaired sys repair s p)

/-- The certificate of a split run is the concatenation of the
    chunk certificates, chunk 2's emitted from the checkpoint
    state. Nothing is re-emitted or re-decided at the seam. -/
theorem repairCert_append {α P : Type} (sys : GateSystem α P)
    (repair : α -> α) :
    ∀ (l₁ l₂ : List P) (s : α),
    repairCert sys repair s (l₁ ++ l₂)
      = repairCert sys repair s l₁ ++
          repairCert sys repair (runRepaired sys repair s l₁) l₂ := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ s; rfl
  | cons p rest ih =>
      intro l₂ s
      by_cases h1 : sys.invariant (sys.step s p) = true
      · have hc : repairCert sys repair s ((p :: rest) ++ l₂)
            = .accepted p ::
                repairCert sys repair (sys.step s p) (rest ++ l₂) := by
          simp [repairCert, h1]
        have hstep : stepRepaired sys repair s p = sys.step s p :=
          stepRepaired_of_safe sys repair s p h1
        have hc2 : repairCert sys repair s (p :: rest)
            = .accepted p :: repairCert sys repair (sys.step s p) rest := by
          simp [repairCert, h1]
        rw [hc, ih l₂ (sys.step s p), hc2, List.cons_append]
        congr 1
        congr 1
        congr 1
        show runRepaired sys repair (sys.step s p) rest
            = runRepaired sys repair s (p :: rest)
        show runRepaired sys repair (sys.step s p) rest
            = runRepaired sys repair (stepRepaired sys repair s p) rest
        rw [hstep]
      · have hf1 : sys.invariant (sys.step s p) = false :=
          Bool.not_eq_true _ |>.mp h1
        by_cases h2 : sys.invariant (repair (sys.step s p)) = true
        · have hc : repairCert sys repair s ((p :: rest) ++ l₂)
              = .repaired p (repair (sys.step s p)) ::
                  repairCert sys repair (repair (sys.step s p))
                    (rest ++ l₂) := by
            simp [repairCert, hf1, h2]
          have hstep : stepRepaired sys repair s p
              = repair (sys.step s p) :=
            stepRepaired_of_unsafe_repaired sys repair s p hf1 h2
          have hc2 : repairCert sys repair s (p :: rest)
              = .repaired p (repair (sys.step s p)) ::
                  repairCert sys repair (repair (sys.step s p)) rest := by
            simp [repairCert, hf1, h2]
          rw [hc, ih l₂ (repair (sys.step s p)), hc2, List.cons_append]
          congr 1
          congr 1
          congr 1
          show runRepaired sys repair (repair (sys.step s p)) rest
              = runRepaired sys repair s (p :: rest)
          show runRepaired sys repair (repair (sys.step s p)) rest
              = runRepaired sys repair (stepRepaired sys repair s p) rest
          rw [hstep]
        · have hf2 : sys.invariant (repair (sys.step s p)) = false :=
            Bool.not_eq_true _ |>.mp h2
          have hc : repairCert sys repair s ((p :: rest) ++ l₂)
              = .rejected p :: repairCert sys repair s (rest ++ l₂) := by
            simp [repairCert, hf1, hf2]
          have hstep : stepRepaired sys repair s p = s :=
            stepRepaired_of_unrepairable sys repair s p hf1 hf2
          have hc2 : repairCert sys repair s (p :: rest)
              = .rejected p :: repairCert sys repair s rest := by
            simp [repairCert, hf1, hf2]
          rw [hc, ih l₂ s, hc2, List.cons_append]
          congr 1
          congr 1
          congr 1
          show runRepaired sys repair s rest
              = runRepaired sys repair s (p :: rest)
          show runRepaired sys repair s rest
              = runRepaired sys repair (stepRepaired sys repair s p) rest
          rw [hstep]

/-- Replay composes over concatenation. -/
theorem replayCert_append {α P : Type} (sys : GateSystem α P)
    (s : α) (c₁ c₂ : List (CertEntry α P)) :
    replayCert sys s (c₁ ++ c₂)
      = replayCert sys (replayCert sys s c₁) c₂ := by
  unfold replayCert
  exact List.foldl_append

/-- Entry honesty composes: a concatenated certificate is honest
    iff chunk 1 is honest from `s` and chunk 2 is honest from
    where chunk 1's replay lands. -/
theorem certValid_append {α P : Type} [DecidableEq α]
    (sys : GateSystem α P) (repair : α -> α) :
    ∀ (c₁ c₂ : List (CertEntry α P)) (s : α),
    certValid sys repair s (c₁ ++ c₂)
      = (certValid sys repair s c₁ &&
          certValid sys repair (replayCert sys s c₁) c₂) := by
  intro c₁
  induction c₁ with
  | nil => intro c₂ s; rfl
  | cons e rest ih =>
      intro c₂ s
      show (entryValid sys repair s e &&
            certValid sys repair (certNext sys s e) (rest ++ c₂))
          = ((entryValid sys repair s e &&
              certValid sys repair (certNext sys s e) rest) &&
            certValid sys repair (replayCert sys s (e :: rest)) c₂)
      rw [ih c₂ (certNext sys s e)]
      show _ = (_ && certValid sys repair
          (replayCert sys (certNext sys s e) rest) c₂)
      rw [Bool.and_assoc]

/-- Verification composes: chunk certificates verifying
    `s → mid` and `mid → final` stitch into a certificate
    verifying `s → final`. The seam state `mid` is the only
    thing the two chunks must agree on. -/
theorem verifyRepairCertificate_append {α P : Type} [DecidableEq α]
    (sys : GateSystem α P) (repair : α -> α) (s mid final : α)
    (c₁ c₂ : List (CertEntry α P))
    (h₁ : verifyRepairCertificate sys repair s c₁ mid = true)
    (h₂ : verifyRepairCertificate sys repair mid c₂ final = true) :
    verifyRepairCertificate sys repair s (c₁ ++ c₂) final = true := by
  obtain ⟨hv₁, hr₁⟩ := verifyRepairCertificate_sound sys repair s c₁ mid h₁
  obtain ⟨hv₂, hr₂⟩ := verifyRepairCertificate_sound sys repair mid c₂ final h₂
  simp [verifyRepairCertificate, certValid_append, replayCert_append,
    hv₁, hv₂, hr₁, hr₂]

/-- Counts add over chunks: benchmark stats for a checkpointed
    run are the sum of the per-chunk certified stats. -/
theorem certCounts_append {α P : Type}
    (c₁ c₂ : List (CertEntry α P)) :
    (certCounts (c₁ ++ c₂)).accepted
        = (certCounts c₁).accepted + (certCounts c₂).accepted ∧
    (certCounts (c₁ ++ c₂)).repaired
        = (certCounts c₁).repaired + (certCounts c₂).repaired ∧
    (certCounts (c₁ ++ c₂)).rejected
        = (certCounts c₁).rejected + (certCounts c₂).rejected := by
  induction c₁ with
  | nil => simp [certCounts]
  | cons e rest ih =>
      cases e <;> simp [certCounts, ih.1, ih.2.1, ih.2.2] <;> omega

/-- End to end: certificates emitted before a checkpoint and
    after resuming concatenate into a certificate that verifies
    against the un-split run's final state. -/
theorem checkpoint_certificate_verifies {α P : Type} [DecidableEq α]
    (sys : GateSystem α P) (repair : α -> α)
    (l₁ l₂ : List P) (s : α) :
    verifyRepairCertificate sys repair s
        (repairCert sys repair s l₁ ++
          repairCert sys repair (runRepaired sys repair s l₁) l₂)
        (runRepaired sys repair s (l₁ ++ l₂)) = true := by
  rw [runRepaired_append]
  exact verifyRepairCertificate_append sys repair s
    (runRepaired sys repair s l₁)
    (runRepaired sys repair (runRepaired sys repair s l₁) l₂)
    _ _
    (verifyRepairCertificate_complete sys repair l₁ s)
    (verifyRepairCertificate_complete sys repair l₂ _)

/-- Safety across a checkpoint: resuming from the checkpoint
    state preserves the invariant exactly as the un-split run
    does (a direct corollary, stated so the checkpoint contract
    is explicit). -/
theorem checkpoint_resume_safe {α P : Type} (sys : GateSystem α P)
    (repair : α -> α) (l₁ l₂ : List P) (s : α)
    (h : sys.invariant s = true) :
    sys.invariant
        (runRepaired sys repair (runRepaired sys repair s l₁) l₂)
      = true :=
  runRepaired_preserves sys repair l₂ _
    (runRepaired_preserves sys repair l₁ s h)

/-! ### Concrete instance: the Phase 34/35 elevator stream, split

Checkpoint after the first three commands (state: floor 5, load 2,
door open — the third command was repaired to stop the car), then
resume with the remaining five. The stitched certificate verifies
against the same final state as the un-split run. -/

example :
    verifyRepairCertificate elevatorSystem elevatorRepair elevatorInit
      (repairCert elevatorSystem elevatorRepair elevatorInit
          [.board 2, .goTo 5, .openDoor] ++
        repairCert elevatorSystem elevatorRepair
          ⟨5, 2, true, false, false⟩
          [.goTo 99, .board 100, .stop, .openDoor, .alight 2])
      ⟨20, 6, true, false, false⟩ = true := by
  decide

/-- A wrong checkpoint surfaces at the seam: chunk 2 emitted from
    a checkpoint claiming floor 6 (chunk 1 actually ended at
    floor 5) claims final floor 9 after `moveBy 3`; stitched onto
    chunk 1 it does not verify `init → 9`, because replay from the
    real seam lands at floor 8. (If the final claim were also
    rewritten to 8 the stitched trace would verify — correctly:
    it is then a genuinely safe trace to 8. The certificate
    proves trace safety and reachability, not provenance.) -/
example :
    verifyRepairCertificate elevatorSystem elevatorRepair elevatorInit
      (repairCert elevatorSystem elevatorRepair elevatorInit
          [.board 2, .goTo 5, .stop] ++
        repairCert elevatorSystem elevatorRepair
          ⟨6, 2, false, false, false⟩
          [.moveBy 3, .stop, .openDoor])
      ⟨9, 2, true, false, false⟩ = false := by
  decide

#check runGated_append
#check runRepaired_append
#check repairCert_append
#check verifyRepairCertificate_append
#check certCounts_append
#check checkpoint_certificate_verifies
