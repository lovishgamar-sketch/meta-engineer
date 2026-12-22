import QuorumCommitmentGate

/-! Phase 151: Overlap-commitment gate — a
single shared lodgement, not an identical
record, is what pins two presentations to the
same roster; disjoint records pin nothing
against each other.

Phase 150 proved uniqueness when two quorum
presentations share the *same* lodged record.
That hypothesis is stronger than the argument
needs: the proof only ever used one lodgement
present in both records. This phase proves
the sharp form. If any commitment `c` lies in
both records, the presented base and hash
agree (`quorum_shared_params_agree`) and the
rosters are identical
(`quorum_unique_of_shared`,
`quorum_unique_of_overlap`), whatever else
each record contains and whatever anchor each
presenter chose. Dropping lodgements cannot
unpin a presentation
(`quorum_of_subrecord`: any nonempty
subrecord is still a quorum record), adding
matching on-roster lodgements preserves it
(`quorum_extend`), and the literal overlap
of the two records is itself a quorum record
for both presentations
(`quorum_overlap_record`), reducing overlap
to Phase 150's same-record case.

Overlap is also exactly the boundary, proved
adversarially: two anchored rosters that
differ can each be fitted, after the fact,
with a singleton lodged record, and those
records are automatically disjoint — a shared
lodgement would force the rosters equal
(`disjoint_records_can_pin_different`).
Equivalently, quorum presentations of
different rosters always have disjoint
records (`quorum_disjoint_of_ne_roster`).
So the pin is neither "same record" (too
strong a hypothesis) nor "each side lodged
something" (no pin at all): it is precisely
one lodgement in common.

Honest scope: that the shared lodgement
really was lodged at that tick with a party
the experimenter does not control, that no
further commitment was lodged off-record, a
real uncontrolled clock, really independent
parties, complete lodged lists,
collision-resistant artefact hashes, a real
frontier baseline, and all Phase 130-150 TCB
remain benchmark TCB. `wideHash` is still a
toy polynomial fold, not a collision-
resistant digest. The v1 proposer is still
synthetic, not a frontier LLM, and no
lower-cost or superiority claim is made.
-/

/-- A commitment lodged in both records forces
    the two presentations to agree on the
    committed base and hash. -/
theorem quorum_shared_params_agree
    {t₁ t₂ b₁ b₂ hh₁ hh₂ : Nat}
    {r₁ r₂ : List Nat}
    {p₁ p₂ :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {e₁ e₂ : List IndexedEntry}
    {C₁ C₂ : List (Nat × Nat × Nat × Nat)}
    {c : Nat × Nat × Nat × Nat}
    (h₁ : quorumCommitmentVerdict t₁ b₁ hh₁
      r₁ p₁ e₁ C₁)
    (h₂ : quorumCommitmentVerdict t₂ b₂ hh₂
      r₂ p₂ e₂ C₂)
    (hc₁ : c ∈ C₁) (hc₂ : c ∈ C₂) :
    b₁ = b₂ ∧ hh₁ = hh₂ :=
  ⟨(h₁.2.2.2 c hc₁).2.1.symm.trans
      (h₂.2.2.2 c hc₂).2.1,
   (h₁.2.2.2 c hc₁).2.2.symm.trans
      (h₂.2.2.2 c hc₂).2.2⟩

/-- Headline: one shared lodgement pins two
    quorum presentations to the identical
    roster, even when the records, anchors,
    bases and hashes presented all differ.
    Phase 150's same-record uniqueness is the
    special case where the overlap is
    everything. -/
theorem quorum_unique_of_shared
    {t₁ t₂ b₁ b₂ hh₁ hh₂ : Nat}
    {r₁ r₂ : List Nat}
    {p₁ p₂ :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {e₁ e₂ : List IndexedEntry}
    {C₁ C₂ : List (Nat × Nat × Nat × Nat)}
    {c : Nat × Nat × Nat × Nat}
    (h₁ : quorumCommitmentVerdict t₁ b₁ hh₁
      r₁ p₁ e₁ C₁)
    (h₂ : quorumCommitmentVerdict t₂ b₂ hh₂
      r₂ p₂ e₂ C₂)
    (hc₁ : c ∈ C₁) (hc₂ : c ∈ C₂) : r₁ = r₂ := by
  obtain ⟨hb, hhash⟩ :=
    quorum_shared_params_agree h₁ h₂ hc₁ hc₂
  subst hb
  subst hhash
  exact length_free_unique h₁.1 h₂.1

/-- Overlap form: if the two lodged records
    have any commitment in common, the
    presented rosters are identical. -/
theorem quorum_unique_of_overlap
    {t₁ t₂ b₁ b₂ hh₁ hh₂ : Nat}
    {r₁ r₂ : List Nat}
    {p₁ p₂ :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {e₁ e₂ : List IndexedEntry}
    {C₁ C₂ : List (Nat × Nat × Nat × Nat)}
    (h₁ : quorumCommitmentVerdict t₁ b₁ hh₁
      r₁ p₁ e₁ C₁)
    (h₂ : quorumCommitmentVerdict t₂ b₂ hh₂
      r₂ p₂ e₂ C₂)
    (hover : ∃ c, c ∈ C₁ ∧ c ∈ C₂) : r₁ = r₂ := by
  obtain ⟨c, hc₁, hc₂⟩ := hover
  exact quorum_unique_of_shared h₁ h₂ hc₁ hc₂

/-- Contrapositive boundary: quorum
    presentations of different rosters have
    disjoint lodged records. Any common
    lodgement would have pinned them equal. -/
theorem quorum_disjoint_of_ne_roster
    {t₁ t₂ b₁ b₂ hh₁ hh₂ : Nat}
    {r₁ r₂ : List Nat}
    {p₁ p₂ :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {e₁ e₂ : List IndexedEntry}
    {C₁ C₂ : List (Nat × Nat × Nat × Nat)}
    (h₁ : quorumCommitmentVerdict t₁ b₁ hh₁
      r₁ p₁ e₁ C₁)
    (h₂ : quorumCommitmentVerdict t₂ b₂ hh₂
      r₂ p₂ e₂ C₂)
    (hne : r₁ ≠ r₂) :
    ∀ c ∈ C₁, c ∉ C₂ :=
  fun _c hc₁ hc₂ =>
    hne (quorum_unique_of_shared h₁ h₂ hc₁ hc₂)

/-- Dropping lodgements cannot unpin a
    presentation: any nonempty subrecord of a
    quorum record is itself a quorum record
    for the same presentation. -/
theorem quorum_of_subrecord
    {anchorTick committedBase committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {C C' : List (Nat × Nat × Nat × Nat)}
    (h : quorumCommitmentVerdict anchorTick
      committedBase committedHash roster
      parties entries C)
    (hne : C' ≠ [])
    (hsub : ∀ c ∈ C', c ∈ C) :
    quorumCommitmentVerdict anchorTick
      committedBase committedHash roster
      parties entries C' :=
  ⟨h.1, hne,
   fun c hc => h.2.2.1 c (hsub c hc),
   fun c hc => h.2.2.2 c (hsub c hc)⟩

/-- Adding lodgements preserves the claim,
    provided every added lodgement is
    on-roster, no later than the anchor, and
    lodges the presented base and hash. -/
theorem quorum_extend
    {anchorTick committedBase committedHash : Nat}
    {roster : List Nat}
    {parties :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {entries : List IndexedEntry}
    {C C' : List (Nat × Nat × Nat × Nat)}
    (h : quorumCommitmentVerdict anchorTick
      committedBase committedHash roster
      parties entries C)
    (hsuper : ∀ c ∈ C, c ∈ C')
    (hon : ∀ c ∈ C', c.1 ∈ roster)
    (hmatch : ∀ c ∈ C',
      c.2.1 ≤ anchorTick
      ∧ c.2.2.1 = committedBase
      ∧ c.2.2.2 = committedHash) :
    quorumCommitmentVerdict anchorTick
      committedBase committedHash roster
      parties entries C' := by
  obtain ⟨c, hc⟩ :=
    List.exists_mem_of_ne_nil C h.2.1
  exact ⟨h.1,
    List.ne_nil_of_mem (hsuper c hc), hon,
    hmatch⟩

/-- The literal overlap of two records is a
    quorum record for both presentations:
    overlap reduces to Phase 150's same-record
    case, with the shared part as the record. -/
theorem quorum_overlap_record
    {t₁ t₂ b₁ b₂ hh₁ hh₂ : Nat}
    {r₁ r₂ : List Nat}
    {p₁ p₂ :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {e₁ e₂ : List IndexedEntry}
    {C₁ C₂ : List (Nat × Nat × Nat × Nat)}
    {c : Nat × Nat × Nat × Nat}
    (h₁ : quorumCommitmentVerdict t₁ b₁ hh₁
      r₁ p₁ e₁ C₁)
    (h₂ : quorumCommitmentVerdict t₂ b₂ hh₂
      r₂ p₂ e₂ C₂)
    (hc₁ : c ∈ C₁) (hc₂ : c ∈ C₂) :
    quorumCommitmentVerdict t₁ b₁ hh₁ r₁ p₁ e₁
        (C₁.filter (fun d => decide (d ∈ C₂)))
      ∧ quorumCommitmentVerdict t₂ b₂ hh₂
        r₂ p₂ e₂
        (C₁.filter (fun d => decide (d ∈ C₂))) := by
  have hmem :
      c ∈ C₁.filter (fun d => decide (d ∈ C₂)) :=
    List.mem_filter.mpr
      ⟨hc₁, decide_eq_true hc₂⟩
  have hne :
      C₁.filter (fun d => decide (d ∈ C₂)) ≠ [] :=
    List.ne_nil_of_mem hmem
  constructor
  · exact quorum_of_subrecord h₁ hne
      (fun d hd => (List.mem_filter.mp hd).1)
  · exact quorum_of_subrecord h₂ hne
      (fun d hd =>
        of_decide_eq_true
          (List.mem_filter.mp hd).2)

/-- Adversarial boundary: overlap is
    load-bearing. Two anchored rosters that
    differ can each be fitted after the fact
    with a singleton lodged record (Phase
    149's posthoc fit, lodged at tick 0 by a
    roster party), and the two records are
    disjoint — so "each side lodged
    something" pins nothing against the other
    side. Only a lodgement in common does. -/
theorem disjoint_records_can_pin_different
    {t₁ t₂ : Nat} {r₁ r₂ : List Nat}
    {p₁ p₂ :
      List (Nat × List (Nat × List (Nat × Nat)))}
    {e₁ e₂ : List IndexedEntry}
    (h₁ : anchoredRosterVerdict t₁ r₁ p₁ e₁)
    (h₂ : anchoredRosterVerdict t₂ r₂ p₂ e₂)
    (hne : r₁ ≠ r₂) :
    ∃ b₁ hh₁ b₂ hh₂ : Nat,
    ∃ C₁ C₂ : List (Nat × Nat × Nat × Nat),
      quorumCommitmentVerdict t₁ b₁ hh₁
          r₁ p₁ e₁ C₁
      ∧ quorumCommitmentVerdict t₂ b₂ hh₂
          r₂ p₂ e₂ C₂
      ∧ ∀ c ∈ C₁, c ∉ C₂ := by
  obtain ⟨b₁, hh₁, hf₁⟩ :=
    length_free_posthoc_fittable h₁
  obtain ⟨b₂, hh₂, hf₂⟩ :=
    length_free_posthoc_fittable h₂
  obtain ⟨x₁, hx₁⟩ : ∃ x, x ∈ r₁ := by
    cases hr : r₁ with
    | nil =>
        exact absurd (hr ▸ h₁)
          anchored_roster_empty_roster_fails
    | cons x xs => exact ⟨x, by simp⟩
  obtain ⟨x₂, hx₂⟩ : ∃ x, x ∈ r₂ := by
    cases hr : r₂ with
    | nil =>
        exact absurd (hr ▸ h₂)
          anchored_roster_empty_roster_fails
    | cons x xs => exact ⟨x, by simp⟩
  refine ⟨b₁, hh₁, b₂, hh₂,
    [(x₁, 0, b₁, hh₁)], [(x₂, 0, b₂, hh₂)],
    single_lodgement_suffices hf₁ hx₁
      (Nat.zero_le t₁) rfl rfl,
    single_lodgement_suffices hf₂ hx₂
      (Nat.zero_le t₂) rfl rfl, ?_⟩
  intro c hc₁ hc₂
  simp at hc₁ hc₂
  subst hc₁
  have hb : b₁ = b₂ := by
    have := congrArg (fun d => d.2.2.1) hc₂
    simpa using this
  have hhash : hh₁ = hh₂ := by
    have := congrArg (fun d => d.2.2.2) hc₂
    simpa using this
  subst hb
  subst hhash
  exact hne (length_free_unique hf₁ hf₂)

/-- Concretely: the Phase 148 registry
    presented with the full two-party record
    and again with only party 2's lodgement
    share that lodgement, so the overlap
    theorem pins both to `[1, 2]`; the
    party-1-only subrecord is still a quorum
    record, and extending it back to the full
    record preserves the claim. -/
theorem overlap_commitment_concrete :
    ∃ entries : List IndexedEntry,
      quorumCommitmentVerdict 0 100 70203 [1, 2]
          [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])]
          entries
          [(1, 0, 100, 70203), (2, 0, 100, 70203)]
      ∧ quorumCommitmentVerdict 0 100 70203
          [1, 2]
          [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])]
          entries
          [(2, 0, 100, 70203)]
      ∧ quorumCommitmentVerdict 0 100 70203
          [1, 2]
          [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])]
          entries
          [(1, 0, 100, 70203)] := by
  obtain ⟨entries, h148, -, -, -⟩ :=
    length_free_concrete
  have hsingle :
      quorumCommitmentVerdict 0 100 70203 [1, 2]
          [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])]
          entries [(1, 0, 100, 70203)] :=
    single_lodgement_suffices h148 (by decide)
      (by decide) rfl rfl
  have hfull :
      quorumCommitmentVerdict 0 100 70203 [1, 2]
          [(1, [(0, [(0, 101), (1, 102)])]),
           (2, [(0, [(0, 101), (1, 102)])])]
          entries
          [(1, 0, 100, 70203),
           (2, 0, 100, 70203)] :=
    quorum_extend hsingle
      (by intro c hc; simp at hc; subst hc; simp)
      (by intro c hc; simp at hc; rcases hc with
          rfl | rfl <;> decide)
      (by intro c hc; simp at hc; rcases hc with
          rfl | rfl <;> exact ⟨by decide, rfl, rfl⟩)
  refine ⟨entries, hfull,
    single_lodgement_suffices h148 (by decide)
      (by decide) rfl rfl,
    hsingle⟩
