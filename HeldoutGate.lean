import SegmentChainGate

/-! Phase 128: Held-out gate — a passing verdict is
not quotable if the tasks it was earned on leaked
into tuning, or if its accepted count was padded by
counting the same task repeatedly.

Phases 124-127 fixed the pass line, the only fair
comparison, and N-segment aggregation. None of them
said anything about *which tasks* the accepted work
was on. A run tuned on the very tasks it is then
scored on, or one that counts one easy task a
thousand times, passes every earlier verdict while
measuring nothing held out — the exact failure the
measurable claim ("held out", same tasks, same
budget) exists to exclude.

This phase adds the missing clause as one predicate.
`heldoutVerdict k tuning heldout acceptedTasks sc`
requires: the Phase 124 verdict, tuning and held-out
task lists disjoint (`disjointTasks`), the accepted
tasks distinct (`List.Nodup`), every accepted task
actually in the held-out list, and the accepted
count exactly the number of distinct accepted tasks.
Headline consequences, all proved: the floor can
never exceed the number of held-out tasks
(`heldout_floor_le_length`), so a floor-1000 claim
needs at least 1,000 distinct held-out tasks behind
it; any overlap between tuning and held-out kills
the verdict however clean the score
(`overlap_fails_heldout`); an accepted task outside
the held-out list kills it
(`accepted_outside_heldout_fails`); and padding the
accepted column past the distinct-task count kills
it (`padded_accepted_fails`). Disjointness is
symmetric and survives shrinking either list
(`disjointTasks_symm`, `disjointTasks_of_subset`),
and the predicate composes with Phase 127: a linked
chain of passing segments whose total accepted work
is witnessed by distinct held-out tasks, disjoint
from tuning, is a held-out pass at the summed floor
(`chain_heldout_verdict`).

Honest scope: task identity here is a `Nat` label.
That two labels denote genuinely different tasks,
that the accepted-task list faithfully records what
the run completed, that tuning never saw held-out
*content* under a different label, and that the
sealed measure and oracle are independent, all
remain benchmark TCB — this phase proves the
bookkeeping cannot be gamed once labels are honest,
not that the labels are honest. The v1 proposer is
still synthetic, not a frontier LLM, and no
lower-cost or superiority claim is made.
-/

/-- No task appears on both sides: tuning never
    touches a held-out task, by label. -/
def disjointTasks (tuning heldout : List Nat) :
    Prop :=
  ∀ t ∈ tuning, t ∉ heldout

/-- The quotable held-out pass: Phase 124 verdict,
    disjoint tuning/held-out lists, and the accepted
    count witnessed by that many distinct tasks, all
    drawn from the held-out list. -/
def heldoutVerdict (k : Nat)
    (tuning heldout acceptedTasks : List Nat)
    (sc : BenchScore) : Prop :=
  benchVerdict k sc
  ∧ disjointTasks tuning heldout
  ∧ acceptedTasks.Nodup
  ∧ (∀ t ∈ acceptedTasks, t ∈ heldout)
  ∧ acceptedTasks.length = sc.accepted

/-- A held-out pass is in particular a Phase 124
    pass: the new clauses only ever strengthen. -/
theorem heldout_verdict_bench {k : Nat}
    {tuning heldout acceptedTasks : List Nat}
    {sc : BenchScore}
    (h : heldoutVerdict k tuning heldout
      acceptedTasks sc) :
    benchVerdict k sc :=
  h.1

/-- Accepted work is bounded by the number of
    held-out tasks: distinct accepted tasks drawn
    from the held-out list cannot outnumber it. -/
theorem heldout_accepted_le_length {k : Nat}
    {tuning heldout acceptedTasks : List Nat}
    {sc : BenchScore}
    (h : heldoutVerdict k tuning heldout
      acceptedTasks sc) :
    sc.accepted ≤ heldout.length := by
  have hle := List.Nodup.length_le_of_subset h.2.2.1
    h.2.2.2.1
  have hlen := h.2.2.2.2
  omega

/-- Headline bound: the floor itself cannot exceed
    the held-out task count. A floor-1000 held-out
    claim needs ≥ 1,000 distinct held-out tasks;
    no relabelling of a small set reaches it. -/
theorem heldout_floor_le_length {k : Nat}
    {tuning heldout acceptedTasks : List Nat}
    {sc : BenchScore}
    (h : heldoutVerdict k tuning heldout
      acceptedTasks sc) :
    k ≤ heldout.length :=
  Nat.le_trans h.1.1 (heldout_accepted_le_length h)

/-- Leakage kills the verdict: one task on both the
    tuning and held-out lists, and no score, however
    clean, is a held-out pass. -/
theorem overlap_fails_heldout {k t : Nat}
    {tuning heldout acceptedTasks : List Nat}
    {sc : BenchScore}
    (ht : t ∈ tuning) (hh : t ∈ heldout) :
    ¬ heldoutVerdict k tuning heldout
      acceptedTasks sc :=
  fun h => h.2.1 t ht hh

/-- Work off the held-out list does not count: an
    accepted task that is not a held-out task kills
    the verdict. -/
theorem accepted_outside_heldout_fails {k t : Nat}
    {tuning heldout acceptedTasks : List Nat}
    {sc : BenchScore}
    (ha : t ∈ acceptedTasks) (hh : t ∉ heldout) :
    ¬ heldoutVerdict k tuning heldout
      acceptedTasks sc :=
  fun h => hh (h.2.2.2.1 t ha)

/-- Padding kills the verdict: an accepted column
    larger than the distinct accepted-task witness
    is not a held-out pass at any floor. -/
theorem padded_accepted_fails {k : Nat}
    {tuning heldout acceptedTasks : List Nat}
    {sc : BenchScore}
    (hpad : acceptedTasks.length < sc.accepted) :
    ¬ heldoutVerdict k tuning heldout
      acceptedTasks sc :=
  fun h => by
    have hlen := h.2.2.2.2
    omega

/-- Disjointness is symmetric: neither side may
    contain the other's tasks. -/
theorem disjointTasks_symm
    {tuning heldout : List Nat}
    (h : disjointTasks tuning heldout) :
    disjointTasks heldout tuning :=
  fun t ht htu => h t htu ht

/-- Shrinking either list keeps disjointness:
    dropping tuning tasks, or retiring held-out
    tasks, cannot create leakage. -/
theorem disjointTasks_of_subset
    {tuning tuning' heldout heldout' : List Nat}
    (h : disjointTasks tuning heldout)
    (ht : ∀ t ∈ tuning', t ∈ tuning)
    (hh : ∀ t ∈ heldout', t ∈ heldout) :
    disjointTasks tuning' heldout' :=
  fun t ht' hh' => h t (ht t ht') (hh t hh')

/-- Tuning on nothing leaks nothing, and an empty
    held-out list is disjoint from any tuning list —
    but by `heldout_floor_le_length` it passes no
    positive floor, so emptiness buys nothing. -/
theorem disjointTasks_nil_left
    (heldout : List Nat) :
    disjointTasks [] heldout :=
  fun t ht => by simp at ht

theorem disjointTasks_nil_right
    (tuning : List Nat) :
    disjointTasks tuning [] :=
  fun t _ ht => by simp at ht

/-- Composition with Phase 127: a linked chain whose
    every segment passes floor `k`, whose summed
    accepted work is witnessed by distinct held-out
    tasks disjoint from tuning, is a held-out pass
    at the summed floor `l.length * k`. This is the
    quotable shape of a long held-out claim. -/
theorem chain_heldout_verdict {k s : Nat}
    {l : List BenchScore}
    {tuning heldout acceptedTasks : List Nat}
    (hlink : chainLinked s l)
    (hall : ∀ a ∈ l, benchVerdict k a)
    (hdisj : disjointTasks tuning heldout)
    (hnodup : acceptedTasks.Nodup)
    (hsub : ∀ t ∈ acceptedTasks, t ∈ heldout)
    (hlen : acceptedTasks.length
      = (chainScore s l).accepted) :
    heldoutVerdict (l.length * k) tuning heldout
      acceptedTasks (chainScore s l) :=
  ⟨chain_verdict hlink hall, hdisj, hnodup, hsub,
    hlen⟩

/-- Concretely: tuning on tasks {1, 2}, held out
    {3, 4, 5}, two distinct held-out tasks accepted
    cleanly within budget passes floor 2 — while the
    same clean score with task 3 also in tuning
    (leakage), or with the accepted column padded to
    4 against a 3-task held-out list, passes the
    plain Phase 124 verdict yet is no held-out pass.
    The earlier verdict alone cannot tell these
    apart; this predicate can. -/
theorem heldout_gate_concrete :
    heldoutVerdict 2 [1, 2] [3, 4, 5] [3, 4]
        ⟨2, 2, 0, 4, 10, 10, 15⟩
    ∧ benchVerdict 2 ⟨2, 2, 0, 4, 10, 10, 15⟩
    ∧ ¬ heldoutVerdict 2 [1, 3] [3, 4, 5] [3, 4]
        ⟨2, 2, 0, 4, 10, 10, 15⟩
    ∧ benchVerdict 4 ⟨4, 4, 0, 4, 10, 10, 15⟩
    ∧ ¬ heldoutVerdict 4 [1, 2] [3, 4, 5] [3, 4, 5]
        ⟨4, 4, 0, 4, 10, 10, 15⟩ := by
  refine ⟨⟨⟨by decide, rfl, by decide, by decide,
      by decide⟩, ?_, by decide, ?_, rfl⟩,
    ⟨by decide, rfl, by decide, by decide,
      by decide⟩, ?_,
    ⟨by decide, rfl, by decide, by decide,
      by decide⟩, ?_⟩
  · intro t ht
    simp at ht ⊢
    omega
  · intro t ht
    simp at ht ⊢
    omega
  · exact overlap_fails_heldout (t := 3) (by simp) (by simp)
  · exact padded_accepted_fails (by decide)
