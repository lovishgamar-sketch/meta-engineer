import ProofGateBench

/-! Phase 30: verified Skill Library.

Design principle (Gödel Foundry / ProofGate): **neural proposes,
Lean kernel disposes**, with a frozen root of trust. Earlier phases
gate each individual proposal at run time. This phase adds the
missing piece for reuse: a *skill library* where every accepted
skill is proof-carrying.

A `Skill α P` bundles a named state transformer together with a
machine-checked proof that it preserves the invariant `P`. Because
the proof travels inside the skill value itself, reusing a skill
needs no trust in whoever proposed it, however it was found, or
how many times it has been reused: the Lean kernel has already
checked the preservation proof once, at acceptance time, and that
check covers every future application.

Consequences proved in this file:

* Any program — any list of skill names, of any length, over any
  library — preserves `P` (`runSkills_preserves`). Unknown names
  are harmless no-ops, never errors that corrupt state.
* The library is append-only in effect: growing it never changes
  what an existing program step does
  (`applyNamed_append_of_found`). Old programs keep their meaning
  as new skills are accepted.
* Any gated proposal from Phase 29 can be accepted as a reusable
  skill (`skillFromGate`), so the gate and the library compose:
  propose → gate → accept → reuse forever.
* A concrete banking instance (`bankingLibrary`) shows the pattern
  on the Phase 26 domain.

Honest scope: a skill guarantees exactly its stated invariant `P`
and nothing more. It says nothing about whether the skill is
useful, optimal, fair, or preserves any *other* property. Choosing
a good `P` remains the constitution's job; this file only makes
preservation of the chosen `P` free to reuse.
-/

/-- A proof-carrying skill: a named state transformer bundled with
    a kernel-checked proof that it preserves invariant `P`.
    Acceptance to a library is therefore trust-free — the proof is
    part of the value. -/
structure Skill (α : Type) (P : α -> Prop) where
  name : String
  step : α -> α
  preserves : ∀ s, P s -> P (step s)

/-- A skill library is just a list of proof-carrying skills over a
    shared state type and invariant. -/
abbrev SkillLibrary (α : Type) (P : α -> Prop) := List (Skill α P)

/-- Look a skill up by name. First match wins, which is what makes
    append-only growth safe: later additions can never shadow an
    existing name. -/
def findSkill {α : Type} {P : α -> Prop} :
    SkillLibrary α P -> String -> Option (Skill α P)
  | [], _ => none
  | sk :: rest, name =>
      if sk.name = name then some sk else findSkill rest name

/-- A found skill really is a member of the library it was found
    in — lookup cannot invent skills. -/
theorem findSkill_mem {α : Type} {P : α -> Prop}
    {lib : SkillLibrary α P} {name : String} {sk : Skill α P}
    (h : findSkill lib name = some sk) : sk ∈ lib := by
  induction lib with
  | nil => simp [findSkill] at h
  | cons hd tl ih =>
      by_cases hc : hd.name = name
      · simp [findSkill, hc] at h
        simp [h]
      · simp [findSkill, hc] at h
        exact List.mem_cons_of_mem hd (ih h)

/-- A found skill's name matches the query — lookup cannot return
    a differently-named skill. -/
theorem findSkill_name {α : Type} {P : α -> Prop}
    {lib : SkillLibrary α P} {name : String} {sk : Skill α P}
    (h : findSkill lib name = some sk) : sk.name = name := by
  induction lib with
  | nil => simp [findSkill] at h
  | cons hd tl ih =>
      by_cases hc : hd.name = name
      · simp [findSkill, hc] at h
        rw [← h]; exact hc
      · simp [findSkill, hc] at h
        exact ih h

/-- Apply a skill by name. An unknown name is the identity:
    programs mentioning not-yet-registered (or removed) skills
    degrade to no-ops instead of failing. -/
def applyNamed {α : Type} {P : α -> Prop}
    (lib : SkillLibrary α P) (name : String) (s : α) : α :=
  match findSkill lib name with
  | some sk => sk.step s
  | none => s

/-- One named step always preserves `P`, for any library and any
    name — known names by the skill's bundled proof, unknown
    names because they change nothing. -/
theorem applyNamed_preserves {α : Type} {P : α -> Prop}
    (lib : SkillLibrary α P) (name : String) (s : α) (h : P s) :
    P (applyNamed lib name s) := by
  unfold applyNamed
  cases hf : findSkill lib name with
  | none => exact h
  | some sk => exact sk.preserves s h

/-- Unknown skill names are exact no-ops. -/
theorem unknown_skill_noop {α : Type} {P : α -> Prop}
    {lib : SkillLibrary α P} {name : String} (s : α)
    (h : findSkill lib name = none) :
    applyNamed lib name s = s := by
  unfold applyNamed
  rw [h]

/-- The identity skill: always available, preserves everything. -/
def identitySkill {α : Type} {P : α -> Prop} : Skill α P where
  name := "identity"
  step := id
  preserves := fun _ h => h

theorem identitySkill_step {α : Type} {P : α -> Prop} (s : α) :
    (identitySkill (α := α) (P := P)).step s = s :=
  rfl

/-- Sequential composition of skills is itself a skill: names
    concatenate and preservation composes. This is how compound
    skills are built from accepted ones without new proof work
    beyond the components'. -/
def composeSkill {α : Type} {P : α -> Prop}
    (first second : Skill α P) : Skill α P where
  name := first.name ++ ">>" ++ second.name
  step := fun s => second.step (first.step s)
  preserves := fun s h =>
    second.preserves _ (first.preserves s h)

/-- The composed skill's step is definitionally "first, then
    second" — no hidden behaviour. -/
theorem composeSkill_step {α : Type} {P : α -> Prop}
    (first second : Skill α P) (s : α) :
    (composeSkill first second).step s =
      second.step (first.step s) :=
  rfl

theorem composeSkill_name {α : Type} {P : α -> Prop}
    (first second : Skill α P) :
    (composeSkill first second).name =
      first.name ++ ">>" ++ second.name :=
  rfl

/-- Run a program: a list of skill names applied left to right. -/
def runSkills {α : Type} {P : α -> Prop} (lib : SkillLibrary α P) :
    α -> List String -> α
  | s, [] => s
  | s, name :: rest => runSkills lib (applyNamed lib name s) rest

/-- Headline theorem: ANY program — any list of names, of any
    length, over any library — preserves `P`. 1,000 dependent
    skill applications or 1,000,000: the proof is by induction on
    the program, so length does not matter, and no trust in the
    proposer of the program is needed. -/
theorem runSkills_preserves {α : Type} {P : α -> Prop}
    (lib : SkillLibrary α P) :
    ∀ (names : List String) (s : α), P s ->
    P (runSkills lib s names) := by
  intro names
  induction names with
  | nil => intro s h; exact h
  | cons name rest ih =>
      intro s h
      exact ih _ (applyNamed_preserves lib name s h)

/-- Append-only growth, lookup level: if a name already resolves
    in `lib`, appending more skills cannot change what it
    resolves to. First-match lookup makes shadowing impossible. -/
theorem findSkill_append_of_found {α : Type} {P : α -> Prop}
    {lib extra : SkillLibrary α P} {name : String} {sk : Skill α P}
    (h : findSkill lib name = some sk) :
    findSkill (lib ++ extra) name = some sk := by
  induction lib with
  | nil => simp [findSkill] at h
  | cons hd tl ih =>
      by_cases hc : hd.name = name
      · simp [findSkill, hc] at h ⊢
        exact h
      · simp [findSkill, hc] at h ⊢
        exact ih h

/-- Append-only growth, program level: growing the library never
    changes what an existing program step does. Programs written
    against yesterday's library keep their exact meaning in
    tomorrow's larger library. -/
theorem applyNamed_append_of_found {α : Type} {P : α -> Prop}
    {lib extra : SkillLibrary α P} {name : String} {sk : Skill α P}
    (h : findSkill lib name = some sk) (s : α) :
    applyNamed (lib ++ extra) name s = applyNamed lib name s := by
  unfold applyNamed
  rw [h, findSkill_append_of_found h]

/-- Append-only growth, whole-program level: if every name in a
    program already resolves in `lib`, running it against the
    grown library `lib ++ extra` gives exactly the same final
    state. Library growth is backward-compatible for all existing
    programs, not just single steps. -/
theorem runSkills_append_of_all_found {α : Type} {P : α -> Prop}
    {lib extra : SkillLibrary α P} :
    ∀ (names : List String) (s : α),
    (∀ name ∈ names, ∃ sk, findSkill lib name = some sk) ->
    runSkills (lib ++ extra) s names = runSkills lib s names := by
  intro names
  induction names with
  | nil => intro s _; rfl
  | cons name rest ih =>
      intro s hall
      obtain ⟨sk, hsk⟩ := hall name List.mem_cons_self
      have hstep : applyNamed (lib ++ extra) name s =
          applyNamed lib name s :=
        applyNamed_append_of_found hsk s
      show runSkills (lib ++ extra) (applyNamed (lib ++ extra) name s) rest =
        runSkills lib (applyNamed lib name s) rest
      rw [hstep]
      exact ih _ (fun n hn => hall n (List.mem_cons_of_mem name hn))

/-- ProofGate bridge: any gated proposal (Phase 29) can be
    accepted into the library as a reusable verified skill. The
    gate's one-step soundness proof becomes the skill's bundled
    preservation proof, so a proposal that passed the gate once
    can be replayed by name forever without re-trusting its
    proposer. -/
def skillFromGate {α P : Type} (sys : GateSystem α P) (p : P)
    (name : String) : Skill α (fun s => sys.invariant s = true) where
  name := name
  step := fun s => stepGated sys s p
  preserves := fun s h => stepGated_preserves sys s p h

theorem skillFromGate_step {α P : Type} (sys : GateSystem α P)
    (p : P) (name : String) (s : α) :
    (skillFromGate sys p name).step s = stepGated sys s p :=
  rfl

/-! ### Concrete instance: banking skills (Phase 26 domain) -/

/-- Deposit as a reusable skill, preserving non-negative balance
    via the Phase 26 preservation proof. -/
def depositSkill (n : Int) :
    Skill Account (fun a => 0 <= a.balance) where
  name := s!"deposit {n}"
  step := fun a => stepAccount a (.deposit n)
  preserves := fun _a h => balance_nonneg_preserved h (.deposit n)

/-- Withdraw as a reusable skill, preserving non-negative balance
    via the Phase 26 preservation proof. Overdrawing is already a
    no-op inside `stepAccount`; the skill proof covers all cases. -/
def withdrawSkill (n : Int) :
    Skill Account (fun a => 0 <= a.balance) where
  name := s!"withdraw {n}"
  step := fun a => stepAccount a (.withdraw n)
  preserves := fun _a h => balance_nonneg_preserved h (.withdraw n)

/-- A starter banking library. New denominations can be appended
    freely; `applyNamed_append_of_found` guarantees existing
    programs are unaffected. -/
def bankingLibrary : SkillLibrary Account (fun a => 0 <= a.balance) :=
  [depositSkill 100, withdrawSkill 50, identitySkill]

/-- Corollary: any named program over the banking library, run
    from a non-negative balance, ends non-negative — including
    programs with unknown names mixed in. -/
theorem banking_runSkills_nonneg (names : List String) (a : Account)
    (h : 0 <= a.balance) :
    0 <= (runSkills bankingLibrary a names).balance :=
  runSkills_preserves bankingLibrary names a h

/-- Non-vacuity: known banking skills do real work by name. -/
example :
    runSkills bankingLibrary ⟨200, false⟩
      ["deposit 100", "withdraw 50"] = ⟨250, false⟩ := by
  decide

/-- Unknown names inside a banking program are harmless no-ops. -/
example :
    runSkills bankingLibrary ⟨200, false⟩
      ["deposit 100", "launch-missiles", "withdraw 50"] =
      ⟨250, false⟩ := by
  decide

#check @Skill
#check @findSkill_mem
#check @findSkill_name
#check @applyNamed_preserves
#check @unknown_skill_noop
#check @composeSkill_step
#check @runSkills_preserves
#check @findSkill_append_of_found
#check @applyNamed_append_of_found
#check @skillFromGate
#check @banking_runSkills_nonneg

#print axioms runSkills_preserves
#print axioms applyNamed_append_of_found
