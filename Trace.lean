import Refinement

/-- Phase 21: trace recorder + all-safe theorem (differential oracle in diff_verify.py). -/
structure TraceRow where
  tick : Nat
  posX : Int
  posY : Int
  score : Int
  status : GameStatus
deriving Repr, DecidableEq

def snapshot (tick : Nat) (s : FullArenaState) : TraceRow where
  tick := tick
  posX := s.arena.player.pos.x
  posY := s.arena.player.pos.y
  score := s.score
  status := s.status

def runAndRecord : Nat -> FullArenaState ->
    List (Int × Int × Int × Int) -> List TraceRow
  | tick, s, [] => [snapshot tick s]
  | tick, s, (a, b, c, d) :: rest =>
      snapshot tick s ::
        runAndRecord (tick + 1) (stepFullArena s a b c d) rest

theorem runAndRecord_all_safe : ∀ (inputs : List (Int × Int × Int × Int))
    (tick : Nat) (s : FullArenaState),
    ValidArena2D s -> SafePoint s.arena.player.pos ->
    ∀ r ∈ runAndRecord tick s inputs, SafePoint ⟨r.posX, r.posY⟩ := by
  intro inputs
  induction inputs with
  | nil =>
      intro tick s _ hsafe r hr
      simp [runAndRecord, snapshot] at hr
      subst hr; exact hsafe
  | cons i rest ih =>
      intro tick s hvalid hsafe r hr
      obtain ⟨a, b, c, d⟩ := i
      simp only [runAndRecord, List.mem_cons] at hr
      cases hr with
      | inl h =>
          subst h; exact hsafe
      | inr h =>
          exact ih (tick + 1) (stepFullArena s a b c d)
            (stepArena2D_full_preserves_valid hvalid a b c d)
            (stepFullArena_preserves_safe hvalid hsafe a b c d) r h

#check runAndRecord_all_safe
