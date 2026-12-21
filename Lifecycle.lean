import Trace

/-- Phase 22: lifecycle invariants (Gemini design). -/
def VelBounded (s : FullArenaState) : Prop :=
  -50 <= s.arena.player.vel.x ∧ s.arena.player.vel.x <= 50 ∧
  -50 <= s.arena.player.vel.y ∧ s.arena.player.vel.y <= 50

structure LifecycleValid (s : FullArenaState) : Prop where
  valid : ValidArena2D s
  safePos : SafePoint s.arena.player.pos
  velBound : VelBounded s
  orbSafe : SafePoint s.orbPos

theorem terminal_absorbing {s : FullArenaState}
    (h : s.status = .won ∨ s.status = .gameOver) (a b c d : Int) :
    stepFullArena s a b c d = s := terminal_state_frozen h a b c d

theorem runFull_terminal_absorbing :
    ∀ (inputs : List (Int × Int × Int × Int)) (s : FullArenaState),
    (s.status = .won ∨ s.status = .gameOver) -> runFull s inputs = s := by
  intro inputs
  induction inputs with
  | nil => intro s _; rfl
  | cons i rest ih =>
      intro s h
      obtain ⟨a, b, c, d⟩ := i
      show runFull (stepFullArena s a b c d) rest = s
      rw [terminal_state_frozen h a b c d]
      exact ih s h

theorem runFull_score_mono :
    ∀ (inputs : List (Int × Int × Int × Int)) (s : FullArenaState),
    ValidArena2D s -> s.score <= (runFull s inputs).score := by
  intro inputs
  induction inputs with
  | nil => intro s _; exact Int.le_refl _
  | cons i rest ih =>
      intro s hvalid
      obtain ⟨a, b, c, d⟩ := i
      show s.score <= (runFull (stepFullArena s a b c d) rest).score
      exact Int.le_trans (score_monotonic hvalid a b c d)
        (ih _ (stepArena2D_full_preserves_valid hvalid a b c d))

theorem velBounded_of_valid {s : FullArenaState} (h : ValidArena2D s) :
    VelBounded s := by
  obtain ⟨⟨_, _, _, _, v1, v2, v3, v4, _, _⟩, _⟩ := h.1
  exact ⟨v1, v2, v3, v4⟩

theorem orbSafe_of_valid {s : FullArenaState} (h : ValidArena2D s)
    (horb : s.orbPos ∈ orbRespawnTable) : SafePoint s.orbPos :=
  orb_respawns_safe s.orbPos horb

theorem reachable_lifecycle_valid {s : FullArenaState}
    (h : Reachable initFullState s)
    (horb : s.orbPos ∈ orbRespawnTable) : LifecycleValid s := by
  obtain ⟨hvalid, hsafe⟩ := reachable_player_safe initFullState_valid h
  exact ⟨hvalid, hsafe, velBounded_of_valid hvalid,
         orbSafe_of_valid hvalid horb⟩

#check runFull_terminal_absorbing
#check runFull_score_mono
#check reachable_lifecycle_valid
