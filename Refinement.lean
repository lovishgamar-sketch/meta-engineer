import Safety
import Reachability

/-- Phase 20: lift safe-zone invariant onto real stepFullArena + traces. -/
theorem resolveAll_pos_cases : ∀ (rs : List Rect) {prev e : Entity2D},
    (resolveAll prev e rs).pos = prev.pos ∨
    ((resolveAll prev e rs).pos = e.pos ∧
     ∀ r ∈ rs, pointInRect e.pos r = false) := by
  intro rs
  induction rs with
  | nil => intro prev e; exact Or.inr ⟨rfl, fun r hr => by simp at hr⟩
  | cons r rs ih =>
      intro prev e
      show (resolveAll prev (resolveObstacle prev e r) rs).pos = prev.pos ∨ _
      by_cases hc : pointInRect e.pos r = true
      · have hpos : (resolveObstacle prev e r).pos = prev.pos := by
          unfold resolveObstacle; simp [hc]
        cases ih (prev := prev) (e := resolveObstacle prev e r) with
        | inl h => exact Or.inl h
        | inr h => exact Or.inl (by rw [h.1, hpos])
      · have hfalse : pointInRect e.pos r = false := by
          cases h : pointInRect e.pos r with
          | false => rfl
          | true => exact absurd h hc
        have heq : resolveObstacle prev e r = e := by
          unfold resolveObstacle; simp [hfalse]
        cases ih (prev := prev) (e := resolveObstacle prev e r) with
        | inl h => exact Or.inl h
        | inr h =>
            refine Or.inr ⟨?_, fun q hq => ?_⟩
            · show (resolveAll prev (resolveObstacle prev e r) rs).pos = e.pos
              rw [h.1, heq]
            · cases List.mem_cons.mp hq with
              | inl hqr => subst hqr; exact hfalse
              | inr hqrs =>
                  have := h.2 q hqrs
                  rw [heq] at this
                  exact this

theorem stepArena2D_preserves_safe {a : ArenaState}
    (ha : ValidArena a) (hsafe : SafePoint a.player.pos)
    (pax pay hax hay : Int) :
    SafePoint (stepArena2D a pax pay hax hay).player.pos := by
  have hvalid := stepArena2D_preserves_valid ha pax pay hax hay
  obtain ⟨b1, b2, b3, b4, _, _, _, _, _, _⟩ := hvalid.1
  refine ⟨b1, b2, b3, b4, fun r hr => ?_⟩
  have hpos : (stepArena2D a pax pay hax hay).player.pos =
      (resolveAll a.player (stepEntity2D a.player pax pay 0)
        defaultObstacles).pos := by
    unfold stepArena2D
    by_cases hc : decide (Int.natAbs
        ((resolveAll a.player (stepEntity2D a.player pax pay 0) defaultObstacles).pos.x -
         (resolveAll a.hazard (stepEntity2D a.hazard hax hay 0) defaultObstacles).pos.x) <= 35 ∧
        Int.natAbs
        ((resolveAll a.player (stepEntity2D a.player pax pay 0) defaultObstacles).pos.y -
         (resolveAll a.hazard (stepEntity2D a.hazard hax hay 0) defaultObstacles).pos.y) <= 35) <;> simp [hc]
  rw [hpos]
  cases resolveAll_pos_cases defaultObstacles
      (prev := a.player) (e := stepEntity2D a.player pax pay 0) with
  | inl h => rw [h]; exact hsafe.2.2.2.2 r hr
  | inr h => rw [h.1]; exact h.2 r hr

theorem stepFullArena_preserves_safe {s : FullArenaState}
    (hs : ValidArena2D s) (hsafe : SafePoint s.arena.player.pos)
    (pax pay hax hay : Int) :
    SafePoint (stepFullArena s pax pay hax hay).arena.player.pos := by
  unfold stepFullArena
  by_cases hst : s.status = .playing
  · have hb : (s.status != .playing) = false := by simp [hst]
    simp only [hb, Bool.false_eq_true, ite_false]
    exact stepArena2D_preserves_safe hs.1 hsafe pax pay hax hay
  · have hb : (s.status != .playing) = true := by
      cases hs2 : s.status <;> simp_all
    simp [hb]
    exact hsafe

inductive Reachable (init : FullArenaState) : FullArenaState -> Prop where
  | init : Reachable init init
  | step {s : FullArenaState} (h : Reachable init s)
      (a b c d : Int) : Reachable init (stepFullArena s a b c d)

theorem reachable_player_safe {s : FullArenaState}
    (hvalid : ValidArena2D initFullState)
    (h : Reachable initFullState s) :
    ValidArena2D s ∧ SafePoint s.arena.player.pos := by
  induction h with
  | init => exact ⟨hvalid, spawn_safe⟩
  | step _ a b c d ih =>
      exact ⟨stepArena2D_full_preserves_valid ih.1 a b c d,
             stepFullArena_preserves_safe ih.1 ih.2 a b c d⟩

theorem runTrace_preserves_safe (s : FullArenaState)
    (inputs : List (Int × Int × Int × Int))
    (hvalid : ValidArena2D s) (hsafe : SafePoint s.arena.player.pos) :
    SafePoint (runFull s inputs).arena.player.pos := by
  induction inputs generalizing s with
  | nil => exact hsafe
  | cons i rest ih =>
      obtain ⟨a, b, c, d⟩ := i
      show SafePoint (runFull (stepFullArena s a b c d) rest).arena.player.pos
      exact ih _ (stepArena2D_full_preserves_valid hvalid a b c d)
        (stepFullArena_preserves_safe hvalid hsafe a b c d)

theorem initFullState_valid : ValidArena2D initFullState := by
  unfold ValidArena2D ValidArena ValidEntity2D initFullState
  refine ⟨⟨by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

#check stepFullArena_preserves_safe
#check reachable_player_safe
#check runTrace_preserves_safe
