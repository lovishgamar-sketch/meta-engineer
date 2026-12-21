import Arena2D

/-- Phase 16: strict wire protocol. Grammar: "reset" | int64 SP int64 SP int64 SP int64
    int64: -?(0|[1-9][0-9]{0,18}) within [INT64_MIN, INT64_MAX], line <= 256 chars.
    Invalid frame -> ERR|<code>|<tick>, state unchanged. -/
inductive Frame | reset | step (a b c d : Int) deriving Repr, DecidableEq

def validIntToken (t : String) : Bool :=
  let cs := t.toList
  let digits := match cs with | '-' :: rest => rest | _ => cs
  !digits.isEmpty && digits.length <= 19 &&
  digits.all (fun c => '0' <= c && c <= '9') &&
  (digits.length == 1 || digits.head! != '0') &&
  !(t == "-0")

def parseInt64 (t : String) : Option Int :=
  if validIntToken t then
    match t.toInt? with
    | some n => if -9223372036854775808 <= n && n <= 9223372036854775807
                then some n else none
    | none => none
  else none

theorem parseInt64_bounds {t : String} {n : Int}
    (h : parseInt64 t = some n) :
    -9223372036854775808 <= n ∧ n <= 9223372036854775807 := by
  unfold parseInt64 at h
  split at h
  · split at h
    · split at h
      · injection h with h'
        subst h'
        simp_all
      · cases h
    · cases h
  · cases h

def decodeFrame (line : String) : Option Frame :=
  if line.length > 256 then none
  else if line == "reset" then some .reset
  else
    match line.splitOn " " with
    | [a, b, c, d] =>
        match parseInt64 a, parseInt64 b, parseInt64 c, parseInt64 d with
        | some w, some x, some y, some z => some (.step w x y z)
        | _, _, _, _ => none
    | _ => none

/-- Total frame handler: invalid input is a no-op error. -/
def handleFrame (s : FullArenaState) (line : String) :
    FullArenaState × Option Frame :=
  match decodeFrame line with
  | none => (s, none)
  | some .reset => (s, some .reset)
  | some (.step a b c d) => (stepFullArena s a b c d, some (.step a b c d))

theorem invalid_frame_preserves_state {s : FullArenaState} {line : String}
    (h : decodeFrame line = none) :
    handleFrame s line = (s, none) := by
  unfold handleFrame; rw [h]

theorem valid_step_matches_kernel {s : FullArenaState} {line : String}
    {a b c d : Int} (h : decodeFrame line = some (.step a b c d)) :
    (handleFrame s line).1 = stepFullArena s a b c d := by
  unfold handleFrame; rw [h]

#check invalid_frame_preserves_state
#check valid_step_matches_kernel
#check parseInt64_bounds
