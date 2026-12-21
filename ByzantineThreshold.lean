import QuorumIntersection

/-! Phase 76: Byzantine threshold — safety and availability
together force `3f < n`.

Phase 75 proved the safety half: if the compromised witnesses
`bad` satisfy `bad.length + roster.length < 2 * k`, any two
valid certificates share a signer outside `bad`
(`certs_honest_common`). But a threshold chosen only for safety
can be so high that the honest witnesses alone can never form
a certificate — the gate is safe and permanently stuck. Phase
76 proves the availability half and the exact point where the
two halves meet.

Availability: the honest signers are the roster minus `bad`
(`honestSigners`). At most `bad.length` roster members are
removed (`honestSigners_length_ge`), so whenever
`k + bad.length ≤ roster.length` the first `k` honest signers
form a valid certificate containing no compromised signer
(`honest_cert_exists`) — honest work never needs a Byzantine
cosigner.

The two conditions on the threshold,

  safety:       roster.length + bad.length < 2 * k
  availability: k + bad.length ≤ roster.length,

are jointly satisfiable exactly when `3 * bad.length <
roster.length` (`threshold_feasible_iff`) — the classic
Byzantine bound `n ≥ 3f + 1`, here derived from the Phase 74
certificate definition rather than assumed. When it holds,
one threshold delivers both properties at once
(`byzantine_safety_and_availability`): an honest-only
certificate exists, and any two valid certificates share an
honest signer. When it fails, no threshold can do both —
raising `k` for safety breaks availability and lowering it
for availability breaks safety, with no middle ground.

Honest scope: `bad` is a list of compromised roster ids; the
theorems say what a threshold choice buys *if* at most those
witnesses are compromised and the honest ones actually sign.
Signature binding, gossip delivery, and detecting which
witnesses are in `bad` remain the Phase 74 TCB items. This is
the counting/feasibility theorem for the cosign gate, not a
full BFT protocol: no rounds, views, or liveness under
asynchrony are claimed.
-/

/-- The honest signers: roster members not in the compromised
    list, in roster order. -/
def honestSigners (roster bad : List Nat) : List Nat :=
  roster.filter (fun w => !(bad.contains w))

/-- Membership in `honestSigners` is roster membership plus
    absence from `bad`. -/
theorem mem_honestSigners {roster bad : List Nat} {w : Nat} :
    w ∈ honestSigners roster bad ↔ w ∈ roster ∧ w ∉ bad := by
  simp [honestSigners]

/-- Honest signers of a duplicate-free roster are
    duplicate-free. -/
theorem nodup_honestSigners {roster bad : List Nat}
    (hroster : roster.Nodup) :
    (honestSigners roster bad).Nodup :=
  nodup_filter_of_nodup _ hroster

/-- At most `bad.length` roster members are compromised, so
    at least `roster.length - bad.length` honest signers
    remain. -/
theorem honestSigners_length_ge {roster bad : List Nat}
    (hroster : roster.Nodup) :
    roster.length ≤ (honestSigners roster bad).length
      + bad.length := by
  have hpart := length_filter_partition roster
    (fun w => bad.contains w)
  have hle : (roster.filter
        (fun w => bad.contains w)).length ≤ bad.length :=
    nodup_subset_length_le
      (nodup_filter_of_nodup _ hroster)
      (fun x hx => by
        have := (List.mem_filter.mp hx).2
        simpa using this)
  unfold honestSigners
  omega

/-- Availability: if the threshold leaves room for every
    compromised witness to refuse (`k + bad.length ≤
    roster.length`), the honest signers alone can form a
    valid certificate — no Byzantine cosigner is ever
    needed. -/
theorem honest_cert_exists {roster bad : List Nat} {k : Nat}
    (hroster : roster.Nodup)
    (hk : k + bad.length ≤ roster.length) :
    ∃ signers, certOk roster k signers = true
      ∧ ∀ w ∈ signers, w ∉ bad := by
  have hlen : k ≤ (honestSigners roster bad).length := by
    have h := honestSigners_length_ge hroster (bad := bad)
    omega
  refine ⟨(honestSigners roster bad).take k, ?_, ?_⟩
  · have hnodup : ((honestSigners roster bad).take k).Nodup :=
      (List.take_sublist k _).nodup
        (nodup_honestSigners hroster)
    simp only [certOk, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true]
    refine ⟨⟨?_, hnodup⟩, ?_⟩
    · rw [List.length_take]
      omega
    · intro w hw
      have hw' := List.mem_of_mem_take hw
      exact List.contains_iff_mem.mpr
        (mem_honestSigners.mp hw').1
  · intro w hw
    exact (mem_honestSigners.mp
      (List.mem_of_mem_take hw)).2

/-- The exact feasibility boundary: a threshold that is both
    safe (`n + f < 2k`, Phase 75) and available
    (`k + f ≤ n`, honest signers suffice) exists if and only
    if `3f < n` — the classic `n ≥ 3f + 1` Byzantine bound. -/
theorem threshold_feasible_iff {n f : Nat} :
    (∃ k, n + f < 2 * k ∧ k + f ≤ n) ↔ 3 * f < n := by
  constructor
  · rintro ⟨k, hsafe, havail⟩
    omega
  · intro h
    exact ⟨n - f, by omega, by omega⟩

/-- Safety and availability at one threshold: under
    `bad.length + roster.length < 2 * k` and
    `k + bad.length ≤ roster.length`, an honest-only
    certificate exists *and* any two valid certificates
    share an honest signer. -/
theorem safety_and_availability {roster bad : List Nat}
    {k : Nat} (hroster : roster.Nodup)
    (hsafe : bad.length + roster.length < 2 * k)
    (havail : k + bad.length ≤ roster.length) :
    (∃ signers, certOk roster k signers = true
        ∧ ∀ w ∈ signers, w ∉ bad)
      ∧ ∀ a b, certOk roster k a = true
          → certOk roster k b = true
          → ∃ w, w ∈ a ∧ w ∈ b ∧ w ∉ bad :=
  ⟨honest_cert_exists hroster havail,
    fun _a _b ha hb => certs_honest_common ha hb hsafe⟩

/-- Capstone: whenever `3 * bad.length < roster.length`,
    some threshold gives the cosign gate safety and
    availability together. By `threshold_feasible_iff` this
    condition is also necessary — no threshold choice can
    rescue a roster that is at least one-third compromised. -/
theorem byzantine_safety_and_availability
    {roster bad : List Nat} (hroster : roster.Nodup)
    (h : 3 * bad.length < roster.length) :
    ∃ k, (∃ signers, certOk roster k signers = true
          ∧ ∀ w ∈ signers, w ∉ bad)
        ∧ ∀ a b, certOk roster k a = true
            → certOk roster k b = true
            → ∃ w, w ∈ a ∧ w ∈ b ∧ w ∉ bad := by
  obtain ⟨k, hsafe, havail⟩ :=
    threshold_feasible_iff.mpr h
  exact ⟨k, safety_and_availability hroster
    (by omega) havail⟩

/-- Concrete instance: roster `[1, 2, 3, 4]`, one compromised
    witness `4`. The threshold `k = 3` is safe
    (`1 + 4 < 6`) and available (`3 + 1 ≤ 4`), and the
    honest signers `[1, 2, 3]` form a valid certificate
    without witness 4. -/
example :
    honestSigners [1, 2, 3, 4] [4] = [1, 2, 3]
      ∧ certOk [1, 2, 3, 4] 3 [1, 2, 3] = true := by
  decide

/-- Sharpness: roster size 3 with 1 compromised witness
    admits no threshold that is both safe and available
    (`3 * 1 < 3` is false) — `k = 2` is available but two
    certificates can share only the compromised signer,
    `k = 3` is safe but needs the compromised signer. -/
example : ¬ ∃ k, 3 + 1 < 2 * k ∧ k + 1 ≤ 3 := by
  intro h
  have := threshold_feasible_iff.mp h
  omega
