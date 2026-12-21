"""ProofGate-Bench v1: held-out domains, paired proposal streams.

v0 flaws fixed here:
  * held-out task families (inventory / thermostat / bounded queue)
    that never appeared in v0 (banking + arena);
  * paired streams -- ungated and gated arms receive the IDENTICAL
    proposal list per domain/seed (v0 consumed one RNG stream, so
    the arms saw different proposals);
  * the gate semantics mirror ProofGateBench.lean exactly
    (accept iff invariant(next_state), else state unchanged),
    where runGated_preserves proves zero violations for ANY stream.

Honest scope: the proposer is synthetic (random, adversarial-leaning
amounts), NOT a frontier LLM. v1 measures gate mechanics and cost
per accepted change; it does not measure model quality and must not
be quoted as "beats frontier agent". That comparison needs a real
model proposer at equal budget -- future work.

Deterministic: python3 proofgate_bench_v1.py
Writes bench_v1_results.json next to this file.
"""
import json
import os
import random

# --- Held-out domains: (initial state, invariant, raw step, op sampler)
# Raw steps have NO guards, mirroring the Lean definitions.

def inv_invariant(s):
    stock, reserved = s
    return 0 <= stock and 0 <= reserved and reserved <= stock

def inv_step(s, op):
    stock, reserved = s
    kind, n = op
    if kind == "restock": return (stock + n, reserved)
    if kind == "sell": return (stock - n, reserved)
    if kind == "reserve": return (stock, reserved + n)
    if kind == "release": return (stock, reserved - n)
    if kind == "shipReserved": return (stock - n, reserved - n)
    raise ValueError(kind)

def thermo_invariant(s):
    temp, target, heater = s
    return (5 <= temp <= 35 and 10 <= target <= 30
            and (not heater or temp <= target + 2))

def thermo_step(s, op):
    temp, target, heater = s
    kind, n = op
    if kind == "setTarget": return (temp, n, heater)
    if kind == "heat": return (temp + n, target, heater)
    if kind == "cool": return (temp - n, target, heater)
    if kind == "setHeater": return (temp, target, bool(n))
    raise ValueError(kind)

def queue_invariant(s):
    size, capacity = s
    return 0 <= size <= capacity and 1 <= capacity <= 1000

def queue_step(s, op):
    size, capacity = s
    kind, n = op
    if kind == "enqueue": return (size + n, capacity)
    if kind == "dequeue": return (size - n, capacity)
    if kind == "resize": return (size, n)
    raise ValueError(kind)

DOMAINS = {
    "inventory": dict(
        init=(10, 0), invariant=inv_invariant, step=inv_step,
        kinds=["restock", "sell", "reserve", "release", "shipReserved"],
        amount=lambda rng: rng.randint(-5, 20)),
    "thermostat": dict(
        init=(20, 21, False), invariant=thermo_invariant, step=thermo_step,
        kinds=["setTarget", "heat", "cool", "setHeater"],
        amount=lambda rng: rng.randint(-10, 40)),
    "queue": dict(
        init=(0, 100), invariant=queue_invariant, step=queue_step,
        kinds=["enqueue", "dequeue", "resize"],
        amount=lambda rng: rng.randint(-20, 150)),
}

SEEDS = range(10)
CHANGES_PER_RUN = 1000  # dependent changes per domain/seed


def proposal_stream(domain, seed, n=CHANGES_PER_RUN):
    """One fixed stream per (domain, seed); both arms consume it."""
    rng = random.Random(f"proofgate-v1:{domain}:{seed}")
    d = DOMAINS[domain]
    return [(rng.choice(d["kinds"]), d["amount"](rng)) for _ in range(n)]


def run_arm(domain, ops, gated):
    d = DOMAINS[domain]
    state = d["init"]
    accepted = rejected = violations = 0
    for op in ops:
        nxt = d["step"](state, op)
        if gated and not d["invariant"](nxt):
            rejected += 1
            continue
        if not d["invariant"](nxt):
            violations += 1
        state = nxt
        accepted += 1
    # violations = accepted steps landing in an invariant-violating
    # state (once ungated state breaks, later steps usually stay broken,
    # so this counts violating steps, not distinct breakage events).
    return dict(accepted=accepted, rejected=rejected,
                violations=violations,
                final_invariant=bool(d["invariant"](state)))


def main():
    results = {}
    totals = {arm: dict(accepted=0, rejected=0, violations=0)
              for arm in ("ungated", "gated")}
    for domain in DOMAINS:
        results[domain] = {}
        for arm, gated in (("ungated", False), ("gated", True)):
            agg = dict(accepted=0, rejected=0, violations=0, final_ok=0)
            for seed in SEEDS:
                ops = proposal_stream(domain, seed)
                r = run_arm(domain, ops, gated)
                agg["accepted"] += r["accepted"]
                agg["rejected"] += r["rejected"]
                agg["violations"] += r["violations"]
                agg["final_ok"] += int(r["final_invariant"])
            agg["proposals"] = agg["accepted"] + agg["rejected"]
            agg["acceptance_rate"] = round(
                agg["accepted"] / agg["proposals"], 4)
            agg["proposals_per_accepted"] = round(
                agg["proposals"] / agg["accepted"], 4) if agg["accepted"] else None
            results[domain][arm] = agg
            for k in totals[arm]:
                totals[arm][k] += agg[k]
    for arm in totals:
        t = totals[arm]
        t["proposals"] = t["accepted"] + t["rejected"]
        t["acceptance_rate"] = round(t["accepted"] / t["proposals"], 4)
        t["proposals_per_accepted"] = round(
            t["proposals"] / t["accepted"], 4) if t["accepted"] else None
    results["TOTAL"] = totals
    results["meta"] = dict(
        version="proofgate-bench-v1",
        held_out_domains=list(DOMAINS),
        seeds=list(SEEDS), changes_per_run=CHANGES_PER_RUN,
        paired_streams=True,
        proposer="synthetic random (not a frontier LLM)")

    for domain in list(DOMAINS) + ["TOTAL"]:
        for arm in ("ungated", "gated"):
            a = results[domain][arm]
            print(f"{domain:12s} {arm:8s} proposals={a['proposals']:6d} "
                  f"accepted={a['accepted']:6d} rejected={a['rejected']:6d} "
                  f"violating_steps={a['violations']:6d} "
                  f"accept_rate={a['acceptance_rate']:.3f} "
                  f"prop/accepted={a['proposals_per_accepted']}")
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                       "bench_v1_results.json")
    with open(out, "w") as f:
        json.dump(results, f, indent=2)
    print("wrote", out)
    # Gate guarantee, empirically: must match runGated_preserves.
    assert totals["gated"]["violations"] == 0
    assert totals["ungated"]["violations"] > 0


if __name__ == "__main__":
    main()
