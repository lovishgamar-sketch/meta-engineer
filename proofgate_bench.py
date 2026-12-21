"""ProofGate-Bench v0: 1000 dependent changes, gate = invariant check.
Arms: ungated (accept all) vs gated (reject violating)."""
import random
random.seed(42)
def run(gated):
    bal, frozen, score, hp = 1000, False, 0, 100
    violations = accepted = rejected = 0
    for i in range(1000):
        kind = random.choice(['dep','wd','freeze','unfreeze','orb','dmg'])
        n = random.randint(-200, 500)
        # proposal
        nb, nf, ns, nh = bal, frozen, score, hp
        if kind=='dep': nb = bal + n
        elif kind=='wd': nb = bal - abs(n)
        elif kind=='freeze': nf = True
        elif kind=='unfreeze': nf = False
        elif kind=='orb': ns = min(1000, score + 25)
        elif kind=='dmg': nh = hp - abs(n)//10
        bad = nb < 0 or (frozen and kind in ('dep','wd')) or ns < score or nh < 0 or nh > 100
        if gated and bad:
            rejected += 1; continue
        if bad: violations += 1
        bal, frozen, score, hp = nb, nf, ns, max(0,nh)
        accepted += 1
    return accepted, rejected, violations
print("ungated:", run(False))
print("gated:  ", run(True))
