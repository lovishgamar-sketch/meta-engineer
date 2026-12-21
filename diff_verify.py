#!/usr/bin/env python3
"""Phase 15 differential oracle: Lean evaluator vs emitted C++ worker.
Same adversarial inputs to both; bit-for-bit canonical state compare."""
import json, random, subprocess, sys

def spawn(cmd):
    return subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1)

lean = spawn(["./.lake/build/bin/meta_oracle"])
cpp = spawn(["./arena2d_worker"])

def send(p, line):
    p.stdin.write(line + "\n"); p.stdin.flush()
    return p.stdout.readline().strip()

def cpp_canonical(line):
    d = json.loads(line)
    st = {"playing":0,"won":1,"gameOver":2}[d["status"]]
    f = [d["tick"],d["player_x"],d["player_y"],d["player_vx"],d["player_vy"],
         d["player_hp"],d["hazard_x"],d["hazard_y"],d["hazard_vx"],
         d["hazard_vy"],d["hazard_hp"],d["score"],d["orb_x"],d["orb_y"],st]
    return "|".join(str(x) for x in f)

EXTREMES = [0,1,-1,9999,10000,-9999,-10000,2147483647,-2147483648,
            9223372036854775807,-9223372036854775808]
total = 0
for seed in [1,42,1337,99991,20261221]:
    rng = random.Random(seed)
    send(lean,"reset"); send(cpp,"reset")
    for ep in range(70):
        send(lean,"reset"); send(cpp,"reset")
        for tick in range(500):
            if tick < len(EXTREMES):
                vals = [EXTREMES[tick]]*4
            else:
                vals = []
                for _ in range(4):
                    r = rng.random()
                    if r < 0.55: vals.append(rng.randint(-10,10))
                    elif r < 0.75: vals.append(rng.choice([-10,10]))
                    elif r < 0.9: vals.append(rng.randint(-100000,100000))
                    else: vals.append(rng.choice(EXTREMES[-2:]))
            line = " ".join(str(v) for v in vals)
            a = send(lean,line); b = cpp_canonical(send(cpp,line))
            total += 1
            if a != b:
                print(f"DIVERGENCE seed={seed} ep={ep} tick={tick} input={line}")
                print(" lean:",a); print(" cpp :",b); sys.exit(1)
    print(f"seed {seed}: 35000 ticks identical")
print(f"TOTAL {total} differential ticks, Lean == C++ bit-for-bit")
