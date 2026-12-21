#!/usr/bin/env python3
import random, subprocess, sys
def spawn(c): return subprocess.Popen(c,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
lean=spawn(["./.lake/build/bin/meta_oracle"]); cpp=spawn(["./arena2d_worker"])
def send(p,b):
    p.stdin.write(b+b"\n"); p.stdin.flush(); return p.stdout.readline().strip()
# cpp returns JSON on valid, ERR on invalid; compare ERR equality + state via next valid handled by diff_verify
rng=random.Random(7)
corpus=[b"",b" ",b"1.5 0 0 0",b"1e5 0 0 0",b"0x10 0 0 0",b"01 0 0 0",b"+1 0 0 0",
 b"9223372036854775808 0 0 0",b"-9223372036854775809 0 0 0",b"NaN 0 0 0",
 b"Infinity 0 0 0",b"10 0 0",b"10 0 0 0 0",b"10  0 0 0",b"-0 0 0 0",
 b"x"*10000,b"10 0 0 0 ",b" 10 0 0 0",b"reset ",b"RESET"]
total=0
for i in range(50000):
    if i < len(corpus): line=corpus[i]
    elif i%10==0: line=b"10 0 0 0"
    elif i%10==1: line=b"reset"
    else:
        line=bytes(rng.choice(b"0123456789-+.eExNaInfity reset") for _ in range(rng.randint(0,40)))
    a=send(lean,line); b=send(cpp,line); total+=1
    a_err=a.startswith(b"ERR"); b_err=b.startswith(b"ERR")
    if a_err!=b_err or (a_err and a!=b):
        print("MISMATCH",line,a,b); sys.exit(1)
print(f"TOTAL {total} protocol frames, ERR behaviour identical, no crash/hang")
