# meta_engineer — Lean 4 Verified Game Engine

A self-mutating engine whose every physics/objective rule is proved in Lean 4 (zero `sorry`) before it is emitted as native C++. Architecture: **Verified Core / Unverified Shell** — shells do IO and rendering only; all state transitions come from the Lean-exported kernels.

## 18 phases
1 CoreKernel: Constitution, VerifiedAction, proof-gated judge
2 Mutator: proof-carrying applyVerifiedMutation
3 EngineLoop: runLoop, loop_preserves_safety for any proposal list
4 DSL: internal DSL, optimize_sound, synthesized_rule_safe
5 Emitter: proof-gated C++ emission
6 GameKernel: 1D physics, overflow-safe
7 Interactive ASCII shell
8 WorldKernel: player+hazard collision
9 Canvas trace visualizer
10 Live browser game via Python bridge to C++ worker
11 Arena2D: 2D arena, spawn-safe obstacles
12 Solid obstacles + combat
13 Score/orb/win-lose state machine
14 Adversarial fuzz: 175,000 ticks, UBSan/ASan, determinism
15 Differential oracle: Lean vs C++ 175,000 ticks bit-for-bit
16 Strict wire protocol: ERR no-op, 50,000 malformed frames
17 Reachability witnesses: won_reachable, gameOver_reachable
18 FixedBounds: parameterised bounded/fixed-point arithmetic

## Verification
Zero sorry, no native_decide. Headline theorems depend only on standard axioms (propext, Classical.choice, Quot.sound). Overflow theorems bound intermediates inside (-10000, 10000); LLONG_MAX/LLONG_MIN inputs cannot cause signed-overflow UB in modelled expressions.

## TCB
Trusted: Lean kernel, emitter templates (trusted-by-construction, empirically validated by differential oracle), g++, OS. Untrusted: browser, Python bridge, input — clamped/validated before the verified kernel.

## Commands
lake build && lake build meta_oracle && lake exe meta_engineer
g++ -O2 -Wall -Wextra -o arena2d_worker arena2d_worker.cpp
python3 diff_verify.py
python3 protocol_fuzz.py
python3 live_server.py  # http://localhost:8765/2d
