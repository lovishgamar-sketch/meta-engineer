# Wire Protocol (Phase 16)
Frame: `reset` | `<int64> <int64> <int64> <int64>` (pax pay hax hay), one per line, max 256 chars.
int64 grammar: `-?(0|[1-9][0-9]{0,18})` within [INT64_MIN, INT64_MAX]. No floats, hex, leading zeros, `+`, or trailing garbage.
Invalid frame -> `ERR|2|<tick>`, state and tick unchanged, worker never crashes.
Valid step delegates exactly to Lean `stepFullArena` (`valid_step_matches_kernel`).
