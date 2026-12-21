#!/usr/bin/env bash
set -e
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake build
lake build meta_oracle
lake exe meta_engineer >/dev/null
g++ -std=c++17 -O2 -Wall -Wextra -o arena2d_worker arena2d_worker.cpp
g++ -std=c++17 -O2 -Wall -Wextra -o world_worker world_worker.cpp
echo "Open http://localhost:8765/2d"
python3 live_server.py
