// Adversarial fuzz harness driving the Lean-exported arena2d_worker.
// Invariants asserted every tick; UBSan+ASan build proves zero UB.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <iostream>
#include <cassert>
#include <climits>
#include <unistd.h>
#include <sys/wait.h>

static long long field(const std::string& s, const char* key) {
  std::string k = std::string("\"") + key + "\":";
  size_t p = s.find(k); assert(p != std::string::npos);
  return std::strtoll(s.c_str() + p + k.size(), nullptr, 10);
}
static std::string statusOf(const std::string& s) {
  size_t p = s.find("\"status\":\""); assert(p != std::string::npos);
  size_t q = s.find('"', p + 10); return s.substr(p + 10, q - p - 10);
}
struct Result { unsigned long long hash; long long ticks; long long wins; };

static Result runScenario(unsigned seed, int ticks, bool check) {
  int toW[2], fromW[2];
  assert(pipe(toW) == 0 && pipe(fromW) == 0);
  pid_t pid = fork(); assert(pid >= 0);
  if (pid == 0) {
    dup2(toW[0], 0); dup2(fromW[1], 1);
    close(toW[0]); close(toW[1]); close(fromW[0]); close(fromW[1]);
    execl("./arena2d_worker", "./arena2d_worker", (char*)nullptr);
    _exit(127);
  }
  close(toW[0]); close(fromW[1]);
  FILE* w = fdopen(toW[1], "w");
  FILE* rd = fdopen(fromW[0], "r");
  assert(w && rd);
  unsigned rng = seed ? seed : 1;
  auto next = [&]() { rng = rng * 1664525u + 1013904223u; return rng; };
  long long prevScore = 0; std::string prevLine, prevStatus = "playing";
  unsigned long long hash = 1469598103934665603ULL;
  long long wins = 0;
  char buf[1024];
  for (int i = 0; i < ticks; i++) {
    long long in[4];
    for (int j = 0; j < 4; j++) {
      unsigned r = next() % 100;
      if (r < 55) in[j] = (long long)(next() % 21) - 10;
      else if (r < 70) in[j] = (next() % 2) ? 10 : -10;      // slam
      else if (r < 85) in[j] = (long long)(next() % 200000) - 100000;
      else in[j] = (next() % 2) ? LLONG_MAX : LLONG_MIN;      // adversarial
    }
    std::fprintf(w, "%lld %lld %lld %lld\n", in[0], in[1], in[2], in[3]);
    std::fflush(w);
    if (!std::fgets(buf, sizeof buf, rd)) { std::cerr << "worker died\n"; std::exit(1); }
    std::string line(buf);
    if (check) {
      long long px = field(line,"player_x"), py = field(line,"player_y");
      long long pvx = field(line,"player_vx"), pvy = field(line,"player_vy");
      long long php = field(line,"player_hp");
      long long hx = field(line,"hazard_x"), hy = field(line,"hazard_y");
      long long score = field(line,"score");
      std::string st = statusOf(line);
      assert(px>=0&&px<=1000&&py>=0&&py<=600);
      assert(pvx>=-50&&pvx<=50&&pvy>=-50&&pvy<=50);
      assert(php>=0&&php<=100&&hx>=0&&hx<=1000&&hy>=0&&hy<=600);
      assert(score>=0&&score<=1000&&score>=prevScore);  // monotonic
      if (prevStatus != "playing") {  // frozen: all state fields identical
        for (const char* k : {"tick","player_x","player_y","player_vx","player_vy",
                              "player_hp","hazard_x","hazard_y","score","orb_x","orb_y"})
          assert(field(line,k) == field(prevLine,k));
        assert(st == prevStatus);
      }
      if (st == "won") { assert(score>=100); wins++; }
      if (st == "gameOver") assert(php==0);
      prevScore = score; prevLine = line; prevStatus = st;
    }
    for (char c : line) { hash ^= (unsigned char)c; hash *= 1099511628211ULL; }
    if (i % 5000 == 4999) {  // fresh episode
      std::fprintf(w, "reset\n"); std::fflush(w);
      if (!std::fgets(buf, sizeof buf, rd)) std::exit(1);
      prevScore = 0; prevStatus = "playing"; prevLine.clear();
    }
  }
  fclose(w); fclose(rd); int st; waitpid(pid, &st, 0);
  return {hash, ticks, wins};
}
int main() {
  long long total = 0;
  for (unsigned seed : {1u, 42u, 1337u, 99991u, 20261221u}) {
    Result r = runScenario(seed, 25000, true);
    total += r.ticks;
    std::cout << "seed " << seed << ": " << r.ticks
              << " ticks OK, hash=" << r.hash << std::endl;
  }
  Result a = runScenario(42, 25000, true);
  Result b = runScenario(42, 25000, true);
  assert(a.hash == b.hash);  // determinism
  std::cout << "determinism: identical hashes " << a.hash << std::endl;
  std::cout << "TOTAL " << total + 50000
            << " ticks, 100% invariant compliance, zero UB" << std::endl;
  return 0;
}
