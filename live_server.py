#!/usr/bin/env python3
"""Zero-dependency bridge: browser <-> Lean-verified C++ world_worker."""
import json, re, subprocess, threading
from http.server import BaseHTTPRequestHandler, HTTPServer
from urllib.parse import urlparse, parse_qs

def spawn(path):
    return subprocess.Popen([path], stdin=subprocess.PIPE,
                            stdout=subprocess.PIPE, text=True, bufsize=1)
worker = spawn("./world_worker")
worker2d = spawn("./arena2d_worker")
lock = threading.Lock()

def send(cmd, w=None):
    w = w or worker
    with lock:
        w.stdin.write(cmd + "\n"); w.stdin.flush()
        return w.stdout.readline().strip()

class H(BaseHTTPRequestHandler):
    def log_message(self, *a): pass
    def reply(self, body, ctype="application/json"):
        b = body.encode(); self.send_response(200)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(b))); self.end_headers()
        self.wfile.write(b)
    def do_GET(self):
        u = urlparse(self.path); q = parse_qs(u.query)
        if u.path == "/step":
            pa = q.get("pa", ["0"])[0]; ha = q.get("ha", ["0"])[0]
            self.reply(send(f"{pa} {ha}"))
        elif u.path == "/reset":
            self.reply(send("reset"))
        elif u.path == "/step2d":
            g = lambda k: q.get(k, ["0"])[0]
            if not all(re.fullmatch(r"-?(0|[1-9][0-9]{0,18})", g(k)) for k in ("pax","pay","hax","hay")):
                self.reply('{"error":"malformed"}'); return
            self.reply(send(f"{g('pax')} {g('pay')} {g('hax')} {g('hay')}", worker2d))
        elif u.path == "/reset2d":
            self.reply(send("reset", worker2d))
        elif u.path == "/2d":
            self.reply(open("live_game_2d.html").read(), "text/html")
        else:
            self.reply(open("live_game.html").read(), "text/html")

if __name__ == "__main__":
    print("Live verified game: http://localhost:8765")
    HTTPServer(("127.0.0.1", 8765), H).serve_forever()
