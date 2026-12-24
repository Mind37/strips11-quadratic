"""Our own checker for the longest-shortest-plan problem (standard library only).

    python3 -I check.py <answer file> [--all]

Reads the Left to Solve answer format:

    vars n
    action P E        (P, E literals +i or -i, i in 1..n; when P holds, the action makes E hold)
    ...
    start s           (n characters 0/1; character i is variable i)
    goal g

and prints the length of the shortest plan from start to goal, found by breadth-first search over the 2^n states.
With --all it also prints the farthest distance from the start and the number of states at each distance.

Written independently of the site's checker (site-checker/chains.py); the two are compared in tests/run_tests.py.
"""
import re
import sys
from collections import deque

LIT = re.compile(r"([+-])([1-9][0-9]?)")


class Bad(Exception):
    pass


def parse(text):
    """Return (n, actions, start, goal); an action is ((var, value), (var, value)) with var 0-based."""
    rows = []
    for no, raw in enumerate(text.replace("\r\n", "\n").split("\n"), 1):
        line = raw.strip(" \t")
        if line and not line.startswith("#"):
            rows.append((no, line.split()))
    if not rows or len(rows[0][1]) != 2 or rows[0][1][0] != "vars" or not rows[0][1][1].isdigit():
        raise Bad("the first line must be `vars n`")
    n = int(rows[0][1][1])
    if not 1 <= n <= 20:
        raise Bad("n must be 1..20")

    def lit(tok, no):
        m = LIT.fullmatch(tok)
        if not m or not 1 <= int(m.group(2)) <= n:
            raise Bad("line %d: bad literal %r" % (no, tok))
        return int(m.group(2)) - 1, m.group(1) == "+"

    acts, states = [], {}
    for no, t in rows[1:]:
        if t[0] == "action" and len(t) == 3:
            acts.append((lit(t[1], no), lit(t[2], no)))
        elif t[0] in ("start", "goal") and len(t) == 2:
            if len(t[1]) != n or set(t[1]) - set("01"):
                raise Bad("line %d: a state is %d characters 0/1" % (no, n))
            if t[0] in states:
                raise Bad("line %d: a second %s" % (no, t[0]))
            states[t[0]] = sum(1 << i for i, ch in enumerate(t[1]) if ch == "1")
        else:
            raise Bad("line %d: unexpected %r" % (no, " ".join(t)))
    if "start" not in states or "goal" not in states:
        raise Bad("a start and a goal are needed")
    return n, acts, states["start"], states["goal"]


def distances(n, acts, start):
    """Breadth-first search from start; returns a dict state -> distance."""
    dist = {start: 0}
    queue = deque([start])
    while queue:
        s = queue.popleft()
        for (pv, pb), (ev, eb) in acts:
            if bool(s >> pv & 1) == pb:
                t = s | (1 << ev) if eb else s & ~(1 << ev)
                if t not in dist:
                    dist[t] = dist[s] + 1
                    queue.append(t)
    return dist


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    if len(args) != 1:
        raise SystemExit("usage: python3 -I check.py <answer file> [--all]")
    with open(args[0], encoding="ascii") as f:
        try:
            n, acts, start, goal = parse(f.read())
        except Bad as e:
            print("refused: %s" % e)
            return 1
    dist = distances(n, acts, start)
    if goal not in dist:
        print("refused: the goal cannot be reached from the start")
        return 1
    print("shortest plan: %d actions (%d actions given, %d variables)" % (dist[goal], len(acts), n))
    if "--all" in sys.argv:
        far = max(dist.values())
        levels = [0] * (far + 1)
        for d in dist.values():
            levels[d] += 1
        print("farthest state: %d; reachable states: %d of %d" % (far, len(dist), 1 << n))
        print("states at each distance: %s" % levels)
    return 0


if __name__ == "__main__":
    sys.exit(main())
