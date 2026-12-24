"""Finite certificates for the paper (Proposition 9, "finite facts", and Appendix B; Python 3 standard library only).

    python3 -I certificate.py            all checks; exit status 0 only if every check passes
    python3 -I certificate.py --corrupt  also runs three deliberately corrupted variants, each of which must fail
                                         its checks cleanly (an exception is an error, not a detection)

States are tuples of bits. Every cost vector is computed by Bellman-Ford relaxation over the explicit edge list.

Stretched controller (k >= 1), bits h0..h4, x1..xk, z, with actions (Table 1 of the paper, without the track):
  h2->~h0 h1->h4 z->~h2 h3->~z z->h1 ~h0->~z ~h4->~h1 ~h2->h4 ~h4->h2 h2->h3 ~h1->h0 ~h1->~h3,
  and +u -> +v, -v -> -u for consecutive u, v in (h4, x1, ..., xk, z).
Original engine controller (Appendix B), bits h0..h4:
  h2->~h0 h1->h4 h4->~h2 h3->~h4 h4->h1 ~h0->~h4 ~h4->~h1 ~h2->h4 ~h4->h2 h2->h3 ~h1->h0 ~h1->~h3.
Opportunities: the r-th needs h0 = 1 (r odd) or h3 = 0 (r even).

Checks, as numbered in the paper (Proposition 9):
  F1 common support R of all vectors at phases 0-3; |R|, |C|, |H|
  F2 C is closed under steps
  F3 V3 = V1 on C and V1 + Delta on H, Delta >= 0, for the unit cost and every single-variable cost; the increments
  F4 restricted seeding (transitions 1->2 and 2->3) from C reproduces C
  F5 unit vector = sum of single-variable vectors, phases 0-3
  F6 maxima over R at phases 0-3, each attained by exactly one state; the designated endpoint s*_r (r = 1, 2) is in R and in H and attains the maximum;
     interior costs <= 4r + 7 at r = 0..3 with equality at s*_r (r = 1, 2, 3), max at r = 0 equal to 7; the complete
     single-variable profile at s*_1 and s*_2 (r+1, 2r+3, 2r+3, r+1, then 4r+7 for h4, x1..xk, z)
  F7 (k = 1) ten reachable states with h4=1, x=0 and z=0
Diagnostics (not used by the proof): the induction formula computed directly at phases 4-20; the interior bound to 20.
Full systems: G(L, k) for L <= 6, k <= 4 by breadth-first search (distance identity, maximum, reachable count, and
d = S for n <= 13); the original engine for L <= 9 against (n^2 + 11n - 50)/2.
"""
import json
import os
import sys
from collections import deque

HERE = os.path.dirname(os.path.abspath(__file__))
INF = float("inf")
STRETCHED = "h2->~h0 h1->h4 z->~h2 h3->~z z->h1 ~h0->~z ~h4->~h1 ~h2->h4 ~h4->h2 h2->h3 ~h1->h0 ~h1->~h3"
ENGINE = "h2->~h0 h1->h4 h4->~h2 h3->~h4 h4->h1 ~h0->~h4 ~h4->~h1 ~h2->h4 ~h4->h2 h2->h3 ~h1->h0 ~h1->~h3"


def build(text, names, chain=None, corrupt=None):
    idx = {nm: i for i, nm in enumerate(names)}

    def lit(t):
        return (idx[t.lstrip("~")], 0 if t.startswith("~") else 1)
    acts = [tuple(map(lit, a.split("->"))) for a in text.split()]
    if chain:
        c = [idx[x] for x in chain]
        for u, v in zip(c, c[1:]):
            acts += [((u, 1), (v, 1)), ((v, 0), (u, 0))]
    plus, minus = (idx["h0"], 1), (idx["h3"], 0)
    if corrupt == "guard":
        plus = (idx["h0"], 0)
    if corrupt == "chain":
        acts.remove(((idx[chain[1]], 0), (idx[chain[0]], 0)))
    return len(names), acts, plus, minus


def stretched(k, corrupt=None):
    names = ["h0", "h1", "h2", "h3", "h4"] + ["x%d" % i for i in range(1, k + 1)] + ["z"]
    return build(STRETCHED, names, ["h4"] + ["x%d" % i for i in range(1, k + 1)] + ["z"], corrupt)


def engine():
    return build(ENGINE, ["h0", "h1", "h2", "h3", "h4"])


def edges(nb, acts):
    out = []
    for m in range(1 << nb):
        s = tuple((m >> i) & 1 for i in range(nb))
        for (pv, pb), (ev, eb) in acts:
            if s[pv] == pb and s[ev] != eb:
                t = list(s)
                t[ev] = eb
                out.append((s, tuple(t), ev))
    return out


def relax(E, init, cost):
    d = dict(init)
    changed = True
    while changed:
        changed = False
        for s, t, b in E:
            if s in d:
                c = d[s] + cost(b)
                if c < d.get(t, INF):
                    d[t] = c
                    changed = True
    return d


def phases(E, nb, plus, minus, cost, rmax):
    V = [relax(E, {tuple([0] * nb): 0}, cost)]
    for r in range(1, rmax + 1):
        g = plus if r % 2 == 1 else minus
        V.append(relax(E, {s: v for s, v in V[-1].items() if s[g[0]] == g[1]}, cost))
    return V


class Report:
    def __init__(self, quiet=False):
        self.ok, self.quiet = True, quiet

    def __call__(self, tag, cond, detail):
        self.ok = self.ok and bool(cond)
        if not self.quiet or not cond:
            print("%-4s %-4s %s" % ("ok" if cond else "FAIL", tag, detail))


def mask(s):
    return sum(s[i] << i for i in range(5))


def certify(label, system, rep, expect, interior=(), per_bit=True, rmax=20, dump=None):
    """The checks F1-F7 (and diagnostics) for one controller. expect: dict of expected numbers."""
    nb, acts, plus, minus = system
    E = edges(nb, acts)
    costs = [("unit", lambda b: 1)]
    if per_bit:
        costs += [("bit%d" % j, (lambda jj: (lambda b: 1 if b == jj else 0))(j)) for j in range(nb)]
    V = {nm: phases(E, nb, plus, minus, cf, rmax) for nm, cf in costs}
    U = V["unit"]
    R = set(U[0])
    support = all(set(V[nm][r]) == R for nm, _ in costs for r in range(4))
    H = {s for s in R if U[3].get(s, INF) > U[1].get(s, INF)}
    C = R - H
    rep("F1", support and (len(R), len(C), len(H)) == expect["RCH"],
        "%s: common support at phases 0-3 %s; |R|, |C|, |H| = %d, %d, %d (expected %s)"
        % (label, support, len(R), len(C), len(H), expect["RCH"]))
    closed = all(t in C for s, t, b in E if s in C)
    rep("F2", closed, "%s: C closed under steps: %s" % (label, closed))
    delta = {}
    for nm, _ in costs:
        on_c = all(V[nm][3].get(s, INF) == V[nm][1].get(s, INF) for s in C)
        ds = {V[nm][3].get(s, INF) - V[nm][1].get(s, INF) for s in H}
        delta[nm] = ds.pop() if (on_c and len(ds) == 1) else None
    good = all(delta[nm] is not None and delta[nm] >= 0 for nm, _ in costs)
    inc = [delta.get("bit%d" % j) for j in range(nb)] if per_bit else []
    good = good and delta["unit"] == expect["unit_inc"]
    if per_bit:
        good = good and inc == expect["bit_inc"] and sum(inc) == delta["unit"]
    rep("F3", good, "%s: V3 = V1 on C and V1 + Delta on H for all %d cost functions; unit Delta %s%s"
        % (label, len(costs), delta["unit"], ("; single-variable increments %s" % inc) if per_bit else ""))
    f4 = True
    for nm, cf in costs:
        for r in (2, 3):
            g = plus if r % 2 == 1 else minus
            dC = relax(E, {s: v for s, v in V[nm][r - 1].items() if s in C and s[g[0]] == g[1]}, cf)
            f4 = f4 and all(dC.get(s, INF) == V[nm][r].get(s, INF) for s in C)
    rep("F4", f4, "%s: restricted seeding from C reproduces C at transitions 1->2 and 2->3" % label)
    if per_bit:
        f5 = all(U[r].get(s, INF) == sum(V["bit%d" % j][r].get(s, INF) for j in range(nb)) for r in range(4) for s in R)
        rep("F5", f5, "%s: unit = sum of single-variable vectors at phases 0-3" % label)
    mx = [max(U[r].values()) for r in range(4)]
    nmax = [sum(1 for v in U[r].values() if v == mx[r]) for r in range(4)]
    f6 = mx == expect["max"] and nmax == [1, 1, 1, 1]
    star = {}
    for r in (1, 2, 3):
        want_mask = expect["star_mask"][r % 2]
        tg = [s for s in R if mask(s) == want_mask and all(s[i] for i in range(4, nb))]
        star[r] = tg[0] if len(tg) == 1 else None
        if r in (1, 2):
            f6 = f6 and star[r] is not None and star[r] in H and U[r][star[r]] == mx[r]
    for j in interior:
        f6 = f6 and max(V["bit%d" % j][0].values()) == 7
        for r in range(4):
            f6 = f6 and max(V["bit%d" % j][r].values()) <= 4 * r + 7
        for r in (1, 2, 3):
            f6 = f6 and star[r] is not None and V["bit%d" % j][r][star[r]] == 4 * r + 7
    if "profile" in expect:  # complete single-variable profile at s*_1 and s*_2 (Corollary: farthest-state profile)
        for r in (1, 2):
            got = [V["bit%d" % j][r].get(star[r], INF) for j in range(nb)] if star[r] is not None else None
            f6 = f6 and got == expect["profile"][r]
    rep("F6", f6, "%s: maxima at phases 0-3 %s (expected %s), each attained by exactly one state (%s); s*_1, s*_2 in H and "
        "attain them%s"
        % (label, mx, expect["max"], nmax, "; interior costs <= 4r+7 (r = 0..3), = 7 max at r = 0, = 4r+7 at s*_r"
           if interior else "") + ("; profile at s*_1, s*_2 = %s, %s" % (expect["profile"][1], expect["profile"][2])
                                   if "profile" in expect else ""))
    if "split_masks" in expect:
        masks = sorted(mask(s) for s in R if s[4:] == (1, 0, 0))
        rep("F7", masks == expect["split_masks"],
            "%s: h4=1, x=0, z=0 at masks %s" % (label, masks))
    if "mixed" in expect:
        mixed = sum(1 for s in R if s[5] != s[6])
        rep("diag", mixed == expect["mixed"], "%s: mixed-interior states %d (expected %d)" % (label, mixed, expect["mixed"]))
    # diagnostics
    diag = True
    for nm, _ in costs:
        for r in range(4, rmax + 1):
            p, t = (1, (r - 1) // 2) if r % 2 else (2, (r - 2) // 2)
            diag = diag and all(V[nm][r].get(s, INF) == V[nm][p].get(s, INF) + (t * delta[nm] if s in H else 0) for s in R)
    for j in interior:
        for r in range(4, rmax + 1):
            diag = diag and max(V["bit%d" % j][r].values()) <= 4 * r + 7
    rep("diag", diag, "%s: induction formula agrees at phases 4-%d%s" % (label, rmax, "; interior bound to %d" % rmax if interior else ""))
    if dump is not None:
        dump[label] = {"classes": {"C": sorted("".join(map(str, s)) for s in C), "H": sorted("".join(map(str, s)) for s in H)},
                       "phases": {nm: [{"".join(map(str, s)): v for s, v in sorted(V[nm][r].items())} for r in range(4)]
                                  for nm, _ in costs}}
    return U


def _profile(k, r):  # h0, h1, h2, h3 = r+1, 2r+3, 2r+3, r+1; h4, x1..xk, z = 4r+7
    return [r + 1, 2 * r + 3, 2 * r + 3, r + 1] + [4 * r + 7] * (k + 2)


EXPECT = {
    1: dict(RCH=(45, 9, 36), unit_inc=36, bit_inc=[2, 4, 4, 2, 8, 8, 8], max=[29, 47, 65, 83], star_mask={1: 22, 0: 31},
            split_masks=[16, 17, 18, 22, 24, 25, 26, 27, 30, 31],
            profile={1: _profile(1, 1), 2: _profile(1, 2)}),
    2: dict(RCH=(55, 10, 45), unit_inc=44, bit_inc=[2, 4, 4, 2, 8, 8, 8, 8], max=[36, 58, 80, 102], star_mask={1: 22, 0: 31},
            mixed=10, profile={1: _profile(2, 1), 2: _profile(2, 2)}),
}
EXPECT_ENGINE = dict(RCH=(25, 7, 18), unit_inc=20, max=[15, 25, 35, 45], star_mask={1: 22, 0: 31})


def full_bfs(n, acts):
    d = {0: 0}
    q = deque([0])
    while q:
        s = q.popleft()
        for (pv, pb), (ev, eb) in acts:
            if (s >> pv) & 1 == pb and (s >> ev) & 1 != eb:
                t = s ^ (1 << ev)
                if t not in d:
                    d[t] = d[s] + 1
                    q.append(t)
    return d


def min_flips(n, acts, var):
    d = {0: 0}
    q = deque([0])
    while q:
        s = q.popleft()
        for (pv, pb), (ev, eb) in acts:
            if (s >> pv) & 1 == pb and (s >> ev) & 1 != eb:
                t = s ^ (1 << ev)
                w = 1 if ev == var else 0
                if d[s] + w < d.get(t, INF):
                    d[t] = d[s] + w
                    (q.append if w else q.appendleft)(t)
    return d


def with_track(system, L, ctl_positions):
    """Embed a controller (bits 0..nb-1) and a track of length L: controller bit i -> variable ctl_positions[i];
    track c1..cL -> variables 5..4+L. Returns (n, actions)."""
    nb, acts, plus, minus = system
    m = ctl_positions
    full = [((m[p], b1), (m[e], b2)) for (p, b1), (e, b2) in acts]
    full += [((m[plus[0]], plus[1]), (5, 1)), ((m[minus[0]], minus[1]), (5, 0))]
    for i in range(L - 1):
        full += [((5 + i, b), (6 + i, b)) for b in (0, 1)]
    return 5 + L + (nb - 5), full


def designated(L, k):
    """The distinguished farthest state of G(L, k) (variables as in with_track): controller mask 22 (L odd) or
    31 (L even), the alternating track ending in 1, every chain variable on."""
    g = 22 if L % 2 else 31
    for i in range(L):
        if (L - 1 - i) % 2 == 0:
            g |= 1 << (5 + i)
    for c in range(5 + L, 5 + L + k + 1):
        g |= 1 << c
    return g


def D_formula(L, k):
    return L * (L + 1) // 2 + (14 + 4 * k) * L + 22 + 7 * k


def r_values(w):
    ww = list(w) + [0]
    return [sum(1 for j in range(i, len(w)) if ww[j] != ww[j + 1]) for i in range(len(w))]


def full_checks(rep, Us):
    ok = True
    for k in range(1, 5):
        sysk = stretched(k)
        U = Us.get(k) or phases(edges(sysk[0], sysk[1]), sysk[0], sysk[2], sysk[3], lambda b: 1, 7)
        for L in range(1, 7):
            ctl = list(range(5)) + list(range(5 + L, 5 + L + k + 1))
            n, acts = with_track(sysk, L, ctl)
            if n > 16:
                continue
            d = full_bfs(n, acts)
            ident = True
            for s, v in d.items():
                cs = tuple((s >> c) & 1 for c in ctl)
                rv = r_values([(s >> (5 + i)) & 1 for i in range(L)])
                if U[rv[0] if rv else 0].get(cs, INF) + sum(rv) != v:
                    ident = False
                    break
            dS = True
            if n <= 13:
                tot = {s: 0 for s in d}
                g = designated(L, k)
                prof = []
                for var in range(n):
                    mf = min_flips(n, acts, var)
                    prof.append(mf.get(g, INF))
                    for s in d:
                        tot[s] += mf.get(s, INF)
                dS = all(tot[s] == d[s] for s in d)
                want = {0: L + 1, 1: 2 * L + 3, 2: 2 * L + 3, 3: L + 1, 4: 4 * L + 7}
                for i in range(L):
                    want[5 + i] = L - i
                for c in range(5 + L, 5 + L + k + 1):
                    want[c] = 4 * L + 7
                dS = dS and prof == [want[v] for v in range(n)] and d.get(g) == D_formula(L, k)
            far = max(d.values())
            unique = sum(1 for v in d.values() if v == far) == 1 and d.get(designated(L, k)) == far
            good = ident and far == D_formula(L, k) and len(d) == (35 + 10 * k) * 2 ** L and dS and unique
            ok = ok and good
    rep("full", ok, "G(L, k), L <= 6, k <= 4 (n <= 16), by breadth-first search: distance identity, maximum D(L, k), "
        "(35 + 10k) 2^L reachable states, a unique farthest state (the distinguished one); for n <= 13, d = S "
        "everywhere and the flip profile of the farthest state")
    eok = True
    for L in range(1, 10):
        n, acts = with_track(engine(), L, list(range(5)))
        d = full_bfs(n, acts)
        far = max(d.values())
        eok = eok and far * 2 == n * n + 11 * n - 50 and sum(1 for v in d.values() if v == far) == 1
    rep("full", eok, "original engine, L = 1..9 (n = 6..14): farthest distance (n^2 + 11n - 50)/2, a unique farthest state")
    return ok and eok


def run_clean(quiet=False):
    os.makedirs(os.path.join(HERE, "outputs"), exist_ok=True)
    rep = Report(quiet)
    dump, Us = {}, {}
    for k in (1, 2):
        Us[k] = certify("k=%d" % k, stretched(k), rep, EXPECT[k], interior=list(range(5, 5 + k)), dump=dump)
    certify("engine", engine(), rep, EXPECT_ENGINE, per_bit=False, dump=dump)
    full_checks(rep, Us)
    with open(os.path.join(HERE, "outputs", "uniform_vectors.json"), "w") as fh:
        json.dump(dump, fh)
    return rep.ok


def run_corrupt():
    """Each corrupted variant must fail at least one check, without raising an exception."""
    results = []
    for kind in ("guard", "chain", "increment"):
        rep = Report(quiet=True)
        try:
            if kind == "increment":
                bad = dict(EXPECT[1], unit_inc=37)
                certify("k=1 [corrupt: increment]", stretched(1), rep, bad, interior=[5], rmax=6)
            else:
                certify("k=1 [corrupt: %s]" % kind, stretched(1, corrupt=kind), rep, EXPECT[1], interior=[5], rmax=6)
            results.append((kind, not rep.ok, None))
        except Exception as e:  # an exception is a defect of the checker, not a detection
            results.append((kind, False, "%s: %s" % (type(e).__name__, e)))
    allok = True
    for kind, detected, err in results:
        print("corruption %-10s %s" % (kind, "detected (checks failed cleanly)" if detected
                                       else "ERROR: %s" % err if err else "NOT DETECTED"))
        allok = allok and detected
    return allok


def main():
    ok = run_clean()
    print("ALL PASS" if ok else "FAILURES")
    if "--corrupt" in sys.argv:
        print("\n--- corrupted variants (each must fail cleanly) ---")
        ok = run_corrupt() and ok
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
