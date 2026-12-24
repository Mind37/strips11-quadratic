"""Optimization over the split n = L + k + 6 (Section 9 of the paper; Python 3 standard library only).

    python3 -I optimize.py        prints the checks and writes outputs/optimize_table.tsv

Uses the formula of Theorem 1, D(L, k) = L(L+1)/2 + (14 + 4k)L + 22 + 7k, and compares three columns: the original
engine (n^2 + 11n - 50)/2 (Appendix B), the best single fixed track length L <= 7 (Remark 17), and the optimum of the
construction over 1 <= L <= n - 7. Every value here is deduced from the formulas; the formulas themselves are
checked against breadth-first search by certificate.py (G(L, k) for n <= 16, the engine for n <= 14).
"""
import os
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
F1 = {1: 48, 2: 68, 3: 89, 4: 111, 5: 134, 6: 158, 7: 183}


def D(L, k):
    return L * (L + 1) // 2 + (14 + 4 * k) * L + 22 + 7 * k


def Dn(n, L):
    return D(L, n - 6 - L)


def engine(n):
    return Fr(n * n + 11 * n - 50, 2)


def seven(n):
    vals = [F1[L] + (4 * L + 7) * (n - L - 7) for L in F1 if n >= L + 7]
    return max(vals) if vals else None


def main():
    ok = True
    # 1. the substituted polynomial: -7/2 L^2 + (4n - 33/2) L + 7n - 20, checked on a grid of exact integers
    poly = lambda n, L: Fr(-7, 2) * L * L + (4 * n - Fr(33, 2)) * L + 7 * n - 20  # noqa: E731
    sub_ok = all(Dn(n, L) == poly(n, L) for n in range(8, 200) for L in range(1, n - 6))
    print("1. D(n, L) = -7/2 L^2 + (4n - 33/2) L + 7n - 20 on 1 <= L <= n - 7, 8 <= n < 200: %s" % sub_ok)
    ok = ok and sub_ok
    # 2. integer maximization: enumeration vs the two integers around (8n - 33)/14, clipped
    rows, mism, ties = [], 0, 0
    for n in range(8, 1001):
        feas = range(1, n - 6)
        best = max(Dn(n, L) for L in feas)
        arg = [L for L in feas if Dn(n, L) == best]
        ties += len(arg) > 1
        x = Fr(8 * n - 33, 14)
        cand = {min(max(int(x), 1), n - 7), min(max(int(x) + 1, 1), n - 7)}
        if max(Dn(n, L) for L in cand) != best:
            mism += 1
        rows.append((n, arg[0], n - 6 - arg[0], best, len(arg)))
    print("2. enumeration vs the two integers around (8n-33)/14 for 8 <= n <= 1000: %d mismatches; %d sizes with a tie"
          % (mism, ties))
    ok = ok and mism == 0
    # 3. small n, rounding loss and the asymptotic comparison
    for n in (8, 9, 10):
        r = rows[n - 8]
        print("3. n = %d: best L %d, k %d, D %d; engine %s; seven-track envelope %s" % (n, r[1], r[2], r[3], engine(n), seven(n)))
    loss_ok, lb_ok = True, True
    for n in range(11, 1001):
        x = Fr(8 * n - 33, 14)
        real_max = poly(n, x)
        best = rows[n - 8][3]
        if not (1 <= x <= n - 7 and real_max - best <= Fr(7, 8)):
            loss_ok = False
        if not best > engine(n):
            lb_ok = False
    print("3. for 11 <= n <= 1000: real maximizer feasible and rounding loss <= 7/8: %s; beats the engine: %s"
          % (loss_ok, lb_ok))
    # algebra: real maximum = 7n - 20 + (8n - 33)^2 / 56 = (8/7) n^2 - (17/7) n + 529/56 ... check symbolically
    for n in (11, 50, 999):
        rm = poly(n, Fr(8 * n - 33, 14))
        alt = 7 * n - 20 + Fr((8 * n - 33) ** 2, 56)
        exp = Fr(8, 7) * n * n - Fr(17, 7) * n + Fr(1089, 56) - 20
        assert rm == alt == exp, (n, rm, alt, exp)
    print("3. real maximum = 7n - 20 + (8n-33)^2/56 = (8/7)n^2 - (17/7)n + 1089/56 - 20 (checked exactly at n = 11, 50, 999)")
    diff = lambda n: Fr(8, 7) * n * n - Fr(17, 7) * n + Fr(1089, 56) - 20 - Fr(7, 8) - engine(n)  # noqa: E731
    print("   lower bound minus engine: %s at n = 11, increasing: %s (difference of consecutive terms is positive)"
          % (diff(11), all(diff(n + 1) > diff(n) for n in range(11, 1000))))
    ok = ok and loss_ok and lb_ok
    # 4. table, and the fixed-track crossover
    want = {20: (9, 5, 408), 30: (15, 9, 955), 50: (26, 18, 2735), 100: (55, 39, 11185)}
    for n, (L, k, d) in want.items():
        r = rows[n - 8]
        good = (r[1], r[2], r[3]) == (L, k, d)
        ok = ok and good
        print("4. n = %d: (L, k, D) = (%d, %d, %d) %s" % (n, r[1], r[2], r[3], "as stated" if good else "DIFFERS from %s" % (want[n],)))
    for n in (46, 47, 48):
        print("4. crossover: n = %d: seven-track envelope %s, engine %s" % (n, seven(n), engine(n)))
    os.makedirs(os.path.join(HERE, "outputs"), exist_ok=True)
    with open(os.path.join(HERE, "outputs", "optimize_table.tsv"), "w") as f:
        f.write("n\tengine\tseven_track_envelope\tuniform_D\tbest_L\tbest_k\tties\tuniform_label\n")
        for n, L, k, d, t in rows:
            label = "from Theorem 1 (formula also checked by BFS in certificate.py for L <= 6, k <= 4)" if n <= 16 else "from Theorem 1"
            f.write("%d\t%s\t%s\t%d\t%d\t%d\t%d\t%s\n" % (n, engine(n), seven(n), d, L, k, t, label))
    print("\nn    engine   seven-track   uniform  (L, k)")
    for n in (10, 12, 14, 16, 18, 20, 25, 30, 47, 48, 50, 100):
        r = rows[n - 8]
        print("%-4d %-8s %-13s %-8d (%d, %d)" % (n, engine(n), seven(n), r[3], r[1], r[2]))
    fl_bad = [n for n in range(10, 1001) if rows[n - 8][3] != (64 * n * n - 136 * n - 31) // 56]
    print("5. exact form: family optimum = floor((64n^2 - 136n - 31)/56) for 10 <= n <= 1000: %s"
          % ("yes" if not fl_bad else "NO at %s" % fl_bad[:5]))
    ok = ok and not fl_bad
    print("ALL PASS" if ok else "FAILURES")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
