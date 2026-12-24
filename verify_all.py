"""Single reproduction command for the paper (Python 3 standard library only).

    python3 -I verify_all.py      exit status 0 only if every check passes

1. certificate.py: one-copy certificate, k = 2 cross-check, Appendix B (the original engine), and the full-system checks;
2. certificate.py corruption tests: three broken variants must each fail cleanly;
3. optimize.py: the optimization of Section 9, for 8 <= n <= 1000;
4. every example in examples/ against its expected goal distance and farthest distance (check.py's search).
"""
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import certificate  # noqa: E402
import check  # noqa: E402

EXAMPLES = {  # file: (goal distance, farthest distance)
    "L3_k2_n11.txt": (108, 108), "L4_k4_n14.txt": (180, 180), "L5_k1_n12.txt": (134, 134),
    "L6_k3_n15.txt": (220, 220), "L7_k2_n15.txt": (218, 218), "n8_60.txt": (60, 60), "n9_71.txt": (71, 71), "L5_k2_n13.txt": (161, 161),
}


def main():
    ok = True
    print("Python %s" % sys.version.split()[0])
    print("== 1. certificate")
    good = certificate.run_clean(quiet=True)
    print("   %s" % ("pass" if good else "FAIL"))
    ok = ok and good
    print("== 2. corruption tests")
    ok = certificate.run_corrupt() and ok
    print("== 3. optimization")
    r = subprocess.run([sys.executable, "-I", os.path.join(HERE, "optimize.py")], capture_output=True, text=True)
    good = r.returncode == 0 and "ALL PASS" in r.stdout
    print("   %s" % ("pass" if good else "FAIL\n" + r.stdout[-2000:]))
    ok = ok and good
    print("== 4. examples")
    for f, (want_goal, want_far) in sorted(EXAMPLES.items()):
        with open(os.path.join(HERE, "examples", f)) as fh:
            n, acts, start, goal = check.parse(fh.read())
        d = check.distances(n, acts, start)
        good = d.get(goal) == want_goal and max(d.values()) == want_far
        ok = ok and good
        print("   %-16s goal %s (expected %d), farthest %d (expected %d): %s"
              % (f, d.get(goal), want_goal, max(d.values()), want_far, "pass" if good else "FAIL"))
    print("ALL PASS" if ok else "FAILURES")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
