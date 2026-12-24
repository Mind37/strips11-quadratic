"""Compare actual Lean finite tasks with the public examples, accounting for bit order."""
from pathlib import Path
from subprocess import check_output
import sys

root = Path(__file__).resolve().parent
paper = Path(sys.argv[1]) if len(sys.argv) > 1 else root.parent
text = check_output(["lake", "env", "lean", "--run", "Export.lean"], cwd=root, text=True)
count = 0
for line in text.splitlines():
    cells = line.split()
    if cells[0] == "task":
        L, k, D = map(int, cells[1:])
        n = L + k + 6
        # File order h0..h4, track, x's, z expressed as Lean indices.
        order = [*range(5), *range(6+k, n), *range(5, 6+k)]
        def file_lit(tok):
            return tok[0] + str(order.index(int(tok[1:])-1)+1)
        actions = []
    elif cells[0] == "action":
        actions.append('action ' + ' '.join(map(file_lit, cells[1:])))
    elif cells[0] == "goal":
        bits = ''.join(cells[1][i] for i in order)
        file = paper / "examples" / f"L{L}_k{k}_n{n}.txt"
        lines = [l.strip() for l in file.read_text().splitlines() if l.strip() and not l.startswith("#")]
        if sorted(lines) != sorted(actions + [f"vars {n}", "start "+"0"*n,"goal "+bits]):
            sys.exit(f"instance mismatch for {file}")
        result = check_output([sys.executable, "-I", str(paper / "check.py"), str(file)], text=True)
        if not result.startswith(f"shortest plan: {D} actions "):
            sys.exit(f"distance mismatch for {file}")
        print(f"{file.name}: {len(actions)} actions, start, complete goal and distance {D} match")
        count += 1
    else:
        sys.exit(line)
if count != 6:
    sys.exit("expected six instances")
