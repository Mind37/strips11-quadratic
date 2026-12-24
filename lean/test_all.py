"""Reproduce the table and test rejection of corrupt inputs in isolated files."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys

root = Path(__file__).resolve().parent
src = root / 'All'
table = (src / 'Table.lean').read_text()
regen = run([sys.executable, '-B', 'make_all.py', *sys.argv[1:]],
            cwd=root, capture_output=True, text=True, check=True)
if regen.stdout != table:
    sys.exit('Table regeneration mismatch')
print('Reproduced All/Table.lean from the one-copy data')
proof = (src / 'Checks.lean').read_text().replace('import All.Table', table)
with TemporaryDirectory() as folder:
    path = Path(folder) / 'Negative.lean'
    for label, old, new in [
        ('one coordinate at phase two','3,7,7,3,15,15,15','3,7,7,3,15,13,15'),
        ('two-demand increment','then 4 else 8','then 4 else 7'),
        ('missing predecessor witnesses','actions.any (incoming s r)','false')]:
        if old not in proof:
            sys.exit('Missing mutation target: '+old)
        path.write_text(proof.replace(old,new,1))
        p = run(['lake','env','lean',str(path)], cwd=root, capture_output=True,text=True)
        if not p.returncode or not all(x in p.stdout for x in
                ('is false', 'Tactic `decide`', 'exhaustive check')):
            sys.exit(p.stdout+p.stderr+'Unexpected result: '+label)
        print('Lean rejected', label)
