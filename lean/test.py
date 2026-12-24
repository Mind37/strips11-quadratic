"""Regenerate inputs and make sure Lean actually rejects each damaged proof."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
import sys

root = Path(__file__).resolve().parent
src = root / 'StripsPilot'
for name, module in [('generate.py','Data'), ('routes.py','Routes')]:
    result = run([sys.executable, '-B', name], cwd=root, capture_output=True, check=True)
    if result.stdout != (src/(module+'.lean')).read_bytes():
        sys.exit('Generated input differs: '+module)
    print('reproduced', module)

with TemporaryDirectory() as folder:
    for label, dep, proof, old, new in [
        ('unit potential', 'Data', 'Certificate', 'live 65 47 15 11','live 66 47 15 11'),
        ('flip potential', 'Data', 'Certificate', 'live 65 47 15 11','live 65 47 16 11'),
        ('loop action', 'Routes', 'Witness', 'cycle2 : List Nat := [2,', 'cycle2 : List Nat := [0,')]:
        inp = (src/(dep+'.lean')).read_text()
        if old not in inp:
            sys.exit('Mutation missing: '+label)
        text = (src/(proof+'.lean')).read_text()
        text = text.replace('import StripsPilot.'+dep, inp.replace('import StripsPilot.Model',''))
        if dep == 'Data':
            text = 'import StripsPilot.Model\n'+text
        path = Path(folder)/'Damaged.lean'
        path.write_text(text.replace(old,new,1))
        result = run(['lake','env','lean',str(path)], cwd=root, capture_output=True, text=True)
        if not result.returncode or 'is false' not in result.stdout or 'Tactic `decide`' not in result.stdout:
            sys.exit(result.stdout + result.stderr + 'Unexpected result: '+label)
        print('Lean rejected', label)
