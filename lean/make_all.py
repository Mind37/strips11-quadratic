"""Untrusted table for the one-copy controller. Run from the Lean directory."""
import json,sys
from pathlib import Path
root=Path(__file__).resolve().parent
src=Path(sys.argv[1]) if len(sys.argv)>1 else root.parent/'outputs/uniform_vectors.json'
data=json.loads(src.read_text())['k=1']
rows=data['phases']
def tree(s):
    if len(s)<7:
        a,b=tree(s+'1'),tree(s+'0')
        if a==b:return a
        return f'(if s {len(s)} then {a} else {b})'
    if s not in rows['unit'][0]:return 'none'
    def vec(r):
        return '⟨'+','.join(str(rows['bit'+str(i)][r][s]) for i in range(7))+'⟩'
    return 'some ⟨'+','.join(vec(r) for r in range(3))+','+str(s in data['classes']['H']).lower()+'⟩'
print("""import Full
namespace StripsPilot.Full.All
structure Vec where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  x : Nat
  z : Nat
structure Entry where
  zero : Vec
  one : Vec
  two : Vec
  grows : Bool
-- Candidate data only. Checked by the kernel in Checks.lean.
def lookup (s : Hub) : Option Entry :=""")
print('  '+tree('').replace(' else ', ' else\n    '))
print('end StripsPilot.Full.All')
