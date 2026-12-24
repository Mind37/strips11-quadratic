# A quadratic lower bound of 8n²/7 − O(n) for shortest plans in STRIPS(1,1)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25602356.svg)](https://doi.org/10.5281/zenodo.25602356)

Archived at Zenodo: [10.5281/zenodo.25602356](https://doi.org/10.5281/zenodo.25602356) always resolves to the latest
version.
- **Version 1.3.0** adds a Lean 4 proof of the main theorem, the lower bound and the refutation (`lean/`), and
  revises the paper to a one-copy argument with a matching one-copy certificate.
- **[Version 1.1.0](https://doi.org/10.5281/zenodo.25602666)** archives revision 4 and the code and examples used in revision 5.
- **Version 1.0.1** adds this DOI to the paper; the code is unchanged.
- **Version 1.0.0** is [10.5281/zenodo.25602357](https://doi.org/10.5281/zenodo.25602357).

*The paper is dated December 24, 2026.*

In propositional STRIPS planning with one precondition and one effect per action (STRIPS¹₁), plan existence is
NP-hard, and it is open whether it lies in NP. It would be, if every solvable instance had a plan of polynomial
length. Let L(n) be the largest length of a shortest plan over all solvable instances with n Boolean variables.

This repository holds the paper and the programs that check it. The paper is
[`paper/longest-plan-paper.pdf`](paper/longest-plan-paper.pdf). Its main results are:

- **Main theorem (Theorem 1).** A five-variable controller from the lean4-strips11 project writes alternating values
  into a one-way track. Stretching its variable h₄ into an ordered chain of k copies gives a system G(L, k) on
  n = L + k + 6 variables, which the paper determines exactly for every track length L and number k of interior chain variables:
  - it has a unique farthest state, at distance L(L+1)/2 + (14 + 4k)L + 22 + 7k;
  - it has (35 + 10k)·2^L reachable states;
  - every distance equals the sum over the variables of the fewest flips each must make.
- **Lower bound (Corollary 2).** For every n ≥ 10, L(n) ≥ ⌊(64n² − 136n − 31)/56⌋ = (8/7)n² − O(n). The strongest
  earlier quadratic construction we identified has leading coefficient 1/2.
- **Refutation (Corollary 3).** For every constant C there is an n with L(n) > n²/2 + Cn. This refutes a conjecture
  recorded in the public lean4-strips11 research log. Already L(13) ≥ 161 > 156.
- **The earlier engine (Appendix B).** The same method derives the original engine's farthest distance,
  (n² + 11n − 50)/2, independently.

The proof rests on a finite certificate for a 128-state controller with one interior copy, an induction, and a
projection–expansion argument that reduces any number of copies to one. The Python programs check every finite fact,
and they check the formulas against plain breadth-first search on the full systems. Theorem 1, the lower bound and
the refutation are also verified in Lean 4 (`lean/`).

## Run it

Only the Python 3 standard library is needed.

```
python3 -I verify_all.py              # everything below, plus every example; exit 0 only if all pass   (~2 s)
python3 -I certificate.py --corrupt   # Proposition 9, Appendix B, full-system BFS, three corrupted variants (~1 s)
python3 -I optimize.py                # the optimization over the split, 8 <= n <= 1000                   (~1 s)
python3 -I check.py examples/L5_k1_n12.txt --all     # an independent shortest-plan checker
paper/build.sh                        # runs verify_all.py, then pandoc and tectonic
```

The Lean proof needs Elan and the pinned toolchain (Lean 4.33.1) and only Lean's standard library:

```
cd lean && ./verify.sh                # builds the proof and prints the axiom audit (~20 s from scratch)
```

The main results depend only on `propext`, `Classical.choice` and `Quot.sound`; there are no `sorry`s, custom axioms
or `native_decide`. See [`lean/README.md`](lean/README.md) for the theorem names and optional diagnostics.

The outputs of these runs are in `outputs/`; `outputs/verify_all.log` is the authoritative reproduction log (Python
3.13.1).

## Contents

| Path | What it is |
|---|---|
| `certificate.py` | The finite certificates. Checks (F1)–(F7) of Proposition 9 for the one-copy controller (k = 1), with a k = 2 cross-check, including uniqueness of each phase maximizer, the complete flip profile of the farthest state (Corollary 15), the analogue for the original engine, and the full systems by breadth-first search: G(L, k) for L ≤ 6, k ≤ 4, and the engine for L ≤ 9, each with a unique farthest state. Also runs three corrupted variants, each of which must fail cleanly. |
| `optimize.py` | The integer optimization of Section 9 and the floor formula, for 8 ≤ n ≤ 1000. |
| `check.py` | A shortest-plan checker for the instance format (`vars n`, `action P E`, `start s`, `goal g`). |
| `verify_all.py` | One command for everything, including each example against its expected distance. |
| `examples/` | G(L, k) at the distinguished farthest state for six (L, k) (108, 134, 161, 180, 218, 220; 161 is the worked example G(5, 2)), and the explicit n = 8 and n = 9 systems of the Discussion (60, 71). |
| `lean/` | The Lean 4 formalization: Theorem 1 for all k, L ≥ 1 (`All.lean`), the optimized bound and the refutation (`Full.lean`), the axiom audit (`Audit.lean`), proof guides (`milestone1–3.md`) and build logs. |
| `paper/` | The paper: Markdown source, generated LaTeX and PDF, and the build script. |
| `outputs/` | Logs, the per-state cost vectors (`uniform_vectors.json`) and the optimization table. |

## Credit

The controller and track are from the lean4-strips11 project
(github.com/galvusdamor/lean4-strips11, commit c913201). That project also observed the 4L + 7 writes of h₄ and proved
a forced-write bound for its fixed goal in Lean. The stretching, the exact analysis of the family, the optimization,
the independent derivation of the engine's formula and the Lean formalization in `lean/` are this work's; the
formalization copies no upstream Lean source and imports no upstream modules.

## License

MIT (see `LICENSE`).
