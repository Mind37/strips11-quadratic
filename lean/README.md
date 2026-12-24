# Lean verification of the stretched STRIPS construction

**Milestone 3 complete.** [All.lean](All.lean) proves all three conclusions of Theorem 1
of the [paper](../paper/longest-plan-paper.md) for a single finite STRIPS task, for every
positive track length L and positive number k of interior chain variables. Lean takes k first.

* The goal is uniquely farthest from the all-off start. Its shortest distance is
  L(L+1)/2 + (14+4k)L + 22 + 7k.
* Exactly (35+10k)·2^L different complete assignments are reachable.
* At every reachable assignment a single shortest plan achieves the individual minimum
  flip count of each variable. Every shortest plan to that assignment has those counts.

The [Milestone 3 proof guide](milestone3.md) explains the alternative one-copy argument
and maps the formal statements to the paper. [Full.lean](Full.lean) contains the optimized
bound and refutation from [Milestone 2](milestone2.md). The [Milestone 1 notes](milestone1.md)
cover the reference controller and provenance.

## Verify

From this directory, with Elan and the pinned Lean 4.33.1 toolchain:

```sh
./verify.sh
```

Only Lean's standard library is required. The checked-in Lean files suffice without Python,
Mathlib, the upstream project, or any input logs. [Audit.lean](Audit.lean) prints the principal
theorems and axiom dependencies, and checks the 10-, 13- and 100-variable specializations.

- [Clean build and audit](milestone3.log) with the pinned toolchain and no prior build cache. Individual timings will vary.
- [Project verification](milestone3-project.log) records the run in the installed directory.
- The main bound and refutation depend only on propext, Classical.choice and Quot.sound.
  No custom axioms, sorry placeholders or native_decide. The finite proof uses decide +kernel.

Optional diagnostics after the Lean build:

```sh
python3 -B test_all.py
python3 -B test.py
python3 -B compare.py
```

[Milestone 3 tests](milestone3-tests.log) check table reproduction and reject three corrupted inputs.
[Earlier results](milestone2-tests.log) include regeneration of both controller inputs, three deliberately
damaged inputs rejected by Lean, and six complete comparisons with the paper's replication package.
[Export.lean](Export.lean) evaluates the very same finite task definition used in the theorem.
[compare.py](compare.py) translates addresses to the example format, compares all actions with
multiplicity, checks the all-off start and every goal bit, then runs the paper's BFS checker.
The two other examples at n = 8 and 9 belong to different constructions.

## Theorems and scope

In StripsPilot.Full.All, the main entry points are as follows.

| Theorem | Meaning |
|---|---|
| main | The three conclusions together on finite assignments and lists of actions. |
| farthest | Exact greatest distance and uniqueness of the endpoint. |
| reachableCount | A duplicate-free enumeration with the stated length, covering exactly the reachable assignments. |
| allStates | A common minimizing plan, equality of distance and sum of minima, and identical counts for all shortest plans. |
| goalProfile | The address-by-address formulas at the farthest state, in the change-only Path model. |

The following earlier theorems are in StripsPilot.Full.

| Theorem | Meaning |
|---|---|
| constructed | The specific finite task has minimum solution length L(L+1)/2 + (14+4k)L + 22 + 7k. |
| family_upper, optimized | No split with this size has a larger designated-goal value. The rounded split attains the floor formula for n ≥ 10. |
| main_bound | For each n ≥ 10 there exists a task on exactly n Boolean variables whose shortest plan has length floor((64n² − 136n − 31)/56). |
| counterexamples | For natural C and every n ≥ 2C + 10, there is a solvable task for which every plan reaching the goal has 2·length > n² + 2Cn. |
| no_half_quadratic_bound | No single natural C works for every solvable finite task. |

The existential form of main_bound directly witnesses the lower bound on the unrestricted
extremal function. It does not assert global optimality. The threshold 2C + 10 is sufficient,
with no claim that it is sharp. The inequalities use doubled lengths so odd n induces no
rounding. The Lean quantifier is over natural C. For any real constant, choosing a nonnegative
integer at least that large yields the real-coefficient consequence by monotonicity.
That last Archimedean observation is stated in prose, not formalized over the reals.

The conjecture is the one recorded in the public
[research log](https://github.com/galvusdamor/lean4-strips11/blob/c913201dea5c86d1de9e17fb5fd248c82ae1311d/HANDOFF.md#L11216-L11234).
A larger quadratic upper bound and the polynomial-length question remain open.

## Milestone 2 proof guide

1. [Task](Full/Task.lean) defines moves as one tested Boolean and one assigned Boolean on
   distinct addresses. The proof first uses natural-number addresses and shows that all reads
   and writes lie below n. Addresses in order are h0..h4, k copies, z and L track cells.
   [Rules](Full/Rules.lean) proves that an executable action list implements precisely the
   inductively specified action relation.
2. [Order](Full/Order.lean) proves the prefix property including the boundary bits. Reading the
   last copy positively or the first negatively gives the same required value on any selected copy.
3. [Counts](Full/Counts.lean) tracks the parity and monotonicity of track flip counts. Adjacent
   goal bits differ, so counts strictly decrease to a last count at least one. Thus the first
   bit flips at least L times and the entire track costs at least L(L+1)/2.
4. [Lower](Full/Lower.lean) projects any solution to a reference walk for each representative.
   Importantly the number r of first-bit flips can exceed L. Its parity still agrees with L,
   so the endpoint matches the controller theorem. Count the hub and first copy together at
   18L + 29 or more and each other copy at 4L + 7 or more.
5. [Sweep](Full/Sweep.lean), [Lift](Full/Lift.lean) and [Exact](Full/Exact.lean) expand the
   attaining walk. Turn copies on left to right and off right to left. At the observations
   write prefixes of lengths L, L−1, ..., 1. This gives a path within the lower bound, hence
   equality.
6. [Finite](Full/Finite.lean) transfers the path result to actual lists of actions on Fin n.
   Tasks have a finite action list, an all-off start and a complete Boolean goal. The finite
   semantics allow redundant writes. Removing them never increases length and the internal
   path semantics require actual changes. Both directions are proved in Lean.
7. [Optimize](Full/Optimize.lean) completes the square using integer equalities. Choosing
   L = floor((8n−26)/14) makes the squared error at most 49 in units of 1/56, so the best
   integral length equals the floor of the real maximum. [Full.lean](Full.lean) finishes the
   bound and refutation.
