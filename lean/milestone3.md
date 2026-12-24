# Milestone 3 — all reachable states

The entry point is [StripsPilot.Full.All.main](All.lean). It proves Theorem 1 of
[the paper](../paper/longest-plan-paper.md) for all positive k and L. The task uses
the same finite actions, start and designated goal as Milestone 2. The proof uses
only the Lean standard library.

## Reading the statement

* `system k L hk` has L+k+6 Boolean addresses. An accessible assignment is one reached
  by an executable finite list from the all-off assignment.
* `Count P n` gives a list of length n with no duplicates, containing exactly the objects
  satisfying P. The count applies to finite assignments. The infinite false tail used
  in intermediate proofs contributes no extra states.
* `Distance T y d` gives an execution of length d to y and a lower bound d on every
  such execution. The distance maximum is taken from the fixed start.
* `flips l` replays the list. Each changed value increments its address's counter.
  A redundant write costs a step and contributes no flip. The theorem supplies a plan
  whose length equals its total flips, and shows that its counters are componentwise
  minimal among all plans to the same assignment. This gives the sum identity directly.
  A shortest plan can vary in order, while its counts are fixed.
* [goalProfile](All/Goal.lean) proves the paper's Corollary 15 in the change-only model.
  The counts for h0 and h3 are L+1, for h1 and h2 they are 2L+3, and for h4, each
  interior copy and z they are 4L+7. Track index i starts at zero and costs L−i.
  [Lists](All/Lists.lean) proves both directions between counted executions and action lists.

## Why one interior representative suffices

Revision 5 used a two-copy reference controller for mixed interiors. Revision 6 and the Lean
proof keep one interior copy at a time. Lemma 13 derives the endpoint comparison by appending
a legal flip in either direction and using parity. This works because the following property
of this particular controller is verified for every number of demands.

Fix the exterior switches with h4 on and z off. Whenever a representative value is
reachable, both values are reachable. Switching between those endpoint choices leaves
every exterior minimum unchanged and changes the interior minimum by exactly one.
The theorem [mix](All/Phase.lean) proves this from the checked table.

For example, with three interior copies ending in 110, suppose the cheaper representative
ends off. First realize the uniform endpoint 000 and turn on the first two copies
left to right. If the cheaper one ends on, realize 111 and turn off the last copy.
The unchanged boundary values enable either required partial sweep. For general k,
the same argument applies at any split. Projecting onto each individual copy supplies
the matching lower bound. The count uses a fixed last-copy convention, so choosing a
cheaper endpoint for the cost proof cannot double-count states.

## Proof dependencies

1. [Table](All/Table.lean), [Checks](All/Checks.lean) and [Bounds](All/Bounds.lean)
   encode and verify candidate per-bit costs for the seven-bit controller.
   [Phase](All/Phase.lean) extends the finite comparisons to all demand counts using
   parity and a two-demand increment. [Attain](All/Attain.lean) follows tight predecessors
   by induction on cost plus demand count. This establishes attainability independently
   of the program that proposed the table.
2. [Track](All/Track.lean) represents an arbitrary word by its minimum flip counts.
   From right to left each count stays equal or rises by one, as dictated by parity.
   [Expand](All/Expand.lean) realizes each observation by writing just the required prefix.
3. [Lower](All/Lower.lean) tracks the physical flip counts and proves potential bounds
   for every choice of representative. [Recipe](All/Recipe.lean) and
   [Decode](All/Decode.lean) give a matching construction for every reachable endpoint.
4. [Optimal](All/Optimal.lean) proves equality of the coordinate bounds and distance,
   then analyzes equality in the global upper bound to derive uniqueness.
5. [Counting](All/Counting.lean) and [Census](All/Census.lean) enumerate 45 uniform
   controller assignments and 10 possibilities at each of k−1 nontrivial splits.
   Each supports all 2^L track words. The inverse recovers the last-copy projection,
   the split and the word, establishing injectivity.
6. [Lists](All/Lists.lean) and [All.lean](All.lean) transfer the results to the finite
   task and combine them. The worked example G(5,2) has 1,760 reachable assignments
   and maximum distance 161. [Audit](Audit.lean) also checks 90 states for G(1,1).

## Reproduction and limits

Run these commands in the Lean directory with the pinned toolchain.

```sh
./verify.sh
python3 -B test_all.py
```

The first command needs no Python data. The second regenerates the table from the
paper's one-copy data and asks Lean to reject three damaged versions in temporary
directories. The [clean audit](milestone3.log) records only propext, Classical.choice
and Quot.sound for the combined theorem. See also the [negative tests](milestone3-tests.log).

The formal result concerns this family. It leaves open the optimal asymptotic growth
over all STRIPS(1,1) instances and the polynomial-length question. It does not formalize
the historical comparison, the separate original engine in Appendix B, or a theorem
that arbitrary controllers have the one-copy property.
