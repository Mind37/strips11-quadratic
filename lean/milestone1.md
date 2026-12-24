# Milestone 1 — exact controller bounds in Lean 4

**Passed.** For the seven controller variables in Table 1 of the [paper](../paper/longest-plan-paper.md) at k = 1,
Lean proves simultaneous attainment and lower bounds for **every** number r of alternating observations.
This includes zero. The full track and arbitrary-length chain are outside this milestone.

## Statement

In [StripsPilot.lean](StripsPilot.lean), `StripsPilot.controller_exact` says:

- For each natural r there exists a controller walk from all off to the designated endpoint with
  exactly r observations, 18r + 29 controller actions and 4r + 7 actual flips of x.
- Every controller walk with those observations and that endpoint takes at least 18r + 29 actions
  and flips x at least 4r + 7 times. These inequalities hold separately, even for non-shortest walks.

The endpoint is 0110111 for odd r and 1111111 for even r in the order h0 h1 h2 h3 h4 x z.
For example, five observations require 119 controller actions and 27 flips of x.
The paper's 13-variable example has an additional copy and a track, so its corresponding total is
119 + 27 + 15 = 161. This final combination is an illustration, not yet a Lean theorem here.

## Reproduce

Run in this directory with Elan and the pinned Lean 4.33.1 toolchain.

```sh
./verify.sh
python3 -B test.py
```

The first command builds the project and prints the theorem and axiom dependencies. Only Lean's
standard library is needed. The checked-in Lean files are sufficient without Python or Mathlib.
The second command is optional. It regenerates both candidate inputs in memory from the sibling
paper/replication directory, then requires explicit Lean rejection of three mutations in temporary files.
Run the first command before the second.

[Clean build and axiom report](verification.log) on this arm64 Mac took 4.08 seconds including Lake and
the audit, with no prior project build artifacts. The installed toolchain was already available.
This is one timing, not a guarantee. [Mutation results](tests.log) show both inputs reproduced exactly,
and Lean rejected an increased unit potential, an increased flip potential, and a bad first loop action.

The final theorem uses only propext, Classical.choice and Quot.sound. The finite check uses
`decide +kernel`, not native evaluation. There are no proof placeholders, new axioms or Python
results asserted as premises. The correspondence of the handwritten action list to the published
model still deserves human review.

## How the proof works

[Model](StripsPilot/Model.lean) defines the 16 controller actions, a legal walk and the two guards.
Observing h0 on or h3 off in alternating order records a possible write to the first track bit.
Observations have no controller cost and do not change the controller. A walk may pass opportunities
without recording them. Counting redundant writes as actions permits more walks than the paper,
while x counts only actual changes.

[Data](StripsPilot/Data.lean) is a candidate table produced by [generate.py](generate.py)
from the k = 1 vectors of the paper. The labels outside, dead and live correspond to the proposed
complement of R, C and H. Lean needs only the following closure properties. No enabled move from
a certified state may enter outside, and dead cannot reach live. Thus a walk ending at a live target
never passes through dead. No exact classification of all reachable states is assumed.

For a live state s use four natural-number potentials. For each cost let a be 18 (actions) or 4
(x flips). Take the even potential from V₂(s) and the odd potential from V₁(s) + a, using the
corresponding cost vector. These numbers are merely guesses until checked.

[Certificate](StripsPilot/Certificate.lean) checks all 128 Boolean assignments against every enabled
action and both possible guards. For parity p, an action s → t of cost c must satisfy

    P_p(t) ≤ P_p(s) + c.

An observation must satisfy

    P_next(s) + a ≤ P_p(s).

Consequently a walk of cost b with r observations ending in a live state satisfies

    a r + P_parity(r)(s) ≤ b + P_even(start).

[The induction](StripsPilot.lean) proves this for both costs. Initial potentials are 36 and 8.
At the respective parity targets they are 65 and 15. Subtraction gives the constants 29 and 7.
This avoids formalizing a shortest-path algorithm or the entire all-endpoint recurrence.

[Witness](StripsPilot/Witness.lean) verifies three [instruction lists](StripsPilot/Routes.lean)
found by [routes.py](routes.py). A closed walk supplies two observations in 36 actions and 8 x flips.
Prepending that loop preserves the polarity of subsequent observations. The even and odd finishing
walks use respectively (0, 29, 7) and (1, 47, 11) for observations, actions and flips. Lean proves
replay soundness and induction over r, giving witnesses for all r.

## Upstream comparison and provenance

Reviewed galvusdamor/lean4-strips11 at commit c913201dea5c86d1de9e17fb5fd248c82ae1311d.

- [Basic.lean](https://github.com/galvusdamor/lean4-strips11/blob/c913201dea5c86d1de9e17fb5fd248c82ae1311d/lean/Strips11/Basic.lean)
  represents states by Boolean functions and actions by one tested literal and one assigned literal.
  Our generic State and Action encode the same operations independently. Walk specializes to the controller
  and adds observations. No formal interoperability theorem or upstream build is claimed.
- [EngineFamily.lean](https://github.com/galvusdamor/lean4-strips11/blob/c913201dea5c86d1de9e17fb5fd248c82ae1311d/lean/Strips11/EngineFamily.lean)
  and [M8Gate.lean](https://github.com/galvusdamor/lean4-strips11/blob/c913201dea5c86d1de9e17fb5fd248c82ae1311d/lean/Strips11/M8Gate.lean#L928-L987)
  concern the original engine and fixed goal. Its write count for h4 differs from actual flips of x
  in the stretched system. Credit for the original controller and track belongs to that project.
- The repository metadata returned no overall license. The pinned recursive tree showed
  [an Apache 2.0 license under lean-mx](https://github.com/galvusdamor/lean4-strips11/blob/c913201dea5c86d1de9e17fb5fd248c82ae1311d/lean-mx/LICENSE).
  I found no license expressly covering lean/Strips11. This pilot copies no upstream Lean source
  and imports no upstream modules.

## Recommendation for Milestone 2

First formalize the alternating track goal. Project any solution to the controller and mark the first L
writes that flip c1. Prove each c_i flips at least L−i+1 times and the marked observations have the
required polarities. Conversely insert decreasing prefix writes of lengths L through 1 at the marked
opportunities. This should give the k = 1 designated-goal distance L(L+1)/2 + 18L + 29.

Next project onto one chosen interior representative using the chain prefix invariant. Each omitted
copy independently costs at least 4L+7 flips, since each can itself be retained. Expand a witness by
turning copies on left to right and off right to left. This targets the single-goal bound for all k.
Only then optimize L and k. The full STRIPS instance, track proof, projection and expansion, global
extremal bound, uniqueness, reachable counts and all-state flip profiles remain to be formalized.
