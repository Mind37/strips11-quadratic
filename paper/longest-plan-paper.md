---
title: "A quadratic lower bound of $8n^2/7 - O(n)$ for shortest plans in STRIPS with one precondition and one effect"
author: '`Bill Parker\\[2pt]\small Mind37`{=latex}'
date: "December 24, 2026"
documentclass: article
classoption: [11pt]
geometry: margin=1in
numbersections: true
colorlinks: true
linkcolor: blue
urlcolor: blue
header-includes: |
  \usepackage{amsmath,amssymb,amsthm}
  \usepackage{booktabs}
  \usepackage{needspace}
  \usepackage{tikz}
  \usetikzlibrary{positioning,arrows.meta}
  \newtheorem{theorem}{Theorem}
  \newtheorem{proposition}[theorem]{Proposition}
  \newtheorem{lemma}[theorem]{Lemma}
  \newtheorem{corollary}[theorem]{Corollary}
  \theoremstyle{definition}
  \newtheorem{definition}[theorem]{Definition}
  \newtheorem{example}[theorem]{Example}
  \theoremstyle{remark}
  \newtheorem{remark}[theorem]{Remark}
abstract: |
  In STRIPS planning with one precondition and one effect per action (STRIPS$^1_1$), plan existence is NP-hard, and
  it would lie in NP if every solvable instance had a plan of polynomial length. Let $\mathcal L(n)$ be the largest
  length of a shortest plan over solvable instances with $n$ Boolean variables. The strongest earlier quadratic
  construction we identified has length $(n^2+11n-50)/2$, and a public research log conjectures
  $\mathcal L(n) \le n^2/2 + Cn$. We show $\mathcal L(n) \ge \lfloor (64n^2-136n-31)/56 \rfloor = \tfrac87 n^2 - O(n)$
  for every $n \ge 10$, refuting that conjecture for every constant $C$. A known five-variable controller writes
  alternating values into a one-way track. We stretch one controller variable into an ordered chain. For every
  track length $L \ge 1$ and number $k \ge 1$ of interior chain variables, the resulting system has a unique farthest
  reachable state at distance $L(L+1)/2 + (14+4k)L + 22 + 7k$. Exactly $(35+10k)\,2^L$ states are reachable.
  The distance from the start to each of them equals the sum of the
  per-variable minimum flip counts. The proof reduces arbitrary chain lengths to a single interior
  variable. We formalize the three family results and the optimized lower bound in Lean 4.
  The polynomial-length question remains open.
---

# Introduction

Imagine thirteen switches, all initially off. The goal is to end with nine specified switches on and
the other four off. If the switches were independent, nine moves would suffice. Now suppose that each
move has a single condition. For example, one switch may be turned on only while a second is off.
How many moves can such simple rules force? In the instance in Section \ref{sec:example}, the shortest
solution takes **161 moves**. Four switches must each change position at least 27 times.

Automated planning asks how to reach a goal by a sequence of allowed actions. How far must a planner
search before it can rule out a solution? Here an exhaustive search through 160 moves would fail even
though the goal is reachable. We ask how large a step limit must be to cover every solvable instance
of a given size.

In the planning model studied here, STRIPS$^1_1$, each action tests one Boolean variable and sets another.
Deciding whether a plan exists is NP-hard [1]. Whether this problem belongs to NP remains open. A polynomial bound
on shortest-plan length would suffice, since a verifier could check a short solution by simulating its
actions in polynomial time. This connection motivates the work of Edelkamp and Jonsson [2] and
Edelkamp, Fink, Gregor, Jonsson and Nebel [3].

Let $\mathcal L(n)$ be the largest length of a shortest plan, over all solvable STRIPS$^1_1$ instances with $n$ Boolean
variables, complete start states and complete goal states. The SAT computations of [3] give $\mathcal L(5) = 29$ and
$\mathcal L(6) = 39$, and an example of length 50 for $n = 7$. Earlier work [2, 3] introduced several scalable families
of instances, including families whose shortest-plan length grows quadratically [3, Table 1].

A public research project on this fragment, lean4-strips11 [4], built a five-variable *controller* that feeds
alternating values into a one-way *track*. Its farthest state lies at distance $(n^2+11n-50)/2$, as we derive
independently in Appendix B. The project's public research log [4, HANDOFF.md, §48 addendum 126] reports that
no instance was then known to exceed $n^2/2 + 5.5n$ and conjectures that

$$
\mathcal L(n) \le \frac{n^2}{2} + Cn \quad \text{for some constant } C.
$$

Our construction shows why increasing the linear allowance cannot suffice. We make repeated changes of one
controller variable propagate through a chain of variables. In the optimized construction, both the number of required
changes and the length of the chain grow linearly. Their product raises the leading quadratic coefficient
from $1/2$ to $8/7$. This rules out the proposed bound for every fixed $C$ while leaving open the possibility
of a quadratic upper bound with a larger coefficient.

**Results.** We stretch the controller variable $h_4$ into an ordered chain with $k$ interior copies and determine the
resulting two-parameter family exactly.

\begin{theorem}\label{thm:main}
For integers $L, k \ge 1$, the system $G(L,k)$ of Section \ref{sec:construction}, with track length $L$ and $k$ interior
chain variables, has $n = L + k + 6$ variables and,
from the all-off start:
\begin{enumerate}
\item there is a unique farthest reachable state, and its distance is
  $D(L,k) = \tfrac{L(L+1)}{2} + (14+4k)L + 22 + 7k$;
\item exactly $(35 + 10k)\,2^L$ states are reachable;
\item every reachable state $s$ satisfies $d(s) = \sum_v \mu_v(s)$, where $\mu_v(s)$ is the fewest flips of variable
  $v$ on any plan reaching $s$.
\end{enumerate}
\end{theorem}

Choosing $L$ and $k$ well for each $n$ gives the main bound.

\begin{corollary}\label{cor:floor}
For every $n \ge 10$,
$$\mathcal L(n) \;\ge\; \left\lfloor \frac{64n^2 - 136n - 31}{56} \right\rfloor \;=\; \frac87 n^2 - \frac{17}{7}n - O(1).$$
\end{corollary}

\begin{corollary}\label{cor:refute}
For every constant $C$ there is an $n$ with $\mathcal L(n) > n^2/2 + Cn$. Already
$\mathcal L(13) \ge 161 > 13^2/2 + 5.5\cdot 13 = 156$.
\end{corollary}

The leading coefficient $8/7$ is $16/7 \approx 2.29$ times that of the earlier construction. This compares two
constructions; neither is known to be optimal.

**Mechanism.** Four ingredients combine:

1. A fixed controller supplies *demands*, that is, alternating writes into the track.
2. The track is a shift register: both values travel forward. Writing the alternating word of length $L$ that ends in
   1 needs $L$ demands and $L(L+1)/2$ track steps.
3. For $r \ge 1$, the minimum number of flips of $h_4$ on a walk supplying $r$ demands and ending at the
   distinguished controller state $s^*_r$ is $4r+7$. Each of the $k$ interior copies must also flip at least
   $4r+7$ times. The count applies to the whole walk.
4. The total is about $L^2/2 + 4kL$. With $L + k \approx n$, the best split is $L \approx 4n/7$, which gives
   $\tfrac87 n^2$.

We reduce the track to demands (Section \ref{sec:track}) and analyze a seven-variable controller
by a finite computation and induction (Section \ref{sec:controller}). A single representative of
the interior chain suffices even when the copies end in different states. In that case, a final
partial sweep attains the minimum for every copy (Section \ref{sec:stretch}).
Section \ref{sec:example} works through the thirteen-switch example. Theorem \ref{thm:main}
and Corollary \ref{cor:floor} have been verified in Lean 4 (Section \ref{sec:lean}).

Part 3 of Theorem \ref{thm:main} is stronger than the lower bound needs, and it is unusual. Minimizing the flips of one
variable can force extra flips of another, so $d(s)$ can exceed $\sum_v \mu_v(s)$. Example \ref{ex:coord}
below has a state at distance 4 where that sum is only 2. In $G(L,k)$ such conflicts never happen: the shortest-plan
distance splits exactly into independently minimized costs, one per variable, and every shortest plan to a given
state makes the same number of flips of each variable (Remark \ref{rem:samevector}).

**Attribution.** The controller, the track, the observation that $h_4$ is written $4L+7$ times on the farthest goal,
and a Lean proof of a forced-write bound for a fixed goal, are all from lean4-strips11 [4]. Our contributions are:

- the stretching of $h_4$;
- the exact analysis of the two-parameter family;
- the optimization and a Lean formalization of the family results and lower bound;
- the independent derivation of the earlier formula in Appendix B.

# Preliminaries

**Model.** There are $n$ Boolean variables. A *literal* is $+v$ ("$v$ is on") or $-v$ ("$v$ is off"). An action
$p \to e$ consists of two literals on different variables. In a state where $p$ holds and $e$ does not, it makes $e$
hold and changes nothing else. So every step flips exactly one variable. A *plan* from $s$ to $t$ is a sequence of
applicable actions leading from $s$ to $t$. We write $d(t)$ for the length of a shortest plan from the start state to
$t$, or $\infty$ if there is none.

**Relation to other conventions.** Bylander's STRIPS$^1_1$ [1] and the formulation of [3] allow up to one precondition
and one effect per action. We use instances of a more restricted form:

- exactly one precondition;
- precondition and effect on different variables;
- complete start and goal states;
- unit action costs.

An action whose effect already holds changes nothing, and removing such steps never lengthens a plan. Our instances are
therefore instances of the general fragment, and a lower bound in our model is a lower bound there. With partial
goals allowed, a complete goal is a special case.

Complementing a variable everywhere (in both states and in every action) preserves shortest-plan lengths. So we may
assume that the start is the all-off state $\mathbf 0$.

**Forced flips.** For a variable $v$ and a reachable state $t$, let $\mu_v(t)$ be the fewest flips of $v$ on any plan
from $\mathbf 0$ to $t$, and let $S(t) = \sum_v \mu_v(t)$. Every plan to $t$ flips each $v$ at least $\mu_v(t)$
times, and flips one variable per step, so
$$ d(t) \;\ge\; S(t). \tag{1}$$
Bounds of this kind are standard in planning, as additive cost partitioning [5]. Equality is not the rule.

\begin{example}\label{ex:coord}
Take four variables $a, b, c, d$ and the actions
$-a\to+c$, $+b\to-c$, $-a\to+d$, $+b\to-d$, $+c\to+a$, $+d\to+a$, $+c\to+b$, $+d\to+b$.
The goal $a = b = 1$, $c = d = 0$ is at distance 4 (for example: $c$ on, $a$ on, $b$ on, $c$ off). Yet
$\mu_a = \mu_b = 1$ and $\mu_c = \mu_d = 0$, since either helper can be avoided, so $S = 2$. Some temporary work is
unavoidable even though no particular variable is forced to do it.
\end{example}

# The construction {#sec:construction}

**Variables.** The controller has five variables $h_0,\dots,h_4$. The construction adds an ordered chain
$h_4, x_1, \dots, x_k, z$, which starts at the controller variable $h_4$, and a track $c_1, \dots, c_L$. So $G(L,k)$ has
$n = 5 + k + 1 + L = L + k + 6$ variables and the $2L + 2k + 14$ actions of Table \ref{tab:actions}.

\begin{table}[ht]
\centering
\begin{tabular}{@{}ll@{}}
\toprule
Group & Actions \\
\midrule
controller, internal (8) & $+h_2\to-h_0,\ +h_1\to+h_4,\ -h_2\to+h_4,\ -h_4\to-h_1,$ \\
 & $-h_4\to+h_2,\ +h_2\to+h_3,\ -h_1\to+h_0,\ -h_1\to-h_3$ \\
end of chain (4) & $+z\to+h_1,\ +z\to-h_2$ (effects), $\ +h_3\to-z,\ -h_0\to-z$ (resets of $z$) \\
chain ($2k+2$) & $+u\to+v$ and $-v\to-u$ for consecutive $u,v$ in $(h_4,x_1,\dots,x_k,z)$ \\
writes (2) & $+h_0\to+c_1$ (``plus''), $\ -h_3\to-c_1$ (``minus'') \\
track ($2L-2$) & $+c_i\to+c_{i+1}$ and $-c_i\to-c_{i+1}$ for $1\le i<L$ \\
\bottomrule
\end{tabular}
\caption{The actions of $G(L,k)$. The start is all off.}\label{tab:actions}
\end{table}

\begin{figure}[ht]
\centering
\begin{tikzpicture}[node distance=10mm and 12mm, every node/.style={font=\small},
  box/.style={draw, rounded corners, minimum height=8mm, inner sep=4pt}, ->, >=Stealth]
\node[box] (hub) {controller $h_0,\dots,h_3$};
\node[box, right=16mm of hub] (h4) {$h_4$};
\node[box, right=of h4] (x1) {$x_1$};
\node[right=5mm of x1] (dots) {$\cdots$};
\node[box, right=5mm of dots] (xk) {$x_k$};
\node[box, right=of xk] (z) {$z$};
\node[box, below=18mm of hub] (c1) {$c_1$};
\node[box, right=of c1] (c2) {$c_2$};
\node[right=5mm of c2] (cd) {$\cdots$};
\node[box, right=5mm of cd] (cL) {$c_L$};
\draw ([yshift=1.5mm]hub.east) -- node[above]{\scriptsize sets $+h_4$} ([yshift=1.5mm]h4.west);
\draw ([yshift=-1.5mm]h4.west) -- node[below]{\scriptsize read by} ([yshift=-1.5mm]hub.east);
\draw (h4) -- node[above]{\scriptsize on} (x1);
\draw (xk) -- node[above]{\scriptsize on} (z);
\draw[bend left=25] (z) to node[below]{\scriptsize off} (xk);
\draw[bend left=25] (x1) to node[below]{\scriptsize off} (h4);
\draw (z.north) to[out=105,in=75] node[above]{\scriptsize $z$ sets $+h_1$, $-h_2$} ([xshift=-6mm]hub.north);
\draw[dashed] ([xshift=6mm]hub.north) to[out=50,in=135] node[pos=0.5, fill=white, inner sep=1pt]{\scriptsize resets $z$ ($+h_3$ or $-h_0$)} (z.north west);
\draw (hub) -- node[left, align=right]{\scriptsize $+c_1$ if $h_0$\\[-1pt]\scriptsize $-c_1$ if $\neg h_3$} (c1);
\draw (c1) -- node[above]{\scriptsize copy} (c2);
\draw (cd) -- (cL);
\end{tikzpicture}
\caption{Schematic of $G(L,k)$. The controller turns $h_4$ on (through $+h_1$ or $-h_2$) and reads $h_4$ in two of its
actions. The chain turns on from left to right and off from right to left; the only way to turn $h_4$ off is through
$x_1$. The far end $z$ carries the two effects that $h_4$ has in the original controller, and the controller resets $z$
(dashed) when $h_3$ is on or $h_0$ is off. The controller writes $+c_1$ when $h_0$ is on and $-c_1$ when $h_3$ is off;
the track copies both values forward and never influences the controller.}\label{fig:construction}
\end{figure}

**Relation to the original engine.** The original controller of [4, engine.py] has $+h_4\to-h_2$, $+h_4\to+h_1$,
$+h_3\to-h_4$ and $-h_0\to-h_4$ in place of the four end-of-chain actions. It has no chain, so it has $n = L + 5$
variables. In $G(L,k)$, the two effects of $+h_4$ move to the far end $z$ of the chain, and so do the two actions that
turned $h_4$ off.

**Structure.** Three facts are used throughout:

- **Prefix.** The chain variables $x_j$ turn on only through their predecessor and off only through their successor.
  $h_4$ turns off only through $x_1$, and $z$ turns on only through $x_k$. Starting from all off, the chain
  $(h_4,x_1,\dots,x_k,z)$ therefore always has the form $1\cdots10\cdots0$.
- **Isolation.** The interior variables $x_1,\dots,x_k$ appear in no action other than the chain actions.
- **One-way track.** Track variables are preconditions only of track actions. So the track never influences the
  controller or the chain.

We call the $k+6$ variables $h_0,\dots,h_4,x_1,\dots,x_k,z$ the *controller part*, and a state of these variables a
*controller state*.

# Eliminating the track {#sec:track}

A track state is a word $w = w_1\cdots w_L \in \{0,1\}^L$. Put $w_{L+1} = 0$ and
$$ r_i = \#\{\, j : i \le j \le L,\ w_j \ne w_{j+1} \,\}, \qquad r = r_1. $$
Call a moment at which $h_0 = 1$ a *plus opportunity*, and one at which $h_3 = 0$ a *minus opportunity*.

\begin{lemma}[track lower bound]\label{lem:tracklb}
On any plan from $\mathbf 0$ to a state with track word $w$, each $c_i$ flips at least $r_i$ times. Moreover, the
flips of $c_1$ happen at $r$ (or more) moments $t_1 \le \dots \le t_r$, where $t_j$ is a plus opportunity for odd $j$
and a minus opportunity for even $j$.
\end{lemma}

\begin{proof}
For $i < L$, $c_{i+1}$ changes only by copying: it turns on only while $c_i = 1$ and off only while $c_i = 0$. Its
flips alternate on, off, on, \dots, because it starts at $0$. Just before each flip of $c_{i+1}$, $c_i$ already holds
the new value. So $c_i$ must change before the first flip of $c_{i+1}$ and between any two consecutive ones, which
gives $f_i \ge f_{i+1}$, where $f$ counts flips.

At the last flip of $c_{i+1}$, $c_i$ equals $w_{i+1}$. If $w_i \ne w_{i+1}$, then $c_i$ changes again later, so
$f_i \ge f_{i+1} + [w_i \ne w_{i+1}]$. If $c_{i+1}$ never flips, then $w_{i+1} = 0$, and parity from the zero start
gives $f_i \ge [w_i \ne 0]$. The same parity argument gives $f_L \ge [w_L \ne 0] = r_L$. Induction downward from $L$
gives $f_i \ge r_i$.

$c_1$ changes only through the two writes. Its flips alternate, starting with on, so its $j$-th flip uses a plus
opportunity for odd $j$ and a minus opportunity for even $j$.
\end{proof}

\begin{lemma}[attainability]\label{lem:trackub}
Suppose the controller part passes through moments $t_1 \le \dots \le t_r$ as in Lemma \ref{lem:tracklb}. Then
inserting track steps at those moments, without changing any controller step, reaches track word $w$ with exactly
$r_i$ flips of each $c_i$.
\end{lemma}

\begin{proof}
If $r = 0$, then $w = 0^L$, and the empty sequence of track steps realizes it. Suppose $r \ge 1$, and let
$j_1 > j_2 > \dots > j_r$ be the indices $j$ with $w_j \ne w_{j+1}$. At moment $t_m$, write $v_m$ to $c_1$, where
$v_m = 1$ for odd $m$ and $0$ for even $m$, and copy it through $c_1, \dots, c_{j_m}$.
\begin{itemize}
\item \textbf{Every write changes a bit.} Before step $m$, the prefix $c_1 \cdots c_{j_m}$ holds $v_{m-1}$, since
  $j_m < j_{m-1}$, and $v_m \ne v_{m-1}$. Before step 1, everything is 0.
\item \textbf{The word ends at $w$.} Positions after $j_1$ stay $0$, which is $w$ there. The run of $w$ ending at $j_m$
  receives $v_m$, and these values alternate exactly as the runs of $w$ do.
\item \textbf{The flip counts are exact.} Bit $i$ flips once at each step with $j_m \ge i$, which is $r_i$ times.
\end{itemize}
Consecutive writes at one moment are allowed when both guards hold.
\end{proof}

For a cost function $\kappa$ that assigns a nonnegative cost to each step of the controller part, let $V^\kappa_r(s)$
be the least cost of a walk of the controller part from $\mathbf 0$ to controller state $s$ that passes through moments
$t_1 \le \dots \le t_r$ as in Lemma \ref{lem:tracklb}, or $\infty$ if there is none. Two cost functions matter:

- the **unit cost**, in which every step costs 1, written $V_r$;
- the **single-variable cost** $(v)$, in which a flip of the controller variable $v$ costs 1 and every other step,
  including every track step, costs 0.

\begin{proposition}[decomposition]\label{prop:decomp}
Let $s$ be a controller state and $w$ a track word, with $r = r_1(w)$.
\begin{enumerate}
\item In $[0, \infty]$, $d(s, w) = V_r(s) + \sum_i r_i$.
\item If $(s, w)$ is reachable, then $\mu_v(s, w) = V^{(v)}_r(s)$ for every controller variable $v$, and
  $\mu_{c_i}(s, w) = r_i$ for every track variable.
\end{enumerate}
\end{proposition}

\begin{proof}
Controller steps and track steps are disjoint, and track steps do not affect the controller. For part 1, the lower
bound comes from Lemma \ref{lem:tracklb} and the definition of $V$; if $V_r(s) = \infty$, no plan reaches $(s, w)$.
The matching plan comes from Lemma \ref{lem:trackub}, applied to an optimal controller walk.

For part 2, project any plan to $(s, w)$ onto the controller part. The result supplies $r$ opportunities, so it flips
$v$ at least $V^{(v)}_r(s)$ times. Conversely, a walk attaining $V^{(v)}_r(s)$, completed with track steps by
Lemma \ref{lem:trackub}, reaches $(s, w)$. The track variables attain $r_i$ by the two lemmas.
\end{proof}

For every $w$, $r \le L$ and $\sum_i r_i \le L(L+1)/2$. Both are equalities for the alternating word ending in 1
($w_i = 1$ exactly when $L - i$ is even). The alternating word ending in 0 needs only $L - 1$ demands.

# The controller with one interior variable {#sec:controller}

Throughout this section $k=1$. Write $x=x_1$ for the sole interior variable. We need the
costs at every controller endpoint because projecting a longer chain can leave $x$ either on or off.

**Recurrence.** For an assignment $\alpha$ of values in $[0,\infty]$ to controller states, let $\mathrm{cl}^\kappa(\alpha)$
be its shortest-path closure under cost $\kappa$: the value at $s$ is the least $\alpha(t)$ plus walk cost from $t$ to
$s$. Let $g_r$ be the guard of the $r$-th opportunity: $h_0 = 1$ for odd $r$, and $h_3 = 0$ for even $r$.

\begin{lemma}\label{lem:recurrence}
$V^\kappa_0$ is the closure of the assignment that gives $\mathbf 0$ the value $0$ and every other state the value
$\infty$. For $r \ge 0$, $V^\kappa_{r+1}$ is the closure of $V^\kappa_r$ restricted to the states satisfying $g_{r+1}$
(the value $\infty$ elsewhere).
\end{lemma}

\begin{proof}
Split a walk that supplies $r+1$ opportunities at the moment $t_{r+1}$. The part before is a walk supplying $r$
opportunities that ends at a state satisfying $g_{r+1}$. The part after is an arbitrary walk. Zero steps between
opportunities are allowed, and steps after the last opportunity are included in the closure.
\end{proof}

Requiring more opportunities never lowers a minimum, so $V^\kappa_{r+1} \ge V^\kappa_r$ pointwise.

**Why two classes.** Once at least one demand has been imposed, adding two further demands follows a simple pattern.
At some controller endpoints the extra demands cost nothing; at the others they cost a fixed amount more. (This fails
for the step from zero to two demands: some endpoints then cost 2 more.) The certificate finds the two classes,
$C$ (no extra cost) and $H$ (fixed extra cost), and checks two separate properties:

- **forward closure:** once a walk enters $C$, it cannot return to $H$, so every walk ending in $H$ starts from a seed in
  $H$;
- **restricted seeding:** walks from $H$ into $C$ do exist, but seeds in $C$ alone already attain the minimum costs on
  $C$ in the two reference transitions.

Together these make the values on $H$ shift by a constant every two demands while the values on $C$ stay fixed. That
is what lets a finite computation decide the behaviour for all $r$.

**The certificate.** Let the collection $\mathcal K$ consist of the unit cost and the single-variable costs $(v)$ for
each of the seven controller variables. We compute $V^\kappa_0,\dots,V^\kappa_3$ for each
$\kappa\in\mathcal K$ on the 128 assignments of this controller. Let $R$ be the set of
reachable controller states. Let $H$ be the set of states in $R$ where the unit vector satisfies $V_3 > V_1$, and let
$C = R \mathbin{\backslash} H$. Maxima of controller costs are taken over $R$. Let $s^*_r$ be the controller state with all chain variables on and $h_0,\dots,h_4$ given
by the mask $22$ ($h_1, h_2, h_4$ on; $h_0$ is the low bit) for odd $r$, and by $31$ for even $r$.

\begin{proposition}[finite facts]\label{prop:cert}
The one-copy controller has the following properties.
\begin{enumerate}
\item[(F1)] For every $\kappa \in \mathcal K$, the vectors $V^\kappa_0,\dots,V^\kappa_3$ are finite precisely on $R$, with
  $|R|=45$, $|C|=9$ and $|H|=36$.
\item[(F2)] $C$ is closed under steps: no step leads from $C$ into $H$.
\item[(F3)] For every $\kappa \in \mathcal K$, $V^\kappa_3 = V^\kappa_1$ on $C$, and $V^\kappa_3 = V^\kappa_1 +
  \Delta_\kappa$ on $H$ for a constant $\Delta_\kappa \ge 0$. In the order $h_0,h_1,h_2,h_3,h_4,x,z$,
  the increments are $2,4,4,2,8,8,8$. Their sum is the unit increment $\Delta=36$.
\item[(F4)] For every $\kappa \in \mathcal K$, restricting the seeds to $C$ in the transitions $1 \to 2$ and $2 \to 3$
  gives the same values on $C$.
\item[(F5)] At $r = 0, 1, 2, 3$, the unit vector equals the sum of the single-variable vectors, pointwise.
\item[(F6)] The largest unit values for $r=0,1,2,3$ are $29,47,65,83$, each attained uniquely.
  For $r=1,2$ the maximizer is $s^*_r\in H$. At all four phases $V^{(x)}_r\le 4r+7$ on $R$.
  At $s^*_r$ for $r=1,2$ the minima in the order above are
  $r+1,2r+3,2r+3,r+1,4r+7,4r+7,4r+7$.
\item[(F7)] Exactly ten states in $R$ have $h_4=1$, $x=0$ and $z=0$.
\end{enumerate}
\end{proposition}

These are finite computations, checked by `certificate.py` (Appendix A gives a check-by-check map).

\begin{lemma}[induction]\label{lem:induction}
Let $\kappa \in \mathcal K$ and $r \ge 1$, and write $r = p + 2t$ with $p \in \{1,2\}$. Then
$V^\kappa_r = V^\kappa_p$ on $C$, and $V^\kappa_r = V^\kappa_p + t\,\Delta_\kappa$ on $H$.
\end{lemma}

\begin{proof}
The cases $r = 1, 2$ are trivial. Assume the statement for $r$, and compare the transition $r \to r+1$ with the
reference transition $p \to p+1$. Both use the same guard, since $r \equiv p \pmod 2$.
\begin{itemize}
\item \textbf{Targets in $H$.} By (F2), states of $H$ are reached only from seeds in $H$, in both transitions. Those
  seeds are shifted by the common constant $t\Delta_\kappa$. So the values on $H$ are the reference values plus
  $t\Delta_\kappa$.
\item \textbf{Targets in $C$.} The seeds in $C$ equal the reference seeds, and by (F4) they alone produce the
  reference values on $C$. The seeds in $H$ are shifted upward, since $\Delta_\kappa \ge 0$, so they cannot do better.
  So the values on $C$ are the reference values.
\item \textbf{The wrap.} If $p = 1$, the reference result is $V^\kappa_2$, which is the claim for $r + 1 = 2 + 2t$. If
  $p = 2$, the reference result is $V^\kappa_3$, which by (F3) equals $V^\kappa_1$ on $C$ and $V^\kappa_1 +
  \Delta_\kappa$ on $H$. That is the claim for $r + 1 = 1 + 2(t+1)$.
\end{itemize}
The support stays $R$, so every reachable controller state can supply arbitrarily many opportunities.
\end{proof}

\begin{corollary}\label{cor:smallk}
For every $r\ge0$ in the one-copy controller,
\begin{enumerate}
\item $\max_{s \in R} V_r(s) = 29+18r$, attained only at $s^*_r$ when $r \ge 1$;
\item $V_r = \sum_v V^{(v)}_r$ pointwise on $R$, the sum running over the controller variables;
\item $V^{(x)}_r \le 4r + 7$ on $R$, with equality at $s^*_r$ when $r \ge 1$;
\item for $r \ge 1$, the single-variable values at $s^*_r$ are $r+1,\ 2r+3,\ 2r+3,\ r+1$ for $h_0, \dots, h_3$, and
  $4r + 7$ for $h_4$, $x$ and $z$.
\end{enumerate}
\end{corollary}

\begin{proof}
For $r = 0$, parts 1 and 2 are (F6) and (F5), and part 3 is the $r = 0$ bound of (F6). For $r \ge 1$, write
$r = p + 2t$ as in Lemma \ref{lem:induction}.
\begin{itemize}
\item \textbf{Part 2.} It holds at $p$ by (F5), and the increments of (F3) sum to the unit increment.
\item \textbf{Part 3.} By the lemma, $V^{(x)}_r = V^{(x)}_p + 8t$ on $H$ and $V^{(x)}_p$ on $C$. Since
  $V^{(x)}_p \le 4p + 7$ (F6), both are at most $4r + 7$. Equality holds at $s^*_p \in H$ (F6), and $s^*_r = s^*_p$
  because $r \equiv p \pmod 2$.
\item \textbf{Part 4.} At $s^*_p \in H$ the values are those of (F6), and each grows by its increment of (F3) per two
  demands: $2, 4, 4, 2$ and $8$. This gives the stated linear forms.
\item \textbf{Part 1.} The values on $C$ stay fixed, while every value on $H$ grows by $t\Delta$. The largest value at
  phase $p$ is attained only at $s^*_p \in H$ (F6). Shifting all of $H$ by the same amount keeps $s^*_p$ strictly above the
  rest of $H$, and the fixed values on $C$ stay below it. So the largest value at phase $r$ is attained only at
  $s^*_r = s^*_p$, and equals $\max V_p + t\Delta$, which is the stated formula.
\end{itemize}
\end{proof}

By Corollary \ref{cor:smallk}(2), a shortest controller walk to $s$ with $r$ opportunities makes exactly $V^{(v)}_r(s)$
flips of each controller variable $v$. Its length is the sum of its flips, and each term is at least its minimum. We call
such a walk *simultaneously minimal*.

# Stretching to every chain length {#sec:stretch}

One interior variable suffices to analyze a chain of any length. To bound the flips of a particular
copy, we keep that copy and delete the others. To attain all the bounds together, we first make the
copies agree. If the target is mixed, one final sweep over part of the chain finishes the plan.

Write $x$ for the sole interior variable of $G(L,1)$. Call all variables other than the interior
copies *exterior*, including $h_4$, $z$ and the track. For a full state $u$ of $G(L,k)$ let $u_b$
be the state of $G(L,1)$ with the same exterior and $x=b$. Use $d_1$ and $\mu^1$ for distances
and minima in $G(L,1)$. By Proposition \ref{prop:decomp} and Corollary \ref{cor:smallk}(2),
every reachable $u_b$ admits a plan attaining all its minima simultaneously.

\begin{lemma}[projection and expansion]\label{lem:proj}
Fix $1 \le j \le k$. Every plan of $G(L,k)$ projects to a plan of $G(L,1)$ by retaining $x_j$ as $x$,
preserving all flips of the retained variables. Conversely, a plan of $G(L,1)$ expands to a plan
of $G(L,k)$ in which each copy flips as often as $x$ and all exterior flip counts are preserved.
\end{lemma}

\begin{proof}
In projection, omit the steps of the deleted copies. When $x_j$ turns on, its predecessor is on,
so the prefix property gives $h_4=1$. When $x_j$ turns off, its successor is off, so $z=0$.
Thus the corresponding flip of $x$ is legal. Turning $h_4$ off requires $x_1=0$, which implies
$x_j=0$. Turning $z$ on requires $x_k=1$, which implies $x_j=1$. No other exterior action
reads an interior variable.

For expansion, replace each change of $x$ by a sweep of all $k$ copies. Turn them on from
left to right, starting with $h_4=1$, or off from right to left, starting with $z=0$. Each step
after the first reads the copy just changed. Between sweeps the copies agree, so the boundary
tests for $h_4$ and $z$ still hold whenever required.
\end{proof}

\begin{lemma}[two choices of endpoint]\label{lem:toggle}
Suppose $h_4=1$ and $z=0$ in the prescribed exterior, and at least one of $u_0,u_1$ is reachable.
Then both are reachable, and
\[
  \mu^1_v(u_0)=\mu^1_v(u_1)\quad(v\text{ exterior}),\qquad
  \big|\mu^1_x(u_0)-\mu^1_x(u_1)\big|=1.
\]
\end{lemma}

\begin{proof}
The actions $+h_4\to+x$ and $-z\to-x$ allow a final step in either direction between
the two endpoints. Appending this step to a plan minimizing the flips of $v$ leaves that
count unchanged for every exterior $v$. Applying the argument in both directions gives equality.
For $x$ the same argument bounds the difference by one. Since $x$ starts off, the minimum is
even at $u_0$ and odd at $u_1$, so the difference is exactly one.
\end{proof}

\begin{proposition}[one representative]\label{prop:stretch}
Let $u$ be reachable in $G(L,k)$ and put $b_j=u(x_j)$. Among the values occurring in the interior,
choose $b$ minimizing $a_b=\mu^1_x(u_b)$. Write $m$ for the number of copies with $b_j\ne b$.
Then
\begin{align*}
  \mu_v(u)&=\mu^1_v(u_b) &&(v\text{ exterior}),\\
  \mu_{x_j}(u)&=\mu^1_x(u_{b_j}) &&(1\le j\le k),\\
  d(u)&=d_1(u_b)+(k-1)a_b+m=\sum_v\mu_v(u).
\end{align*}
\end{proposition}

\begin{proof}
Project onto each $x_j$ in turn. This proves reachability of every endpoint used in the
statement and gives the stated lower bounds for the individual counts. For a mixed interior,
the prefix property forces $h_4=1$ and $z=0$, so Lemma \ref{lem:toggle} applies.

Expand a simultaneously minimal plan to $u_b$. The exterior counts are already minimal,
and each copy has flipped $a_b$ times. If $m=0$ the plan is complete. Otherwise the target
interior is $1^p0^{k-p}$ with $0<p<k$. If $b=0$, turn on the first $p$ copies from left to
right. If $b=1$, turn off the last $k-p$ copies from right to left. The same boundary
conditions enable these partial sweeps. Exactly the $m$ disagreeing copies flip once more.
By Lemma \ref{lem:toggle} each needs precisely that extra flip. Thus one plan attains all the
lower bounds. Expansion and the final sweep add $(k-1)a_b+m$ steps.
\end{proof}

**A mixed endpoint.** Take $k=3$, leave the track off and require exactly $h_1,h_4,x_1,x_2$
to be on. The interior pattern is $110$. In the one-copy system the sequence of effects
$+h_4,+x,+z,+h_1,-z$ reaches $u_1$ in five steps. Each is necessary because setting $h_1$
requires $z$, which must then be cleared. Thus $d_1(u_1)=5$ and $a_1=1$. Ending with $x$
off requires one further flip, so $a_0=2$. Expanding from $u_1$ gives $111$ and clearing
$x_3$ finishes the plan in $5+2\cdot1+1=8$ steps.

# Proof of the main theorem

**Distance and uniqueness.** For a reachable one-copy endpoint with track word $w$, put $r=r_1(w)$.
By Proposition \ref{prop:decomp} and Corollary \ref{cor:smallk},
$$
d_1(u_b)\le 29+18r+\sum_i r_i(w)\le D(L,1),\qquad
\mu^1_x(u_b)\le 4r+7\le 4L+7.
$$
Equality in the distance bound requires the alternating track ending in 1, since each
$r_i(w)\le L-i+1$ and equality throughout requires every adjacent pair of the padded word
to differ. Then $r=L\ge1$, and the unique maximizing controller is $s^*_L$.
Reachability follows from Lemma \ref{lem:induction} and Proposition \ref{prop:decomp}.

Now keep any one copy, say $x_1$. Proposition \ref{prop:stretch} and Lemma \ref{lem:toggle}
give the same exterior minima for either occurring value, so
$$
d(u)=d_1(u_{b_1})+\sum_{j=2}^k \mu^1_x(u_{b_j})
\le D(L,1)+(k-1)(4L+7)=D(L,k).
$$
Equality forces the projection onto $x_1$ to be the one-copy maximizer. In particular $z=1$,
so the prefix property forces every copy on. Conversely, expanding the one-copy maximizer
reaches this state, and each copy has minimum $4L+7$ by Corollary \ref{cor:smallk}(3).
This proves uniqueness and the distance formula. The sum identity for every reachable state
is part of Proposition \ref{prop:stretch}.

**Reachable states.** Every one-copy controller state in $R$ supports every track word by
Lemma \ref{lem:induction} and Proposition \ref{prop:decomp}. Fix a word. Projection and
expansion give exactly $45$ states with uniform interior, one for each controller state
in $R$. For a mixed interior, projecting onto the last copy gives $x=0$, $h_4=1$ and $z=0$.
There are exactly ten such controller states by (F7). Each lifts to every split
$1^p0^{k-p}$ with $1\le p<k$, by expanding from $x=0$ and turning on the first $p$ copies.
The last-copy projection and the split recover the choices uniquely. Thus there are
$45+10(k-1)=35+10k$ states per word, giving $(35+10k)2^L$ in all.

\Needspace{10\baselineskip}
\begin{corollary}[profile of the farthest state]\label{cor:profile}
Let $g$ be the unique farthest state. For all $L, k \ge 1$,
$$\mu_{h_0}(g) = \mu_{h_3}(g) = L + 1,\qquad \mu_{h_1}(g) = \mu_{h_2}(g) = 2L + 3,$$
$$\mu_{h_4}(g) = \mu_{x_j}(g) = \mu_z(g) = 4L + 7,\qquad \mu_{c_i}(g) = L - i + 1.$$
\end{corollary}

\begin{proof}
At the maximizing state the interior is uniformly on. Proposition \ref{prop:stretch}
therefore transfers the one-copy counts from Proposition \ref{prop:decomp}(2) and
Corollary \ref{cor:smallk}(4) with $r=L$ to all $k$ copies. The track values are $r_i = L - i + 1$ for the alternating word ending in 1.
\end{proof}

Summing the profile shows where the length comes from:
$$D(L,k) \;=\; \underbrace{\tfrac{L(L+1)}{2}}_{\text{track}} \;+\; \underbrace{6L + 8}_{h_0,\dots,h_3}
\;+\; \underbrace{(k+2)(4L+7)}_{\text{chain } h_4, x_1, \dots, x_k, z}.$$
The track gives the $L^2/2$ of the earlier construction. The chain adds $4L + 7$ for each of its $k + 2$ variables, and
that product $4Lk$ is what raises the leading coefficient.

\begin{remark}\label{rem:samevector}
By part 3 of Theorem \ref{thm:main}, every shortest plan $P$ to a reachable state $s$ makes exactly $\mu_v(s)$ flips of
each variable $v$: each count is at least $\mu_v(s)$, and their sum is $d(s) = \sum_v \mu_v(s)$. So all shortest plans
to $s$ have the same per-variable flip counts. For the farthest state, these are the counts of
Corollary \ref{cor:profile}.
\end{remark}

**Checks.** Independently of the proof, plain breadth-first search over all $2^n$ states confirms, for $L \le 6$ and
$k \le 4$ ($n \le 16$):

- the distance identity of Proposition \ref{prop:decomp} at every reachable state;
- the value of $D(L,k)$, and that the farthest state is unique;
- the number of reachable states;
- for $n \le 13$, the identity $d = S$ at every reachable state, and the profile of Corollary \ref{cor:profile}.

\Needspace{14\baselineskip}

# A worked example: $L = 5$, $k = 2$, $n = 13$ {#sec:example}

The thirteen switches of the introduction form $G(5,2)$. The farthest state has the alternating track $c_1\cdots c_5 = 10101$, controller mask $22$ (since $L = 5$ is odd), and
$x_1 = x_2 = z = 1$.

- **Track.** The padded word $101010$ has changes at positions $5, 4, 3, 2, 1$, so $r = 5$, and the track bits flip
  $r_1, \dots, r_5 = 5, 4, 3, 2, 1$ times: 15 track steps (Lemmas \ref{lem:tracklb} and \ref{lem:trackub}).
- **Controller.** The one-copy controller costs $29+18\cdot5=119$ steps by Corollary \ref{cor:smallk}.
  The second copy adds $4\cdot5+7=27$ steps by Proposition \ref{prop:stretch}, giving $146$ controller steps.
  By Corollary \ref{cor:profile}, $h_4$, $x_1$, $x_2$ and $z$ each flip $4 \cdot 5 + 7 = 27$ times, $h_1$ and $h_2$
  13 times, and $h_0$ and $h_3$ 6 times: $4 \cdot 27 + 2 \cdot 13 + 2 \cdot 6 = 146$.
- **Total.** $D(5, 2) = 146 + 15 = 161$. This exceeds $13^2/2 + 5.5\cdot 13 = 156$, the threshold of [4], and the earlier
  construction's $(13^2 + 11\cdot 13 - 50)/2 = 131$.

The goal has nine bits on. In a shortest plan, the remaining $161-9=152$ flips form 76 pairs of
opposite changes on individual variables. The profile shows exactly where this extra work occurs.

With $k = 3$ copies instead ($n = 14$, keeping $L = 5$), the extra copy adds another 27 steps: $D(5,3) = 188$.

# Optimizing the split {#sec:optimize}

Put $k = n - 6 - L$. Then
$$D = -\tfrac72 L^2 + \left(4n - \tfrac{33}{2}\right)L + 7n - 20, \qquad 1 \le L \le n - 7.$$
The real maximizer is $L^* = (8n - 33)/14$, with maximum value $(64n^2 - 136n - 31)/56$. For $n \ge 11$, $L^*$ lies in
$[1, n-7]$. The best integer is within $1/2$ of $L^*$, so rounding loses at most $\tfrac72 \cdot \tfrac14 = \tfrac78$.
The loss equals $7/8$ when $L^*$ lies halfway between integers, as at $n = 12$.

\begin{proof}[Proof of Corollary \ref{cor:floor}]
Let $D^*$ be the best integer value, and $M = (64n^2-136n-31)/56$. Then $D^* \le M$, and for $n \ge 11$,
$D^* \ge M - 7/8$. An integer in $[M - 7/8, M]$ equals $\lfloor M\rfloor$, unless the fractional part of $M$ exceeds
$7/8$. In that case the interval contains no integer, which contradicts the existence of $D^*$. So
$D^* = \lfloor M \rfloor$. For $n = 10$, $\lfloor M \rfloor = 89 = D(3, 1)$ directly.
\end{proof}

Enumerating every feasible $L$ confirms $D^* = \lfloor M\rfloor$ for all $10 \le n \le 1000$. The formula overstates at
$n = 8, 9$ (53 and 70, against optima 48 and 68).

\begin{proof}[Proof of Corollary \ref{cor:refute}]
For $n \ge 11$, $D^* \ge M - 7/8$, and $M - 7/8 - (n^2/2 + Cn)$ is a quadratic in $n$ with positive leading
coefficient $8/7 - 1/2 = 9/14$. At $n = 13$, $D(5, 2) = 161$ (Section \ref{sec:example}).
\end{proof}

\Needspace{19\baselineskip}

Table \ref{tab:compare} compares the bound with the earlier construction at its farthest state (Appendix B) and with
the threshold of [4].

\begin{table}[!ht]
\centering
\begin{tabular}{@{}rrrrr@{}}
\toprule
$n$ & $(n^2+11n-50)/2$ & $\lfloor(64n^2-136n-31)/56\rfloor$ & best $(L,k)$ & $n^2/2 + 5.5n$ \\
\midrule
10 & 80 & 89 & (3, 1) & 105 \\
12 & 113 & 134 & (4, 2), (5, 1) & 138 \\
13 & 131 & 161 & (5, 2) & 156 \\
14 & 150 & 189 & (6, 2) & 175 \\
16 & 191 & 253 & (7, 3) & 216 \\
20 & 285 & 408 & (9, 5) & 310 \\
30 & 590 & 955 & (15, 9) & 615 \\
50 & 1500 & 2735 & (26, 18) & 1525 \\
100 & 5525 & 11185 & (55, 39) & 5550 \\
\bottomrule
\end{tabular}
\caption{The construction against the earlier engine (Appendix B) and against the threshold $n^2/2 + 5.5n$ of [4].}\label{tab:compare}
\end{table}

\begin{remark}
A fixed track length is not enough. For each fixed $L$, the distance is linear in $n$. The best of
$L = 1, \dots, 7$ ends as $35n - 307$, which ties the engine at $n = 47$ and falls behind from $n = 48$. The quadratic
bound needs $L$ to grow with $n$, which is why the uniform analysis is needed.
\end{remark}

\Needspace{12\baselineskip}

# Discussion

**Small values.** For $n = 8$ and $9$ the construction gives only 48 and 68. Other explicit systems do better. The
50-step system of [3], with one chain variable inserted at its variable 4 (one-based), reaches 60 at $n = 8$. A 49-step
seven-variable system found in our searches, stretched by two chain variables, reaches 71 at $n = 9$. The accompanying
repository includes both, and breadth-first search verifies them.

| $n$ | largest in [3, Table 1] | best recorded in [4] | explicit example here |
|---|---|---|---|
| 8 | 57 | 59 | 60 |
| 9 | 65 | 65 | 71 |

These are explicit examples, not extremal values.

**Beyond $8/7$.** The coefficient comes from the marginal rate of four forced flips of $h_4$ per demand. For a
stretchable controller with marginal forced-flip rate $a > 1$, under the same track and expansion arguments, the
optimal split $L \approx \tfrac{a}{2a-1}\,n$ would give leading coefficient $a^2/(4a-2)$. Exploratory searches did not find a higher
rate. They covered single and double edits of the twelve controller actions, the choice of write guards, random
controllers with five and six variables, and one way of coupling two controllers, and they measured rates over a
finite window of demands. These finite searches establish neither a universal rate bound nor the optimality of the
present construction. Two questions are open:

1. Does some fixed finite controller have an asymptotic forced-flip rate above four?
2. Are the achievable rates unbounded as the number of controller variables grows?

For a fixed controller that supports arbitrarily many demands, a repeatable walk gives a finite cost per demand, so
its rate is finite; the second question is the more consequential one. An unbounded rate, if the stretching argument
carried over, would rule out every quadratic upper bound.

**What remains open.** The polynomial-length question for STRIPS$^1_1$ is untouched: a quadratic lower bound is
consistent with polynomial plans. The exact values of $\mathcal L(n)$ for $n \ge 7$ are open, and so is the asymptotic
growth rate of $\mathcal L(n)$ and, if it is quadratic, the optimal leading coefficient.

# Conclusion

The thirteen-switch example illustrates the source of the lower bound. A switch may have to change
repeatedly because other actions depend on its value. Stretching that switch into an ordered chain
forces every interior copy to repeat those changes. Optimizing the division of variables between track
and chain gives $\mathcal L(n) \ge \lfloor (64n^2-136n-31)/56 \rfloor$ for $n \ge 10$.
The leading coefficient $8/7$ more than doubles the strongest earlier coefficient we identified and
rules out the conjectured bound $n^2/2+Cn$ for every fixed $C$.

For every $L,k \ge 1$, we identify the unique farthest reachable state, determine its distance and count
all reachable states. We also show that all shortest plans to any one reachable state have the same
per-variable flip counts. These formulas give exact benchmarks for checking both the length of a plan
and how often it changes each variable. Whether every solvable instance of STRIPS$^1_1$ admits a
polynomial-length plan remains open.

\Needspace{11\baselineskip}

# Formal verification and reproducibility {#sec:lean}

**Lean verification.** The theorem \texttt{StripsPilot.Full.All.main} in \texttt{All.lean}
proves all three parts of Theorem \ref{thm:main} for every positive $k,L$. It uses a finite
list of actions on $L+k+6$ Boolean addresses. The formal semantics permit an enabled action
to write a value already held. Such a step consumes one action and makes no flip. Deleting
it preserves executability and the endpoint, so allowing these steps leaves all minima unchanged.

The formal proof checks the controller costs by a second method. Candidate flip counts for
phases 0, 1 and 2 and their two-demand increments define a label for each variable.
Lean checks that an action increases a label by at most its charge to that variable, and
that a permitted observation cannot increase any label. Starting with zero labels, these
inequalities give lower bounds along every walk. In the reverse direction, every listed
state and phase other than the initial pair has a predecessor attaining equality in all
coordinates. Either a controller step decreases the sum of the labels by one when traced
backwards, or an observation decreases the phase by one. Induction on their sum yields
a walk attaining every bound. Comparing both initial values and increments extends the
finite checks to all phases. The formalization also checks the endpoint identities in
Lemma \ref{lem:toggle} directly from the labels.

The theorem \texttt{goalProfile} proves Corollary \ref{cor:profile} in the model counting
actual changes. In \texttt{Full.lean}, \texttt{main\_bound} proves Corollary \ref{cor:floor}
by exhibiting a finite task at the stated length. For every natural $C$, \texttt{counterexamples}
proves the strict inequality of Corollary \ref{cor:refute} for every $n\ge 2C+10$.
For a real constant, take a nonnegative integer at least as large. This last observation
and the separate derivation in Appendix B are outside the formalization.

**Reproduction.** Run \texttt{./verify.sh} in the accompanying \texttt{lean/} directory
with Lean 4.33.1. The build uses the standard library and requires no Python execution.
The kernel checks the supplied data. The axiom audit for the main results reports only
\texttt{propext}, \texttt{Classical.choice} and \texttt{Quot.sound}.

In the repository root, run \texttt{python3 -I verify\_all.py} to reproduce the
finite computations, optimization checks and examples with the Python standard library.
The checks include deliberate corruptions and independent breadth-first searches.

**Version information.** The earlier Python programs and examples are archived in
version 1.1.0 (\url{https://doi.org/10.5281/zenodo.25602666}). The Lean proof and
revised one-copy certificate postdate that archive.
The project repository is \url{https://github.com/Mind37/strips11-quadratic}.

# Acknowledgments {.unnumbered}

The controller and track of Section \ref{sec:construction} are from the lean4-strips11 project [4], which also
established a forced-write bound for its fixed goal. The software, computations and drafting of this paper were
carried out with assistance from Anthropic Claude Opus 5.5. A second AI system, OpenAI Astra 6.3, drafted the
first version of the uniform argument. The argument was then reviewed claim by claim, and the accompanying
programs independently checked the finite computations it uses. OpenAI Codex assisted with the Lean formalization
and the one-representative proof in this revision. The author takes responsibility for the paper.

\Needspace{20\baselineskip}

# References {.unnumbered}

[1] T. Bylander, The computational complexity of propositional STRIPS planning, *Artificial Intelligence* 69 (1994),
165--204. `\url{https://doi.org/10.1016/0004-3702(94)90081-7}`{=latex}

[2] S. Edelkamp and A. Jonsson, On the complexity of STRIPS$^1_1$, in *Proc. Workshop on Planning, Scheduling,
Configuration and Design (PuK 2024)*, held with KI 2024.
`\url{https://www.puk-workshop.de/rc_images/complexitystrips1_32_.pdf}`{=latex}

[3] S. Edelkamp, J. Fink, P. Gregor, A. Jonsson and B. Nebel, Intermediate results on the complexity of
STRIPS$^1_1$, arXiv:2602.08708v1 (2026). `\url{https://arxiv.org/abs/2602.08708v1}`{=latex}

[4] galvusdamor/lean4-strips11, public research repository, commit `c913201` (8 December 2026). The controller and
track: `engine.py`. The forced-write theorem: `lean/Strips11/M8Gate.lean`, lines 928--987,
`\url{https://github.com/galvusdamor/lean4-strips11/blob/c913201dea5c86d1de9e17fb5fd248c82ae1311d/lean/Strips11/M8Gate.lean\#L928-L987}`{=latex}.
The conjecture: `HANDOFF.md`, §48 addendum 126, lines 11216--11234,
`\url{https://github.com/galvusdamor/lean4-strips11/blob/c913201dea5c86d1de9e17fb5fd248c82ae1311d/HANDOFF.md\#L11216-L11234}`{=latex}.

[5] M. Katz and C. Domshlak, Optimal additive composition of abstraction-based admissible heuristics, in *Proc.
18th International Conference on Automated Planning and Scheduling (ICAPS 2008)*, AAAI Press, 2008, 174--181.

\appendix

# The finite certificate

`certificate.py` builds the controller graph of Table \ref{tab:actions}, without the track, for $k = 1$ and $k = 2$.
Only the one-copy computation enters the proof. The second serves as a cross-check.
It represents states as tuples of bits and uses Bellman--Ford relaxation on the explicit edge
list for unit and individual costs.

\begin{table}[ht]
\centering
\small
\begin{tabular}{@{}lp{8cm}l@{}}
\toprule
Check & Assertion for the one-copy controller & Result \\
\midrule
F1 & Common support and sizes $|R|,|C|,|H|$ & $45,9,36$ \\
F2 & $C$ closed under steps & yes \\
F3 & Two-demand increments on $H$ & $2,4,4,2,8,8,8$ \\
F4 & Seeding from $C$ suffices on $C$ at $1\to2$ and $2\to3$ & yes \\
F5 & Unit cost equals the sum of individual minima & yes \\
F6 & Unique maxima for $r=0,1,2,3$ & $29,47,65,83$ \\
F6 & Maximizers, interior bounds and flip profiles as stated & yes \\
F7 & States in $R$ with $(h_4,x,z)=(1,0,0)$ & $10$ \\
\bottomrule
\end{tabular}
\caption{One-copy checks in \texttt{certificate.py} for Proposition \ref{prop:cert}.}\label{tab:cert}
\end{table}

For (F7), the masks of $h_0,\dots,h_4$ in increasing order are
$16,17,18,22,24,25,26,27,30,31$. Each allows both choices of $x$ when $z=0$.

As diagnostics, which the proof does not use, the program also computes the induction formula directly for every cost
function at $r = 4, \dots, 20$, and the interior bound $4r + 7$ up to $r = 20$.

\Needspace{8\baselineskip}

The full systems $G(L,k)$ with $L \le 6$ and $k \le 4$ are checked by breadth-first search, as in the Checks paragraph
of the proof; for $n \le 13$ this includes the flip profile of Corollary \ref{cor:profile}. With `--corrupt`,
the program also runs three deliberately broken variants (the plus guard reversed, the action $-x_1\to-h_4$ deleted,
and a wrong expected increment). Each must fail its checks without raising an exception; an exception is reported as
an error, not a detection. The
per-state vectors are written to `outputs/uniform_vectors.json`.

The command `python3 -I verify_all.py` runs the Python checks and prints `ALL PASS` on success.

\Needspace{23\baselineskip}

# The original engine {#sec:engine}

The method of Sections \ref{sec:track} and \ref{sec:controller} applies unchanged to the original controller of [4]:
the five variables $h_0, \dots, h_4$, with the actions of Table \ref{tab:actions} in which the four end-of-chain actions
are replaced by $+h_4\to-h_2$, $+h_4\to+h_1$, $+h_3\to-h_4$ and $-h_0\to-h_4$. It has the same writes and track, and no
chain, so $n = L + 5$.

\begin{proposition}\label{prop:engine}
For the original engine with track length $L \ge 1$, the farthest state from the all-off start lies at distance
$$\frac{L(L+1)}{2} + 10L + 15 \;=\; \frac{n^2 + 11n - 50}{2}.$$
\end{proposition}

\begin{proof}
Proposition \ref{prop:decomp} holds as before, so $d(s, w) = V_r(s) + \sum_i r_i$. For the unit cost,
\texttt{certificate.py} checks the analogues of (F1)--(F4) and (F6) on the 32-state controller graph: there are 25 reachable controller states,
with $|C| = 7$ and $|H| = 18$; $C$ is closed under steps; $V_3 = V_1$ on $C$ and $V_1 + 20$ on $H$; restricted seeding
reproduces $C$; and the largest values on $R$ at $r = 0, \dots, 3$ are $15, 25, 35, 45$, attained for $r = 1, 2$ at
states of $H$ (masks 22 and 31), each by exactly one state.
The argument of Lemma \ref{lem:induction}, which uses only (F2)--(F4), then gives $\max_{s \in R} V_r(s) = 15 + 10r$ for
every $r \ge 0$, with the maximum attained in $H$ as in Corollary \ref{cor:smallk}. The alternating word ending in 1
maximizes $r$ and $\sum_i r_i$ at once, which gives the formula, and, as in Section 7, a unique farthest state;
substituting $L = n - 5$ gives the second form.
\end{proof}

The formula is the one observed in [4]; the derivation here is independent of the proofs there. `certificate.py` also
confirms it by breadth-first search for $L \le 9$ ($n \le 14$).
