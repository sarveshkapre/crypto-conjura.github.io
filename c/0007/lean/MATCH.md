# Checking the model in c/0007

This is an AI comparison with the statement at revision 1, SHA-256 `a1d041c66c5494b55a90f8c41180dd563489e11a696618f4ce13d4d75677971f`. Independent human review remains open.

## Level-by-level statement

Start at [Layers.aicr0007](Layers.lean). A level has a common query label and a table mapping a node and an answer to the next node. The program may use a different table every time. The hypothesis `unique` prohibits duplicate labels. The source and all sink triples are unrestricted. A coin outcome fixes the entire program. Its nonnegative weight is independent of the random function and all weights sum to one. Each schedule has length at most T.

The equality `Layers.walk_eq` proves that lookup by query label reproduces the level-by-level execution. The proof uses uniqueness precisely where a later level would otherwise share a key with the first one. Numbering the nodes of each level in `Fin W` and padding unused numbers remains the direct representation of a width-W graph.

The theorem chooses a deterministic program with success at least the weighted average, then applies both finite bounds. For half success and sufficiently large N it proves the two inequalities below together. No rounding of the bit budget is needed in the logarithmic inequality.

## Representation of the imported bounds

- Take `X = Fin N`. The expectation in `triple_bound` is uniform on **all** functions from `X` to `X`.
- Take `M = Fin W`. Number the nodes separately at every level and pad unused labels arbitrarily. The list `l` gives the fixed query schedule. Its only restriction is `l.Nodup`. Since each label occurs at most once, the function `step x` can be the full transition table for that level. The source is `z`. No extra state is available to the program.
- The output at the last level is `out`. The indicator `success` permits arbitrary triples and checks all three inequalities and both equalities of images. It never requires that an output was queried. The lemma `unseen` bounds successful guesses outside the query list.
- The order on `X` is auxiliary. The theorem introduces a second order by query time and uses `arrange_win` to transfer back to the original success event. The input list need not be increasing in the original order.
- `randomized_bound` averages over independent uniform finite coins. They may change the initial node, transition table, query list and sink labels. Each list has length `T`.

## Reading the result

For an integer bit budget `s` with `W ≤ 2^s`, the success probability is at most

$$
1/N+T^2\min(T,s+3)/N^2.
$$

The proof uses a base-two exponential moment, charges at most $T^2$ pairs, and keeps the direct count $T$ as an alternative. The theorem `half_success` gives both integer inequalities for success at least one half and $N\ge4$ in the deterministic model. The same arithmetic applies to the randomized bound.

Take $s=\lceil\log_2 W\rceil$. Width one fixes the output for each choice of coins and cannot succeed half the time. Otherwise $S=\log_2 W\ge1$, so $s+3\le5S$. The two inequalities imply $T^3\ge N^2/4$ and $T^2 S\ge N^2/20$. This last translation to real logarithms and asymptotic notation is on paper.

## The stronger bound

`Sharp.lean` imports the basic proof. For the same schedules and arbitrary sink labels, `ReadOnce.bit_bound` gives

$$
(p - 1/N)\ln N - 1 \le T^2 (\ln W)/N^2.
$$

`bit_randomized` gives the same inequality after averaging over independent finite coins. For a fixed program, `bit_half` gives $N^2\ln N\le 8T^2\ln W$ when $N\ge 4$, $\ln N\ge 8$ and $p\ge1/2$. Dividing by $\ln 2$ converts both logarithms to bits.

The proof charges only the last two output positions and requires the omitted label to be in the prefix. The schedule is fixed so the decoder can check this condition. The adaptive proof on paper relaxes this to absence from the suffix. The probability estimate in Lean sums over all ordered pairs, with zero terms for pairs out of order.

The general collision size, adaptive queries without repeats, parallel batches, disjoint outputs and matching upper bound are written proofs only.

## Reproduction

Use the toolchain and Mathlib revision pinned in this directory.

```sh
lake build Proof Sharp Layers
lake env leanchecker --verbose Proof
lake env leanchecker --verbose Sharp
lake env leanchecker --verbose Layers
```

The eight axiom reports in the three modules contain only `propext`, `Classical.choice` and `Quot.sound`. The checker replays declarations from each module against its imported environment. The repository's top-level Lean workflow does not build this directory.

Sarvesh Kapre directed the investigation. OpenAI Codex developed the argument and Lean proof.
