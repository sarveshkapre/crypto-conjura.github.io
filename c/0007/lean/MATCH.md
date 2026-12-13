# Checking the model in c/0007

This is an AI comparison with the statement at revision 1, SHA-256 `a1d041c66c5494b55a90f8c41180dd563489e11a696618f4ce13d4d75677971f`. Independent human review remains open.

## Representation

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

The sharper moment optimization, adaptive queries without repeats, parallel batches and disjoint outputs in the note are outside the formal claim.

## Reproduction

Use the toolchain and Mathlib revision pinned in this directory.

```sh
lake build Proof
lake env leanchecker --verbose Proof
```

The three axiom reports in `Proof.lean` contain only `propext`, `Classical.choice` and `Quot.sound`. The checker replays declarations from this module against its imported environment. The repository's top-level Lean workflow does not build this directory.

Sarvesh Kapre directed the investigation. OpenAI Codex developed the argument and Lean proof.
