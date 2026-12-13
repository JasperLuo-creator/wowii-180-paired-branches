# The cost of fixing a maximum independent set

[![Verify graph and Lean proofs](https://github.com/JasperLuo-creator/wowii-180-paired-branches/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/JasperLuo-creator/wowii-180-paired-branches/actions/workflows/verify.yml)

[中文说明与证明](README.zh-CN.md) · [中文图解 PDF](Paired-Branches-CN.pdf) · [Full proof](PROOF.md) · [Lean source](Obstruction.lean) · [Prior work](PRIOR_ART.md)

**A 17-vertex counterexample, an unbounded gap and an exact trade-off.**
Research note, 13 December 2026. Independent AI-assisted work, pending external review.

Can we find a large induced bipartite graph by starting with a maximum independent set, then choosing a second independent set from what remains? For the target in [Written on the Wall II, problem 180](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/), the answer is **no**, even when we can choose the best possible maximum set.

This settles the [existential strengthening recorded on 7 December 2026](https://github.com/YOUTH368/wowii-180/blob/c93c79ba6a933edcf553f8e875fce3fa68546e91/verification/README.md). The original Graffiti.pc inequality holds on our examples. Its general case remains outside this result.

![A 17-vertex graph with its unique maximum independent set and the three remaining edges highlighted](data/witness.svg)

## One graph, two answers

Let $L$ be the maximum number of leaves of a spanning tree, $M$ the largest count of vertices at even distance from a root (including the root), $\alpha$ the independence number and $b$ the largest order of an induced bipartite subgraph. The original target is $L+b\ge 1+\alpha+M$.

The [base graph](data/base.edges) has $L=8$, $M=12$ and $\alpha=10$. An induced bipartite witness needs **15 vertices**.

| First class | Best second class | Total | Meets the target? |
| --- | ---: | ---: | --- |
| Unique maximum, 10 vertices | 4 | 14 | No |
| Joint choice, 9 vertices | 7 | 16 | Yes |

The ten filled vertices are forced in a maximum independent set. The remaining seven vertices induce three disjoint edges and one isolated vertex, so the next class adds at most four. Deleting vertex 2 instead leaves a bipartite graph on 16 vertices. The complete proof gives both colourings explicitly.

## Family theorem

Glue $k$ copies at prescribed leaves. The resulting graphs are planar, have maximum degree four and have $16k+1$ vertices. Let $F(s)$ be the largest union of two disjoint independent sets when the first may be at most $s$ vertices short of maximum, for integer $s\ge0$. Then

$$
F(s)=13k+1+2\min(s,k).
$$

The target is $14k+1$. Starting with a maximum set misses by $k$. Joint choice beats the target by $k$. The first class must give up at least $\lceil k/2\rceil$ vertices, and that much suffices. [Read the theorem and proof](PROOF.md).

## Verification

Download or clone the project. From its root, with Python 3.10+ and [Lean 4 via Elan](https://lean-lang.org/install/), run

```sh
python verify.py
python -m unittest -v
lake build
python audit.py
```

Use `python3` in place of `python` if needed. No Python package installation or Mathlib download is required. Elan may fetch the pinned Lean 4.36.0 toolchain on first use.

- **Exhaustive check.** `verify.py` checks all 131,072 vertex subsets and all 969 candidate 16-edge sets. It finds 75 spanning trees, 40 with eight leaves. It also checks the local trade-off and explicit family witnesses in ten chain and branching runs, up to 257 vertices. [Exact output](data/expected.json).
- **Formal check.** `Obstruction.lean` works over a concrete graph on `Fin 17` with explicit edges. It proves the failure at root 0, which suffices because $M\ge e(0)$. It also proves the local weighted inequality and compatible extremal pairs. `audit.py` reruns Lean and checks the reported dependencies of three theorems against `propext`, `Classical.choice` and `Quot.sound`. This is a dependency check, not a separate implementation of Lean's kernel.
- **Written proof.** [PROOF.md](PROOF.md) covers the whole infinite family. The family induction, exact global invariants and translation between leaves and connected domination have not been formalized in Lean.
- **Reproduction.** `python blocks.py 1` emits the base edge list. `python blocks.py 4` emits a chain, and `python blocks.py 7 --branching` emits a branching example. Labels begin at zero.

The checks passed on Windows with Python 3.12.14 and Lean 4.36.0. [GitHub Actions reproduced them on Ubuntu 24.04](https://github.com/JasperLuo-creator/wowii-180-paired-branches/actions/runs/49100507620) at [commit 96102a0](https://github.com/JasperLuo-creator/wowii-180-paired-branches/commit/96102a04238d2bba1efd572a974e859a2648d9f6). The [workflow](.github/workflows/verify.yml) reruns on pushes and pull requests.

The minimum order of a counterexample remains undetermined here. The [search log](PRIOR_ART.md) records the scope of the priority check. This preprint awaits external review.
