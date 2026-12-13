# Problem provenance and scope of the search

**Search date: 13 December 2026.** This is a dated account of the evidence inspected. The mathematical claims do not depend on who found them first.

## Problem identification

1. Ermelinda DeLaVina's [Written on the Wall II, Graffiti.pc catalogue](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/), no. 180, announced 8 August 2005. The [November PDF](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf) and the web entry specify a maximum **induced bipartite** subgraph. This is the original question.
2. The [Formal Conjectures source](https://github.com/google-deepmind/formal-conjectures/blob/8d74a57aadafa82413b97f04af34c2b363427eef/FormalConjectures/WrittenOnTheWallII/GraphConjecture180.lean) and [rendered statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/WrittenOnTheWallII/GraphConjecture180/) give a separate transcription of the original. This project does not depend on that package or claim a proof of its theorem.
3. The direct source of our question is the last section of [YOUTH368/wowii-180, verification notes](https://github.com/YOUTH368/wowii-180/blob/d5e7b51abd68d05fb38c36a883f4dfb5e35c6ed9/verification/README.md). The author already gave a graph of order eight defeating a bad choice of maximum independent set. Another maximum set in that example succeeds. The notes explicitly leave unresolved whether a suitable maximum set always exists. The [7 December 2026 version](https://github.com/YOUTH368/wowii-180/blob/c93c79ba6a933edcf553f8e875fce3fa68546e91/verification/README.md) already contains this question. The same passage was present in the [13 December snapshot](https://github.com/YOUTH368/wowii-180/blob/43f2e3e0b448cbd570c55c0e82b3cf3866c62315/verification/README.md). The file's Git blob ID at all three snapshots is `2cb2a3b82ed66f3fa336d8d9f83ef760f1fa899a`.

The question answered here is whether **some** maximum independent set $I$ always has $\gamma_c\le n-M+\alpha(G-I)-1$. The quantifier is essential. Our 17-vertex graph has just one maximum set. On our whole family even the best such set misses by an unbounded amount.

## Related work and checks

- Read the [source project's results index](https://github.com/YOUTH368/wowii-180/blob/43f2e3e0b448cbd570c55c0e82b3cf3866c62315/README.md). Its results for special classes concern the original bound. In particular, our base graph becomes bipartite on deleting one vertex, so the original inequality on this graph is expected.
- Checked related public work on [rooted repairs](https://github.com/vjdad4m/maths/blob/36e5f45791756087b2050eedff2b95fde05384c5/graffiti-180-nonadjacent/README.md), [higher bipartization deficit](https://github.com/vjdad4m/maths/blob/36e5f45791756087b2050eedff2b95fde05384c5/graffiti-180-rank-three/README.md), and [private successors](https://github.com/vjdad4m/maths/blob/36e5f45791756087b2050eedff2b95fde05384c5/graffiti-180-port-parity/README.md). A protected subset that can be recoloured is different from a whole maximum independent set required as one colour class. Also checked commit titles including a [radius-two case](https://github.com/FlareZ123/sniper/commit/3d7229a6905ec73bc0a90294dad076acef904151).
- Searched GitHub code, repositories, issues and commit messages with combinations of `WOWII 180`, `wowii-180`, `GraphConjecture180`, `Graffiti.pc`, `Conjecture 180`, `WrittenOnTheWallII`, `maximum independent`, and `合适的最大独立集`. One code search did not retrieve the known source text, so the source files were fetched directly and checked at pinned revisions.
- Web and arXiv searches combined those problem names with “maximum leaves”, “connected domination”, “even distance”, “two disjoint independent sets”, “induced bipartite”, “counterexample” and Chinese variants. The standard question about *two* disjoint maximum independent sets is different. The required second set here need only be large enough to meet a particular threshold.

I found no earlier public resolution of this exact existential question or the trade-off formula in the records inspected. Searches miss private material, new commits, unindexed files and equivalent statements under different terminology. See [GitHub's documented coverage](https://docs.github.com/en/search-github/github-code-search/about-github-code-search#limitations). Priority and the mathematical argument should be independently checked.

## Extent of verification

- Python enumerates the labelled example with its supplied edges, not every graph on 17 vertices. No assertion about the minimum order follows.
- The Lean proof defines the graph on a specific finite type. It proves failure at vertex 0 for any genuine shortest-distance function from that vertex. Replacing that count by the maximum over all roots only makes the inequality harder to satisfy.
- The local tile bounds and the two colourings are also checked in Lean. The proof for all numbers of copies uses the written gluing and counting argument. Neither an independent external kernel nor peer review is claimed.
- The graph, program and proof files were developed in an AI-assisted research session with OpenAI ChatGPT. The cited problem sources and research notes are not endorsements. No repository content from those projects is bundled.
