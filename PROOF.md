# A linear obstruction to choosing a maximum independent colour class

**Research note · 13 December 2026**
[Overview](README.md) · [中文说明](README.zh-CN.md) · [Sources and scope](PRIOR_ART.md)

## 1. The question

All graphs here are finite, simple, undirected and connected, of order $n\ge 3$. Write $L$ for the largest number of leaves in a spanning tree, $\alpha$ for the independence number and $b$ for the largest order of an induced bipartite subgraph. Let

$$
e(v)=|\{u : d_G(u,v)\equiv 0\pmod 2\}|,\qquad M=\max_v e(v).
$$

In particular $v$ contributes to $e(v)$. A bipartite induced subgraph is the union of two disjoint independent sets. Its two colour classes can be chosen jointly. [Graffiti.pc 180](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/) asks whether

$$
L+b \ \ge\ 1+\alpha+M. \tag{1}
$$

An [explicitly unresolved strengthening](https://github.com/YOUTH368/wowii-180/blob/d5e7b51abd68d05fb38c36a883f4dfb5e35c6ed9/verification/README.md) asks whether one can require a maximum independent set as one of the classes and still meet the target in (1). Let

$$
\beta=\max\{\alpha(G-I): I\text{ independent},\ |I|=\alpha\}.
$$

Taking the best second class disjoint from a maximum first class gives order $\alpha+\beta$. Thus the proposed strengthening is

$$
L+\beta \ \ge\ 1+M. \tag{2}
$$

Equivalently it requires $\gamma_c\le n-M+\beta-1$, where $\gamma_c$ is the minimum size of a connected dominating set. Indeed $L=n-\gamma_c$ for $n\ge3$. The non-leaves of a spanning tree form a connected dominating set. Conversely, take a tree on a connected dominating set and attach every remaining vertex as a leaf.

Our examples refute (2) even with the best possible maximum first class. They satisfy (1).

## 2. Statement and construction

For an integer $s\ge 0$ define

$$
F_G(s)=\max\{|I|+|J|: I,J\text{ independent},\ I\cap J=\varnothing,\ |I|\ge\alpha-s\}.
$$

**Theorem.** For each $k\ge1$, the construction below gives connected planar graphs of maximum degree four with $16k+1$ vertices and $19k$ edges. Each has a unique maximum independent set. Every allowed pattern of attachments satisfies

$$
\begin{aligned}
M &= 11k+1, & L &= 6k+2, & \gamma_c &= 10k-1,\\
\alpha &= 9k+1, & \beta &= 4k, & b &= 15k+1,\\
F_G(s) &= 13k+1+2\min\{s,k\}. &&
\end{aligned}
$$

In particular (2) fails by $k$, whereas (1) holds with slack $k$. The least relaxation $s$ that suffices to meet the bipartite order required by (1) is exactly $\lceil k/2\rceil$.

![Graph B, with the unique maximum independent set filled](data/witness.svg)

**Base graph $B$.** Use the labels $0,\ldots,16$ in the figure. Put in the triangle on $1,2,5$, the edges $01,23,34,56$ (each digit denotes one vertex), and two branches. For $a\in\{7,12\}$ put $t=a+1$, $u=a+2$ and add the six edges

$$
(3,a),\ (a,t),\ (6,t),\ (t,u),\ (u,u+1),\ (u,u+2).
$$

The [edge list](data/base.edges) is canonical for this note. A planar drawing is displayed above.

**Gluing.** Start with $B$ rooted at 0. Attach a fresh copy by identifying its vertex 0 with one *unused* vertex labelled 10, 11, 15 or 16 in an earlier copy. No other identifications or edges are made. Repeat until there are $k$ copies. The graph of attachments is a tree. Each joint has degree two after gluing two leaves. Vertex 3 has degree four, all others have degree at most three. The operation preserves planarity. There are $1+16k$ vertices and $19k$ edges.

For bookkeeping, the root of the first copy counts once. The other vertices are partitioned into $k$ disjoint sets of 16, called tiles, each consisting of labels 1 through 16 in one copy. A joint is counted in its parent tile.

## 3. Even distances

The distance layers in $B$ from 0, in increasing order, are

| Distance | Vertices |
| --- | --- |
| 0 | 0 |
| 1 | 1 |
| 2 | 2, 5 |
| 3 | 3, 6 |
| 4 | 4, 7, 8, 12, 13 |
| 5 | 9, 14 |
| 6 | 10, 11, 15, 16 |

Thus $e_B(0)=12$. For completeness, direct breadth-first search from the 17 labels gives the following partition.

| Even count | Starting vertices |
| ---: | --- |
| 12 | 0 |
| 5 | 1 |
| 8 | 2, 4, 6, 7, 9, 12, 14 |
| 9 | 3, 5, 8, 10, 11, 13, 15, 16 |

Every attachment lies at even distance from the initial root. Each new tile contributes 11 more even vertices from that root. Conversely, for any starting vertex, begin with a copy containing it, and expose the other copies in tree order away from that copy. Paths into a new copy must pass through a single joint. Distances inside the copy are unchanged, since leaving and re-entering at the same joint cannot shorten a path. The first copy contributes at most 12. A later copy entered at $z$ contributes either $e_B(z)-1$ or $17-e_B(z)$ new even vertices according to the parity of the distance to $z$. Both are at most 11 for every possible joint, since $z\in\{0,10,11,15,16\}$ and $e_B(z)\in\{12,9\}$. Hence $M=11k+1$.

## 4. Connected domination and leaves

A connected dominating set must meet any vertex separator whose removal disconnects the graph. If it avoids the separator, it lies in one remaining component and cannot dominate the others.

In each copy, the six vertices $1,3,8,9,13,14$ are cut vertices. In the base graph the following six sets are also separators. The right column names a component after deletion.

| Separator | One remaining component |
| --- | --- |
| 2, 5 | 0, 1 |
| 2, 6 | 0, 1, 5 |
| 6, 7 | 8, 9, 10, 11 |
| 6, 12 | 13, 14, 15, 16 |
| 2, 7, 12 | 3, 4 |
| 5, 7, 12 | 0, 1, 2, 3, 4 |

All these separations persist after gluing. Every part attached outside a fixed copy meets it at one vertex only and cannot join different components. At least three of $\{2,5,6,7,12\}$ are needed. Without 6 one needs 2, 7 and 12. With 6 one needs at least one of 2 or 5, and neither one alone meets both three-element separators.

This forces nine internal vertices per copy. Each of the $k-1$ joints is another cut vertex, distinct from them all. Conversely the set

$$
D_0=\{1,2,3,5,6,8,9,13,14\}
$$

is connected and dominating within each copy. Taking these sets and all joints joins them into a connected dominating set, since each joint is adjacent to an internal member on each side. Therefore $\gamma_c=9k+(k-1)=10k-1$ and $L=6k+2$.

## 5. What one colour class costs

In a tile an independent set uses at most one vertex from the triangle $\{1,2,5\}$, one from $\{3,4\}$, one from $\{6\}$ and one from each of $\{7,8\},\{12,13\}$. Each of the paths on $\{9,10,11\}$ and $\{14,15,16\}$ contributes at most two. This proves the upper bound nine.

Equality forces 6 and all four bottom leaves. It therefore excludes 5, 8 and 13, forces 7 and 12, excludes 3 and forces 4. The only choice left is one of 1 and 2. In either case the residual independence number of the tile is four. Indeed the residual contains the separate edges $(8,9)$ and $(13,14)$, and its last three vertices induce either an edge plus an isolated vertex or a path with two edges.

Globally $\alpha\le9k+1$. Equality requires the initial root and nine vertices in every tile. Since vertex 0 is selected in the first copy, 1 is excluded there. The four bottom leaves are selected, so 0 is selected in every child. Repeating this argument proves uniqueness. In every copy the same maximum set and a compatible second set are

$$
I_0=\{0,2,4,6,7,10,11,12,15,16\},\qquad J_0=\{1,3,9,14\}.
$$

This exhibits $\alpha=9k+1$ and $\beta=4k$. All joints lie in $I_0$ in both incident copies.

For two arbitrary disjoint independent sets, write $i,j$ for their sizes in one tile. The triangle forces $i+j\le15$. If $i\le8$, then $3i+j\le 16+15=31$. If $i=9$, the residual bound gives $3i+j\le27+4=31$. Adding the tile inequalities and the contribution of the initial root gives

$$
|I|+|J|\le15k+1,\qquad 3|I|+|J|\le31k+3.
$$

When $|I|\ge9k+1-s$, it follows that $|I|+|J|\le13k+1+2s$.

Both local extremes can be combined freely. The alternative pair

$$
I_1=\{0,3,5,8,10,11,13,15,16\},\qquad J_1=\{1,4,6,7,9,12,14\}
$$

has tile sizes $(8,7)$, versus $(9,4)$ for the first pair. Both choices assign 0 and all four allowed attachment labels to the first class. Their union across copies therefore respects all edges. Vertex 4 changes colour, which is why we have excluded it as an attachment site.

Using the alternative pair on exactly $r=\min\{s,k\}$ copies gives $|I|=9k+1-r$ and $|J|=4k+3r$. This attains both pieces of the claimed formula. Taking $s=k$ yields $b=15k+1$.

## 6. Consequences and scope

The target order for an induced bipartite witness in (1) is $1+\alpha+M-L=14k+1$. The exact formula gives $F_G(0)=13k+1$, $F_G(k)=15k+1$ and the first successful value $s=\lceil k/2\rceil$. A bounded additive correction to (2) cannot work on this family. Even allowing the first class to fall a fixed number of vertices below maximum will eventually fail.

For $k=1$, a 14-vertex union is the best with a maximum first class. The target is 15, while joint choice gives 16. This answers the existential strengthening and explains why optimizing the first class separately can lose too much. The general status of (1) is outside this result. No minimality claim is made for 17.

The finite obstruction and the local weighted inequality with its two extremal colourings are proved in [Lean](Obstruction.lean). The general gluing argument above is a written mathematical proof. See [verification details](README.md#verification) for its computational checks.
