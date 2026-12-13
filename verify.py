"""Recompute the entire finite witness, without a solver or downloaded data."""
from __future__ import annotations

import json
import re
from itertools import combinations
from pathlib import Path

import blocks

ROOT = Path(__file__).resolve().parent


def check(test, why):
    if not test:
        raise ValueError(why)


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def subset(vertices):
    return sum(1 << i for i in set(vertices))


def read_graph():
    edges = [tuple(map(int, row.split())) for row in
             (ROOT / "data/base.edges").read_text(encoding="utf8").splitlines()]
    check(len(edges) == len(set(edges)) == 19, "wrong number of distinct edges")
    check(all(0 <= i < j < 17 for i, j in edges), "invalid edge")
    check(edges == blocks.base_edges(), "base and constructor disagree")
    src = (ROOT / "Obstruction.lean").read_text(encoding="utf8")
    raw = src.split("def edges :", 1)[1].split(":=", 1)[1].split("def Adj", 1)[0]
    lean_edges = [tuple(map(int, p)) for p in re.findall(r"\((\d+),\s*(\d+)\)", raw)]
    check(lean_edges == edges, "different graph in the Lean proof")
    return edges


class Graph:
    def __init__(self, n, edges):
        self.n = n
        self.all = (1 << n) - 1
        self.adj = [0] * n
        for i, j in edges:
            self.adj[i] |= 1 << j
            self.adj[j] |= 1 << i

    def neighbours(self, group):
        reached = 0
        for i in bits(group):
            reached |= self.adj[i]
        return reached

    def independent(self, group):
        return all(not (group & self.adj[i]) for i in bits(group))

    def connected(self, group):
        if not group:
            return False
        seen = frontier = group & -group
        while frontier:
            frontier = self.neighbours(frontier) & group & ~seen
            seen |= frontier
        return seen == group

    def cds(self, group):
        return (group | self.neighbours(group)) == self.all and self.connected(group)

    def even_count(self, root):
        seen = 0
        layer = 1 << root
        depth, even = 0, 0
        while layer:
            if depth % 2 == 0:
                even += layer.bit_count()
            depth += 1
            seen |= layer
            layer = self.neighbours(layer) & ~seen
        check(seen == self.all, "disconnected graph")
        return even

    def bipartite(self, group):
        # Two-colour each component of the induced graph.
        unseen = group
        colours = [0, 0]
        while unseen:
            layer = unseen & -unseen
            side = 0
            while layer:
                unseen &= ~layer
                colours[side] |= layer
                neighbours = self.neighbours(layer) & group
                if neighbours & colours[side]:
                    return False
                layer = neighbours & unseen
                side ^= 1
        return True


def enumerate_graph():
    edges = read_graph()
    g = Graph(17, edges)
    even = [g.even_count(v) for v in range(17)]
    independent, cds, bipartite = [], [], []
    ports = subset(blocks.PORTS)
    for group in range(1 << g.n):
        if g.independent(group):
            independent.append(group)
            check((group >> 1).bit_count() <= 9, "tile independence bound")
        if g.cds(group):
            cds.append(group)
            check((group & ~ports).bit_count() >= 9, "local internal domination bound")
        if g.bipartite(group):
            bipartite.append(group)

    # All ordered disjoint pairs in the 16-vertex tile (remove vertex 0).
    tile_sets = [s for s in independent if not (s & 1)]
    rows = [(s.bit_count(), max(t.bit_count() for t in tile_sets if not (s & t)))
            for s in tile_sets]
    check(max(3*i+j for i,j in rows) == 31, "weighted tile bound")
    check(max(i+j for i,j in rows) == 15, "tile bipartite bound")
    alpha = max(map(int.bit_count, independent))
    best = [s for s in independent if s.bit_count() == alpha]
    residuals = [max(j.bit_count() for j in independent if not (j & s)) for s in best]
    beta = max(residuals)
    gamma = min(map(int.bit_count, cds))
    b = max(map(int.bit_count, bipartite))
    trees, leaf_max, opt_trees = 0, 0, 0
    for chosen in combinations(edges, g.n - 1):
        t = Graph(g.n, chosen)
        if not t.connected(t.all):
            continue
        trees += 1
        leaves = sum(row.bit_count() == 1 for row in t.adj)
        if leaves > leaf_max:
            leaf_max, opt_trees = leaves, 0
        opt_trees += int(leaves == leaf_max)
    check(leaf_max == g.n - gamma, "tree and domination counts disagree")
    check((alpha, len(best), beta, gamma, b, leaf_max, max(even)) ==
          (10, 1, 4, 9, 16, 8, 12), "witness values changed")
    check(best == [subset(blocks.WITNESS)], "wrong maximum independent set")
    check(subset(blocks.DOMINATORS) in cds, "invalid proposed connected dominating set")
    check(min(even) == 5 and even[0] == 12, "wrong distance bound")
    return {
        "vertices": 17, "edges": len(edges), "subsets_checked": 1 << 17,
        "independent_sets_including_empty": len(independent),
        "maximum_independent_sets": [list(bits(s)) for s in best],
        "residual_independence_numbers": residuals,
        "connected_dominating_sets": len(cds),
        "bipartite_induced_sets_including_empty": len(bipartite),
        "edge_subsets_of_size_16": sum(1 for _ in combinations(edges, 16)),
        "spanning_trees": trees, "maximum_leaf_trees": opt_trees,
        "even_counts_by_vertex": even, "alpha": alpha, "beta": beta,
        "gamma_connected": gamma, "L": leaf_max, "b": b, "M": max(even),
        "strengthening_deficit": max(even) + 1 - leaf_max - beta,
        "original_slack": leaf_max + b - 1 - alpha - max(even)
    }


def check_family(k, branching):
    """Check explicit witnesses, cut vertices and parity. General bounds are in PROOF.md."""
    edges, copies = blocks.assemble(k, branching=branching)
    n = 16*k + 1
    g = Graph(n, edges)
    check(len(set(edges)) == 19*k and max(map(int.bit_count, g.adj)) == 4, "size/degree")
    check(g.connected(g.all), "not connected")
    check(g.even_count(0) == max(g.even_count(v) for v in range(n)) == 11*k + 1, "M")
    marked = subset(m[i] for m in copies for i in blocks.WITNESS)
    check(g.independent(marked) and marked.bit_count() == 9*k+1, "independent witness")
    other = subset(m[i] for m in copies for i in (1, 3, 9, 14))
    check(g.independent(other) and not (other & marked) and other.bit_count() == 4*k, "residual")
    deleted = subset(m[2] for m in copies)
    check(g.bipartite(g.all ^ deleted), "bipartite witness")
    joints = subset(m[0] for m in copies[1:])
    dom = subset(m[i] for m in copies for i in blocks.DOMINATORS) | joints
    check(g.cds(dom) and dom.bit_count() == 10*k-1, "dominating witness")
    check(all(not g.connected(g.all ^ (1 << j)) for j in bits(joints)), "joint is not a cut")
    for r in range(k+1):
        left, right = set(), set()
        for i, m in enumerate(copies):
            a, b = ((0, 3, 5, 8, 10, 11, 13, 15, 16), (1, 4, 6, 7, 9, 12, 14)) if i < r else (
                blocks.WITNESS, (1, 3, 9, 14))
            left.update(m[v] for v in a)
            right.update(m[v] for v in b)
        check(left.isdisjoint(right) and g.independent(subset(left)) and
              g.independent(subset(right)), "invalid colouring")
        check(len(left) == 9*k+1-r and len(right) == 4*k+3*r, "wrong trade-off")


def main():
    result = enumerate_graph()
    expected = json.loads((ROOT / "data/expected.json").read_text(encoding="utf8"))
    check(result == expected, "recomputed output differs from data/expected.json")
    for k in (1, 2, 3, 7, 16):
        for branching in (False, True):
            check_family(k, branching)
    print(json.dumps(result, indent=2))
    print("PASS: exhaustive base graph and 10 family checks")


if __name__ == "__main__":
    main()
