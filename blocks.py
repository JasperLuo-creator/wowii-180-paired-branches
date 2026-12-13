"""Generate the paired branches examples. Pure Python 3.10 or newer."""
from __future__ import annotations

import argparse
from collections import deque
from itertools import combinations

# Labels are kept in the same order as the proof and the Lean vertices.
PORTS = (0, 10, 11, 15, 16)
WITNESS = (0, 2, 4, 6, 7, 10, 11, 12, 15, 16)
DOMINATORS = (1, 2, 3, 5, 6, 8, 9, 13, 14)


def base_edges():
    pairs = [(0, 1), (2, 3), (3, 4), (5, 6)]
    pairs.extend(combinations((1, 2, 5), 2))
    for a in (7, 12):
        t, u = a + 1, a + 2
        pairs.extend([(3, a), (a, t), (6, t), (t, u), (u, u + 1), (u, u + 2)])
    return sorted(pairs)


def assemble(k: int, *, branching: bool = False):
    """Graft vertex 0 of each new copy onto a free port of an earlier copy.

    The default uses local port 10 of the most recent copy. The branching
    variant uses the available ports in breadth-first order. Vertex 0 stays
    the root. Returns the sorted edges and each local-to-global label map.
    """
    if k < 1:
        raise ValueError("The number of copies must be positive")
    edges = []
    copies = []
    available = deque([0])
    for j in range(k):
        root = available.popleft()
        m = (root, *range(16*j + 1, 16*j + 17))
        copies.append(m)
        edges.extend((m[a], m[b]) for a, b in base_edges())
        available.extend(m[i] for i in (PORTS[1:] if branching else (10,)))
    return sorted(edges), copies


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("copies", type=int, nargs="?", default=1)
    p.add_argument("--branching", action="store_true")
    args = p.parse_args()
    edges, _ = assemble(args.copies, branching=args.branching)
    for i, j in edges:
        print(i, j)


if __name__ == "__main__":
    main()
