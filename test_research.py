"""Regression tests for the distinctions on which the result depends."""
import re
import unittest
import xml.etree.ElementTree as ET

import audit
import blocks
from verify import ROOT, Graph, bits, read_graph, subset


class EvidenceTests(unittest.TestCase):
    def setUp(self):
        self.edges = read_graph()
        self.g = Graph(17, self.edges)

    def test_documented_distances(self):
        # Read both language versions and reconstruct layers from the edges.
        seen, frontier, layers = 0, 1, []
        while frontier:
            layers.append(list(bits(frontier)))
            seen |= frontier
            frontier = self.g.neighbours(frontier) & ~seen
        self.assertEqual(seen, self.g.all)
        sizes = ",".join(str(len(layer)) for layer in layers)
        chinese = (ROOT / "README.zh-CN.md").read_text(encoding="utf8")
        self.assertIn(f"各距离层大小为 ${sizes}$", chinese)
        proof = (ROOT / "PROOF.md").read_text(encoding="utf8")
        for depth, layer in enumerate(layers):
            self.assertIn(f"| {depth} | {', '.join(map(str, layer))} |", proof)
        lean = (ROOT / "Obstruction.lean").read_text(encoding="utf8")
        levels = [0] * 17
        for depth, layer in enumerate(layers):
            for v in layer:
                levels[v] = depth
        raw = lean.split("def level ", 1)[1].split(".getD", 1)[0].split(":=", 1)[1]
        self.assertEqual([int(x) for x in re.findall(r"\d+", raw)], levels)

    def test_drawing_matches_edge_list(self):
        svg = ET.parse(ROOT / "data/witness.svg")
        positions = {}
        marked = set()
        for group in svg.findall(".//{*}g[@transform]"):
            xy = re.fullmatch(r"translate\((\d+),(\d+)\)", group.get("transform"))
            self.assertIsNotNone(xy)
            v = int(group.find("{*}text").text)
            positions[xy.groups()] = v
            if group.find("{*}circle").get("fill") == "#006a68":
                marked.add(v)
        self.assertEqual(sorted(positions.values()), list(range(17)))
        self.assertEqual(marked, set(blocks.WITNESS))
        drawn = []
        for line in svg.findall(".//{*}line"):
            edge = tuple(sorted(positions[line.get("x"+i), line.get("y"+i)] for i in "12"))
            self.assertEqual(line.get("stroke") == "#cd5925", marked.isdisjoint(edge))
            drawn.append(edge)
        self.assertEqual(sorted(drawn), self.edges)

    def test_maximum_first_class_restricts_second(self):
        s = subset(blocks.WITNESS)
        self.assertTrue(self.g.independent(s))
        self.assertEqual(list(v for v in range(17) if s & (1 << v)), list(blocks.WITNESS))
        self.assertEqual([(i, j) for i, j in self.edges if not (s & subset([i, j]))],
                         [(1, 5), (8, 9), (13, 14)])
        self.assertTrue(self.g.bipartite(self.g.all ^ (1 << 2)))
        self.assertFalse(self.g.bipartite(self.g.all))

    def test_rejected_colouring(self):
        # These two pairs of vertices are adjacent. A proposed early colouring
        # put them on the same side, and was rejected by Lean.
        self.assertFalse(self.g.independent(subset([1, 3, 6, 7, 9, 12, 14])))
        self.assertTrue(self.g.independent(subset([1, 4, 6, 7, 9, 12, 14])))

    def test_adjacent_and_distant_roots_differ(self):
        self.assertEqual(self.g.even_count(0), 12)
        self.assertEqual(self.g.even_count(1), 5)
        self.assertEqual(self.g.even_count(4), 8)

    def test_connected_domination_needs_both_conditions(self):
        d = subset(blocks.DOMINATORS)
        self.assertTrue(self.g.cds(d))
        disconnected = d ^ (1 << 2)
        self.assertEqual(disconnected | self.g.neighbours(disconnected), self.g.all)
        self.assertFalse(self.g.connected(disconnected))
        self.assertFalse(self.g.cds(disconnected))

    def test_proof_audit_rejects_placeholders_and_missing_output(self):
        clean = "\n".join(f"'PairedBranches.{key}' depends on axioms: [propext]"
                          for key in audit.EXPECTED)
        audit.audit(clean)
        for bad in ("", clean.replace("propext", "sorryAx", 1),
                    clean.replace("propext", "user_axiom", 1)):
            with self.assertRaises(ValueError):
                audit.audit(bad)

    def test_nonpositive_copy_count_is_invalid(self):
        with self.assertRaises(ValueError):
            blocks.assemble(0)


if __name__ == "__main__":
    unittest.main()
