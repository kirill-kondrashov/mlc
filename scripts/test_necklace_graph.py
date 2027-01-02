#!/usr/bin/env python3
"""Tests of the layout and of the reduction of the arrows in `necklace_graph.py`."""

import json
import re
import unittest
from pathlib import Path

import necklace_graph as G

PAGE = Path(__file__).resolve().parents[1] / "docs" / "necklace" / "graph.html"


class Graph(unittest.TestCase):
    deps = {"a": ["b", "x"], "b": ["c"], "x": ["c", "d"], "c": ["d"], "d": []}

    def test_heights(self):
        self.assertEqual(G.heights(self.deps), {"d": 0, "c": 1, "b": 2, "x": 2, "a": 3})
        with self.assertRaises(SystemExit):
            G.heights({"a": ["b"], "b": ["a"]})

    def test_main_edges(self):
        # a uses c through x; the arrow a -> c follows from a -> b -> c, and a -> d from a -> b -> c -> d
        self.assertEqual(G.main_edges(self.deps, ["a", "b", "c", "d"]), {"a": ["b"], "b": ["c"], "c": ["d"], "d": []})
        self.assertEqual(G.main_edges(self.deps, ["a", "c"]), {"a": ["c"], "c": []})

    def test_layout(self):
        lv = G.level_up(self.deps, G.heights(self.deps))
        pos = G.layout(self.deps, lv, 10, 20, 1, 5)
        self.assertEqual(len(set(pos.values())), 5)
        for n, ds in self.deps.items():
            for d in ds:
                self.assertLess(pos[n][1], pos[d][1])

    def test_page(self):
        data = json.loads(re.search(r"^const D=(.*);$", PAGE.read_text(), re.M).group(1))
        nodes = data["nodes"]
        self.assertEqual({nodes[m[0]][0] for m in data["main"]}, set(G.MAIN))
        for n in nodes:
            self.assertNotEqual(n[6].split(".")[0], "MLC", n[0])
            if n[1] == 1:
                self.assertIn(n[6].split(".")[0], {"Carleson", "NoWanderingDomains"})
        self.assertIn("MLC.boundedOrbitMLC_iff_links", G.MAIN)


if __name__ == "__main__":
    unittest.main()
