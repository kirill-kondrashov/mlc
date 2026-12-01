"""The decomposition of Problems 4.3 and 4.4 into trees of statements.

`docs/problems/*.json` hold five trees, one for each cluster of the programme (G, D, T, TC and
V), that a breadth-first search produced: the literature that adjoins the definitions, and the
analogies in other areas of mathematics (groups, combinatorics, algebraic topology and others),
at every node down to the leaves. A node has a statement, how its children combine (`kind`:
`and`, `or`, `leaf`), a status that the search assigned (`open`, `provable`, `published`,
`unclear`, `false`), the sources (`verified`: the abstract or the statement was read, otherwise
the source is only named), the analogies with their verdicts, and the pitfalls.

This module wires the trees into the two problems, adds what the formalization knows (the Lean
theorems that prove a node, those that only bear on it, and the status of a lemma in the
programme), reads the process log from the ledger, and checks the result. The payload goes into
the page of the proof spine (`problem_graph.py`).

The searches are the work of research agents; their claims are labelled as read or named, and a
node counts as proved only when a Lean theorem listed in `PROVED` exists.
"""

from __future__ import annotations

import json
from dataclasses import dataclass
from pathlib import Path

from programme import LEMMA, LEMMAS

CLUSTERS = ("TC", "G", "D", "T", "V")
# The order in which the clusters enter the trees: the nodes that move to another problem come
# after the nodes of the cluster that they join.
BUILD_ORDER = ("G", "D", "V", "T", "TC")
DATA = ("docs", "problems")

PROBLEMS = (
    (
        "p43",
        "P43",
        "Problem 4.3",
        "Establish pseudo-Siegel a priori bounds in the remaining unbounded satellite "
        "quadratic-like cases (Dudko, arXiv:2512.24171, §4.4).",
    ),
    (
        "p44",
        "P44",
        "Problem 4.4",
        "Interpolation Problem: develop a Virtual Molecule version of the Near-Degenerate "
        "Regime (Dudko, arXiv:2512.24171, §4.5).",
    ),
)

# The nodes that the trees do not contain: the two problems and the lemmas of the programme that
# the clusters hang from. (id, parent, title, statement, kind)
SYNTHETIC = (
    (
        "P43",
        None,
        "Problem 4.3 · pseudo-Siegel a priori bounds",
        PROBLEMS[0][3] + " In the programme: the cap G on the jumps and the linear dichotomy D "
        "for the pseudo-Siegel degeneration, and the phase–parameter transfer T. Nothing "
        "here says that the problem is solved.",
        "and",
    ),
    (
        "P44",
        None,
        "Problem 4.4 · virtual Molecule",
        PROBLEMS[1][3] + " In the programme: the exponential bound VT1 for the virtual levels "
        "of bounded type, the dichotomies VD1 and VD2, the cap VG2 and the virtual transfer "
        "VT. Nothing here says that the problem is solved.",
        "and",
    ),
    (
        "lem:G",
        "P43",
        "Lemma G · cap on the jumps",
        "At a parameter of unbounded satellite type, a jump of the pseudo-Siegel "
        "degeneration by a fixed factor C₀ at a level of large relative period lands below a "
        "fixed ceiling B₀.",
        "or",
    ),
    (
        "lem:T",
        "P43",
        "Lemma T · phase–parameter transfer",
        "A bound on the degeneration of the levels of the tower of c gives a connected "
        "parameter nest whose pieces shrink to c.",
        "or",
    ),
    (
        "lem:TC",
        "P43",
        "Lemma TC · the Teichmüller contraction, and TC′ (retired)",
        "The published contraction bounds the degeneration of a tower of bounded type "
        "exponentially in the level. Its pseudo-Siegel version TC′ was a lemma of Problem 4.3 "
        "until update 52, when a record argument made it redundant.",
        "or",
    ),
)

# The parent of the root of each cluster in the trees, and the nodes that move to another
# problem: the contraction of the virtual levels hangs from VT1, the virtual transfer from VT.
CLUSTER_PARENT = {"G": "lem:G", "T": "lem:T", "TC": "lem:TC", "D": "P43", "V": "P44"}
REPARENT = {"TC.3": "V.2", "VT": "V.6"}

# The lemma of the programme that a node states.
LEMMA_OF = {
    "lem:G": "unboundedJumpCap",
    "D.0": "unboundedDichotomy",
    "lem:T": "transfer",
    "lem:TC": "teichmuller",
    "V.2": "virtualTeichmuller",
    "V.3": "virtualDichotomy",
    "V.4": "virtualJumpCap",
    "V.5": "virtualLinearDichotomy",
    "V.6": "virtualTransfer",
}

# Nodes that a Lean theorem proves: the node and the names of the theorems (a name matches the
# end of a fully qualified name). The names are checked to exist.
PROVED: dict[str, tuple[str, ...]] = {
    "TC.1.1.2": ("WidthTower.aPrioriBounds_of_expGrowth",),
    "TC.2.1": (
        "WidthTower.aPrioriBounds_of_unbounded_cap",
        "WidthTower.exists_large_rel_ge",
        "Geometry.hasBound_of_unbounded",
    ),
    "TC.3.1": ("WidthTower.aPrioriBounds_of_unbounded_cap", "Geometry.virtual_hasBound"),
    "TC.3.2.3": ("WidthTower.aPrioriBounds_of_expGrowth", "Geometry.virtual_hasBound"),
    "TC.4.1": ("ContractionModel.schwarz_pick",),
    "TC.4.4": ("ContractionModel.dist_iterate_le_sum", "ContractionModel.width_iterate_le"),
    "G.1": (
        "WidthTower.aPrioriBounds_of_jumpCap",
        "WidthTower.aPrioriBounds_iff_jumpCap",
        "WidthTower.aPrioriBounds_of_tails",
        "WidthTower.aPrioriBounds_of_unbounded_cap",
        "WidthTower.uniformities_necessary",
        "WidthTower.lemmas_shift_iff",
    ),
    "G.1.1": ("WidthTower.exists_jumpCap_iff",),
    "G.1.2": (
        "WidthTower.aPrioriBounds_iff_jumpCap",
        "WidthTower.uniformities_necessary",
        "WidthTower.factTower_not_jumpCap",
    ),
    "G.1.3": (
        "WidthTower.factTower_teichmuller",
        "WidthTower.factTower_linearDichotomy",
        "WidthTower.factTower_not_bounded",
    ),
    "G.3.1.4.1": ("extWidth_ge_of_series", "extLength_series"),
    "D.1.1": ("WidthTower.APrioriBounds.linearDichotomy", "WidthTower.aPrioriBounds_iff_jumpCap"),
    "D.1.2": ("WidthTower.linearDichotomy_iff_uniformThreshold",),
    "D.1.3": (
        "WidthTower.UniformThreshold.superOptimistic",
        "WidthTower.aPrioriBounds_of_superOptimistic",
    ),
    "D.2.1": ("extWidth_parallel_finset", "extWidth_mono"),
    "D.2.3.A4": ("harmonic_sums_sq_le",),
    "D.3.1": ("extWidth_ge_of_series",),
    "T.2.2.4": (
        "ConnectedNest.DivergentModuli.shrinking",
        "ConnectedNest.closure_piece_subset_closedBall_of_sum",
        "ConnectedNest.exists_divergentSubnest",
    ),
    "V.2.2": (
        "WidthTower.aPrioriBounds_of_expGrowth",
        "bounded_of_exists_double_window",
        "Geometry.virtual_hasBound",
    ),
    "V.4.1": ("LevelTower.largePeriodJumpCap_of_collars", "LevelGeometry.virtualJumpCap"),
    "V.5.1": ("LevelTower.linearDichotomy_of_stacked", "LevelGeometry.virtualLinearDichotomy"),
    "V.6.1": ("Geometry.virtualTransfer_iff_virtualNest", "LevelGeometry.virtualNest"),
    "V.6.2.1": (
        "not_forall_virtualJuliaNest_separation",
        "not_forall_virtualJuliaNest_separation_neg_two",
    ),
}

# Lean theorems that bear on a node without proving it.
RELATED: dict[str, tuple[str, ...]] = {
    "TC.1.1": ("WidthTower.aPrioriBounds_of_expGrowth",),
    "TC.1.2": ("WidthTower.expGrowth_of_teichmuller", "WidthTower.jumpCap_of_teichmuller"),
    "TC.4": ("ContractionModel.schwarz_pick", "ContractionModel.width_iterate_le"),
    "G.3.1.4": ("extWidth_ge_of_series", "LevelTower.jumpCap_of_collars"),
    "G.3.1.5": ("LevelTower.jumpCap_of_collars", "IsCollar.ofReal_le_extWidth"),
    "G.3.2.1": ("bounded_of_exists_double_window",),
    "D.1": (
        "WidthTower.linearDichotomy_iff_uniformThreshold",
        "LevelTower.linearDichotomy_of_stacked",
    ),
    "D.1.4": (
        "WidthTower.linearDichotomy_iff_stacked",
        "LevelTower.linearDichotomy_of_stacked",
        "sum_extWidth_loopFamily_le",
    ),
    "D.2": ("extWidth_parallel_finset",),
    "D.2.3.A": ("harmonic_sums_sq_le",),
    "D.3": ("extWidth_ge_of_series",),
    "T.1": (
        "Geometry.transfer_iff_phaseParameter",
        "ConnectedNest.exists_divergentSubnest",
        "ConnectedNest.relativePiece_cofinal",
    ),
    "T.2.2": ("Geometry.transfer_of_comparison",),
    "T.2.2.2": ("Geometry.transfer_of_comparison", "extWidth_loopFamily_round"),
    "VT.1": ("Geometry.virtualTransfer_iff_virtualNest",),
    "VT.3.2": ("VirtualPhaseParameter.parameterSeparationEstimate",),
    "V.6.2": ("Geometry.virtualTransfer_of_hullRoute", "Geometry.virtualControl"),
    "V.6.2.2": ("tendsto_diam_zero_iff_volume_kernel_zero",),
    "V.6.3": ("LevelGeometry.virtualTransfer",),
}

# The nodes that are context of a problem, which does not require them: the published contraction
# of the bounded type, which Problem 4.3 does not need. They do not count in the tally of the
# problem.
CONTEXT = ("lem:TC",)
# The nodes that are moot since Lemma TC′ left the programme: the routes to prove it.
MOOT = ("TC.2.2", "TC.2.3")
# The nodes that left the programme, with the reason.
RETIRED = {
    "TC.2": "Lemma TC′ left ProgrammeInput in update 52: a cap on the jumps at the large "
    "periods, the linear dichotomy and unbounded relative periods give a priori bounds with "
    "no contraction (WidthTower.aPrioriBounds_of_unbounded_cap).",
}

# The process log: a fragment of the subject of the update in the ledger, the nodes that the
# update bears on, the kind of the step, and a short description.
EVENTS = (
    ("Reduce MLC root to Dudko problems", ("P43", "P44"), "setup",
     "MLC is reduced to the two open problems"),
    ("Formalize virtual-Molecule programme", ("P44",), "setup",
     "the virtual-Molecule programme is formalized"),
    ("Decompose Problems 4.3 and 4.4 into thirteen lemmas",
     ("P43", "P44", "lem:G", "D.0", "lem:T", "lem:TC", "V.2", "V.3", "V.4", "V.5", "V.6"),
     "decompose", "thirteen lemmas; the degeneration recursion is proved"),
    ("Refine Lemma D to a linear dichotomy", ("D.0", "lem:G"), "reduce",
     "D becomes a linear dichotomy; both uniformities are necessary"),
    ("Refine Problem 4.3 after a literature pass", ("lem:G", "D.0", "lem:TC"), "literature",
     "literature pass; the extremal-length laws"),
    ("Prove the tail invariance", ("lem:G", "D.0", "lem:TC"), "lean",
     "the statements pass to the tail of a tower"),
    ("Prove that nested annuli of divergent moduli shrink", ("lem:T", "V.6"), "lean",
     "divergent moduli force shrinking"),
    ("Prove that the moduli form of Lemma T is equivalent", ("lem:T",), "lean",
     "Lemma T is equivalent to its moduli form"),
    ("Prove the pullback law for the iterates", ("lem:TC",), "lean",
     "pullback law with area multiplicity 2^p"),
    ("Prove that the virtual separation estimate is the shrinking", ("V.6",), "lean",
     "the virtual separation estimate is the shrinking of the hulls"),
    ("Prove the quasi-invariance of the extremal width", ("lem:T", "lem:G"), "lean",
     "quasi-invariance under C¹ embeddings of bounded dilatation"),
    ("Prove the collar estimate", ("lem:G",), "lean", "an annulus with a quasi-round collar"),
    ("Derive Lemma G from collars", ("lem:G", "lem:T"), "reduce",
     "G from collars at the jumps; T from the comparison of moduli"),
    ("Close the chain from collars to local connectivity", ("lem:G", "D.0", "lem:T"), "reduce",
     "collars to local connectivity, with a logarithmic depth bound"),
    ("Derive Lemma D from stacked annuli", ("D.0",), "reduce", "D from stacked annuli"),
    ("State Lemmas G, D and T as geometric statements",
     ("lem:G", "D.0", "lem:T", "V.3", "V.4", "V.5", "V.6"), "reduce",
     "G, D and T as statements about the level sets"),
    ("Correct the stacked annuli and the geometric form", ("D.0",), "correct",
     "stacked annuli corrected; equivalent to D in the round model"),
    ("Make the virtual transfer a parameter-nest statement", ("V.6", "V.3", "V.5"), "reduce",
     "VT as a parameter-nest statement"),
    ("Correct the survey's route through the virtual Julia sets", ("V.6",), "refute",
     "the statement for every virtual Julia nest is false"),
    ("Show that MLC is equivalent to the existence of a dictionary", ("P43", "P44"), "audit",
     "MLC is equivalent to a dictionary that satisfies the programme"),
    ("Check the hypotheses of the refutation at c", ("V.6",), "refute",
     "the refutation holds at c = −2"),
    ("Analyse the draft necklace statement", ("P43", "P44"), "context",
     "nests of little copies and the area argument"),
    ("Remove Lemma TC′ from the programme", ("lem:TC", "TC.2", "V.2", "D.0", "lem:G"),
     "redundant", "TC′ is redundant; TC and VT1 are restated; D is an abstract uniform threshold"),
)

# The fields of the analogies, grouped. A field belongs to the first group with a keyword that
# its name contains.
FIELD_GROUPS = (
    ("groups", "group theory", ("group", "kleinian", "monodromy", "mapping class", "hierarchical")),
    ("comb", "combinatorics", ("combinatorics", "perron", "entropy", "ramsey", "pigeonhole",
                               "substitution", "continued fractions", "order theory")),
    ("topology", "algebraic topology", ("algebraic topology", "cell-like", "cech", "shape",
                                        "fixed-point", "euler", "point-set", "continuum")),
    ("teich", "Teichmüller theory", ("teich", "riemann surfaces", "extremal length",
                                    "holomorphic motions")),
    ("potential", "potential theory and analysis", ("potential", "complex analysis", "electrical",
                                                   "prime ends", "conformal geometry")),
    ("dynamics", "other dynamics", ("dynamics", "parabolic", "renormalization", "rational maps",
                                    "real quadratic", "parameter-plane", "cubic")),
)


def field_group(field: str) -> str:
    low = field.lower()
    for key, _, words in FIELD_GROUPS:
        if any(word in low for word in words):
            return key
    return "other"


def data_dir(root: Path) -> Path:
    return root.joinpath(*DATA)


def load_clusters(root: Path) -> dict[str, dict]:
    return {
        name: json.loads((data_dir(root) / f"{name}.json").read_text(encoding="utf-8"))
        for name in CLUSTERS
    }


def resolve(name: str, names) -> list[str]:
    """The fully qualified names that end with `name`."""
    return [full for full in names if full == name or full.endswith("." + name)]


@dataclass
class Row:
    number: int
    date: str
    subject: str


def ledger_rows(root: Path) -> list[Row]:
    ledger = json.loads(root.joinpath("docs", "progress", "ledger.json").read_text("utf-8"))
    return [Row(i, item["timestamp"][:10], item["subject"]) for i, item in enumerate(ledger)]


def clean_source(source: dict) -> dict:
    url = source.get("url", "")
    return {
        "ref": source["ref"],
        "what": source["what"],
        "read": bool(source["verified"]),
        "repo": url[len("repo:"):] if url.startswith("repo:") else "",
        "url": "" if url.startswith("repo:") else url,
    }


def build(root: Path, fq_index, statuses: dict[str, str]) -> dict:
    """The payload of the problem views: the nodes of the trees, the order of their children,
    the Lean declarations that they cite, the programme lemmas, and the process log."""
    clusters = load_clusters(root)
    names = sorted(fq_index)
    nodes: dict[str, dict] = {}
    children: dict[str, list[str]] = {}

    def add(node: dict, parent: str | None) -> None:
        node["parent"] = parent
        nodes[node["id"]] = node
        children.setdefault(node["id"], [])
        if parent is not None:
            children.setdefault(parent, []).append(node["id"])

    for node_id, parent, title, statement, kind in SYNTHETIC:
        add(
            {
                "id": node_id, "title": title, "statement": statement, "kind": kind,
                "agent": "open", "formal": "literature-only", "difficulty": 5, "sources": [],
                "bfs": [], "pitfalls": "", "synthetic": True,
            },
            parent,
        )
    for name in BUILD_ORDER:
        for raw in clusters[name]["nodes"]:
            parent = REPARENT.get(raw["id"], CLUSTER_PARENT.get(raw["parent"], raw["parent"]))
            add(
                {
                    "id": raw["id"], "title": raw["title"], "statement": raw["statement"],
                    "kind": raw["kind"], "agent": raw["status"], "formal": raw["formal"],
                    "difficulty": raw["difficulty"],
                    "sources": [clean_source(s) for s in raw["sources"]],
                    "bfs": [
                        {
                            "field": b["field"], "group": field_group(b["field"]),
                            "analogy": b["analogy"], "verdict": b["verdict"],
                            "source": b.get("source", ""),
                        }
                        for b in raw["bfs"]
                    ],
                    "pitfalls": raw["pitfalls"], "synthetic": False,
                },
                parent,
            )

    # the order of the lemmas below the root of Problem 4.3: the cap, the dichotomy, the
    # transfer, and the contraction
    children["P43"] = ["lem:G", "D.0", "lem:T", "lem:TC"]

    # the Lean declarations that the nodes cite
    cited: dict[str, list[str]] = {}
    for table in (PROVED, RELATED):
        for found in table.values():
            for name in found:
                full = resolve(name, names)
                if full:
                    cited[name] = full
    lean = {}
    for name, full in cited.items():
        decl = fq_index[full[0]]
        lean[name] = {"full": full[0], "file": decl.file, "line": decl.line}

    # the state of a node: Lean proves it, the literature does, it is open, unclear, to do
    moot: set[str] = set()
    stack = list(MOOT)
    while stack:
        current = stack.pop()
        moot.add(current)
        stack.extend(children.get(current, ()))
    for node_id, node in nodes.items():
        if node_id in RETIRED:
            state = "retired"
        elif node_id in moot:
            state = "moot"
        elif node_id in PROVED and node["agent"] == "false":
            state = "false"
        elif node_id in PROVED:
            state = "lean"
        elif node["synthetic"]:
            state = "pub" if node_id == "lem:TC" else "open"
        else:
            state = {
                "open": "open", "provable": "todo", "published": "pub",
                "unclear": "unclear", "false": "false",
            }[node["agent"]]
        node["state"] = state
        node["context"] = node_id in CONTEXT
        node["lean"] = list(PROVED.get(node_id, ()))
        node["related"] = list(RELATED.get(node_id, ()))
        if node_id in RETIRED:
            node["retired"] = RETIRED[node_id]
        key = LEMMA_OF.get(node_id)
        if key:
            lemma = LEMMA[key]
            node["lemma"] = {
                "key": key, "status": statuses.get(key, "open"), "title": lemma.title,
                "sub": lemma.sub, "lean": lemma.lean, "reduction": lemma.reduction,
            }
            for name in (lemma.lean, lemma.reduction):
                if name:
                    lean[name] = {
                        "full": name, "file": fq_index[name].file, "line": fq_index[name].line,
                    }

    # the live leaves of a subtree: proved in Lean, published, and the others
    def tally(node_id: str) -> tuple[int, int, int]:
        kids = children[node_id]
        if not kids:
            state = nodes[node_id]["state"]
            if state == "lean":
                return 1, 0, 1
            if state == "pub":
                return 0, 1, 1
            if state in ("open", "todo", "unclear"):
                return 0, 0, 1
            return 0, 0, 0
        lean_n = pub_n = live = 0
        for kid in kids:
            if nodes[kid]["context"]:
                continue
            a, b, c = tally(kid)
            lean_n += a
            pub_n += b
            live += c
        return lean_n, pub_n, live

    for node_id, node in nodes.items():
        node["lean_n"], node["pub_n"], node["live"] = tally(node_id)

    rows = ledger_rows(root)
    events = []
    for fragment, targets, kind, short in EVENTS:
        found = [row for row in rows if fragment in row.subject]
        if len(found) != 1:
            raise RuntimeError(f"the process log entry {fragment!r} matches {len(found)} updates")
        row = found[0]
        events.append(
            {"n": row.number, "date": row.date, "kind": kind, "short": short,
             "subject": row.subject, "nodes": list(targets)}
        )

    return {
        "problems": [
            {"key": key, "root": root_id, "title": title, "statement": statement}
            for key, root_id, title, statement in PROBLEMS
        ],
        "nodes": nodes,
        "children": children,
        "lean": lean,
        "events": events,
        "groups": [{"key": key, "title": title} for key, title, _ in FIELD_GROUPS]
        + [{"key": "other", "title": "other"}],
        "lemmas": [
            {"key": lemma.key, "title": lemma.title, "status": statuses.get(lemma.key, "open")}
            for lemma in LEMMAS
        ],
    }


def check(payload: dict, names) -> list[str]:
    """The problems of the payload: a node without a parent in the tree, a cycle, a node that no
    problem reaches, a cited Lean name that does not exist, an unknown node in the process log."""
    issues: list[str] = []
    nodes, children = payload["nodes"], payload["children"]
    reached: set[str] = set()
    for problem in payload["problems"]:
        stack = [problem["root"]]
        while stack:
            current = stack.pop()
            if current in reached:
                issues.append(f"{current} is reached twice")
                continue
            reached.add(current)
            stack.extend(children.get(current, ()))
    for node_id, node in nodes.items():
        if node_id not in reached:
            issues.append(f"{node_id} is not reached from a problem")
        if node["parent"] is not None and node["parent"] not in nodes:
            issues.append(f"{node_id} has the unknown parent {node['parent']}")
    for table in (PROVED, RELATED):
        for node_id, found in table.items():
            if node_id not in nodes:
                issues.append(f"{node_id} is not a node")
            for name in found:
                if not resolve(name, names):
                    issues.append(f"{node_id} cites the missing declaration {name}")
    for event in payload["events"]:
        for node_id in event["nodes"]:
            if node_id not in nodes:
                issues.append(f"the process log cites the unknown node {node_id}")
    return issues


# The status of a node, as the report names it.
STATE_TEX = {
    "lean": "proved in Lean", "pub": "published", "todo": "provable", "unclear": "unclear",
    "open": "open", "false": "false", "moot": "moot", "retired": "retired",
}
TEX_EXTRA = {
    "Δ": r"$\Delta$", "′": r"$'$", "∖": r"$\setminus$", "ψ": r"$\psi$", "•": r"$\bullet$",
    "¹": r"$^1$", "·": r"$\cdot$", "ü": r'\"u', "é": r"\'e", "⇒": r"$\Rightarrow$",
    "⇔": r"$\Leftrightarrow$", "\u0304": "",
}


def tex_text(value: object) -> str:
    """Plain text of a node as TeX: the special characters are escaped and the symbols are set
    in math (the font of the report has no glyph for some of them)."""
    from progress_report import TEX_SPECIAL

    text = (
        str(value).replace("<=>", "⇔").replace("=>", "⇒").replace("<=", "≤").replace(">=", "≥")
        .replace("->", "→")
    )
    return "".join(TEX_EXTRA.get(char, TEX_SPECIAL.get(char, char)) for char in text)


def problems_tex(payload: dict) -> str:
    """The appendix of the report: for each problem the statements down to the second level, with
    their status and the number of Lean theorems, the analogies by area of mathematics, and the
    process log. The environment of the tables is in `docs/mlc_progress.tex`."""
    nodes, children = payload["nodes"], payload["children"]
    groups = {group["key"]: group["title"] for group in payload["groups"]}
    out: list[str] = []
    for problem in payload["problems"]:
        root = nodes[problem["root"]]
        below: list[str] = []
        stack = [problem["root"]]
        while stack:
            current = stack.pop()
            below.append(current)
            stack.extend(children[current])
        by_state: dict[str, int] = {}
        for node_id in below:
            by_state[nodes[node_id]["state"]] = by_state.get(nodes[node_id]["state"], 0) + 1
        analogies: dict[str, list[int]] = {}
        for node_id in below:
            for item in nodes[node_id]["bfs"]:
                found = analogies.setdefault(item["group"], [0, 0])
                found[0] += 1
                found[1] += item["verdict"] == "transfers-as-theorem"
        open_leaves = root["live"] - root["lean_n"] - root["pub_n"]
        out.append(rf"\subsection*{{{tex_text(problem['title'])}}}")
        out.append(
            tex_text(problem["statement"]) + f" The tree has {len(below) - 1} statements below the "
            f"problem and {root['live']} live leaves: {root['lean_n']} are proved in Lean, "
            f"{root['pub_n']} are published (literature, not formalized) and {open_leaves} are "
            "not yet. Closing a leaf leaves its lemma open, and the problem stays open."
        )
        out.append("")
        out.append(
            "By status: "
            + ", ".join(
                f"{by_state[state]} {STATE_TEX[state]}"
                for state in STATE_TEX
                if state in by_state
            )
            + ". Analogies from other areas, with the number that transfer as theorems: "
            + ", ".join(
                f"{tex_text(groups[key])} {found[0]} ({found[1]})"
                for key, found in sorted(analogies.items(), key=lambda item: -item[1][0])
            )
            + "."
        )
        out.append("")
        out.append(r"\begingroup\footnotesize")
        out.append(r"\begin{xltabular}{\linewidth}{@{}p{0.09\linewidth}p{0.13\linewidth}Xr@{}}")
        header = r"Node & Status & Statement & Lean \\"
        out += [r"\toprule", header, r"\midrule", r"\endfirsthead", r"\toprule", header,
                r"\midrule", r"\endhead", r"\bottomrule", r"\endfoot"]
        for lemma_id in children[problem["root"]]:
            for depth, node_id in [(0, lemma_id)] + [(1, kid) for kid in children[lemma_id]]:
                node = nodes[node_id]
                label = tex_text(node["id"]) if not node_id.startswith("lem:") else tex_text(
                    node["id"][4:]
                )
                title = tex_text(node["title"])
                if depth == 0:
                    title = r"\textbf{" + title + "}"
                    if node.get("lemma"):
                        title += r" \textit{(" + tex_text(node["lemma"]["status"]) + ")}"
                else:
                    title = r"\hspace{1em}" + title
                count = len(node["lean"])
                out.append(
                    rf"\texttt{{{label}}} & {STATE_TEX[node['state']]} & {title} & "
                    + (str(count) if count else "") + r" \\"
                )
        out += [r"\end{xltabular}", r"\endgroup", ""]
        events = [event for event in payload["events"] if any(
            node_id in below for node_id in event["nodes"]
        )]
        out.append(rf"\paragraph{{The process.}} The updates of the ledger that bear on "
                   rf"{tex_text(problem['title'])} (the number is the row of the Progress table): ")
        out.append(
            "; ".join(
                f"\\#{event['n']}~{tex_text(event['short'])} ({event['date']})" for event in events
            )
            + "."
        )
        out.append("")
    return "\n".join(out)
