#!/usr/bin/env python3
"""Checks of the trees of Problems 4.3 and 4.4: the five clusters of the search are wired into two
trees without a loose node, the Lean theorems that the nodes cite exist, a node that counts as
proved has no live child that is not closed, the process log matches the ledger, and the payload
can be embedded in the page."""

from __future__ import annotations

import json
import subprocess
from pathlib import Path

import problem_graph as pg
import problems as pb
from programme import LEMMA, lemma_statuses
from progress_report import lean_research_text
from test_typology import declared_names

ROOT = Path(__file__).resolve().parents[1]


def decls() -> dict:
    from generate_dependency_graph_site import parse_decls_from_file

    paths = sorted((ROOT / "Mlc").glob("*.lean")) + sorted((ROOT / "Mlc" / "Research").rglob("*.lean"))
    paths += sorted((ROOT / "Mlc" / "Foundations").rglob("*.lean"))
    return {decl.fq_name: decl for path in paths for decl in parse_decls_from_file(path, ROOT)[0]}


def payload() -> dict:
    return pb.build(ROOT, decls(), lemma_statuses(lean_research_text(ROOT)))


def test_the_clusters_are_complete_and_the_trees_have_no_loose_node() -> None:
    data = payload()
    assert pb.check(data, sorted(decls())) == []
    nodes = data["nodes"]
    raw = pb.load_clusters(ROOT)
    # the five files of the search are unchanged; the extensions add nodes below their leaves
    base = sum(
        len(json.loads((pb.data_dir(ROOT) / f"{name}.json").read_text(encoding="utf-8"))["nodes"])
        for name in pb.CLUSTERS
    )
    assert base == 144
    agent_ids = [node["id"] for cluster in raw.values() for node in cluster["nodes"]]
    assert len(agent_ids) == len(set(agent_ids)) >= base
    assert set(agent_ids) | {entry[0] for entry in pb.SYNTHETIC} == set(nodes)
    roots = [problem["root"] for problem in data["problems"]]
    assert roots == ["P43", "P44"]
    # every node belongs to exactly one of the two problems
    below: list[str] = []
    for root in roots:
        stack = [root]
        while stack:
            current = stack.pop()
            below.append(current)
            stack.extend(data["children"][current])
    assert sorted(below) == sorted(nodes)
    # the contraction of the virtual levels hangs from VT1, the virtual transfer from VT
    assert nodes["TC.3"]["parent"] == "V.2" and nodes["VT"]["parent"] == "V.6"
    foundations = [pb.EXT_CLUSTER] if pb.EXT_CLUSTER in nodes else []
    assert data["children"]["P43"] == ["lem:G", "D.0", "lem:T", "lem:TC"] + foundations


def test_every_lemma_of_the_programme_in_the_trees_is_in_the_catalogue() -> None:
    data = payload()
    for node_id, key in pb.LEMMA_OF.items():
        assert key in LEMMA, key
        assert data["nodes"][node_id]["lemma"]["key"] == key
    # the lemma that left the programme is not a lemma of the trees
    assert "unboundedTeichmuller" not in LEMMA
    assert "unboundedTeichmuller" not in pb.LEMMA_OF.values()
    assert data["nodes"]["TC.2"]["state"] == "retired"
    assert "aPrioriBounds_of_unbounded_cap" in " ".join(pb.PROVED["TC.2.1"])


def test_the_lean_names_of_the_nodes_exist_and_a_proved_node_is_closed() -> None:
    names = declared_names()
    data = payload()
    nodes = data["nodes"]
    proved = {node_id: node["lean"] for node_id, node in nodes.items() if node["lean"]}
    related = {node_id: node["related"] for node_id, node in nodes.items() if node["related"]}
    # a node that Lean proves exactly while a statement below it is still to do is demoted: the
    # theorems then prove an abstraction, and they are listed as related
    demoted = {node_id for node_id, node in nodes.items() if node["demoted"]}
    assert demoted and set(pb.PROVED) <= set(proved) | demoted
    assert set(pb.RELATED) <= set(related) and demoted <= set(related)
    for node_id in demoted:
        assert nodes[node_id]["state"] in ("todo", "open", "unclear", "pub"), node_id
    cited = [name for table in (proved, related) for found in table.values() for name in found]
    cited += [n[key] for n in nodes.values() for key in ("edge", "lean_stmt") if n.get(key)]
    assert len(cited) > 60
    for name in cited:
        assert pb.resolve(name, names), name
    # a name of the table is a link into the sources
    for name in cited:
        assert name in data["lean"] and data["lean"][name]["file"].endswith(".lean")
    for node_id in proved:
        node = nodes[node_id]
        assert node["state"] in ("lean", "false", "moot"), node_id  # a moot route may be proved too
        if node["kind"] == "or":
            continue  # an open route does not undo a closed one
        for kid in data["children"][node_id]:
            # a node that Lean proves exactly has no live child that is still to do
            if nodes[kid]["state"] in ("moot", "retired") or nodes[kid]["context"]:
                continue
            assert nodes[kid]["state"] not in ("open", "todo", "unclear"), (node_id, kid)
    # a node that an edge theorem proves from its children is closed when they are
    derived = [node_id for node_id, node in nodes.items() if node["derived"]]
    assert derived and not set(derived) & set(proved)
    for node_id in derived:
        node = nodes[node_id]
        assert node["agent"] == "provable" and node["edge"] and not node["partial"], node_id
        assert node["state"] in ("lean", "pub"), node_id
        kids = [k for k in data["children"][node_id] if nodes[k]["state"] not in ("moot", "retired")]
        shut = [nodes[k]["state"] in ("lean", "pub") for k in kids if not nodes[k]["context"]]
        assert (any(shut) if node["kind"] == "or" else all(shut)), node_id
    # the state follows the agent's status unless the formalization says more
    for node_id, node in nodes.items():
        if node_id in proved or node["synthetic"] or node_id in pb.RETIRED or node["derived"]:
            continue
        if node["state"] == "moot":
            continue
        assert node["state"] == {
            "open": "open", "provable": "todo", "published": "pub", "unclear": "unclear",
            "false": "false",
        }[node["agent"]], node_id
    # the moot routes are the routes to the lemma that left
    assert all(nodes[node_id]["state"] == "moot" for node_id in ("TC.2.2", "TC.2.2.1", "TC.2.3"))


def test_the_shares_count_the_live_leaves() -> None:
    data = payload()
    nodes, children = data["nodes"], data["children"]
    for node_id, node in nodes.items():
        if children[node_id]:
            live_kids = [kid for kid in children[node_id] if not nodes[kid]["context"]]
            assert node["live"] == sum(nodes[kid]["live"] for kid in live_kids)
            assert node["lean_n"] == sum(nodes[kid]["lean_n"] for kid in live_kids)
        else:
            assert node["live"] == (1 if node["state"] in ("lean", "pub", "open", "todo", "unclear") else 0)
        assert node["lean_n"] + node["pub_n"] <= node["live"]
    # Problems 4.3 and 4.4 are not closed: a node of each remains open
    for problem in data["problems"]:
        root = nodes[problem["root"]]
        assert root["state"] == "open" and root["live"] > root["lean_n"] + root["pub_n"]
    # the published contraction and the foundations are context of Problem 4.3, not its conjuncts
    foundations = [pb.EXT_CLUSTER] if pb.EXT_CLUSTER in nodes else []
    assert [kid for kid in data["children"]["P43"] if nodes[kid]["context"]] == ["lem:TC"] + foundations
    assert not any(node["context"] for node_id, node in nodes.items()
                   if node_id not in ("lem:TC", *foundations))


def test_the_process_log_matches_the_ledger() -> None:
    data = payload()
    rows = pb.ledger_rows(ROOT)
    numbers = [event["n"] for event in data["events"]]
    assert numbers == sorted(numbers) and len(set(numbers)) == len(numbers)
    for event in data["events"]:
        assert event["subject"] == rows[event["n"]].subject
        assert event["kind"] in {
            "setup", "decompose", "literature", "lean", "reduce", "refute", "correct", "audit",
            "context", "redundant",
        }
    # the removal of the lemma bears on the lemma that left; the extension of the trees follows it
    removal = [event for event in data["events"] if event["kind"] == "redundant"]
    assert len(removal) == 1 and "TC.2" in removal[0]["nodes"]
    decompose = [event for event in data["events"] if event["kind"] == "decompose"]
    assert decompose[-1]["n"] > removal[0]["n"]


def test_the_fields_of_the_analogies_are_grouped() -> None:
    assert pb.field_group("Kleinian groups") == "groups"
    assert pb.field_group("geometric group theory / Teichmueller theory") == "groups"
    assert pb.field_group("combinatorics (entropy)") == "comb"
    assert pb.field_group("algebraic topology (cell-like maps, Moore decompositions)") == "topology"
    assert pb.field_group("Teichmueller theory") == "teich"
    assert pb.field_group("potential theory") == "potential"
    assert pb.field_group("parabolic implosion") == "dynamics"
    assert pb.field_group("logic") == "other"
    data = payload()
    groups = [b["group"] for node in data["nodes"].values() for b in node["bfs"]]
    keys = {g["key"] for g in data["groups"]}
    assert set(groups) <= keys
    # the three areas that the search was asked for are all represented, with many analogies
    for key in ("groups", "comb", "topology"):
        assert groups.count(key) >= 20, key
    assert groups.count("other") < 0.12 * len(groups)
    verdicts = {b["verdict"] for node in data["nodes"].values() for b in node["bfs"]}
    assert verdicts == {"transfers-as-theorem", "template-only", "caution", "irrelevant"}


def test_the_sources_say_whether_they_were_read_and_hold_no_local_path() -> None:
    raw = pb.load_clusters(ROOT)
    text = json.dumps(raw, ensure_ascii=False)
    for bad in ("/home/kir", "file://", "files/bfs", "this session", "scratch Lean"):
        assert bad not in text, bad
    data = payload()
    # a link into the repository names a file that the repository tracks (a file that only this
    # machine has, such as a package under .lake, would be missing in the checkout of the CI)
    listing = subprocess.run(
        ["git", "ls-files"], cwd=ROOT, capture_output=True, text=True, check=False
    ).stdout.splitlines()
    tracked = set(listing)
    flags = [s["read"] for node in data["nodes"].values() for s in node["sources"]]
    assert any(flags) and not all(flags)  # some sources were read and some only named
    for node in data["nodes"].values():
        for source in node["sources"]:
            assert not (source["repo"] and source["url"])
            if source["repo"]:
                assert not source["repo"].startswith("."), source["repo"]
                assert (ROOT / source["repo"]).exists(), source["repo"]
                if tracked:
                    assert source["repo"] in tracked, source["repo"]


def test_the_report_appendix_is_balanced_and_escapes_the_text() -> None:
    tex = pb.problems_tex(payload())
    # the two problems, the findings, the register, and the closures once there are any
    data = payload()
    closures = any(e["status"] != "open" for e in data["register"]["entries"])
    library = bool(data["library"])
    assert tex.count(r"\begin{xltabular}") == tex.count(r"\end{xltabular}") == 3 + closures + library
    assert tex.count(r"\subsection*") == 4 + closures + library
    assert r"\begin{itemize}" in tex and tex.count(r"\begin{itemize}") == tex.count(r"\end{itemize}")
    assert pb.tex_text("W_{k+1} <= B & C") == r"W\_\{k+1\} $\leq$ B \& C"
    assert pb.tex_text("Teichmüller Δ′ ⇒") == r"""Teichm\"uller $\Delta$$'$ $\Rightarrow$"""
    # the symbols that the font of the report may lack are set in math
    for char in "Δ≤⇒′⪰𝒲⊃⊕⊂ℂ𝔻":
        assert char not in tex
    # both problems, and the lemma that left, are in the tables
    assert "Problem 4.3" in tex and "Problem 4.4" in tex and "retired" in tex


def test_the_register_covers_the_frontier_of_the_trees() -> None:
    data = payload()
    register = data["register"]
    entries = register["entries"]
    assert len(entries) > 50 and len(register["groups"]) >= 5
    nodes, children = data["nodes"], data["children"]
    frontier = [
        node_id for node_id, node in nodes.items()
        if not children[node_id] and node["state"] in ("open", "todo", "unclear")
    ]
    # the register is a snapshot of the frontier: a leaf that a later split or closure moved is
    # allowed, and a handful of new leaves is allowed before the register is refreshed
    assert len(data["register_gap"]) <= 0.03 * len(frontier), data["register_gap"][:10]
    covered = [leaf for entry in entries for leaf in entry["leaves"]]
    assert len(covered) == len(set(covered)) and set(covered) <= set(nodes)
    # an entry that is irreducible has no split, and every entry names what would close it
    for entry in entries:
        assert entry["needs"] and entry["statement"] and entry["nearest"], entry["key"]
        assert not (entry["irreducible"] and entry.get("split")), entry["key"]
        # the problem of an entry follows its leaves
        starts = {leaf.split(".")[0] for leaf in entry["leaves"]}
        p43 = {"G", "D", "T", "TC", "FD"}
        p44 = {"V", "VT"}
        assert entry["problem"] in ("p43", "p44", "both"), entry["key"]
        if entry["problem"] == "p43":
            assert starts <= p43 | {"TC"}, entry["key"]
        if entry["problem"] == "p44":
            assert starts <= p44 | {"TC"}, entry["key"]
    # the entries that Lean could not shorten are the open core: none is claimed closed
    assert sum(entry["irreducible"] for entry in entries) > 20


def test_the_payload_can_be_embedded_in_the_page() -> None:
    data = payload()
    text = pg.problem_data_json(data)
    assert "</" not in text
    assert json.loads(text.replace("<\\/", "</")) == json.loads(json.dumps(data, ensure_ascii=False))
    assert pg.problem_data_json({"x": "</script>"}) == '{"x":"<\\/script>"}'
    assert 'id="problemPanel"' in pg.problem_panel_html()
    # the script reads the data of the page and shows the views that the hash names
    assert "problem-data" in pg.PROBLEM_SCRIPT and "mlcProblems" in pg.PROBLEM_SCRIPT
    assert "`" in pg.PROBLEM_SCRIPT and '"""' not in pg.PROBLEM_SCRIPT


if __name__ == "__main__":
    for name, function in sorted(globals().items()):
        if name.startswith("test_"):
            function()
            print(f"ok {name}")
