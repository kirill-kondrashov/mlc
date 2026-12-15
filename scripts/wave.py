"""The Lean modules of the decomposition wave, and how the graph of the proof reaches them.

The trees of Problems 4.3 and 4.4 (`docs/problems`) were split much further by research agents
(`docs/problems/ext`), and the pieces that Lean can check are in `Mlc/Research/Wave`: the modules of
the agents, named after the cluster of the agent (`WG1...` for the satellite route of Lemma G, and so
on). No theorem of the programme depends on them, so the graph reaches them through side roots.
There are thousands of declarations, so the roots are computed: a declaration of a cluster that no
other declaration of the wave uses is a root (the headline results), and the dependency cone of the
roots is the whole cluster.
"""

from __future__ import annotations

# prefix of the modules -> (title of the bud, short line, the lemma of the programme it hangs from,
# the node of the trees that it serves)
CLUSTERS: dict[str, tuple[str, str, str, str]] = {
    "WG1": ("Wave · Lemma G, the satellite route", "pull-off, collars and near-rotation flowers",
            "unboundedJumpCap", "G.3.1"),
    "WG2": ("Wave · Lemma G, closure and the routes B, C and D", "deep doubling, the circular closure step",
            "unboundedJumpCap", "G.3.2"),
    "WD1": ("Wave · Lemma D, the amplification", "parallel law, planarity, quasi-additivity arithmetic",
            "unboundedDichotomy", "D.2"),
    "WD2": ("Wave · Lemma D, the Wave Lemma and the degeneration", "alternatives, conversion and loss bookkeeping",
            "unboundedDichotomy", "D.3"),
    "WT1": ("Wave · Lemma T, the transfer", "moduli, nests and local connectivity",
            "transfer", "T.2"),
    "WTC": ("Wave · the Teichmüller contraction", "Schwarz–Pick, Carathéodory metric and recursions",
            "teichmuller", "TC.2"),
    "WVT": ("Wave · the virtual tower and its rigidity", "virtual levels, hulls and the chart",
            "virtualTransfer", "VT"),
    "WV1": ("Wave · virtual widths along the chain", "case split, growth and collars",
            "virtualTeichmuller", "V.2"),
    "WV2": ("Wave · virtual Covering and Wave Lemmas, nests and the audit", "overflow, hyperbolic area and models",
            "virtualDichotomy", "V.3"),
    "WAL": ("Wave · alternative routes and the breadth search", "topological and combinatorial reductions",
            "transfer", "T.3"),
    "WDY": ("Wave · foundations of the dictionary", "polynomial-like maps, renormalization levels of f_c",
            "p43", "FD"),
}
WAVE_DIR = "Mlc/Research/Wave/"

# The library of the foundations that Mathlib lacks (`Mlc/Foundations`), one cluster per area; the
# same tuple shape, with the register entries that the area serves in place of the node.
FOUNDATIONS: dict[str, tuple[str, str, str, str]] = {
    "FHyp": ("Foundations · hyperbolic geometry", "the Poincaré metric, Schwarz–Pick, annuli",
             "p43", "R201, R206, R209"),
    "FRiem": ("Foundations · the Riemann mapping theorem", "Montel, Hurwitz, square roots, Koebe's proof",
              "p43", "R201"),
    "FQc": ("Foundations · quasiconformal maps", "the modulus of curve families, Grötzsch's problem",
            "p43", "R203, R207, R208"),
    "FWind": ("Foundations · winding numbers", "the argument principle, Rouché, Brouwer, crossing arcs",
              "p43", "R202"),
    "FKoebe": ("Foundations · univalent functions", "the area theorem, Bieberbach, Koebe",
               "p43", "R59"),
    "FForm": ("Foundations · formalization tasks of the register", "the routine entries of the register",
              "p43", "R223–R237"),
    "FIll": ("Foundations · the ill-posed statements", "counterexamples and corrected forms",
             "p43", "R211–R222"),
    "FDyn": ("Foundations · the dynamics of z² + c", "the Böttcher coordinate and the Green function",
             "p43", "V.6.4.3.1.1.2, T.2.2.1.1.1"),
    "FNew": ("Foundations · new results on open entries", "Wielandt, combinatorics of hulls and trees",
             "p43", "the open entries"),
    "FGlue": ("Foundations · combinations of the areas", "collars from moduli, Hubbard matrices",
              "p43", "R59, R36, R206, R209"),
}
FOUNDATIONS_DIR = "Mlc/Foundations/"


def prefix_of(path: str) -> str | None:
    """The cluster of a module of the wave or of the foundations, from its path
    (`Mlc/Research/Wave/WG1Core.lean`, `Mlc/Foundations/FHypDisc.lean`)."""
    for directory, clusters in ((WAVE_DIR, CLUSTERS), (FOUNDATIONS_DIR, FOUNDATIONS)):
        if path.startswith(directory):
            stem = path[len(directory):].split("/")[-1]
            return next((prefix for prefix in clusters if stem.startswith(prefix)), None)
    return None


def cluster(prefix: str) -> tuple[str, str, str, str]:
    return CLUSTERS.get(prefix) or FOUNDATIONS[prefix]


def wave_roots(fq_index, edges) -> dict[str, tuple[str, ...]]:
    """For each cluster, the declarations of its modules that no other declaration of the wave
    uses; `fq_index` maps a name to its declaration (with `file`), `edges` to the names it uses."""
    by_prefix: dict[str, set[str]] = {}
    for name, decl in fq_index.items():
        prefix = prefix_of(decl.file)
        if prefix is not None:
            by_prefix.setdefault(prefix, set()).add(name)
    wave = set().union(*by_prefix.values()) if by_prefix else set()
    used = {dep for name in wave for dep in edges.get(name, ()) if dep in wave and dep != name}
    return {prefix: tuple(sorted(names - used)) for prefix, names in sorted(by_prefix.items())}


def all_side_roots(side_roots, fq_index, edges) -> tuple[str, ...]:
    """The side roots of the page: the fixed ones, then the roots of the wave."""
    extra = [name for roots in wave_roots(fq_index, edges).values() for name in roots]
    return (*side_roots, *extra)


def bud_text(prefix: str, fq_index, names: set[str]) -> str:
    """The text of the bud of a cluster: what it holds, by module and by kind."""
    title, short, _, node = cluster(prefix)
    modules = sorted({fq_index[name].file.rsplit("/", 1)[-1][: -len(".lean")] for name in names})
    theorems = sum(fq_index[name].kind in ("theorem", "lemma") for name in names)
    if prefix in FOUNDATIONS:
        return (
            f"Checked in Lean, with the ground axioms only: {len(names):,} declarations "
            f"({theorems:,} theorems) in {len(modules)} modules ({', '.join(modules)}): {short}. "
            "Classical theory that Mathlib lacks, built in the repository so that the leaves of "
            f"the trees can use it (register entries {node}); it leaves Problems 4.3 and 4.4 open."
        )
    return (
        f"Checked in Lean, with the ground axioms only: {len(names):,} declarations "
        f"({theorems:,} theorems) in {len(modules)} modules ({', '.join(modules)}). They are the "
        f"pieces of the sub-lemmas of the node {node} of the trees of Problems 4.3 and 4.4 that "
        f"Lean can check: {short}. The dynamical statements that they take as hypotheses are the "
        "open leaves of the trees (open the node in the view of the problem), so the theorems "
        "here leave Problems 4.3 and 4.4 open."
    )
