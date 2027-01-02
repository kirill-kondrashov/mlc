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
# The cluster of the foundations (a canonical dictionary from the dynamics of f_c to the towers)
# exists only as an extension: `docs/problems/ext/*.json`.
EXT_CLUSTER = "FD"
# The order in which the clusters enter the trees: the nodes that move to another problem come
# after the nodes of the cluster that they join.
BUILD_ORDER = ("G", "D", "V", "T", "TC", EXT_CLUSTER)
DATA = ("docs", "problems")
EXT = ("docs", "problems", "ext")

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
REPARENT = {"TC.3": "V.2", "VT": "V.6", EXT_CLUSTER: "P43"}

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
CONTEXT = ("lem:TC", EXT_CLUSTER)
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
    ("Extend the trees of Problems 4.3 and 4.4 to fifteen levels",
     ("P43", "P44", "lem:G", "D.0", "lem:T", "lem:TC", "V.2", "V.3", "V.4", "V.5", "V.6",
      EXT_CLUSTER),
     "decompose", "fifteen levels, Lean for the sub-lemmas, a first referee pass"),
    ("Build the foundations that Mathlib lacks", ("P43", "P44", "lem:G", "D.0", "lem:T", "V.6"),
     "lean", "the foundations: Riemann mapping, Jordan separation, Koebe, quasiconformal maps"),
    ("Combine the foundations", ("lem:G", "D.0", "P43"), "lean",
     "R59 closed by the Riemann map and Koebe; R36 refuted by Hubbard matrices"),
)

# What the decomposition found about the statements that were there before it: corrections and
# refutations. `level` is the evidence: `lean` (a theorem of the wave states it, in the model of
# the towers or of the nests), `referee` (a referee re-read the claim and the Lean) or `agent` (the
# claim of the agent that read the sources, not re-read). Each has the nodes it bears on and the
# Lean theorems.
FINDINGS = (
    {
        "level": "lean",
        "title": "The package yoccoz-theorem proves nothing about Julia sets",
        "text": "Its modulus of a set is the integral of exp(−|z|²) over it, a weighted area of total "
                "mass π, so the moduli of the disjoint annuli of any nest are summable, "
                "NonRenormalizable c is false for every c and yoccoz_theorem is vacuous. The "
                "repository does not use it: its criterion is the divergence of extremal widths of "
                "loops.",
        "nodes": ("T.2.2.4.4",),
        "lean": ("WT1.not_nonRenormalizable", "WT1.summable_modulus_puzzleAnnulus"),
    },
    {
        "level": "lean",
        "title": "A uniform exponential bound and the cap at the records are reformulations of a priori bounds",
        "text": "For one tower, a priori bounds give the exponential bound with base 1, and under the "
                "halving dichotomy the exponential bound gives them back; under the linear dichotomy "
                "and unbounded periods the cap at the record levels is equivalent to them too. "
                "Neither is an independent route, and uniformity in the period cannot be "
                "expressed for one tower: it is a statement about a family of towers, and open "
                "(abstract towers).",
        "nodes": ("TC.1.1.2.6", "TC.2.1.3"),
        "lean": ("WTC.aPrioriBounds_of_expGrowth_halving", "WTC.expGrowth_of_aPrioriBounds",
                 "WTC.aPrioriBounds_of_recordCap_unbounded"),
    },
    {
        "level": "lean",
        "title": "The linear dichotomy is the trichotomy at the records",
        "text": "The restriction to the record levels and the third alternative cost nothing: the "
                "two statements are equivalent for every tower, so the pitfall that the dichotomy "
                "can fail at non-record levels is void.",
        "nodes": ("D.3.4.2",),
        "lean": ("WD2.linearDichotomy_iff_recordTrichotomy",),
    },
    {
        "level": "lean",
        "title": "The published threshold of the loss of weight is unbounded along the periods",
        "text": "In the form of the published bookkeeping the threshold M(p) = 36 p q_{8p} tends to "
                "infinity along the periods of a tower of unbounded relative periods, so it cannot "
                "give Lemma D at the unbounded satellite levels as it stands; M(p) is of the order "
                "p^{Θ(p)}. The identification of the Lean function with Kahn's threshold is a "
                "reading.",
        "nodes": ("D.2.3.A2.1", "D.2.3.B.3"),
        "lean": ("WD1.published_threshold_not_bounded", "WD1.kahnM_ge"),
    },
    {
        "level": "lean",
        "title": "The constant of estimate (4.6) is (1 − δ)/δ relative to W(G)",
        "text": "The text with C_δ = 1/δ is relative to W(G^q); relative to W(G) the exact "
                "equivalence is (1 − δ) W ≤ W ⊕ y exactly when y ≥ C_δ W with C_δ = (1 − δ)/δ.",
        "nodes": ("G.3.1.4.1.1.1",),
        "lean": ("WG1.grotzsch46_iff",),
    },
    {
        "level": "lean",
        "title": "The two alternatives of the pull-offs and the Teichmüller contraction do not bound the tower",
        "text": "A factorial tower satisfies both, so the cap of Lemma G stays the missing input of "
                "the satellite route.",
        "nodes": ("G.3.1.4.4.2.4",),
        "lean": ("WG1.pullOffs_not_enough",),
    },
    {
        "level": "lean",
        "title": "Closure by approximants is circular; closure by a cluster point and rigidity is not",
        "text": "Closure along convergent approximants is equivalent to the shrinking of the classes "
                "that it is meant to give. With compactness the rigidity of the members with a "
                "priori bounds is that shrinking, and the inputs are semicontinuity of the widths, "
                "approximants with absolute bounds, and rigidity (Lemma T at the limit).",
        "nodes": ("G.3.2.2.1", "G.3.2.2.2.4.1.2"),
        "lean": ("WG2.tendsto_all_selections_iff", "WG2.rigidBounded_iff_shrinks"),
    },
    {
        "level": "lean",
        "title": "Along a finite chain the bound must be relative, and absolute growth is not enough",
        "text": "An absolute exponential bound gives no bound that is uniform in the length of a "
                "finite chain, while the relative form W_{s'} ≤ K (1 + W_s) Δ^{s' − s} with the cap "
                "and the halving alternative does (chain_bound). The relative form follows from the "
                "old form K W_s Δ^{s' − s}, so it corrects the shape of the bound, not its strength.",
        "nodes": ("V.2.2.2", "V.2.3.1.2"),
        "lean": ("WV1.not_chain_bound_of_absolute", "WV1.chain_bound"),
    },
    {
        "level": "lean",
        "title": "Lemma VT is open local connectivity at the virtual parameters with a bound",
        "text": "Lemma VT is equivalent to the open local connectivity of M at the virtual "
                "parameters with a bound on the virtual levels, for every dictionary: a Geometry has "
                "no field that ties the virtual tower to the dynamics. VT1 is independent of VD and "
                "VG for bounded periods: a tower of bounded periods can lack bounds.",
        "nodes": ("VT.1.4", "VT.2.1.2.2"),
        "lean": ("WVT.Geometry.virtualTransfer_nest_openLC", "WVT.exists_bounded_period_tower_without_bounds"),
    },
    {
        "level": "lean",
        "title": "Lemma T is open local connectivity at the bounded-tower parameters",
        "text": "Transfer, its moduli form and the open local connectivity of M at the parameters "
                "with a bound are equivalent for every dictionary, so Lemma T is MLC at those "
                "parameters and its content is rigidity.",
        "nodes": ("T.1.4",),
        "lean": ("WT1.transfer_iff_phaseParameter_iff_openLC",),
    },
    {
        "level": "lean",
        "title": "The entropy bound for Hubbard matrices is false",
        "text": "Entry R36 asked for D·log λ ≤ r·log p for the primitive Hubbard matrices of period p. "
                "The real centres with kneading L R^{p−2} C, found by the numerical search, give "
                "primitive matrices whose digraph has diameter p − 2 and whose Perron root lies in "
                "(3/2, 2), so D·log λ / log p is unbounded. One step is cited from the literature: "
                "the Hubbard tree of a real centre is the interval [c, c² + c].",
        "nodes": ("D.2.3.A2.3.2.2.2.2.2",),
        "lean": ("Glue.not_R36", "Glue.markovMatrix_eq_chainMatrix"),
    },
    {
        "level": "lean",
        "title": "A collar from a modulus bound in every simply connected domain",
        "text": "Entry R59: for a simply connected proper domain V and E ⊂ V with mod(V∖E) ≥ m₀ "
                "(the loop width of the repository), a Riemann map sends E into the disc of radius "
                "1 − e^{−2π/m₀}, so E has collars of dilatation 1; it combines the Riemann mapping "
                "theorem with the modulus estimates and Koebe.",
        "nodes": ("G.3.1.5.2.3",),
        "lean": ("Glue.collar_of_modulus_ge", "Glue.R59"),
    },
    {
        "level": "referee",
        "title": "UniformHyperbolicity contains its own conclusions",
        "text": "The model of the alternative route holds, among its data, a shrinking connected nest "
                "at each virtual boundary parameter and the width bounds, so the theorems that it "
                "gives (Lemma VT, bounds) repackage its hypotheses; the scaling datum is equivalent "
                "to local connectivity, and the hyperbolicity of the survey is not formalized.",
        "nodes": ("V.8.2.1", "VT.5.1"),
        "lean": (),
    },
    {
        "level": "referee",
        "title": "The dictionary of the programme is not tied to the dynamics",
        "text": "As formalized, FaithfulDictionary constrains four of the eight classes and has no "
                "completeness clause. The dictionary with the class of quadratic growth everywhere "
                "and no towers is faithful, and it satisfies the programme exactly when MLC holds, "
                "so the programme has no dynamical content until the dictionary is tied to f_c; the "
                "library constructs chains of length 0 and 1 only.",
        "nodes": ("FD.5.2", "FD.5.3"),
        "lean": ("WDY.towerless_faithful_iff",),
    },
    {
        "level": "referee",
        "title": "Three inputs of the comparison and the virtual contraction model restate their conclusions",
        "text": "TeichComparison is equivalent to the relative exponential form for every tower (with "
                "κ = 1 + W), and the virtual contraction model is equivalent to VT1 for every "
                "tower, so the edges that use them close nothing; κ has no definition yet.",
        "nodes": ("V.2.3.3", "TC.3.2.2.6"),
        "lean": (),
    },
    {
        "level": "referee",
        "title": "The super-optimistic form implies the linear dichotomy for every tower",
        "text": "The first record above the threshold must jump, and then so must every later "
                "level, so the remark that the super-optimistic form is not conversely weaker is "
                "false in the tower model.",
        "nodes": ("D.1.3",),
        "lean": (),
    },
    {
        "level": "referee",
        "title": "The weakened comparisons of Lemma T assume what Lemma T gives",
        "text": "They assume a connected nest in M with definite widths, which is the "
                "phase–parameter relation itself (equivalent to Transfer), so they give no "
                "reduction of Lemma T.",
        "nodes": ("T.2.2.2.2",),
        "lean": ("WT1.transfer_iff_phaseParameter_iff_openLC",),
    },
    {
        "level": "referee",
        "title": "The refutation of the unit-constant comparison holds in the abstract tower only",
        "text": "The counter-model of D.1.5 violates the exponential bound of the Teichmüller "
                "contraction at bounded relative period, so it says nothing about the dynamics.",
        "nodes": ("D.1.5.4",),
        "lean": ("WD2.exists_levelWeights_not_unitComparison",),
    },
    {
        "level": "agent",
        "title": "The virtual nest of the dictionary does not fix its hulls",
        "text": "VirtualJuliaNest.carrier chooses one of several minimal hulls, and Geometry does "
                "not tie tower c to vtower c, so the virtual statements are about a chosen nest and "
                "an unrelated tower, and the hull route holds only for a chosen nest.",
        "nodes": ("VT.3.1.1.3.1", "VT.1.4"),
        "lean": (),
    },
    {
        "level": "agent",
        "title": "The Wave Lemma as stated mixes two widths and is not uniform in the period",
        "text": "The statement mixes W(U∖T) and W(V∖T), leaves the order ⪰_M undefined, and its loss "
                "2^{−M³}/3 comes from the vertical branch only and is not uniform in p.",
        "nodes": ("D.3.3",),
        "lean": (),
    },
)

# The fields of the analogies, grouped. A field belongs to the first group with a keyword that
# its name contains.
FIELD_GROUPS = (
    ("groups", "group theory", ("group", "kleinian", "monodromy", "mapping class", "hierarchical")),
    ("comb", "combinatorics", ("combinatorics", "perron", "entropy", "ramsey", "pigeonhole",
                               "substitution", "continued fractions", "order theory",
                               "graph theory", "nonnegative matrices", "markov")),
    ("topology", "algebraic topology", ("algebraic topology", "cell-like", "cech", "shape",
                                        "fixed-point", "euler", "point-set", "continuum",
                                        "topolog")),
    ("teich", "Teichmüller theory", ("teich", "riemann surfaces", "extremal length",
                                    "holomorphic motions", "thurston", "holomorphic correspondences")),
    ("potential", "potential theory and analysis", ("potential", "complex analysis", "electrical",
                                                   "prime ends", "conformal geometry",
                                                   "several complex variables", "harmonic",
                                                   "calculus of variations", "geometric function",
                                                   "conformal invariants", "analysis")),
    ("dynamics", "other dynamics", ("dynamics", "dynamical", "parabolic", "renormalization",
                                    "rational maps", "real quadratic", "parameter-plane", "cubic",
                                    "feigenbaum", "unicritical")),
    ("number", "number theory, ergodic theory and probability",
     ("number theory", "ergodic", "diophantine", "probability", "percolation", "random walk")),
    ("geometry", "geometry and metric spaces", ("hyperbolic geometry", "hilbert", "birkhoff",
                                                "banach", "contraction", "metric geometry",
                                                "algebraic geometry")),
)


def field_group(field: str) -> str:
    low = field.lower()
    for key, _, words in FIELD_GROUPS:
        if any(word in low for word in words):
            return key
    return "other"


def data_dir(root: Path) -> Path:
    return root.joinpath(*DATA)


def cluster_of(node_id: str) -> str:
    """The cluster whose tree holds a node: the virtual transfer `VT.*` lives in the cluster T."""
    prefix = node_id.split(".")[0]
    return "T" if prefix == "VT" else prefix


def load_clusters(root: Path) -> dict[str, dict]:
    """The trees: the five clusters of `docs/problems`, then the extensions of
    `docs/problems/ext` (new nodes below the leaves of the clusters, and the cluster FD)."""
    clusters = {
        name: json.loads((data_dir(root) / f"{name}.json").read_text(encoding="utf-8"))
        for name in CLUSTERS
    }
    clusters[EXT_CLUSTER] = {"cluster": EXT_CLUSTER, "nodes": []}
    for path in sorted(root.joinpath(*EXT).glob("*.json")):
        for node in json.loads(path.read_text(encoding="utf-8"))["nodes"]:
            clusters[cluster_of(node["id"])]["nodes"].append({**node, "file": path.stem})
    return clusters


def load_parents(root: Path) -> dict[str, dict]:
    """How the children of an existing node combine, as the extensions say (`parents`): the
    `kind` (`and` or `or`), the Lean theorem `edge` that proves the node from its children, and
    whether that theorem is `partial` (an abstraction or a special case)."""
    parents: dict[str, dict] = {}
    for path in sorted(root.joinpath(*EXT).glob("*.json")):
        parents.update(json.loads(path.read_text(encoding="utf-8")).get("parents", {}))
    return parents


def load_review(root: Path) -> tuple[dict[str, str], dict[str, dict], dict[str, list[str]]]:
    """What the referees said about the extensions: a note for each node whose claim they
    questioned (`notes`), for each extension the number of the nodes that Lean closes in the
    author's claim, how many of them the referee read, the verdicts and how many nodes were
    demoted to partial (`review`), and the claims of the agents that they questioned."""
    notes: dict[str, str] = {}
    reviews: dict[str, dict] = {}
    claims: dict[str, list[str]] = {}
    for path in sorted(root.joinpath(*EXT).glob("*.json")):
        data = json.loads(path.read_text(encoding="utf-8"))
        notes.update(data.get("notes", {}))
        if "review" in data:
            reviews[path.stem] = data["review"]
        if data.get("claims"):
            claims[path.stem] = data["claims"]
    return notes, reviews, claims


REGISTER = ("docs", "problems", "register.json")
REGISTER_KINDS = (
    "analytic", "geometric", "combinatorial", "definition", "foundations", "literature-gap",
    "formalization", "ill-posed",
)


CLOSURES = ("docs", "problems", "closures")
CLOSURE_VERDICTS = ("closed", "partial", "refuted")


def load_closures(root: Path) -> list[dict]:
    """The theorems that the library of the foundations and the later waves give for the entries
    of the register (`docs/problems/closures/*.json`): for each, the entry, the leaves of the trees,
    the Lean names, the verdict (`closed`: the theorems prove the entry; `partial`: they prove a
    part, named in the note; `refuted`: they prove a counterexample) and a note."""
    out: list[dict] = []
    for path in sorted(root.joinpath(*CLOSURES).glob("*.json")):
        data = json.loads(path.read_text(encoding="utf-8"))
        for item in data.get("closures", []):
            out.append({**item, "agent": path.stem})
    return out


EXPERIMENTS = ("docs", "experiments")
EVIDENCE = ("evidence for", "evidence against", "inconclusive")


def load_experiments(root: Path) -> list[dict]:
    """The numerical experiments on entries of the register (`docs/experiments/<name>/results.json`):
    for each, the entry (or a group of entries named in words), the verdict (`evidence for`,
    `evidence against`, `inconclusive`: numerics suggest and prove nothing), a summary and the
    figures, as paths into the repository."""
    out: list[dict] = []
    for path in sorted(root.joinpath(*EXPERIMENTS).glob("*/results.json")):
        for item in json.loads(path.read_text(encoding="utf-8")):
            out.append({
                **item, "experiment": path.parent.name,
                "report": str(path.parent.relative_to(root) / "report.md"),
                "figures": [str(path.parent.relative_to(root) / name) for name in item.get("figures", [])],
            })
    return out


LIBRARY_AREAS = {
    "hyp": "hyperbolic geometry", "riem": "the Riemann mapping theorem", "qc": "quasiconformal maps",
    "wind": "winding numbers and planar topology", "koebe": "univalent functions",
    "form": "formalization tasks", "ill": "ill-posed statements", "new": "new results",
    "glue": "combinations",
}


def load_library(root: Path) -> list[dict]:
    """The headline theorems of the library of the foundations, as the closure files list them
    (`theorems`: a Lean name and its statement in words), with the area of the file."""
    out: list[dict] = []
    for path in sorted(root.joinpath(*CLOSURES).glob("*.json")):
        data = json.loads(path.read_text(encoding="utf-8"))
        for item in data.get("theorems", []):
            out.append({"area": LIBRARY_AREAS.get(path.stem, path.stem), "agent": path.stem, **item})
    return out


def load_register(root: Path) -> dict:
    """The register of the open statements: the frontier of the trees (the leaves that are open,
    unclear or provable and not formalized) grouped into distinct statements, each with the
    leaves it covers (`docs/problems/register.json`)."""
    path = root.joinpath(*REGISTER)
    if not path.exists():
        return {"groups": [], "entries": []}
    return json.loads(path.read_text(encoding="utf-8"))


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


def levels_profile(root: Path) -> dict[str, list[dict[str, int]]]:
    """For each problem, the number of statements at each level of its tree (the problem is level
    0) by the status that the search assigned (`lean` when an extension names an exact Lean
    proof): a light version of `build` for the picture of the levels, with no Lean index."""
    clusters = load_clusters(root)
    parent: dict[str, str | None] = {entry[0]: entry[1] for entry in SYNTHETIC}
    status: dict[str, str] = {entry[0]: "open" for entry in SYNTHETIC}
    for name in BUILD_ORDER:
        for raw in clusters[name]["nodes"]:
            parent[raw["id"]] = REPARENT.get(raw["id"], CLUSTER_PARENT.get(raw["parent"], raw["parent"]))
            status[raw["id"]] = raw["status"]
            if raw.get("file") and raw.get("lean") and not raw.get("partial"):
                status[raw["id"]] = "lean"
    out: dict[str, list[dict[str, int]]] = {}
    for key, root_id, _, _ in PROBLEMS:
        rows: list[dict[str, int]] = []
        for node_id in parent:
            depth, current = 0, node_id
            while current is not None and current != root_id:
                current, depth = parent[current], depth + 1
            if current != root_id:
                continue
            while len(rows) <= depth:
                rows.append({})
            state = status[node_id]
            rows[depth][state] = rows[depth].get(state, 0) + 1
        out[key] = rows
    return out


def build(root: Path, fq_index, statuses: dict[str, str]) -> dict:
    """The payload of the problem views: the nodes of the trees, the order of their children,
    the Lean declarations that they cite, the programme lemmas, and the process log."""
    clusters = load_clusters(root)
    names = sorted(fq_index)
    nodes: dict[str, dict] = {}
    children: dict[str, list[str]] = {}
    proved: dict[str, tuple[str, ...]] = dict(PROVED)  # the tables, with the extensions added
    related: dict[str, tuple[str, ...]] = dict(RELATED)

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
                "bfs": [], "pitfalls": "", "referee": "", "closure": None, "synthetic": True,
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
                    "sources": [clean_source(s) for s in raw.get("sources", [])],
                    "bfs": [
                        {
                            "field": b["field"], "group": field_group(b["field"]),
                            "analogy": b["analogy"], "verdict": b["verdict"],
                            "source": b.get("source", ""),
                        }
                        for b in raw.get("bfs", [])
                    ],
                    "pitfalls": raw.get("pitfalls", ""), "referee": "", "closure": None,
                    "synthetic": False,
                    "ext": raw.get("file"), "lean_stmt": raw.get("lean_stmt"),
                    "needs_def": raw.get("needs_def"), "edge": raw.get("edge"),
                    "partial": bool(raw.get("partial")),
                },
                parent,
            )
            if raw.get("file"):  # an extension names the theorems that prove the node
                if raw.get("partial"):
                    related[raw["id"]] = tuple(raw.get("lean", ())) + tuple(raw.get("related", ()))
                else:
                    if raw.get("lean"):
                        proved[raw["id"]] = tuple(raw["lean"])
                    if raw.get("related"):
                        related[raw["id"]] = tuple(raw["related"])
    notes, reviews, claims = load_review(root)
    for node_id, text in notes.items():
        if node_id not in nodes:
            raise RuntimeError(f"a referee note cites the unknown node {node_id}")
        nodes[node_id]["referee"] = text
    for node_id, info in load_parents(root).items():
        nodes[node_id]["kind"] = info["kind"]
        nodes[node_id]["edge"] = info.get("edge")
        nodes[node_id]["partial"] = bool(info.get("partial"))
    for node_id, node in nodes.items():
        if children[node_id] and node["kind"] == "leaf":
            node["kind"] = "and"  # an extension split the leaf; its children are all needed

    # the closures of the entries of the register: the theorems prove the leaves (closed), bear on
    # them (partial, and the corrected forms of the ill-posed entries), or refute them
    register = load_register(root)
    entry_of = {entry["key"]: entry for entry in register["entries"]}
    closures = load_closures(root)
    closed_by: dict[str, list[dict]] = {}
    for item in closures:
        entry = entry_of.get(item["entry"])
        if entry is None:
            continue  # reported by `check`
        closed_by.setdefault(item["entry"], []).append(item)
        leaves = [leaf for leaf in (item.get("leaves") or entry["leaves"]) if leaf in nodes]
        theorems = tuple(item.get("lean", ()))
        for leaf in leaves:
            if item["verdict"] == "closed" and entry["kind"] != "ill-posed":
                proved[leaf] = tuple(dict.fromkeys([*proved.get(leaf, ()), *theorems]))
            elif item["verdict"] == "refuted":
                proved[leaf] = tuple(dict.fromkeys([*proved.get(leaf, ()), *theorems]))
                nodes[leaf]["agent"] = "false"
            else:
                related[leaf] = tuple(dict.fromkeys([*related.get(leaf, ()), *theorems]))
            nodes[leaf]["closure"] = {
                "entry": item["entry"], "verdict": item["verdict"], "note": item.get("note", ""),
                "agent": item["agent"],
            }

    # the order of the lemmas below the root of Problem 4.3: the cap, the dichotomy, the
    # transfer, the contraction, and the foundations of the dictionary
    children["P43"] = ["lem:G", "D.0", "lem:T", "lem:TC"] + (
        [EXT_CLUSTER] if EXT_CLUSTER in nodes else []
    )

    # the Lean declarations that the nodes cite
    cited: dict[str, list[str]] = {}
    for table in (proved, related):
        for found in table.values():
            for name in found:
                full = resolve(name, names)
                if full:
                    cited[name] = full
    for node in nodes.values():
        for name in (node.get("edge"), node.get("lean_stmt")):
            if name:
                full = resolve(name, names)
                if full:
                    cited[name] = full
    for finding in FINDINGS:
        for name in finding["lean"]:
            full = resolve(name, names)
            if full:
                cited[name] = full
    for item in closures:
        for name in item.get("lean", ()):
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
    def own_state(node_id: str, closed: bool) -> str:
        node = nodes[node_id]
        if node_id in RETIRED:
            return "retired"
        if node_id in moot:
            return "moot"
        if closed and node["agent"] == "false":
            return "false"
        if closed:
            return "lean"
        if node["synthetic"]:
            return "pub" if node_id == "lem:TC" else "open"
        return {
            "open": "open", "provable": "todo", "published": "pub",
            "unclear": "unclear", "false": "false",
        }[node["agent"]]

    # Bottom up. (1) A node that Lean proves exactly has no live child that is still to do (an OR
    # node has routes, and an open route does not undo a closed one): when one is, the theorems
    # prove an abstraction of the node, and they are listed as related.
    # (2) A provable node that a theorem proves from its children (the edge, not partial) is
    # closed when its children are: all of them for AND, one for OR.
    states: dict[str, str] = {}
    demoted: set[str] = set()
    derived: set[str] = set()

    def settle(node_id: str) -> None:
        for kid in children[node_id]:
            settle(kid)
        node = nodes[node_id]
        live = [
            kid for kid in children[node_id]
            if kid not in CONTEXT and states[kid] not in ("moot", "retired")
        ]
        closed = node_id in proved
        if closed and node["agent"] != "false" and node["kind"] != "or" and any(
            states[kid] in ("open", "todo", "unclear") for kid in live
        ):
            demoted.add(node_id)
            related[node_id] = tuple(dict.fromkeys([*proved.pop(node_id), *related.get(node_id, ())]))
            closed = False
        state = own_state(node_id, closed)
        if state == "todo" and node.get("edge") and not node.get("partial") and live:
            kid_states = [states[kid] for kid in live]
            if node["kind"] == "or":
                shut = [s for s in kid_states if s in ("lean", "pub")]
            else:
                shut = kid_states if all(s in ("lean", "pub") for s in kid_states) else []
            if shut:
                lean_only = any if node["kind"] == "or" else all
                state = "lean" if lean_only(s == "lean" for s in shut) else "pub"
                derived.add(node_id)
        states[node_id] = state

    for _, root_id, _, _ in PROBLEMS:
        settle(root_id)
    for node_id, node in nodes.items():
        state = states[node_id]
        node["state"] = state
        node["demoted"] = node_id in demoted
        node["derived"] = node_id in derived
        node["context"] = node_id in CONTEXT
        node["lean"] = list(proved.get(node_id, ()))
        node["related"] = list(related.get(node_id, ()))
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

    # the status of an entry of the register: the strongest verdict of its closures
    rank = {"open": 0, "partial": 1, "closed": 2, "refuted": 2}
    for entry in register["entries"]:
        found = closed_by.get(entry["key"], [])
        status = "open"
        for item in found:
            if rank[item["verdict"]] > rank[status]:
                status = item["verdict"]
        entry["status"] = status
        entry["closures"] = [
            {"verdict": item["verdict"], "lean": list(item.get("lean", ())),
             "note": item.get("note", ""), "agent": item["agent"]}
            for item in found
        ]
    experiments = load_experiments(root)
    for entry in register["entries"]:
        entry["evidence"] = [item for item in experiments if item["entry"] == entry["key"]]
    # the frontier of the trees against the register: the leaves that no entry covers
    covered = {leaf for entry in register["entries"] for leaf in entry["leaves"]}
    gap = sorted(
        node_id for node_id, node in nodes.items()
        if not children[node_id] and node["state"] in ("open", "todo", "unclear")
        and node_id not in covered
    )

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
        "reviews": reviews,
        "claims": claims,
        "register": register,
        "register_gap": gap,
        "closures": closures,
        "experiments": experiments,
        "library": load_library(root),
        "findings": [
            {**finding, "nodes": list(finding["nodes"]), "lean": list(finding["lean"])}
            for finding in FINDINGS
        ],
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
    for node_id, node in nodes.items():
        for name in [*node["lean"], *node["related"], node.get("edge"), node.get("lean_stmt")]:
            if name and not resolve(name, names):
                issues.append(f"{node_id} cites the missing declaration {name}")
    for table in (PROVED, RELATED):
        for node_id in table:
            if node_id not in nodes:
                issues.append(f"{node_id} is not a node")
    for event in payload["events"]:
        for node_id in event["nodes"]:
            if node_id not in nodes:
                issues.append(f"the process log cites the unknown node {node_id}")
    register = payload["register"]
    keys = {entry["key"] for entry in register["entries"]}
    for item in payload.get("closures", []):
        label = f"the closure of {item['entry']} by {item['agent']}"
        if item["entry"] not in keys:
            issues.append(f"{label} names an unknown entry")
        if item["verdict"] not in CLOSURE_VERDICTS:
            issues.append(f"{label} has the unknown verdict {item['verdict']}")
        if item["verdict"] in ("closed", "refuted") and not item.get("lean"):
            issues.append(f"{label} names no Lean theorem")
        for leaf in item.get("leaves", ()):
            if leaf not in nodes:
                issues.append(f"{label} names the unknown node {leaf}")
        for name in item.get("lean", ()):
            if not resolve(name, names):
                issues.append(f"{label} cites the missing declaration {name}")
    for item in payload.get("library", []):
        if not resolve(item["name"], names):
            issues.append(f"the library lists the missing declaration {item['name']}")
    for item in payload.get("experiments", []):
        if item["verdict"] not in EVIDENCE:
            issues.append(f"the experiment on {item['entry']} has the unknown verdict {item['verdict']}")
        if item["entry"].startswith("R") and item["entry"][1:].isdigit() and item["entry"] not in keys:
            issues.append(f"the experiment names the unknown entry {item['entry']}")
    group_keys = {group["key"] for group in register["groups"]}
    seen_keys: set[str] = set()
    seen_leaves: set[str] = set()
    for entry in register["entries"]:
        label = f"the register entry {entry['key']}"
        if entry["key"] in seen_keys:
            issues.append(f"{label} is repeated")
        seen_keys.add(entry["key"])
        if entry["group"] not in group_keys:
            issues.append(f"{label} is in the unknown group {entry['group']}")
        if entry["kind"] not in REGISTER_KINDS:
            issues.append(f"{label} has the unknown kind {entry['kind']}")
        if entry["problem"] not in ("p43", "p44", "both") or not 1 <= entry["difficulty"] <= 5:
            issues.append(f"{label} has a bad problem or difficulty")
        if not entry["leaves"]:
            issues.append(f"{label} covers no leaf")
        for leaf in entry["leaves"]:
            if leaf not in nodes:
                issues.append(f"{label} covers the unknown node {leaf}")
            if leaf in seen_leaves:
                issues.append(f"{leaf} is covered by two entries of the register")
            seen_leaves.add(leaf)
    for finding in payload["findings"]:
        for node_id in finding["nodes"]:
            if node_id not in nodes:
                issues.append(f"the finding {finding['title']!r} cites the unknown node {node_id}")
        for name in finding["lean"]:
            if not resolve(name, names):
                issues.append(f"the finding {finding['title']!r} cites the missing declaration {name}")
    return issues


# The status of a node, as the report names it.
STATE_TEX = {
    "lean": "proved in Lean", "pub": "published", "todo": "provable", "unclear": "unclear",
    "open": "open", "false": "false", "moot": "moot", "retired": "retired",
}
FINDING_LEVEL = {"lean": "Lean", "referee": "referee", "agent": "agent"}
FRONTIER_ROWS = ("lean", "pub", "todo", "unclear", "open")
FORMAL_COLUMNS = ("lean-now", "lean-hard", "literature-only")
LEVEL_HEADS = {
    "lean": "Lean", "pub": "published", "todo": "provable", "unclear": "unclear", "open": "open",
    "other": "other",
}
TEX_EXTRA = {
    "Δ": r"$\Delta$", "′": r"$'$", "∖": r"$\setminus$", "ψ": r"$\psi$", "•": r"$\bullet$",
    "¹": r"$^1$", "·": r"$\cdot$", "ü": r'\"u', "é": r"\'e", "⇒": r"$\Rightarrow$",
    "⇔": r"$\Leftrightarrow$", "\u0304": "", "⪰": r"$\succeq$", "𝒲": r"$\mathcal{W}$",
    "⊃": r"$\supset$", "⊕": r"$\oplus$", "ℂ": r"$\mathbb{C}$", "𝔻": r"$\mathbb{D}$",
    "ℍ": r"$\mathbb{H}$", "∮": r"$\oint$", "⊊": r"$\subsetneq$", "↦": r"$\mapsto$",
    "√": r"$\surd$", "‖": r"$\|$", "∪": r"$\cup$", "∫": r"$\int$", "≠": r"$\neq$",
    "≡": r"$\equiv$", "⁴": r"$^4$", "⁻": r"$^-$", "ⁿ": r"$^n$", "₀": r"$_0$", "₁": r"$_1$",
    "₂": r"$_2$", "ₙ": r"$_n$", "⊂": r"$\subset$", "⊆": r"$\subseteq$",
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
    process log. The environment of the tables is in `docs/report/progress.tex`."""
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
        levels: list[dict[str, int]] = []
        depth_of: dict[str, int] = {problem["root"]: 0}
        queue = [problem["root"]]
        while queue:
            current = queue.pop(0)
            while len(levels) <= depth_of[current]:
                levels.append({})
            state = nodes[current]["state"] if nodes[current]["state"] in FRONTIER_ROWS else "other"
            levels[depth_of[current]][state] = levels[depth_of[current]].get(state, 0) + 1
            for kid in children[current]:
                depth_of[kid] = depth_of[current] + 1
                queue.append(kid)
        out.append(
            rf"\paragraph{{The levels.}} The tree is {len(levels) - 1} levels deep (the problem is "
            "level 0). The table counts the statements at each level by status (other: false, "
            "moot or retired); the levels below the lemmas of the programme are the decomposition."
        )
        out.append("")
        columns = [state for state in (*FRONTIER_ROWS, "other") if any(state in level for level in levels)]
        out.append(r"\begingroup\footnotesize\begin{center}")
        out.append(r"\begin{tabular}{@{}r" + "r" * (len(columns) + 1) + r"@{}}")
        out.append(r"\toprule")
        out.append(
            "Level & " + " & ".join(LEVEL_HEADS[state] for state in columns) + r" & total \\"
        )
        out.append(r"\midrule")
        for depth, level in enumerate(levels):
            out.append(
                f"{depth} & " + " & ".join(str(level.get(state, "")) for state in columns)
                + f" & {sum(level.values())}" + r" \\"
            )
        out += [r"\bottomrule", r"\end{tabular}", r"\end{center}\endgroup", ""]
        live: dict[tuple[str, str], int] = {}
        stack = [problem["root"]]
        while stack:
            current = stack.pop()
            if nodes[current]["context"]:
                continue
            if children[current]:
                stack.extend(children[current])
            elif nodes[current]["state"] in FRONTIER_ROWS:
                key = (nodes[current]["state"], nodes[current]["formal"])
                live[key] = live.get(key, 0) + 1
        out.append(
            r"\paragraph{The frontier.} The live leaves by status and by what formalizing them "
            "takes. The leaves that are open or unclear, and the provable ones that need new "
            "definitions, are the frontier of the decomposition: a proof of the problem "
            "through this tree has to close them (all of an AND node, one of an OR node)."
        )
        out.append("")
        out.append(r"\begingroup\footnotesize\begin{center}")
        out.append(r"\begin{tabular}{@{}lrrrr@{}}")
        out += [r"\toprule", r"Status & now & new definitions & literature only & total \\", r"\midrule"]
        for state in FRONTIER_ROWS:
            counts = [live.get((state, formal), 0) for formal in FORMAL_COLUMNS]
            if any(counts):
                out.append(
                    f"{STATE_TEX[state]} & " + " & ".join(str(count) for count in counts)
                    + f" & {sum(counts)}" + r" \\"
                )
        out += [r"\bottomrule", r"\end{tabular}", r"\end{center}\endgroup", ""]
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
    out.append(r"\subsection*{What the decomposition and the referee pass found}")
    out.append(
        "Corrections of the earlier statements that the search and the Lean modules of the wave "
        "produced, and what the referees found about the models of the wave. "
        "The evidence is marked: Lean (a theorem states it, in the model of the towers or of the "
        "nests), referee (a referee re-read the claim and the Lean) or agent (the claim of the "
        "agent that read the sources, not re-read)."
    )
    out.append("")
    out.append(r"\begin{itemize}")
    for finding in payload["findings"]:
        names = ", ".join(
            r"\texttt{" + tex_text(name).replace(r"\_", r"\_\allowbreak{}") + "}"
            for name in finding["lean"]
        )
        nodes_tex = ", ".join(r"\texttt{" + tex_text(node_id) + "}" for node_id in finding["nodes"])
        out.append(
            rf"\item \textbf{{{tex_text(finding['title'])}}} ({FINDING_LEVEL[finding['level']]}). "
            + tex_text(finding["text"])
            + f" Nodes: {nodes_tex}."
            + (f" Lean: {names}." if names else "")
        )
    out += [r"\end{itemize}", ""]
    register = payload["register"]
    if register["entries"]:
        entries = register["entries"]
        irreducible = [entry for entry in entries if entry["irreducible"]]
        out.append(r"\subsection*{The register of the open statements}")
        out.append(
            f"The leaves of the trees that are open, unclear or provable and not formalized are "
            f"grouped into {len(entries)} distinct statements, and {len(irreducible)} of them are "
            "irreducible: no split with content is known. The page of the proof spine gives, for "
            "each entry, the statement with its objects and quantifiers, the closest published "
            "result, what would close it and the leaves that it covers "
            "(\\texttt{docs/problems/register.json})."
            + (
                f" The library of the foundations closes or refutes "
                f"{sum(e['status'] in ('closed', 'refuted') for e in entries)} entries and proves a "
                f"part of {sum(e['status'] == 'partial' for e in entries)}; Problems 4.3 and 4.4 stay open."
                if any(e.get("status", "open") != "open" for e in entries)
                else " Nothing in the register is solved."
            )
        )
        out.append("")
        out.append(r"\begingroup\footnotesize\begin{center}")
        out.append(r"\begin{tabular}{@{}lrr@{}}")
        out += [r"\toprule", r"Group & statements & irreducible \\", r"\midrule"]
        for group in register["groups"]:
            mine = [entry for entry in entries if entry["group"] == group["key"]]
            if mine:
                out.append(
                    f"{tex_text(group['title'])} & {len(mine)} & "
                    f"{sum(entry['irreducible'] for entry in mine)}" + r" \\"
                )
        out += [r"\bottomrule", r"\end{tabular}", r"\end{center}\endgroup", ""]
        out.append(r"\begingroup\footnotesize")
        out.append(r"\begin{xltabular}{\linewidth}{@{}lXlr@{}}")
        header = r"Key & Irreducible statement & Kind & Leaves \\"
        out += [r"\toprule", header, r"\midrule", r"\endfirsthead", r"\toprule", header,
                r"\midrule", r"\endhead", r"\bottomrule", r"\endfoot"]
        order = {group["key"]: i for i, group in enumerate(register["groups"])}
        for entry in sorted(irreducible, key=lambda e: (order.get(e["group"], 99), e["key"])):
            out.append(
                rf"\texttt{{{tex_text(entry['key'])}}} & {tex_text(entry['title'])} & "
                f"{tex_text(entry['kind'])} & {len(entry['leaves'])}" + r" \\"
            )
        out += [r"\end{xltabular}", r"\endgroup", ""]
        library = payload.get("library", [])
        if library:
            out.append(r"\subsection*{The library of the foundations}")
            out.append(
                "Classical theory that Mathlib lacks, built in \\texttt{Mlc/Foundations} for the leaves "
                f"of the trees: {len(library)} headline theorems in "
                f"{len({item['area'] for item in library})} areas, all checked by the kernel with the "
                "three ground axioms. They close no lemma of the programme by themselves; the entries "
                "of the register that they close are listed below."
            )
            out.append("")
            out.append(r"\begingroup\footnotesize")
            out.append(r"\begin{xltabular}{\linewidth}{@{}p{0.3\linewidth}X@{}}")
            header = r"Theorem & Statement \\"
            out += [r"\toprule", header, r"\midrule", r"\endfirsthead", r"\toprule", header,
                    r"\midrule", r"\endhead", r"\bottomrule", r"\endfoot"]
            area = None
            for item in library:
                if item["area"] != area:
                    area = item["area"]
                    out.append(r"\multicolumn{2}{@{}l}{\textit{" + tex_text(area) + r"}} \\")
                short = item["name"].split(".")[-1]
                out.append(
                    r"\texttt{" + tex_text(short).replace(r"\_", r"\_\allowbreak{}") + "} & "
                    + tex_text(item["statement"]) + r" \\"
                )
            out += [r"\end{xltabular}", r"\endgroup", ""]
        done = [entry for entry in entries if entry.get("status", "open") != "open"]
        if done:
            out.append(r"\subsection*{The entries that the library of the foundations closes}")
            out.append(
                "The theorems of \\texttt{Mlc/Foundations} that prove an entry of the register (closed), "
                "a part of it (partial), or a counterexample to the statement of the tree (refuted). "
                "A closed entry closes its leaves in the trees, unless a statement below a leaf is "
                "still to do."
            )
            out.append("")
            out.append(r"\begingroup\footnotesize")
            out.append(r"\begin{xltabular}{\linewidth}{@{}lXl@{}}")
            header = r"Key & Entry and theorems & Verdict \\"
            out += [r"\toprule", header, r"\midrule", r"\endfirsthead", r"\toprule", header,
                    r"\midrule", r"\endhead", r"\bottomrule", r"\endfoot"]
            for entry in done:
                names = sorted({name for item in entry["closures"] for name in item["lean"]})
                shown = ", ".join(
                    r"\texttt{" + tex_text(name.split(".")[-1]).replace(r"\_", r"\_\allowbreak{}") + "}"
                    for name in names[:4]
                ) + (", \\ldots" if len(names) > 4 else "")
                out.append(
                    rf"\texttt{{{tex_text(entry['key'])}}} & {tex_text(entry['title'])}"
                    + (f" ({shown})" if shown else "")
                    + f" & {tex_text(entry['status'])}" + r" \\"
                )
            out += [r"\end{xltabular}", r"\endgroup", ""]
    return "\n".join(out)
