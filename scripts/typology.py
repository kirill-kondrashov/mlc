"""Typology of the parameter plane for the Progress page.

The page answers four questions.

* **How are M and its boundary assembled?** `PARTS` is the hierarchy: the interior contains the
  hyperbolic components (that they exhaust it is the hyperbolicity conjecture), the boundary
  splits by dimension into a skeleton (the boundaries of the components, of dimension at most 1)
  and a wild part (relative to the skeleton, of dimension 2), and, crossing it, by the type of
  the renormalization of the parameter. The leaves are the classes of the programme
  (`programme.CLASSES`), each with the chain of statements that it needs and their status
  (proved, reduced, literature, open). The dictionary (which parameter has which class and
  tower) is a parameter of every statement.
* **Which characteristic fragments exist?** `FRAGMENTS` are the named features of the parameter
  plane (the valleys, the rabbit, the airplane, ...). Their typing is informal and local; each
  is placed in the hierarchy and in one of the three regimes of the survey (Dudko, §3, the
  universality statement after Question 3.1).
* **Which objects does the formalization add?** `OBJECTS` are the families of Lean definitions
  (towers, levels, nests, collars, stacked annuli, ...) that act across scales; `object_usage`
  reads from the dependency graph of the Lean declarations which objects each statement and each
  reduction of the programme rest on.
* **When was each object mastered?** The ledger lists the milestones of every update;
  `MILESTONE_OBJECTS` assigns each milestone to an object, which gives the timeline.

Nothing here is a claim about the mathematics beyond the statements that the Lean sources prove
or that the programme takes as hypotheses from the literature; the statuses are computed from the
Lean sources (`programme.lemma_statuses`). The thumbnails are numerical renderings of the
parameter plane and an illustration that the Lean proof does not use.
"""

from __future__ import annotations

import base64
import re
import struct
import zlib
from dataclasses import dataclass
from pathlib import Path

from programme import CLASSES, LEMMA, LEMMAS, STATUSES, lemma_statuses, strip_lean_comments

# ---------------------------------------------------------------------------------------------
# The three regimes of a scale near a boundary parameter (Dudko, §3, after Question 3.1).
# ---------------------------------------------------------------------------------------------

REGIMES = {
    "tan": (
        "Tan Lei regime",
        "every hyperbolic component is small against the scale δ, and M looks like the Julia "
        "set J_c near c",
    ),
    "near": (
        "near-neutral regime",
        "a hyperbolic component of size ≫ δ reaches the scale δ: near-parabolic and "
        "near-Siegel effects",
    ),
    "ql": (
        "quadratic-like regime",
        "the components that matter have size comparable to δ: little copies of M",
    ),
}


# ---------------------------------------------------------------------------------------------
# The hierarchy: how M and its boundary are assembled.
# ---------------------------------------------------------------------------------------------


@dataclass(frozen=True)
class Part:
    key: str
    parent: str | None
    title: str
    dim: str  # the Hausdorff dimension that is known for the part
    text: str
    classes: tuple[str, ...] = ()  # keys of programme.CLASSES: the leaf chains
    lean: str = ""  # the Lean statement that carries the part
    brief: str = ""  # one line, shown beside the title
    node: str = ""  # the node of the proof spine that the part links to


PARTS: tuple[Part, ...] = (
    Part(
        "M",
        None,
        "The Mandelbrot set M",
        "2",
        "Compact (Lean) and connected (Douady–Hubbard, a hypothesis here). The disjoint union of "
        "its interior and its boundary. MLC means that M is locally connected at every boundary "
        "point; at interior points that is automatic.",
        lean="MLC.mlc_conjecture",
        brief="compact and connected: the interior and the boundary",
    ),
    Part(
        "interior",
        "M",
        "Interior and its hyperbolic components",
        "2",
        "The interior of M contains the hyperbolic components: the parameters with an attracting "
        "cycle of some period p. That they exhaust the interior is the hyperbolicity conjecture, "
        "a consequence of MLC that is open and lies outside the programme. Each hyperbolic "
        "component has a root, a centre and a multiplier map onto the unit disk, and carries a "
        "little copy of M (tuning). The kernel-checked grid certifies the exterior and part of "
        "the interior up to a layer along the boundary.",
        brief="contains the hyperbolic components (attracting cycle of period p); equality is "
        "the hyperbolicity conjecture",
    ),
    Part(
        "cardioid",
        "interior",
        "Main cardioid (period 1)",
        "2",
        "The parameters with an attracting fixed point. Its root is the cusp c = 1/4, where the "
        "fixed point has multiplier 1, so the census counts it as primitive; its boundary is "
        "parametrized by the multiplier e^{2πiθ}.",
        brief="period 1; the root is the cusp c = 1/4 (primitive in the census)",
    ),
    Part(
        "satellite",
        "interior",
        "Satellite components",
        "2",
        "Attached to a component of a smaller period q at a point where the cycle of that "
        "component has multiplier e^{2πik/r}, r ≥ 2; the period is qr. In the survey's gloss "
        "(Dudko, Figure 3) the satellite case is the zero-entropy case; the gloss concerns the "
        "renormalization step relative to its parent and not the entropy of the whole parameter.",
        brief="attached to a component of period q, multiplier e^{2πik/r}; zero entropy as a "
        "renormalization step",
    ),
    Part(
        "primitive",
        "interior",
        "Primitive components",
        "2",
        "The root has multiplier 1: a cusp that lies on the boundary of no other component (the "
        "main cardioid is counted here and has no parent step). For a primitive renormalization "
        "step below another copy, the survey's gloss (Dudko, Figure 3) is positive entropy "
        "relative to the parent.",
        brief="the root is a cusp with multiplier 1; a primitive step has positive relative "
        "entropy",
    ),
    Part(
        "boundary",
        "M",
        "Boundary ∂M = the unresolved set R",
        "2",
        "The set M ∖ int M that the grid certificate bounds: the same set for every depth of the "
        "grid, which lowers only the certified bound on its area. Hausdorff dimension 2 "
        "(Shishikura's theorem, taken as a hypothesis here).",
        lean="MLC.Research.frontier_mandelbrot_eq_unresolved",
        brief="the unresolved set R of the grid, of dimension 2",
    ),
    Part(
        "skeleton",
        "boundary",
        "Skeleton: boundaries of the components",
        "≤ 1",
        "The boundary of a hyperbolic component is a Jordan curve, real-analytic away from its "
        "root (a cusp at the root of a primitive component), and a parameter with an indifferent "
        "cycle lies on the boundary of a hyperbolic component. So the parameters with an "
        "indifferent cycle lie on countably many analytic images of the circle: a published "
        "fact that is not formalized and enters the Lean statements as the hypothesis hskel. "
        "Countably many C¹ loops have dimension at most 1 (Lean).",
        lean="MLC.Research.dimH_iUnion_range_le_one",
        brief="countably many analytic curves, cusps allowed: dimension at most 1",
        node="prog:dimension",
    ),
    Part(
        "parabolic",
        "skeleton",
        "Parabolic parameters",
        "0",
        "A cycle with a multiplier that is a root of unity: the roots of the components and the "
        "other points of their boundaries with a rational multiplier, countably many. M is "
        "locally connected there (Douady–Hubbard); in the programme they belong to the class "
        "finite, Lemma Y.",
        classes=("finite",),
        brief="a countable set; Lemma Y",
        node="lemma:yoccoz",
    ),
    Part(
        "indifferent",
        "skeleton",
        "Siegel and Cremer parameters",
        "≤ 1",
        "An irrationally indifferent cycle: the parameters on the boundary of a hyperbolic "
        "component where the multiplier is e^{2πiθ} with θ irrational (Siegel: the cycle has a "
        "Siegel disk; Cremer: it has none). In the programme they form the class neutral, "
        "Lemma N (Theorem 4.2 of the survey, as read by the programme).",
        classes=("neutral",),
        brief="an irrational multiplier angle; Lemma N",
        node="lemma:neutral",
    ),
    Part(
        "wild",
        "boundary",
        "Wild part: what the skeleton misses",
        "2",
        "The boundary outside the loops of the skeleton. Lean: for every countable family of C¹ "
        "loops the wild part of ∂M has dimension 2, and when the family covers the indifferent "
        "boundary parameters (hskel) the boundary parameters with no indifferent cycle have "
        "dimension 2. The wild part depends on the family (a larger family has a smaller wild "
        "part); the set of boundary parameters with no indifferent cycle does not. The extra "
        "dimension of the fractal boundary over the smooth curves lies in these parameters. It "
        "is not the set of Problems 4.3 and 4.4: it also contains parameters for which MLC is "
        "known, such as the Misiurewicz parameter c = i.",
        lean="MLC.Research.ShishikuraDimension.dimH_noIndifferentCycle_eq_two",
        brief="no indifferent cycle: the dimension 2 lies here; it also holds cases where MLC is "
        "known",
        node="prog:boundary_split",
    ),
    Part(
        "misiurewicz",
        "wild",
        "Not infinitely renormalizable",
        "—",
        "Misiurewicz parameters (the critical orbit is strictly preperiodic) are end points and "
        "branch points of the filaments of M, for example the end points c = −2 and c = i; and "
        "the other parameters that are not infinitely renormalizable (Yoccoz, Hubbard; "
        "Lemma Y). Near a Misiurewicz parameter M and the Julia set J_c look alike (Tan Lei).",
        classes=("finite",),
        brief="Misiurewicz parameters (end points and branch points of filaments), and the rest; "
        "Lemma Y",
        node="lemma:yoccoz",
    ),
    Part(
        "infinite",
        "wild",
        "Infinitely renormalizable: a nest of copies",
        "—",
        "The parameter lies in infinitely many nested little copies M ⊃ M₁ ⊃ M₂ ⊃ …; every step "
        "is primitive or satellite and has a relative period. The formalization does not "
        "construct the copies: it models the nest by a sequence of numbers (WidthTower: the "
        "relative periods, the kinds of the steps and the degenerations of the levels) that the "
        "dictionary may assign to a parameter (an optional tower), and the classes below are "
        "the combinatorial types of this sequence.",
        brief="nested copies M ⊃ M₁ ⊃ …, modelled by a tower of numbers (WidthTower)",
    ),
    Part(
        "bounded",
        "infinite",
        "Bounded type",
        "—",
        "Bounded relative periods, primitive or satellite; the Feigenbaum parameter is the "
        "model (every level is a satellite of relative period 2). Theorem 4.1.",
        classes=("boundedType",),
        brief="bounded relative periods; Theorem 4.1",
        node="lemma:boundedType",
    ),
    Part(
        "anti",
        "infinite",
        "Anti-Molecule",
        "—",
        "Primitive levels far from the Molecule, with large relative periods (Kahn–Lyubich).",
        classes=("antiMolecule",),
        brief="primitive levels far from the Molecule",
        node="lemma:antiMolecule",
    ),
    Part(
        "qg",
        "infinite",
        "Quadratic growth (satellite)",
        "—",
        "Satellite levels whose type sequence grows quadratically (Cheraghi–Shishikura, "
        "Theorem D).",
        classes=("quadraticGrowth",),
        brief="satellite levels, type sequence of quadratic growth",
        node="lemma:quadraticGrowth",
    ),
    Part(
        "unbounded",
        "infinite",
        "Unbounded satellite type · Problem 4.3",
        "—",
        "Infinitely many satellite levels with unbounded relative periods, outside the class of "
        "quadratic growth: the pseudo-Siegel a priori bounds of Problem 4.3.",
        classes=("unboundedSatellite",),
        brief="unbounded relative periods at satellite levels; open",
        node="open:4.3",
    ),
    Part(
        "virtualBounded",
        "infinite",
        "Virtual Molecule, bounded satellite chain · Problem 4.4",
        "—",
        "A primitive level close to the Molecule with a long virtual chain of satellite copies "
        "of bounded relative periods (the first subcase of Problem 4.4).",
        classes=("virtualBounded",),
        brief="a virtual chain of satellite copies of bounded periods; open",
        node="open:4.4",
    ),
    Part(
        "virtualNear",
        "infinite",
        "Virtual Molecule, near-neutral · Problem 4.4",
        "—",
        "A primitive level close to the Molecule with a virtual near-neutral step (the second "
        "subcase of Problem 4.4).",
        classes=("virtualNearNeutral",),
        brief="a virtual near-neutral step; open",
        node="open:4.4",
    ),
)
PART = {part.key: part for part in PARTS}


# ---------------------------------------------------------------------------------------------
# The characteristic fragments of the parameter plane: the existing, informal typing.
# ---------------------------------------------------------------------------------------------


@dataclass(frozen=True)
class Fragment:
    key: str
    name: str
    where: str
    center: tuple[float, float]
    half: float  # half of the side of the window
    regime: str  # a key of REGIMES; "" for the interior
    part: str  # a key of PARTS
    note: str
    mark: bool = False  # mark the centre of the window


FRAGMENTS: tuple[Fragment, ...] = (
    Fragment(
        "cardioid",
        "Cardioid and basilica disc",
        "periods 1 and 2",
        (-0.5, 0.0),
        1.0,
        "",
        "interior",
        "Hyperbolic components: the interiors are certified by the grid up to a thin layer along "
        "the boundary.",
    ),
    Fragment(
        "rabbit",
        "Rabbit",
        "period $3$, rotation number $1/3$; $c\\approx-0.1226+0.7449i$",
        (-0.12, 0.76),
        0.17,
        "ql",
        "satellite",
        "A satellite component with its little copy of $M$; the Julia set at the centre of the "
        "component is the Douady rabbit.",
    ),
    Fragment(
        "airplane",
        "Airplane",
        "period $3$, primitive; $c\\approx-1.7549$",
        (-1.7549, 0.0),
        0.05,
        "ql",
        "primitive",
        "A primitive component with its little copy of $M$; the Julia set at the centre is the "
        "airplane.",
    ),
    Fragment(
        "seahorse",
        "Seahorse Valley",
        "near $c=-3/4$, the root of the period-2 disc",
        (-0.7453, 0.1127),
        0.012,
        "near",
        "skeleton",
        "Spirals along the boundary of a large component: near-parabolic renormalization.",
    ),
    Fragment(
        "elephant",
        "Elephant Valley",
        "near $c=1/4$, the root of the cardioid",
        (0.2775, 0.0105),
        0.02,
        "near",
        "skeleton",
        "The same regime at the cusp of the cardioid, where satellite copies of large relative "
        "period accumulate.",
    ),
    Fragment(
        "siegel",
        "Siegel parameter",
        "$c=\\mu/2-\\mu^2/4$, $\\mu=e^{2\\pi i\\theta}$, $\\theta=(\\sqrt5-1)/2$",
        (-0.39054, -0.58679),
        0.02,
        "near",
        "indifferent",
        "A smooth arc of the skeleton, with an irrationally indifferent fixed point (class "
        "neutral, Lemma N); the parameter is a point of the boundary of the main cardioid.",
        True,
    ),
    Fragment(
        "feigenbaum",
        "Feigenbaum point",
        "$c\\approx-1.40116$, the limit of period doubling",
        (-1.4011551890920506, 0.0),
        0.012,
        "ql",
        "bounded",
        "Infinitely renormalizable of bounded type: every level is a satellite of relative "
        "period 2 (Theorem 4.1).",
        True,
    ),
    Fragment(
        "dendrite",
        "Tip c = i (Misiurewicz)",
        "$c=i$: the critical orbit $0\\to i\\to-1+i\\to-i\\to-1+i\\to\\cdots$ is strictly "
        "preperiodic (preperiod $2$, period $2$)",
        (0.0, 1.0),
        0.035,
        "tan",
        "misiurewicz",
        "An end point of a filament of $M$: a window centred on $c=i$ shows $M$ crossing the ring "
        "around the centre once, at every scale that was tried. No hyperbolic component reaches "
        "the scale, and $M$ and the Julia set $J_c$ look alike near it (Tan Lei regime); Lemma Y "
        "covers it.",
        True,
    ),
)
FRAGMENT = {fragment.key: fragment for fragment in FRAGMENTS}


# ---------------------------------------------------------------------------------------------
# The objects that the formalization adds.
# ---------------------------------------------------------------------------------------------


@dataclass(frozen=True)
class Obj:
    key: str
    title: str
    picture: str  # what it is in the picture of M
    modules: tuple[str, ...]  # files below Mlc/, without the extension


OBJECTS: tuple[Obj, ...] = (
    Obj(
        "assembly",
        "Dictionary and assembly",
        "Each parameter gets a class and an optional tower of levels (Geometry: tower : ℂ → Option "
        "WidthTower; LevelGeometry adds their level sets); the cases assemble into MLC "
        "(ProgrammeInput, mlc_of_programme), and MLC is equivalent to the existence of a "
        "dictionary that satisfies the programme (mlc_iff_exists_programme).",
        (
            "Research/CaseTree",
            "Research/Published",
            "Research/Problem43",
            "Research/Problem44",
            "Research/Programme",
            "Research/ReturnBudget",
            "Research/LevelGeometry",
            "Research/Consistency",
            "ProgrammeRoot",
        ),
    ),
    Obj(
        "grid",
        "Certified grid",
        "A kernel-checked cover of the neighbourhood of $\\partial M$ by cells: the exterior and part "
        "of the interior outside it are resolved, and the area of the rest is bounded.",
        (
            "GridDefs",
            "GridTMCertificate",
            "GridCertificate",
            "GridCertified",
            "GridTiles/",
            "Research/AreaZero",
        ),
    ),
    Obj(
        "tower",
        "Tower of copies (a model)",
        "An abstract model of the nest $M\\supset M_1\\supset M_2\\supset\\cdots$: the sequence of "
        "relative periods, of kinds (primitive or satellite) and of degenerations $W_k$ of the "
        "levels, which the dictionary may assign to a parameter; the copies themselves are not "
        "constructed. The recursion with jumps and the a priori bounds, with and without a "
        "Teichmüller contraction.",
        (
            "Research/Degeneration",
            "Research/TailInvariance",
            "Research/RecordArgument",
            "Research/FieldIndependence",
            "Research/RunawayGap",
            "Research/BoundedWindows",
            "Research/PublishedCriteria",
            "Research/RedkinLogs",
            "Research/RedkinScheme",
            "Research/RedkinCounting",
            "Research/ContractionModel",
            "Research/HarmonicSums",
        ),
    ),
    Obj(
        "extremal",
        "Moduli as extremal length",
        "The modulus of an annulus as the extremal width of the loops that go around it: series "
        "and parallel laws, round annuli exactly, rectangles.",
        (
            "Research/ExtremalLength",
            "Research/AnnulusModulus",
            "Research/RectangleModulus",
            "Research/RoundAnnulus",
        ),
    ),
    Obj(
        "nest",
        "Parameter nest",
        "Connected pieces of $M$ around $c$ with annuli between them: divergent moduli force the "
        "pieces to shrink (Lemma T in moduli form, and Lemma VT for the virtual levels).",
        (
            "Research/NestModulus",
            "Research/DivergentNest",
            "Research/NestRate",
            "Research/NecklaceNest",
            "Research/TransferTight",
            "Research/ParameterGeometry",
            "Research/PhaseParameter",
            "Research/VirtualNest",
        ),
    ),
    Obj(
        "pullback",
        "Pullback along the iterates",
        "How the iterates of $f_c$ pull an annulus back, with area multiplicity $2^p$.",
        ("Research/AreaMultiplicity",),
    ),
    Obj(
        "chart",
        "Charts of bounded dilatation",
        "$C^1$ charts between neighbourhoods change the moduli by a bounded factor.",
        ("Research/QuasiInvariance",),
    ),
    Obj(
        "collar",
        "Collars",
        "A quasi-round collar around an annulus forces a definite modulus; the pseudo-Siegel "
        "disks are expected to provide them (Lemma G).",
        ("Research/Collar",),
    ),
    Obj(
        "level",
        "Level sets and annuli",
        "A level of the tower as a pair of sets, the filled set and its range domain, and the "
        "annulus between them; Lemmas G and T as geometric statements.",
        ("Research/LevelTower", "Research/RoundTower"),
    ),
    Obj(
        "stacking",
        "Stacked annuli",
        "$p$ disjoint sub-annuli inside the annulus of a deeper level: Lemma D as a geometric "
        "statement, exact in the round model.",
        ("Research/Stacking",),
    ),
    Obj(
        "criterion",
        "Yoccoz criterion in modulus form",
        "Divergent moduli give local connectivity at $c$, with a logarithmic bound on the depth.",
        ("Research/CollarCriterion",),
    ),
    Obj(
        "virtual",
        "Virtual hulls",
        "Hulls of the Cantor small Julia sets that contain the critical orbit up to several "
        "returns: the survey's route to Problem 4.4. Their shrinking is the separation "
        "estimate. The route chooses the nest of hulls and gives Lemma VT "
        "(virtualTransfer_of_hullRoute); the estimate fails for the constant nest of hulls, "
        "so the nest cannot be quantified over (not_forall_virtualJuliaNest_separation, "
        "unconditional at $c=-2$), and the programme asks for the parameter nest alone.",
        (
            "Research/VirtualMolecule",
            "Research/VirtualShrinking",
            "Research/ChebyshevWitness",
            "Research/ConnectedHull",
            "FilledJuliaConnected",
        ),
    ),
    Obj(
        "dimension",
        "Dimension of the boundary",
        "The boundary has dimension $2$ and a loop has dimension at most $1$: the smooth skeleton "
        "and the wild part (relative to it), and the finite partition into classes that shares "
        "the dimension.",
        ("Research/Dimension", "Research/BoundarySplit"),
    ),
    Obj(
        "peano",
        "Peano parametrization",
        "$M$ as a quotient of the interval: MLC holds exactly when $M$ is a regular epimorphic "
        "image of $[0,1]$ in the category of compact Hausdorff spaces, and exactly when $\\partial M$ is "
        "a continuous image of $[0,1]$ (without the Hahn--Mazurkiewicz theorem).",
        ("Research/PeanoObject",),
    ),
    Obj(
        "copies",
        "Chains of copies and tuning words",
        "Nests of little copies of $M$ and the limit points of their centers: the kernel of a nest "
        "of full continua is a full continuum, the centers converge exactly when the diameters "
        "tend to $0$, finitely many large copies (the area argument of the survey) make every "
        "nest shrink, and the monoid of tunings, acting on binary words by substitution, has no "
        "unit but the identity and the exchange of the digits (complex conjugation).",
        ("Research/CopyChains", "Research/TuningWords", "Research/FastSatellite",
         "Research/ShrinkingTail", "Research/RealSlice", "Research/RayBridge", "Research/HalfLimb",
         "Research/ChebyshevJulia", "Research/CuspRays",
         "Research/HalfRootRays", "Research/SecondWakeRoot", "Research/ThirdRaysInWake",
         "Research/WakeInduction", "Research/TipWakes", "Research/TipShrink",
         "Research/TipApprox", "Research/TipOpen", "Research/SeventhsInWake",
         "Research/SixthPairs", "Research/SixthWakes", "Research/SixthShrink",
         "Research/SixthInner", "Research/SixthOpen", "Research/RayChain",
         "Research/RayNest", "Research/RayNestOpen", "Research/DyadicTips",
         "Research/TipFamily", "Research/ThirdFamily", "Research/MisiurewiczRays",
         "Research/PlaneRegions", "Research/RegionPull", "Research/RayLift",
         "Research/Cells", "Research/CellStable", "Research/CellFamily",
         "Research/OpenBasis", "Research/GoodParameters", "Research/BranchPoints",
         "Research/OneCell", "Research/BranchPointX1", "Research/ExteriorItinerary",
         "Research/RootThirdCycle", "Research/RootNotTip",
         "Research/AngleItinerary", "Research/AngleSeparation", "Research/ItineraryLanding",
         "Research/ItineraryCell", "Research/MisiurewiczGood", "Research/RepellingRays",
         "Research/YoccozInequality", "Research/MainCardioid", "Research/CardioidRetraction",
         "Research/RayTurn", "Research/IndifferentCycle", "Research/Cusp",
         "Research/RayPeriod", "Research/CyclePortrait", "Research/SatelliteCycle",
         "Research/SatelliteRoot", "Research/StripBranch",
         "Research/WakePullback", "Research/AirplanePairs", "Research/OuterFibre",
         "Research/PeriodThree", "Research/InnerCycle", "Research/Airplane",
         "Research/PrimitiveCycle", "Research/PrimitivePoints", "Research/PrimitiveInner",
         "Research/PrimitivePair", "Research/PrimitiveNhd", "Research/RealPrimitive",
         "Research/ComplexPrimitive", "Research/CharacteristicPair",
         "Research/PairTransfer", "Research/OddPull",
         "Research/IterateSide", "Research/OddNest", "Research/OddExample",
         "Research/RepPairs", "Research/OuterPair", "Research/CyclePullback",
         "Research/SeparatedCycle", "Research/PostCritical",
         "Research/ParabolicNear", "Research/CycleRay", "Research/FixedCodes",
         "Research/ReturnCode", "Research/CycleSeparation",
         "Research/YoccozStar", "Research/YoccozStarOut",
         "Research/YoccozStarWake", "Research/YoccozDepth",
         "Research/YoccozJoint", "Research/YoccozCount",
         "Research/YoccozEnergy", "Research/YoccozInner",
         "Research/YoccozTools", "Research/YoccozMean",
         "Research/YoccozCut", "Research/YoccozPoint",
         "Research/YoccozSum", "Research/YoccozTheorem",
         "Research/YoccozReal", "Research/BlockItinerary", "Research/YoccozExample",
         "Research/RaySystem", "Research/RaySystemDepth",
         "Research/RaySystemOut", "Research/RaySystemWake",
         "Research/GraphFamily", "Research/RaySystemFamily",
         "Research/GraphFamilyInner", "Research/RaySystemInner",
         "Research/RaySystemTheorem", "Research/RaySystemPreperiodic",
         "Research/CyclesRepelling", "Research/PreperiodicTheorem",
         "Research/RealRaySystem",
         "Research/RealThreeCycle", "Research/RealThreeOrbit",
         "Research/RealPreperiodicSystem", "Research/RealTwoOrbit",
         "Research/RealCycleGraph", "Research/RealNotRenormalizable",
         "Research/RealCoreMap", "Research/RealFinitelyRenormalizable",
         "Research/BackwardOrbit", "Research/CornerPieces", "Research/AlphaPuzzle",
         "Research/RaySeparable", "Research/CriticalSeparation", "Research/FinitePuzzlePeriods",
         "Research/RenormalizationPeriod", "Research/GraphWeight", "Research/PieceClosure", "Research/PuzzleThickening",
         "Research/RenormalizationExample", "Research/RenormalizationTower", "Research/MissingPart"),
    ),
    Obj(
        "wave",
        "Decomposition lemmas",
        "The trees of Problems 4.3 and 4.4 split much further than the lemmas of the programme "
        "(the files docs/problems/ext): the arithmetic, the order-theoretic and the model-geometric "
        "pieces of the sub-lemmas, and the edges that combine children into their parent, are "
        "checked in Lean, cluster by cluster (the satellite route of Lemma G, the amplification "
        "and the Wave Lemma of Lemma D, the transfer, the Teichmüller contraction, the virtual "
        "levels, the alternative routes, and the foundations of the dictionary). Their "
        "dynamical hypotheses are the open leaves of the trees.",
        ("Research/Wave", "Research/Wave/"),
    ),
    Obj(
        "foundations",
        "Foundations that Mathlib lacks",
        "Classical complex analysis and planar topology built in the repository for the leaves of "
        "the trees: the Poincaré metric of the disc and of domains with a Riemann map, Schwarz–Pick, "
        "the hyperbolic metric of a round annulus and its core geodesic; Montel's and Hurwitz's "
        "theorems and the Riemann mapping theorem for simply connected domains; winding numbers, the "
        "argument principle, Rouché, Brouwer's fixed point theorem in the plane, Janiszewski's lemma "
        "and the crossing of interleaved paths; quasiconformal maps through the modulus of curve "
        "families; the area theorem and Koebe's theorems for univalent functions; and the closures "
        "of entries of the register (docs/problems/closures).",
        ("Foundations", "Foundations/"),
    ),
)
OBJECT = {obj.key: obj for obj in OBJECTS}


def object_usage(fq_index, edges, lemmas=None) -> dict[str, set[str]]:
    """For every statement of the programme, the objects whose modules hold a declaration in the
    dependency cone of the statement or of the Lean theorem that reduces it. `fq_index` maps a
    declaration to its file (`Decl.file`) and `edges` to the declarations that it uses. An entry
    of `Obj.modules` that ends with a slash stands for every file of that directory."""
    files: dict[str, str] = {}
    directories: list[tuple[str, str]] = []
    for obj in OBJECTS:
        for module in obj.modules:
            if module.endswith("/"):
                directories.append((f"Mlc/{module}", obj.key))
            else:
                files[f"Mlc/{module}.lean"] = obj.key

    def object_of(path: str) -> str | None:
        if path in files:
            return files[path]
        return next((key for prefix, key in directories if path.startswith(prefix)), None)

    usage: dict[str, set[str]] = {}
    for lemma in LEMMAS if lemmas is None else lemmas:
        stack = [lemma.lean] + ([lemma.reduction] if lemma.reduction else [])
        seen: set[str] = set()
        used: set[str] = set()
        while stack:
            name = stack.pop()
            if name in seen:
                continue
            seen.add(name)
            decl = fq_index.get(name)
            found = object_of(decl.file) if decl is not None else None
            if found is not None:
                used.add(found)
            stack.extend(edges.get(name, ()))
        usage[lemma.key] = used
    return usage

# The objects of a milestone of the ledger, by the beginning of its label.
MILESTONE_OBJECTS: tuple[tuple[str, str], ...] = (
    ("Conditional root", "assembly"),
    ("Harmonic budget", "assembly"),
    ("Connected parameter nest", "nest"),
    ("Virtual-Molecule bridge", "virtual"),
    ("Filled-Julia topology", "virtual"),
    ("Minimal connected hull", "virtual"),
    ("Mandelbrot compactness", "grid"),
    ("Residual-area envelope", "grid"),
    ("Certified interior parameter ball", "grid"),
    ("Kernel-checked grid bound", "grid"),
    ("A priori bounds from uniform control", "tower"),
    ("Both uniformities are necessary", "tower"),
    ("A priori bounds are equivalent to a jump cap", "tower"),
    ("Extremal length: series and parallel laws", "extremal"),
    ("Tail invariance", "tower"),
    ("Modulus of a round annulus", "extremal"),
    ("Modulus of a rectangle", "extremal"),
    ("Moduli of nested annuli force shrinking", "nest"),
    ("Lemma T is equivalent to its moduli form", "nest"),
    ("Grötzsch's inequality for a coarsening", "nest"),
    ("Pullback law for the iterates", "pullback"),
    ("The virtual separation estimate", "virtual"),
    ("Quasi-invariance of extremal width", "chart"),
    ("Collar estimate", "collar"),
    ("Lemma G from collars", "level"),
    ("Lemma T from the phase–parameter comparison", "level"),
    ("C¹ charts preserve the Hausdorff dimension", "dimension"),
    ("A fiber of positive Hausdorff dimension", "dimension"),
    ("The boundary parameters with no indifferent cycle", "dimension"),
    ("Peano objects of CompHaus", "peano"),
    ("MLC as a Peano parametrization of the boundary", "peano"),
    ("The modulus of the round annulus", "extremal"),
    ("A Teichmüller-type estimate", "nest"),
    ("The Yoccoz criterion in modulus form", "criterion"),
    ("Lemma D from stacked annuli", "stacking"),
    ("In the round model Lemma D is equivalent", "stacking"),
    ("MLC from the geometric form", "assembly"),
    ("MLC from the lemmas of the programme", "assembly"),
    ("MLC is equivalent to the existence of a dictionary", "assembly"),
    ("Finitely many large copies of M", "copies"),
    ("The tuning monoid acts on binary words", "copies"),
    ("Fast satellite words shrink", "copies"),
    ("Shrinking of satellite chains is a tail property", "copies"),
    ("The gap theorem: a tower has the linear dichotomy", "tower"),
    ("Sparse thresholds", "tower"),
    ("Bounded windows", "tower"),
    ("Lemma G of Problem 4.3 needs to be proved only for the fast words", "tower"),
    ("The contraction and the cap of Problem 4.4 need to be proved only for the fast virtual",
     "tower"),
    ("Independent relative periods have a priori bounds almost surely", "tower"),
    ("Fast towers have an infinite geometric mean", "tower"),
    ("A fast tower outside the published criteria", "tower"),
    ("Redkin's backward scheme", "tower"),
    ("Redkin's one-level transfer", "tower"),
    ("Redkin's transfer in two stages", "tower"),
    ("Redkin's growth criterion", "tower"),
    ("Redkin's counting lemmas", "tower"),
    ("Round parameter pieces", "nest"),
    ("The real slice of the Mandelbrot set", "copies"),
    ("Girving's ray library joined to the tree", "copies"),
    ("The 1/2-limb located", "copies"),
    ("Shrinking wakes give local connectivity in the weak sense", "nest"),
    ("The rays 1/3 and 2/3 along the real segment", "copies"),
    ("The second wake around the tip", "copies"),
    ("The cusp is not a landing point", "copies"),
    ("The ray 1/4 does not land at the cusp", "copies"),
    ("The root −3/4 is not a landing point", "copies"),
    ("The rays 5/12 and 7/12 land at the real root", "copies"),
    ("The data of the next wake from the side", "copies"),
    ("The parameter rays 1/2 ± 1/(3·2^n) land together", "copies"),
    ("The Mandelbrot set is locally connected at the tip", "copies"),
    ("Rational pairs of parameter rays that approximate", "copies"),
    ("The orbits that stay in the strip", "copies"),
    ("Lemma T holds at the tip", "copies"),
    ("The rays 1/7, 2/7, 4/7 of f_c land", "copies"),
    ("The parameter rays around 1/6 land", "copies"),
    ("The Mandelbrot set is locally connected at i and", "copies"),
    ("The orbits that stay near a fixed point with three rays", "copies"),
    ("Lemma T holds at c = i", "copies"),
    ("The converse landing theorem", "copies"),
    ("A nest of wakes around a preperiodic", "copies"),
    ("Lemma T holds at infinitely many", "copies"),
    ("Every periodic ray of a Misiurewicz", "copies"),
    ("Lemma T from a condition on one map", "copies"),
    ("Lemma T holds at branch points", "copies"),
    ("One cell at a repelling periodic", "copies"),
    ("The root of the 1/3-limb has one", "copies"),
    ("Lemma T holds at the landing point of the parameter rays 9/56", "copies"),
    ("Two points of the critical orbit of a Misiurewicz", "copies"),
    ("At a Misiurewicz parameter with a rational ray two", "copies"),
    ("Lemma T holds at every Misiurewicz parameter at which", "copies"),
    ("Two components of a disc off", "copies"),
    ("Every repelling periodic point of f_c", "copies"),
    ("Lemma T holds at every Misiurewicz parameter without", "copies"),
    ("The Pommerenke–Levin–Yoccoz inequality", "copies"),
    ("The closed main cardioid is in M", "copies"),
    ("Lemma T holds at the irrational points of the main cardioid", "copies"),
    ("All rays at a repelling periodic point turn", "copies"),
    ("A cycle with a multiplier of modulus less than 1", "copies"),
    ("Lemma T holds at every parameter with an irrationally", "copies"),
    ("Lemma T holds at the cusp 1/4", "copies"),
    ("The period of the rays at a repelling cycle", "copies"),
    ("One new cycle of period nq", "copies"),
    ("Lemma T holds at every satellite root", "copies"),
    ("Two periodic rays that are limits", "copies"),
    ("The pull-backs of a wake", "copies"),
    ("The parameter rays 3/7 and 4/7 land at -7/4", "copies"),
    ("Off the wake of a primitive pair", "copies"),
    ("The outer fibre at -7/4", "copies"),
    ("The two cycles of period 3", "copies"),
    ("The inner part of M at -7/4", "copies"),
    ("Lemma T holds at -7/4", "copies"),
    ("The rays at a cycle are at most two orbits", "copies"),
    ("The place of the common landing point", "copies"),
    ("The other cycle at a primitive root", "copies"),
    ("If one ray at a cycle is fixed by the first return", "copies"),
    ("The two fixed points near a primitive root", "copies"),
    ("The inner part of M at a primitive root", "copies"),
    ("The parameter rays in a nest of wakes", "copies"),
    ("Lemma T holds at infinitely many primitive roots", "copies"),
    ("Points near a landing ray tend to its landing point", "copies"),
    ("The limit parameter rays of a nest of wakes land at a primitive root", "copies"),
    ("Lemma T at primitive roots that are not real", "copies"),
    ("A parabolic landing point gives a parameter ray", "copies"),
    ("Characteristic pairs of angles", "copies"),
    ("The ends of a characteristic pair have one itinerary", "copies"),
    ("A characteristic pair gives a wake with its data", "copies"),
    ("A pair of rational rays of one map gives a wake", "copies"),
    ("The pull-backs of a characteristic pair", "copies"),
    ("The images of c are not inside the outer pair", "copies"),
    ("Lemma T at a primitive root from angles alone", "copies"),
    ("Lemma T at the primitive root with the parameter rays 13/31", "copies"),
    ("The critical value is joined to the parabolic cycle", "copies"),
    ("An outer characteristic pair of a parabolic cycle", "copies"),
    ("The return of a characteristic pair along a parabolic cycle", "copies"),
    ("Lemma T at a primitive root whose cycle is separated", "copies"),
    ("At most one cycle is not repelling", "copies"),
    ("A primitive root is a limit of parameters off M", "copies"),
    ("A ray lands at a separated parabolic cycle", "copies"),
    ("Each word is the code of a fixed point", "copies"),
    ("Rational rays separate the points of a parabolic cycle", "copies"),
    ("Lemma T at every primitive root", "copies"),
    ("Lemma T at every parameter with an indifferent cycle", "copies"),
    ("The rays at the fixed point alpha move continuously", "copies"),
    ("The rays at the fixed point alpha land together over the whole wake", "copies"),
    ("Different puzzle pieces stay different", "copies"),
    ("The count outside K for the parameter pieces", "copies"),
    ("The energy of the critical orbit over a parameter piece", "copies"),
    ("Inner puzzle pieces stay inner", "copies"),
    ("The sum of the inverse degrees over the genuine critical rings", "copies"),
    ("The parameter pieces shrink to the parameter", "copies"),
    ("Lemma T at the parameters that are not renormalizable", "copies"),
    ("The tip -2 satisfies the hypotheses", "copies"),
    ("Lemma T holds at uncountably many real parameters", "copies"),
    ("The rays at finitely many repelling cycles move continuously", "copies"),
    ("The pieces of depth 0 of the rays at finitely many", "copies"),
    ("The rays at finitely many repelling cycles, at least two", "copies"),
    ("The count outside K and the energy of the critical orbit", "copies"),
    ("The rays at finitely many repelling cycles are a family", "copies"),
    ("For the rays at finitely many repelling cycles at most one", "copies"),
    ("Lemma T for the puzzle of the rays at finitely many", "copies"),
    ("At a real repelling cycle of period 3", "copies"),
    ("A renormalizable real parameter satisfies", "copies"),
    ("Uncountably many renormalizable real parameters", "copies"),
    ("Uncountably many real parameters in the satellite copy of period 2", "copies"),
    ("Lemma T at every real parameter of M that is not renormalizable", "copies"),
    ("Lemma T at every finitely renormalizable real parameter", "copies"),
    ("Lemma T for the puzzle of finitely many periodic or preperiodic rays if the critical point is not recurrent", "copies"),
    ("Lemma T at every parameter of M whose puzzle at the fixed point α is not renormalizable", "copies"),
    ("Lemma T at every parameter of M for which some finite graph of periodic rays", "copies"),
    ("Lemma T at every parameter of M whose puzzle periods are bounded", "copies"),
    ("Rational rays separate the critical point from every point of its orbit", "copies"),
    ("A restriction of an iterate of f_c is quadratic-like", "copies"),
    ("Lemma T at every parameter of M that is only finitely often renormalizable", "copies"),
    ("Lemma T at every parameter of M without an infinite tower of renormalizations", "copies"),
    ("The periods of the quadratic-like restrictions are bounded", "copies"),
    ("MLC is equivalent to the local connectivity of M at the parameters with an infinite tower", "copies"),
    ("The hypotheses of the theorem of Yoccoz imply", "copies"),
    ("Inner pieces stay inner over a parameter piece also", "copies"),
    ("The preimage of a saturated graph of periodic or preperiodic rays", "copies"),
    ("Finitely many preperiodic rays over a domain of parameters", "copies"),
    ("Lemma T for the puzzle of finitely many periodic and preperiodic rays", "copies"),
    ("Lemma T for a saturated puzzle of periodic and preperiodic rays", "copies"),
    ("Lemma T is tight", "nest"),
    ("The open lemmas are pairwise independent", "tower"),
    ("No Teichmüller contraction is needed", "tower"),
    ("The recursion runs on the published exponential form", "tower"),
    ("Lemma D is equivalent to an abstract period-independent threshold", "tower"),
    ("Linear escape of a renormalization orbit", "tower"),
    ("Lemma VT from a chosen virtual Julia nest", "virtual"),
    ("A constant virtual Julia nest", "virtual"),
    ("The refutation for every virtual Julia nest", "virtual"),
    ("Lemma VT is equivalent to its moduli form", "nest"),
    ("Lemma VT from the virtual phase–parameter comparison", "level"),
    ("Lemma VD1 from the stacked annuli", "stacking"),
    ("Wave 1 ·", "wave"),
    ("Foundations ·", "foundations"),
    ("Unconditional MLC", "assembly"),
)


def object_of_label(label: str) -> str | None:
    for prefix, key in MILESTONE_OBJECTS:
        if label.startswith(prefix):
            return key
    return None


# ---------------------------------------------------------------------------------------------
# Counts that the page shows.
# ---------------------------------------------------------------------------------------------

# A declaration of a Lean source without comments: a keyword at the start of a line, after the
# attributes (`@[simp]`) and the modifiers. An anonymous instance counts, as in Lean.
DECLARATION = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\][ \t]*\n?[ \t]*)*"
    r"(?:(?:noncomputable|private|protected|unsafe|partial|mutual)\s+)*"
    r"(?:theorem|lemma|def|abbrev|axiom|structure|inductive|class|instance)\s",
    re.MULTILINE,
)


def count_declarations(source: str) -> int:
    """The declarations of a Lean source: the lines of its comments, docstrings included, do
    not count, and the attributes before a keyword are read."""
    return len(DECLARATION.findall(strip_lean_comments(source)))


def declaration_counts(repo_root: Path) -> dict[str, int]:
    """The number of declarations in the files of every object (a directory entry, which ends
    with a slash, counts the files below it, except the tile modules, which are counted apart)."""
    out = {}
    for obj in OBJECTS:
        total = 0
        for module in obj.modules:
            if module.endswith("/"):
                if module != "GridTiles/":
                    for path in sorted((repo_root / "Mlc" / module).rglob("*.lean")):
                        total += count_declarations(path.read_text(encoding="utf-8"))
                continue
            path = repo_root / "Mlc" / f"{module}.lean"
            if path.exists():
                total += count_declarations(path.read_text(encoding="utf-8"))
        out[obj.key] = total
    return out


def _mobius(n: int) -> int:
    result, p = 1, 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0:
                return 0
            result = -result
        p += 1
    return -result if n > 1 else result


def _totient(n: int) -> int:
    result, m, p = n, n, 2
    while p * p <= m:
        if m % p == 0:
            while m % p == 0:
                m //= p
            result -= result // p
        p += 1
    return result - result // m if m > 1 else result


def census(max_period: int = 10) -> list[dict[str, int]]:
    """The hyperbolic components of M by period: the number of centres of exact period p is
    the sum over d | p of mu(p/d) 2^(d-1); a component is satellite when it is attached to a
    component of period q | p, q < p, with a rotation number k/r, gcd(k, r) = 1 (phi(r) of them
    for every component of period q), and primitive otherwise. The main cardioid, whose root has
    multiplier 1, is the primitive component of period 1."""
    total = {
        p: sum(_mobius(p // d) * 2 ** (d - 1) for d in range(1, p + 1) if p % d == 0)
        for p in range(1, max_period + 1)
    }
    rows = []
    for p in range(1, max_period + 1):
        satellite = sum(total[q] * _totient(p // q) for q in range(1, p) if p % q == 0)
        rows.append({"period": p, "total": total[p], "satellite": satellite,
                     "primitive": total[p] - satellite})
    return rows


# ---------------------------------------------------------------------------------------------
# Thumbnails of the fragments (numerical renderings, an illustration).
# ---------------------------------------------------------------------------------------------


def _png_rgb(pixels, quantize: int = 0) -> bytes:  # pixels: uint8 array (h, w, 3)
    """An 8-bit RGB PNG. With `quantize = q` each channel is rounded to a multiple of `q` (plus
    `q // 2`): a rendering with smooth gradients halves in size for `q = 4` and looks the same."""
    if quantize:
        pixels = (pixels // quantize) * quantize + quantize // 2
    height, width, _ = pixels.shape
    raw = b"".join(b"\x00" + pixels[row].tobytes() for row in range(height))

    def chunk(tag: bytes, data: bytes) -> bytes:
        body = tag + data
        return struct.pack(">I", len(data)) + body + struct.pack(">I", zlib.crc32(body))

    return (
        b"\x89PNG\r\n\x1a\n"
        + chunk(b"IHDR", struct.pack(">IIBBBBB", width, height, 8, 2, 0, 0, 0))
        + chunk(b"IDAT", zlib.compress(raw, 9))
        + chunk(b"IEND", b"")
    )


def _shade(count, dist, active, pixel):
    """The colours of a rendering: the boundary glows (distance estimate in pixels), the exterior
    is banded by the escape time and the interior (`active`: never escaped) is dark."""
    import numpy as np

    glow = np.exp(-(dist / pixel) / 1.6)
    band = 0.5 + 0.5 * np.sin(0.35 * np.where(count > 0, count, 0.0))
    base = np.array([13.0, 24.0, 44.0])
    tint = np.array([22.0, 52.0, 96.0])
    edge = np.array([125.0, 211.0, 252.0])
    pixels = base + band[..., None] * tint * 0.35
    pixels = pixels * (1.0 - glow[..., None]) + edge * glow[..., None]
    pixels[active] = np.array([5.0, 9.0, 18.0])
    return np.clip(pixels, 0, 255).astype(np.uint8)


def render_fragment(center: tuple[float, float], half: float, size: int = 128,
                    max_iter: int = 1500, rotation: float = 0.0, quantize: int = 0) -> bytes:
    """A PNG of the window of the parameter plane: the boundary glows (distance estimate),
    the exterior is banded by the escape time, the interior is dark. The window is the square of
    half-side `half` around `center`, turned by the angle `rotation` (radians, counterclockwise);
    `quantize` rounds the channels (see `_png_rgb`)."""
    import numpy as np

    u = np.linspace(-1.0, 1.0, size)
    v = np.linspace(1.0, -1.0, size)
    turn = half * np.exp(1j * rotation)
    c = (center[0] + 1j * center[1]) + turn * (u[None, :] + 1j * v[:, None])
    z = np.zeros_like(c)
    dz = np.zeros_like(c)
    count = np.full(c.shape, -1.0)
    dist = np.zeros(c.shape)
    active = np.ones(c.shape, dtype=bool)
    with np.errstate(all="ignore"):
        for n in range(max_iter):
            rows, cols = np.nonzero(active)
            if rows.size == 0:
                break
            zz, dd, cc = z[rows, cols], dz[rows, cols], c[rows, cols]
            dd = 2.0 * zz * dd + 1.0
            zz = zz * zz + cc
            z[rows, cols], dz[rows, cols] = zz, dd
            gone = np.abs(zz) > 1e6
            if gone.any():
                r, k = rows[gone], cols[gone]
                modulus = np.abs(zz[gone])
                count[r, k] = n + 1 - np.log2(np.log(modulus))
                slope = np.abs(dd[gone])
                dist[r, k] = np.where(
                    np.isfinite(slope) & (slope > 0),
                    0.5 * modulus * np.log(modulus) / slope,
                    0.0,
                )
                active[r, k] = False
    return _png_rgb(_shade(count, dist, active, 2.0 * half / size), quantize)


def julia_rgb(c: complex, center: complex = 0j, half: float = 2.0, size: int = 128,
              max_iter: int = 600, rotation: float = 0.0):
    """The colours (an array `size x size x 3`) of the window of the dynamical plane of
    `f_c(z) = z^2 + c`, in the style of `render_fragment`: the boundary of the filled Julia set
    glows (distance estimate), the exterior is banded by the escape time, the filled Julia set is
    dark. The window is the square of half-side `half` around `center`, turned by `rotation`."""
    import numpy as np

    u = np.linspace(-1.0, 1.0, size)
    v = np.linspace(1.0, -1.0, size)
    z = center + half * np.exp(1j * rotation) * (u[None, :] + 1j * v[:, None])
    dz = np.ones_like(z)
    count = np.full(z.shape, -1.0)
    dist = np.zeros(z.shape)
    active = np.ones(z.shape, dtype=bool)
    with np.errstate(all="ignore"):
        for n in range(max_iter):
            rows, cols = np.nonzero(active)
            if rows.size == 0:
                break
            zz, dd = z[rows, cols], dz[rows, cols]
            dd = 2.0 * zz * dd
            zz = zz * zz + c
            z[rows, cols], dz[rows, cols] = zz, dd
            gone = np.abs(zz) > 1e6
            if gone.any():
                r, k = rows[gone], cols[gone]
                modulus = np.abs(zz[gone])
                count[r, k] = n + 1 - np.log2(np.log(modulus))
                slope = np.abs(dd[gone])
                dist[r, k] = np.where(
                    np.isfinite(slope) & (slope > 0),
                    0.5 * modulus * np.log(modulus) / slope,
                    0.0,
                )
                active[r, k] = False
    return _shade(count, dist, active, 2.0 * half / size), active


def render_julia(c: complex, center: complex = 0j, half: float = 2.0, size: int = 128,
                 max_iter: int = 600, rotation: float = 0.0) -> bytes:
    """A PNG of `julia_rgb`."""
    return _png_rgb(julia_rgb(c, center, half, size, max_iter, rotation)[0])


def fragment_uri(fragment: Fragment, size: int = 128) -> str:
    png = render_fragment(fragment.center, fragment.half, size)
    return "data:image/png;base64," + base64.b64encode(png).decode("ascii")


# ---------------------------------------------------------------------------------------------
# HTML.
# ---------------------------------------------------------------------------------------------

CODE = re.compile(r"^Lemma\s+(\S+)")


def lemma_code(key: str) -> str:
    found = CODE.match(LEMMA[key].title)
    return found.group(1) if found else key


STATUS_TEXT = {
    "proved": "proved in Lean",
    "reduced": "derived in Lean from a geometric statement that is open",
    "published": "motivated by the literature and taken as a hypothesis (the bridge from the "
    "published statement to the formal one is not formalized)",
    "open": "open",
}


def lemma_chip(name: str, status: str) -> str:
    """A chip of a lemma, coloured by its status and linked to its node of the proof spine."""
    from progress_report import esc

    return (
        f'<a class="lm {status}" href="#n=lemma:{esc(name)}" '
        f'title="{esc(LEMMA[name].title)}: {esc(STATUS_TEXT[status])}">'
        f"{esc(lemma_code(name))}</a>"
    )


def chain_html(class_key: str, statuses: dict[str, str]) -> str:
    lemmas = next(chain for key, _, chain in CLASSES if key == class_key)
    chips = "".join(lemma_chip(name, statuses[name]) for name in lemmas)
    counts = {status: sum(1 for name in lemmas if statuses[name] == status) for status in STATUSES}
    bar = "".join(
        f'<span class="seg {status}" style="flex:{counts[status]}"></span>'
        for status in STATUSES
        if counts[status]
    )
    return (
        f'<div class="ty-chain"><div class="ty-bar">{bar}</div>'
        f'<div class="ty-chips">{chips}</div></div>'
    )


def tree_html(statuses: dict[str, str], resolved: str, rows_census: list[dict[str, int]]) -> str:
    from progress_report import esc, html_rich

    children: dict[str | None, list[Part]] = {}
    for part in PARTS:
        children.setdefault(part.parent, []).append(part)
    in_part: dict[str, list[Fragment]] = {}
    for fragment in FRAGMENTS:
        in_part.setdefault(fragment.part, []).append(fragment)

    def census_html() -> str:
        head = "".join(f"<th>{row['period']}</th>" for row in rows_census)

        def line(label: str, key: str) -> str:
            cells = "".join(f"<td>{row[key]}</td>" for row in rows_census)
            return f"<tr><th>{label}</th>{cells}</tr>"

        return (
            '<div class="table-wrap"><table class="ty-census"><thead><tr><th>period</th>'
            f"{head}</tr></thead><tbody>{line('components', 'total')}"
            f"{line('satellite', 'satellite')}{line('primitive', 'primitive')}</tbody></table></div>"
            '<p class="ty-text">The number of components of period p is the sum over d | p of '
            "μ(p/d) 2^(d−1); a component is satellite when it is attached to a component of "
            "a smaller period.</p>"
        )

    def node(part: Part) -> str:
        dim = (
            f'<span class="chip dim">dim {esc(part.dim)}</span>'
            if part.dim not in ("—", "")
            else ""
        )
        text = part.text
        if part.key == "interior":
            text += f" The grid resolves {resolved} of the envelope."
        extra = census_html() if part.key == "interior" else ""
        lean = f'<p class="ty-lean"><code>{esc(part.lean)}</code></p>' if part.lean else ""
        names = "".join(
            f'<span class="chip fr-chip">{esc(f.name)}</span>' for f in in_part.get(part.key, [])
        )
        chains = "".join(chain_html(key, statuses) for key in part.classes)
        kids = children.get(part.key, [])
        sub = '<ul class="ty-ul">' + "".join(node(kid) for kid in kids) + "</ul>" if kids else ""
        status = ""
        if part.classes:
            order = [
                statuses[name]
                for key in part.classes
                for name in next(chain for k, _, chain in CLASSES if k == key)
            ]
            status = next((s for s in ("open", "reduced", "published", "proved") if s in order), "")
        title = html_rich(part.title)
        if part.node:
            title = f'<a href="#n={esc(part.node)}">{title}</a>'
        brief = f'<div class="ty-brief">{html_rich(part.brief)}</div>' if part.brief else ""
        more = (
            '<details class="ty-more"><summary>more</summary>'
            f'<p class="ty-text">{html_rich(text)}</p>{extra}{lean}</details>'
        )
        return (
            f'<li class="ty-li"><div class="ty-node s-{status}" id="type-{esc(part.key)}">'
            f'<div class="ty-head"><b>{title}</b> {dim}{chains}</div>{brief}'
            f'<div class="ty-meta">{names}</div>{more}</div>{sub}</li>'
        )

    return '<div class="ty-tree"><ul class="ty-ul">' + node(PARTS[0]) + "</ul></div>"


def overall_html(statuses: dict[str, str]) -> str:
    """The statements of the programme by status, as one bar with a legend."""
    from progress_report import esc

    counts = {status: sum(1 for value in statuses.values() if value == status)
              for status in STATUSES}
    segments = "".join(
        f'<span class="seg {status}" style="flex:{counts[status]}" '
        f'title="{counts[status]} {esc(status)}">{counts[status]}</span>'
        for status in STATUSES
        if counts[status]
    )
    legend = "".join(
        f'<span class="lg"><span class="lm {status}">{counts[status]}</span>'
        f"{esc(STATUS_TEXT[status])}</span>"
        for status in STATUSES
    )
    return (
        f'<div class="ty-overall"><div class="ty-bar big">{segments}</div>'
        f'<div class="ty-legend">{legend}</div></div>'
    )


def regimes_html() -> str:
    from progress_report import esc

    items = "".join(
        f"<li><b>{esc(title)}</b>: {esc(text)}</li>" for title, text in REGIMES.values()
    )
    return f'<ul class="ty-regimes">{items}</ul>'


def fragments_html(statuses: dict[str, str]) -> str:
    from progress_report import esc, html_rich

    cards = []
    for fragment in FRAGMENTS:
        part = PART[fragment.part]
        regime = REGIMES.get(fragment.regime)
        chip = (
            f'<span class="chip">{esc(regime[0])}</span>'
            if regime
            else '<span class="chip">interior</span>'
        )
        mark = '<span class="mk"></span>' if fragment.mark else ""
        chains = ""
        for key in part.classes:
            chain = next(chain for k, _, chain in CLASSES if k == key)
            chains += "".join(lemma_chip(name, statuses[name]) for name in chain)
        cards.append(
            '<figure class="fr">'
            f'<div class="fr-img"><img alt="{esc(fragment.name)}" width="128" height="128" '
            f'src="{fragment_uri(fragment)}">{mark}</div>'
            f"<figcaption><b>{esc(fragment.name)}</b> {chip}"
            f"<small>{html_rich(fragment.where)}</small>"
            f'<span class="fr-type">{html_rich(part.title)}</span>'
            f'<span class="fr-chain">{chains}</span>'
            f'<span class="fr-note">{html_rich(fragment.note)}</span></figcaption></figure>'
        )
    return '<div class="fr-grid">' + "".join(cards) + "</div>"


def class_objects(class_key: str, usage: dict[str, set[str]]) -> set[str]:
    chain = next(chain for key, _, chain in CLASSES if key == class_key)
    return {obj for name in chain for obj in usage.get(name, ())}


def mastered_at(rows: list[dict[str, object]]) -> dict[str, int | None]:
    """The number of the first update whose milestones include one of the object."""
    first: dict[str, int | None] = {obj.key: None for obj in OBJECTS}
    for row in rows:
        for label in row["milestones"]:
            key = object_of_label(label)
            if key is not None and first[key] is None:
                first[key] = int(row["number"])
    return first


def milestone_totals(milestones) -> dict[str, int]:
    totals = {obj.key: 0 for obj in OBJECTS}
    for label, _, _ in milestones:
        key = object_of_label(label)
        if key is not None:
            totals[key] += 1
    return totals


def object_facts(
    repo_root: Path, rows: list[dict[str, object]], usage: dict[str, set[str]] | None = None
) -> dict[str, dict[str, object]]:
    """What the tables and the cards say of every object: its size, the update of its first
    milestone, and the titles of the classes whose statements depend on it (`None` without the
    dependency data)."""
    counts = declaration_counts(repo_root)
    tiles = len(list((repo_root / "Mlc" / "GridTiles").glob("*.lean")))
    first = mastered_at(rows)
    used = {key: class_objects(key, usage or {}) for key, _, _ in CLASSES}
    facts: dict[str, dict[str, object]] = {}
    for obj in OBJECTS:
        size = (
            f"{tiles:,} tile modules".replace(",", " ")
            if obj.key == "grid"
            else f"{counts[obj.key]} declarations"
        )
        classes = (
            None
            if usage is None
            else [title for key, title, _ in CLASSES if obj.key in used[key]]
        )
        facts[obj.key] = {"size": size, "first": first[obj.key], "classes": classes}
    return facts


def objects_html(
    repo_root: Path,
    rows: list[dict[str, object]],
    milestones,
    usage: dict[str, set[str]] | None = None,
) -> str:
    """The matrix of the objects and the classes whose statements depend on them."""
    from progress_report import esc, html_rich

    facts = object_facts(repo_root, rows, usage)
    class_keys = [key for key, _, _ in CLASSES]
    used = {key: class_objects(key, usage or {}) for key in class_keys}
    head = "".join(
        f'<th class="o-cls" title="{esc(title)}"><span>{esc(title.split(" (")[0])}</span></th>'
        for _, title, _ in CLASSES
    )
    body = []
    for obj in OBJECTS:
        if usage is not None and not any(obj.key in used[key] for key in class_keys):
            cells = (
                f'<td class="o-all" colspan="{len(class_keys)}">'
                "no statement of the programme depends on it</td>"
            )
        else:
            cells = "".join(
                f'<td class="o-cell{" on" if obj.key in used[key] else ""}"></td>'
                for key in class_keys
            )
        stamp = facts[obj.key]["first"]
        body.append(
            f'<tr><td class="o-name"><b>{esc(obj.title)}</b>'
            f'<span class="sub">{html_rich(obj.picture)}</span></td>'
            f'<td class="o-size">{esc(str(facts[obj.key]["size"]))}</td>'
            f'<td class="o-first">{"" if stamp is None else f"update {stamp}"}</td>{cells}</tr>'
        )
    return (
        '<div class="table-wrap"><table class="ctable otable"><thead><tr>'
        '<th>Object</th><th>Size</th><th>First</th>' + head + "</tr></thead><tbody>"
        + "".join(body) + "</tbody></table></div>"
    )


def timeline_html(rows: list[dict[str, object]], milestones) -> str:
    from progress_report import esc

    totals = milestone_totals(milestones)
    cell, gap, left, top = 15, 2, 190, 18
    width = left + len(rows) * (cell + gap) + 8
    height = top + len(OBJECTS) * (cell + gap) + 6
    parts = [
        f'<svg class="tl" viewBox="0 0 {width} {height}" role="img" '
        f'aria-label="Milestones of every object by update" preserveAspectRatio="xMinYMin meet">'
    ]
    for number in range(0, len(rows), 5):
        x = left + number * (cell + gap) + cell / 2
        parts.append(f'<text class="tl-x" x="{x:.1f}" y="11" text-anchor="middle">{number}</text>')
    for r, obj in enumerate(OBJECTS):
        y = top + r * (cell + gap)
        parts.append(f'<text class="tl-y" x="{left - 8}" y="{y + cell - 3}" text-anchor="end">'
                     f"{esc(obj.title)}</text>")
        previous = 0
        for c, row in enumerate(rows):
            have = sum(1 for label in row["milestones"] if object_of_label(label) == obj.key)
            x = left + c * (cell + gap)
            share = have / totals[obj.key] if totals[obj.key] else 0.0
            step = " step" if have > previous else ""
            previous = have
            tip = (f"Update {row['number']}: {have} of {totals[obj.key]} milestones of "
                   f"{obj.title}")
            style = f"fill-opacity:{0.12 + 0.88 * share:.2f}" if have else ""
            parts.append(
                f'<rect class="tl-c{" on" if have else ""}{step}" x="{x}" y="{y}" '
                f'width="{cell}" height="{cell}" rx="3" style="{style}">'
                f"<title>{esc(tip)}</title></rect>"
            )
    parts.append("</svg>")
    return "".join(parts)


def ladder_html() -> str:
    from progress_report import esc

    rungs = (
        (
            "2",
            "the wild part of ∂M",
            "ShishikuraDimension.dimH_wildPart_eq_two (Lean, from Shishikura's theorem)",
            "also of dimension 2: the interior of M (it has area) and the plane",
        ),
        (
            "1",
            "the skeleton: the boundaries of the hyperbolic components, countably many analytic "
            "curves (cusps at the roots of primitive components)",
            "dimH_iUnion_range_le_one (Lean)",
            "also of dimension 1: the circle of external angles and the interval of a Peano "
            "parametrization; a parametrization of ∂M by an interval is at best 1/2-Hölder "
            "(Lean: ShishikuraDimension.holder_exponent_le_half)",
        ),
        (
            "0",
            "parabolic parameters, Misiurewicz parameters and centres: countable sets",
            "Set.Countable.dimH_zero (Mathlib)",
            "also of dimension 0: the finite sets",
        ),
    )
    items = "".join(
        f'<div class="rung"><div class="rung-dim"><b>{esc(dim)}</b></div>'
        f'<div class="rung-body"><div><b>{esc(boundary)}</b><small>{esc(lean)}</small></div>'
        f'<div class="rung-other">{esc(other)}</div></div></div>'
        for dim, boundary, lean, other in rungs
    )
    return f'<div class="ladder"><div class="ladder-axis">Hausdorff dimension</div>{items}</div>'


def types_cards_html(repo_root: Path, rows: list[dict[str, object]], lean_text: str,
                     milestones, resolved: str,
                     usage: dict[str, set[str]] | None = None) -> str:
    """The cards of the page, to follow the table of the updates."""
    from fold import fold_card
    from progress_report import html_rich

    statuses = lemma_statuses(lean_text)
    summary = html_rich(
        f"The programme has {len(statuses)} statements. A statement is proved when a Lean "
        "theorem proves it, reduced when a Lean theorem derives it from a geometric statement "
        "about the level sets (which is itself open), literature-motivated when a theorem of "
        "the literature suggests it and the development takes it as a hypothesis, and open "
        "otherwise. The dictionary (which parameter has which class and tower) is a parameter "
        "of every statement, so a literature-motivated statement is a hypothesis about the "
        "dictionary; the bridge from the published theorem to this formal statement is not "
        "formalized."
    )
    if usage is None:
        usage_note = (
            "The dependency data is unavailable in this build, so no class is marked."
        )
    else:
        usage_note = (
            "A dot marks that the object holds a declaration on which a statement of the class, "
            "or the Lean theorem that reduces it, depends (computed from the dependency graph "
            "of the Lean declarations). An object without a dot lies downstream of the "
            "statements (it uses their conclusions, as the Yoccoz criterion does) or is a "
            "result on its own."
        )
    types = fold_card(
        "sec-types",
        html_rich("Types of parameters · how $M$ and its boundary are assembled"),
        f'<p class="p-foot ty-lead">{summary} The colour of a leaf is the weakest status in '
        "the chain of statements that its class needs; a class is closed when all of them are "
        "proved. A chip links to the statement in the proof spine.</p>"
        + overall_html(statuses)
        + tree_html(statuses, resolved, census(10))
        + '<p class="p-foot">The skeleton and the wild part split the boundary by dimension, '
        "and the classes split it by the renormalization of the parameter; the two splittings "
        "cross (the parabolic parameters belong to the class of the finitely renormalizable "
        "parameters, and the irrationally indifferent parameters form the class neutral). "
        "For every dictionary some class has dimension 2: a statement about the finite "
        "partition, true even for a dictionary that labels the whole boundary neutral. For the "
        "intended dictionary the class neutral lies in the skeleton, of dimension at most 1, so "
        "other classes carry the dimension, and the formalization does not say which.</p>",
        "p-types",
    )
    fragments = fold_card(
        "sec-fragments",
        html_rich("Characteristic fragments of $M$ · the existing typing"),
        '<p class="p-foot ty-lead">The names are informal and local. Each fragment is placed in '
        "the hierarchy and in one of the three regimes of the survey (§3, after Question 3.1) "
        "at the scale of its window, and the statements below it are those that its type "
        "needs. The matching is a reading of the survey. Numerical renderings: an "
        "illustration that the Lean proof does not use.</p>"
        + regimes_html()
        + fragments_html(statuses),
        "p-frag",
    )
    subsets = fold_card(
        "sec-subsets",
        html_rich("Subsets of $M$ · what the formalization adds to the fragments"),
        _subsets_body(repo_root, rows),
        "p-subsets",
    )
    objects = fold_card(
        "sec-objects",
        "New objects · what the formalization adds",
        '<p class="p-foot ty-lead">'
        + html_rich(
            "The types above are local; the objects below act across scales. Each card shows an "
            "example of the object in the parameter plane ($c$), in the dynamical plane of one "
            "polynomial ($z$), or a diagram of its model; they are numerical renderings, with "
            "schematic overlays where the caption says so, and no Lean statement uses them."
        )
        + f" {usage_note}</p>"
        + _gallery(repo_root, rows, usage)
        + fold_card(
            "sub-objects-matrix",
            "Which classes depend on which object",
            objects_html(repo_root, rows, milestones, usage),
            sub=True,
        )
        + fold_card(
            "sub-objects-timeline",
            "Timeline of the objects",
            '<p class="p-foot ty-lead">Each row is an object and each column an update; a '
            "filled square counts the milestones that the object has reached by then, and a "
            "dark outline marks an update that added one.</p>"
            '<div class="tl-wrap">' + timeline_html(rows, milestones) + "</div>",
            sub=True,
        ),
        "p-objects",
    )
    ladder = fold_card(
        "sec-ladder",
        "Dimension ladder",
        '<p class="p-foot ty-lead">The loops with which the moduli are measured have dimension at '
        "most 1, and the boundary of M has dimension 2. The extra dimension lies in the wild "
        "part, which no countable family of smooth curves removes. The grid bounds the area of "
        "the boundary and does not change the set.</p>" + ladder_html(),
        "p-ladder",
    )
    return types + fragments + subsets + objects + ladder + _necklace_card()


def _subsets_body(repo_root: Path, rows: list[dict[str, object]]) -> str:
    """The body of the card of the subsets of M that the formalization introduces; see
    `subsets.py`."""
    from subsets import subsets_html

    return subsets_html(repo_root, rows)


def _necklace_card() -> str:
    """The card of the necklace statement (figure, claims and numbers); see `necklace.py`."""
    from necklace import necklace_card_html

    return necklace_card_html()


def _gallery(repo_root: Path, rows: list[dict[str, object]],
             usage: dict[str, set[str]] | None = None) -> str:
    """The cards of the objects, one picture for each (see `gallery.py`)."""
    from gallery import Context, gallery_html

    return gallery_html(Context(repo_root, rows), object_facts(repo_root, rows, usage))


# ---------------------------------------------------------------------------------------------
# TeX.
# ---------------------------------------------------------------------------------------------


def types_tex(lean_text: str) -> str:
    """The rows of the table of the classes: the chain with the status of every statement."""
    from progress_report import tex_escape

    statuses = lemma_statuses(lean_text)
    letter = {"proved": "P", "reduced": "R", "published": "L", "open": "O"}
    lines = []
    for key, title, chain in CLASSES:
        codes = ", ".join(f"{lemma_code(name)}\\,({letter[statuses[name]]})" for name in chain)
        counts = [sum(1 for name in chain if statuses[name] == status) for status in STATUSES]
        lines.append(
            " & ".join(
                [tex_escape(title), codes.replace("′", "$'$")] + [str(n) for n in counts]
            )
            + r" \\"
        )
    return "\n".join(lines) + "\n"


def types_table_tex(lean_text: str) -> str:
    """The whole `tabularx` environment of the table of the classes: the rows are not read
    when an `\\input` stands inside the environment (LaTeX reports a misplaced `\\noalign`)."""
    return (
        r"\begin{tabularx}{\linewidth}{@{}>{\raggedright\arraybackslash}p{38mm}"
        r">{\raggedright\arraybackslash}Xcccc@{}}" "\n"
        r"\toprule" "\n"
        r"Class & Chain of statements & P & R & L & O \\" "\n"
        r"\midrule" "\n"
        + types_tex(lean_text)
        + r"\bottomrule" "\n"
        r"\end{tabularx}" "\n"
    )
