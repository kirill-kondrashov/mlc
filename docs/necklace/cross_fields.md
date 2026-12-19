# Cross-field dictionary for the necklace statement and Problems 4.3 and 4.4

Purpose: restate the two missing statements of Dudko's survey (arXiv:2512.24171, §4.3 and §4.4),
preferably through the necklace statement, in the vocabulary of other fields, and record how the
standard methods of those fields treat the corresponding step. This file is a reading guide.
It proves nothing, and none of the cited manuscripts has been read beyond its public summary
(CONTENTS entry or abstract) unless a line says so.

## 1. Provenance rules

* `openai/math` (github.com/openai/math, Apache-2.0) is described by its own README as raw
  research data: 752 manuscripts in 380 families, about 42 % of the top-line results with a Lean
  formalization, and a warning that unformalized results may have issues. A family with a Lean link
  in `CONTENTS.md` has a formal proof of its top-line statement; this does not certify that its
  *use* in a different field is sound.
* The catalogue contains no complex-dynamics family (no Mandelbrot, Julia, renormalization or
  tuning entries). All transfers below are by analogy of method, and each is labelled as such.
* The Whitehead asphericity manuscript (arXiv:2612.22493, Bartholdi–Ionin–Kuzminskiy–Mikhailov,
  14 Dec 2026) states in its AI use statement that ChatGPT 6.3 Astra assisted the proof and the
  first draft, and that the main theorem, including the solvability theorem it relies on, was
  verified in Lean 4.

## 2. The architecture that succeeded in the Whitehead case

| Step in arXiv:2612.22493 | Content |
|---|---|
| Class of objects | Subcomplexes of contractible complexes; the proof uses three closure properties only (closed under subcomplexes, under homotopy equivalence; finite connected members of positive Euler characteristic are contractible). |
| External input | One group-theoretic theorem, Howie's conjecture on nonsingular systems over arbitrary groups (`openai/math` family 256, Lean-linked). |
| Elementary part | A hypothetical non-nullhomotopic map is brought to a combinatorial form with one vertex; a minimal counterexample is chosen; Whitehead's cut-vertex argument and an edge-splitting restrict the vertex link; counting the ends of edges gives `χ(P) ≤ 0`, against `χ(P) > 0` forced by `H₁ = 0`. |
| Verification | The elementary part and the external input are both formalized. |

The MLC programme in this repository has the same shape: a class of parameters, two external
inputs (the operational forms of Problems 4.3 and 4.4), and an elementary reduction (`Mlc/Dudko.lean`,
`Mlc/ProgrammeRoot.lean`) that is checked by Lean down to the three ground axioms. The
counting step has an analogue as well: a hypothetical non-locally-connected parameter has a
non-shrinking nest, hence a convergent sum of annulus moduli, and the Grötzsch inequality together
with the area bound opposes it. The analogy is structural, and it suggests one thing to copy:
**state each external input as a single, finitary, closure-style property**, so that the reduction
visibly uses nothing else.

## 3. Dictionary

Each row: the statement in the other field, how its standard methods proceed, the available
manuscripts, and the experiment that this repository can run.

### 3.1 Group theory: equations over groups

* **Statement.** A finite system of equations over a group `G` with nonsingular exponent matrix
  has a simultaneous solution in an overgroup of `G`; moreover `G` embeds (Howie; Kervaire's
  conjecture is the one-equation case with trivialization excluded).
* **Dictionary to MLC.** Adjoining a solution to a system ↔ completing the parameter nest by a
  *virtual* object (the virtual Molecule of Problem 4.4); the embedding of `G` ↔ the realization of
  the virtual chain in the actual parameter plane (Lemma VT, the parameter nest). The
  nonsingularity condition ↔ a nonzero eigenvalue of the renormalization at the fixed point, the
  number `ρ` of `structure.md`. The tuning monoid acts on words by substitution, and the necklace
  point is the solution of `x = τ_w(x)`.
* **Standard methods.** Adjunction by amalgamated products and HNN extensions, Magnus-type
  embedding, and inductions on the shape of the system. Their uniform feature is that the *completion is built first*
  and the embedding is proved afterwards.
* **Manuscripts.** Family 256 "Nonsingular systems of equations over arbitrary groups" (Oct 2026,
  Lean-linked) and the companion "The Kervaire theorem for groups" (Sep 2026). Not read in detail.
* **Experiment.** In `TuningWords.lean` phrase the necklace fixed point as the solution of
  an equation over the tuning monoid, then test whether the same completion-then-embedding
  order of proof gives the realization lemma for the virtual chains. Open question, with no
  evidence either way.

### 3.2 Modulus methods in quasiconformal geometry

* **Statement (for 4.3).** For satellite returns of period `q`, the annuli of the nest have
  moduli bounded below by an explicit function of `q` (the q-uniform a priori bound).
* **Necklace data.** The ratio of nested copies is `κ_{p/q} q⁻²` with `κ ∈ [0.85, 1.15]` (L1 of
  `structure.md`). Reading: the scale lost per level is polynomial in `q`.
* **Standard methods.** Grötzsch and Teichmüller inequalities, extremal length, discrete
  (combinatorial) modulus; in Cannon's conjecture, the modulus of the families of curves separating
  the quasi-spheres at each scale gives annular linear local connectivity and then a
  quasisymmetric uniformization (Bonk–Kleiner).
* **Manuscripts.** Family 246 "A Modulus Proof of Cannon's Conjecture" (Sep 2026, Lean-linked);
  family 071 "Koebe's circle-domain conjecture" (Lean-linked), whose rigidity part rests on
  removability; family 072 "Brennan's conjecture and the integral-means spectrum" (Lean-linked),
  including a strict bound for univalent functions of inverse-first-power type. Not read.
* **Experiment.** Cannon's route shows that a lower bound for an *annulus modulus family* can
  replace explicit return-map estimates. A candidate statement for the register: "the combinatorial
  modulus of the satellite nest at level `n` is at least `c q^{−a}`". Test numerically on the
  tower data with `a = 2`.

### 3.3 Univalent functions and integral means

* **Statement.** Polynomial (not exponential) control of the distortion of the first-return
  domains of near-parabolic maps in `q`.
* **Standard methods.** Koebe distortion, area theorem, the integral-means spectrum `B(t)`;
  Brennan's range `4/3 < s < 4` and the sharp `B(t) = |t| − 1` for `t ≤ −2` (family 072).
* **Relevance.** The register flags published losses of the form `p^{8p}` (entry D.2.3.A2.1); the
  data of `structure.md` show polynomial scales `q⁻², q⁻³, q⁻⁴`. A sharp univalent-function bound
  on the Koebe-type distortion of the limb parametrization could close the gap between the two.
  Untested.

### 3.4 Dynamics and parameter exclusion

* **Statement (for 4.4, phase-parameter transfer).** A positive-measure or full-nest set of
  parameters inherits the phase-space estimates of a model family.
* **Standard methods.** Parameter exclusion in the style of Jakobson and Benedicks–Carleson:
  transversality of the family, large-deviation bounds, a start-up stage. Phase-to-parameter
  transfer is the central device of Avila–Lyubich–de Melo and of Dudko–Lyubich.
* **Manuscripts.** Family 146 "Positive metric entropy for the standard map at large
  parameters" (Sep 2026) is a large-parameter statement of the same genre; family 144 concerns
  smooth ergodic dynamics. Neither was read, so their method and Lean status are unchecked.
* **Experiment.** If the standard-map argument is a parameter-exclusion scheme, compare its
  transversality constants with the transversality `|dλ/dc|` of the multiplier map at the
  centers `z^j` of the towers (computable from the data of `structure.md`).

### 3.5 Combinatorics on words and number theory

* **Statement.** The external angles of `Z_q` are fixed points of the tuning substitutions
  (automatic sequences; `q = 2` gives the Thue–Morse constant), and the centers `z^j` are algebraic
  integers (roots of Gleason polynomials) of degree growing like `q^j`.
* **Standard methods.** Mahler's method, Cobham's theorem on automatic sequences, the
  Adamczewski–Bugeaud theorem (an automatic real is rational or transcendental), the theory of
  Gleason polynomials and of their discriminants.
* **Question.** Is `Z_q` transcendental, and does `ρ_{p/q}` have a closed form in the angle? Open to
  the best of this repository's knowledge; the numerics give `κ_{1/q} → 0.99 ± 0.02`, a closed form
  of the shape `q⁻² · f(p/q)` with `f` of arithmetic character (jumps at `2/5`, `3/7`, `4/9`).

### 3.6 Algebraic topology: the counting step

* **Statement.** Minimal counterexample plus an Euler-characteristic count of ends (introduction of the
  Whitehead paper). The counterpart in the MLC reduction is a minimal parameter with a non-shrinking
  nest plus the divergent-moduli count.
* **Standard methods.** Whitehead's cut-vertex argument and the combinatorial reduction of a map
  to one vertex.
* **Experiment.** Write the reduction of `Mlc/Dudko.lean` in the Whitehead format: closure
  properties of the class of parameters, then one counting lemma. This is a restructuring of the
  existing proof, with no new mathematical content.

## 4. What to ask a specialist (priority order)

1. Does any known method give a **polynomial in `q`** modulus lower bound for the satellite nest
   (§3.2, §3.3)? The measured scale says that the truth is polynomial.
2. Can the realization of virtual chains be organized as *completion first, embedding second*
   (§3.1)? Needs a statement that is finite and closure-like.
3. Is there a closed form or an exact recursion for `ρ_{p/q}` (§3.5)?
4. Which transversality constants of the standard-map argument transfer to the multiplier map
   along towers (§3.4)?
