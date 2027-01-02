module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Challenge: the two-point criterion for the Mandelbrot set

Statements of the analytic core of the preprint *Local connectivity of the Mandelbrot set by comparing
two parameters, and prospective routes* (K. Kondrashov, working paper, version 183,
`docs/independent/main.pdf` in https://github.com/kirill-kondrashov/mlc):

* `harnack`: Harnack's inequality on the unit disc;
* `one_pair`: Lemma 2.3 (one pair), on the unit disc;
* `two_point`: criterion (3.5), for an arbitrary set `M`;
* `mset_subset_testDomain`, `testDomain_subset_ball`, `eventually_not_mem_testDomain`:
  the properties of the primitive test domains of Section 3.2;
* `two_point_mandelbrot`: criterion (3.5) for the Mandelbrot set.

## Scope

These statements do **not** assert the local connectivity of the Mandelbrot set. In the preprint,
local connectivity (Theorem 4.1) is deduced from criterion (3.5) together with inputs that are not
formalized in this project: the cited Yoccoz theorem, the cited Dudko–Lyubich theorem for
infinitely renormalizable parameters, the comparisons of Section 3.1, and the construction of the
two points `x_j`, `y_j` at bounded hyperbolic distance with `η`-separated images (Sections 3.2 and
3.3). The project `theorem41` of the same repository formalizes the construction and proves
Theorem 4.1. The paper works on a hyperbolic domain `U_s`; passing to the unit disc through a
universal covering map `π` with `g_j = Φ_j ∘ π` is the standard reduction and is not formalized.
The Lean statements take `g j 0 ∈ ∂M` as a hypothesis; in the paper it follows from `x_j ∈ ∂N_j`
by Lemma 2.4. The condition `y_s ∈ M` of the paper is not needed.
-/

@[expose] public section

open Set Metric Filter Topology Finset

namespace TwoPointCriterion

/-- The critical orbit `f_c^n(0)` of the quadratic polynomial `f_c(z) = z ^ 2 + c`. -/
def orb (c : ℂ) (n : ℕ) : ℂ := (fun z : ℂ => z ^ 2 + c)^[n] 0

/-- The Mandelbrot set: parameters with bounded critical orbit. -/
def Mset : Set ℂ := {c | Bornology.IsBounded (range (orb c))}

/-- The normalized product `B_p(c) = 2 ^ (p - 1) * ∏_{i=1}^p f_c^i(0)` (Section 3.2). -/
def Bp (p : ℕ) (c : ℂ) : ℂ := 2 ^ (p - 1) * ∏ i ∈ Icc 1 p, orb c i

/-- The primitive test domain `{‖B_p‖ < 4 ^ p}` of level `p` (Section 3.2). -/
def testDomain (p : ℕ) : Set ℂ := {c | ‖Bp p c‖ < 4 ^ p}

/-- Harnack's inequality on the unit disc for a holomorphic function with positive real part. -/
theorem harnack {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hpos : ∀ z ∈ ball (0 : ℂ) 1, 0 < (F z).re) {v : ℂ} (hv : ‖v‖ < 1) :
    (F 0).re * ((1 - ‖v‖) / (1 + ‖v‖)) ≤ (F v).re := by
  sorry

/-- **One-pair lemma** (Lemma 2.3), on the unit disc and along an arbitrary filter. The maps
`g i` are holomorphic from the unit disc to `B(0,8)`, each fixed point outside `M` is eventually
omitted, the points `v i` stay within hyperbolic distance `L` of `0` (the curvature `-1`
distance is `log ((1 + ‖v‖) / (1 - ‖v‖))`), and `g i 0 ∈ ∂M`. Then the two images merge. -/
theorem one_pair {ι : Type*} {l : Filter ι} {M : Set ℂ}
    {g : ι → ℂ → ℂ} {v : ι → ℂ} {L : ℝ}
    (hg : ∀ i, DifferentiableOn ℂ (g i) (ball 0 1))
    (hmaps : ∀ i, MapsTo (g i) (ball 0 1) (ball 0 8))
    (homit : ∀ b ∉ M, ∀ᶠ i in l, ∀ z ∈ ball (0 : ℂ) 1, g i z ≠ b)
    (hv : ∀ᶠ i in l, ‖v i‖ < 1 ∧ Real.log ((1 + ‖v i‖) / (1 - ‖v i‖)) ≤ L)
    (hx : ∀ᶠ i in l, g i 0 ∈ frontier M) :
    Tendsto (fun i => ‖g i 0 - g i (v i)‖) l (𝓝 0) := by
  sorry

/-- **Two-point criterion** (criterion (3.5)) for an arbitrary set `M`: a nested bounded
sequence `N j` whose diameter is controlled, along infinitely many `j`, by the separation of two
points at bounded hyperbolic distance shrinks to zero. -/
theorem two_point {M : Set ℂ} {N : ℕ → Set ℂ} (hN : Antitone N)
    (hbdd : Bornology.IsBounded (N 0)) {S : Set ℕ} (hS : S.Infinite)
    {g : ℕ → ℂ → ℂ} {v : ℕ → ℂ} {η L : ℝ} (hη : 0 < η)
    (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1))
    (hmaps : ∀ j, MapsTo (g j) (ball 0 1) (ball 0 8))
    (homit : ∀ b ∉ M, ∀ᶠ j in atTop, ∀ z ∈ ball (0 : ℂ) 1, g j z ≠ b)
    (hv : ∀ j ∈ S, ‖v j‖ < 1 ∧ Real.log ((1 + ‖v j‖) / (1 - ‖v j‖)) ≤ L)
    (hx : ∀ j ∈ S, g j 0 ∈ frontier M)
    (hsep : ∀ j ∈ S, η * diam (N j) ≤ ‖g j 0 - g j (v j)‖) :
    Tendsto (fun j => diam (N j)) atTop (𝓝 0) := by
  sorry

/-- The Mandelbrot set lies in every primitive test domain of level `p ≥ 1`. -/
theorem mset_subset_testDomain {p : ℕ} (hp : 1 ≤ p) : Mset ⊆ testDomain p := by
  sorry

/-- Every primitive test domain lies in `B(0,8)`. -/
theorem testDomain_subset_ball (p : ℕ) : testDomain p ⊆ ball 0 8 := by
  sorry

/-- Each parameter outside the Mandelbrot set is omitted by the test domains of large level. -/
theorem eventually_not_mem_testDomain {b : ℂ} (hb : b ∉ Mset) :
    ∀ᶠ p in atTop, ∀ c ∈ testDomain p, c ≠ b := by
  sorry

/-- **Two-point criterion for the Mandelbrot set**: criterion (3.5) with the maps taking values
in the primitive test domains of levels `p j → ∞`. -/
theorem two_point_mandelbrot {N : ℕ → Set ℂ} (hN : Antitone N)
    (hbdd : Bornology.IsBounded (N 0)) {S : Set ℕ} (hS : S.Infinite)
    {p : ℕ → ℕ} (hp : Tendsto p atTop atTop)
    {g : ℕ → ℂ → ℂ} {v : ℕ → ℂ} {η L : ℝ} (hη : 0 < η)
    (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1))
    (hmaps : ∀ j, MapsTo (g j) (ball 0 1) (testDomain (p j)))
    (hv : ∀ j ∈ S, ‖v j‖ < 1 ∧ Real.log ((1 + ‖v j‖) / (1 - ‖v j‖)) ≤ L)
    (hx : ∀ j ∈ S, g j 0 ∈ frontier Mset)
    (hsep : ∀ j ∈ S, η * diam (N j) ≤ ‖g j 0 - g j (v j)‖) :
    Tendsto (fun j => diam (N j)) atTop (𝓝 0) := by
  sorry

end TwoPointCriterion
