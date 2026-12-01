import Mlc.Research.Degeneration
import Mathlib

/-!
# A posteriori bounds from a compact attractor

Dudko's survey says (§3.3, §4.5) that a priori bounds are precompactness of the renormalization
orbit, and that bounds for the virtual Julia sets can be deduced *a posteriori* from a uniform
hyperbolicity of the renormalization (Question 3.1, Conjecture 3.6): the hyperbolic horseshoe is a
compact set of genuine maps with positive modulus, every orbit of interest is attracted to it, and
so the moduli of the levels stay bounded below. This module proves the point-set logic of that
sentence, for an arbitrary space `X` of maps with a modulus function `g : X → ℝ`; no dynamics and
no analytic structure is assumed.

* `exists_pos_lower_bound_of_attracted`: if `g` is lower semicontinuous, positive on the compact
  set `K`, and the sequence `z` approaches `K` (`infDist (z n) K → 0`) with `g (z n) > 0`, then
  `g ∘ z` is bounded below by a positive constant. Lower semicontinuity of the modulus at the
  attractor is what makes the statement true: the modulus cannot collapse in a neighbourhood
  of a genuine map.
* `apriori_iff_relatively_compact`: for a lower semicontinuous, positive `g` whose superlevel sets
  `{δ ≤ g}` are compact (the compactness of the space of quadratic-like maps with modulus at least
  `δ`, survey §3.2), the moduli of an orbit are bounded below exactly when the orbit lies in a compact
  set. This is "a priori bounds = precompactness".
* `WidthTower.ofModulus` and `aPrioriBounds_ofModulus_iff`: the width tower of the repository
  (`Mlc/Research/Degeneration.lean`) built from the moduli of the levels, `W_k = 1 / mod_k`, has a
  priori bounds exactly when the moduli are bounded below. `aPrioriBounds_of_attracted` combines the
  two.

What is not proved: that the renormalization of any family of maps is attracted to a compact set
(this is the hyperbolicity that is open for the Molecule), or that the modulus is lower
semicontinuous on the relevant space of maps (it is, for the quadratic-like modulus on the space
with its analytic structure, but this is not formalized). The statements are the logic of the
conditional route and say nothing yet about the Mandelbrot set itself.
-/

namespace MLC.Research.WAL

open Set Filter Topology Metric

noncomputable section

/-! ### A positive lower bound on finitely many terms -/

/-- A sequence of positive reals is bounded below on every initial segment by a positive constant. -/
theorem exists_pos_le_initial (f : ℕ → ℝ) (hf : ∀ n, 0 < f n) (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n < N, δ ≤ f n := by
  induction N with
  | zero => exact ⟨1, one_pos, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
  | succ N ih =>
    obtain ⟨δ, hδ, h⟩ := ih
    refine ⟨min δ (f N), lt_min hδ (hf N), fun n hn => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | heq
    · exact (min_le_left _ _).trans (h n hlt)
    · subst heq
      exact min_le_right _ _

/-- A positive sequence that is eventually bounded below by a positive constant is bounded below by
a positive constant. -/
theorem exists_pos_lower_bound_of_eventually {f : ℕ → ℝ} (hf : ∀ n, 0 < f n) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hev : ∀ᶠ n in atTop, δ₀ ≤ f n) : ∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ f n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  obtain ⟨δ, hδ, h⟩ := exists_pos_le_initial f hf N
  refine ⟨min δ δ₀, lt_min hδ hδ₀, fun n => ?_⟩
  by_cases hn : n < N
  · exact (min_le_left _ _).trans (h n hn)
  · exact (min_le_right _ _).trans (hN n (not_lt.mp hn))

/-! ### Attraction to a compact set of genuine maps -/

section Attractor

variable {X : Type*} [PseudoMetricSpace X]

/-- **A posteriori bounds.** If the modulus `g` is lower semicontinuous, positive on a nonempty
compact set `K` (the horseshoe), and the sequence `z` of renormalizations approaches `K`, then the
moduli `g (z n)` are bounded below by a positive constant. -/
theorem exists_pos_lower_bound_of_attracted {g : X → ℝ} (hg : LowerSemicontinuous g) {K : Set X}
    (hK : IsCompact K) (hKne : K.Nonempty) (hpos : ∀ x ∈ K, 0 < g x) {z : ℕ → X}
    (hz : Tendsto (fun n => infDist (z n) K) atTop (𝓝 0)) (hzpos : ∀ n, 0 < g (z n)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ g (z n) := by
  obtain ⟨a, haK, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hKne hK (hg.lowerSemicontinuousOn K)
  set m : ℝ := g a with hm
  have hmpos : 0 < m := hpos a haK
  have hUopen : IsOpen {x | m / 2 < g x} := hg.isOpen_preimage (m / 2)
  have hKU : K ⊆ {x | m / 2 < g x} := fun x hx =>
    lt_of_lt_of_le (half_lt_self hmpos) (isMinOn_iff.mp hmin x hx)
  obtain ⟨r, hr, hthick⟩ := hK.exists_thickening_subset_open hUopen hKU
  have hev : ∀ᶠ n in atTop, m / 2 ≤ g (z n) := by
    filter_upwards [hz.eventually (gt_mem_nhds hr)] with n hn
    have hmem : z n ∈ thickening r K := (mem_thickening_iff_infDist_lt hKne).2 hn
    exact (hthick hmem).le
  exact exists_pos_lower_bound_of_eventually hzpos (half_pos hmpos) hev

/-- The compactness of the superlevel sets of the modulus: the space of maps with modulus at
least `δ` is compact for every `δ > 0` (survey §3.2). -/
def PrecompactModulus (g : X → ℝ) : Prop := ∀ δ : ℝ, 0 < δ → IsCompact {x | δ ≤ g x}

/-- **A priori bounds are precompactness of the orbit.** If `g` is lower semicontinuous and positive
and has compact superlevel sets, the moduli of the orbit `z` are bounded below by a positive constant
exactly when the orbit lies in a compact set. -/
theorem apriori_iff_relatively_compact {g : X → ℝ} (hg : LowerSemicontinuous g) (hgpos : ∀ x, 0 < g x)
    (hpre : PrecompactModulus g) (z : ℕ → X) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ g (z n)) ↔ ∃ K : Set X, IsCompact K ∧ ∀ n, z n ∈ K := by
  constructor
  · rintro ⟨δ, hδ, h⟩
    exact ⟨{x | δ ≤ g x}, hpre δ hδ, h⟩
  · rintro ⟨K, hK, hzK⟩
    obtain ⟨a, haK, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn ⟨z 0, hzK 0⟩ hK
      (hg.lowerSemicontinuousOn K)
    exact ⟨g a, hgpos a, fun n => isMinOn_iff.mp hmin (z n) (hzK n)⟩

end Attractor

/-! ### Width towers from moduli -/

/-- The width tower of a renormalization tower from the moduli of its levels: `W_k = 1 / mod_k`
(survey (4.1)). -/
def WidthTower.ofModulus (rel : ℕ → ℕ) (two_le : ∀ k, 2 ≤ rel k) (kind : ℕ → LevelKind)
    (mod : ℕ → ℝ) (hmod : ∀ k, 0 < mod k) : WidthTower where
  rel := rel
  two_le := two_le
  kind := kind
  width k := 1 / mod k
  width_pos k := one_div_pos.mpr (hmod k)

/-- **The width tower has a priori bounds exactly when the moduli are bounded below.** -/
theorem aPrioriBounds_ofModulus_iff (rel : ℕ → ℕ) (two_le : ∀ k, 2 ≤ rel k) (kind : ℕ → LevelKind)
    (mod : ℕ → ℝ) (hmod : ∀ k, 0 < mod k) :
    (WidthTower.ofModulus rel two_le kind mod hmod).APrioriBounds ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ k, δ ≤ mod k := by
  constructor
  · rintro ⟨B, hB⟩
    have hBpos : 0 < B := lt_of_lt_of_le (one_div_pos.mpr (hmod 0)) (hB 0)
    refine ⟨1 / B, one_div_pos.mpr hBpos, fun k => ?_⟩
    have hk : 1 / mod k ≤ B := hB k
    rw [div_le_iff₀ (hmod k)] at hk
    rw [div_le_iff₀ hBpos]
    nlinarith [hmod k]
  · rintro ⟨δ, hδ, h⟩
    refine ⟨1 / δ, fun k => ?_⟩
    exact one_div_le_one_div_of_le hδ (h k)

/-- **A posteriori bounds for the width tower**: if the moduli of the levels are the values of a
lower semicontinuous positive function along a renormalization orbit that is attracted to a compact
set on which it is positive, the width tower has a priori bounds. -/
theorem aPrioriBounds_of_attracted {X : Type*} [PseudoMetricSpace X] {g : X → ℝ}
    (hg : LowerSemicontinuous g) {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    (hpos : ∀ x ∈ K, 0 < g x) {z : ℕ → X}
    (hz : Tendsto (fun n => infDist (z n) K) atTop (𝓝 0)) (hzpos : ∀ n, 0 < g (z n))
    (rel : ℕ → ℕ) (two_le : ∀ k, 2 ≤ rel k) (kind : ℕ → LevelKind) :
    (WidthTower.ofModulus rel two_le kind (fun n => g (z n)) hzpos).APrioriBounds :=
  (aPrioriBounds_ofModulus_iff rel two_le kind _ hzpos).mpr
    (exists_pos_lower_bound_of_attracted hg hK hKne hpos hz hzpos)

end

end MLC.Research.WAL
