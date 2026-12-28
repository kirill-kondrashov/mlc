import MlcUnconditional.BalancedPoints

/-!
# Deep geodesics between intervals do not cross

For stages 4 and 7 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal, no conformal map onto a rectangle.

Let `L = [a, b]` and `L' = [c, d]` be intervals of the real line, `b < c`. A geodesic of the upper half plane with ends `x ∈ L`, `x' ∈ L'` is *deep*, with a constant `Λ ≥ 1`, if two cross ratios are large:
`Λ (c - b) (x' - x) < (b - x) (x' - c)` and `Λ (x' - x) (d - a) < (x - a) (d - x')`. So there is room for many arcs between `L` and `L'` on both sides of it.

* `ends_interleave`: two geodesics meet only if their ends interleave.
* **`not_interleave`**: for two different pairs from a family of disjoint intervals, the ends of deep geodesics do not interleave.
* **`regions_disjoint`**: so the regions `region Λ L L'` that the deep geodesics fill are disjoint for different pairs.
* `Moebius.map_region`: the regions are moved to each other by real Möbius maps. So for a covering of a surface by the half plane, the regions of the lifts of all classes of arcs are disjoint, and each of them is embedded. This is what the canonical rectangles of Thurston and Kahn are used for.
-/

open Set Metric

namespace MLC.Waves

/-- **Half circles meet only if their ends interleave.** -/
theorem ends_interleave {z : ℂ} (hz : 0 < z.im) {u v : ℝ} (huv : u < v) : u - dist z u < v - dist z v ∧ v - dist z v < u + dist z u ∧ u + dist z u < v + dist z v := by
  have e : ∀ t : ℝ, dist z t ^ 2 = (z.re - t) ^ 2 + z.im ^ 2 := fun t => by
    rw [Complex.dist_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have p : ∀ t : ℝ, |z.re - t| < dist z t := fun t => abs_lt_of_sq_lt_sq (by rw [e]; nlinarith) dist_nonneg
  have pu := abs_lt.1 (p u)
  have pv := abs_lt.1 (p v)
  have h : |dist z u - dist z v| < v - u := by
    refine abs_lt_of_sq_lt_sq ?_ (by linarith)
    -- `r s > (x - u) (x - v) + y²`
    have h1 : (z.re - u) * (z.re - v) + z.im ^ 2 < dist z u * dist z v := by
      refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg dist_nonneg dist_nonneg) ?_
      rw [mul_pow, e, e]
      nlinarith [mul_pos (pow_pos hz 2) (pow_pos (sub_pos.2 huv) 2)]
    nlinarith [e u, e v]
  have h' := abs_lt.1 h
  exact ⟨by linarith [h'.1], by linarith [pu.2, pv.1], by linarith [h'.2]⟩

/-- An interval with `a < b`, given by its ends. -/
@[ext] structure Seg where
  a : ℝ
  b : ℝ
  lt : a < b

/-- `L` is to the left of `L'`. -/
def Seg.Left (L L' : Seg) : Prop := L.b < L'.a

/-- Two intervals of a family: equal or apart. -/
def Apart (L M : Seg) : Prop := L = M ∨ L.Left M ∨ M.Left L

lemma Apart.symm {L M : Seg} (h : Apart L M) : Apart M L := by rcases h with h | h | h; exacts [.inl h.symm, .inr (.inr h), .inr (.inl h)]

/-- **A deep pair of ends.** -/
structure Deep (Λ : ℝ) (L L' : Seg) (x x' : ℝ) : Prop where
  left : L.Left L'
  mem : x ∈ Icc L.a L.b
  mem' : x' ∈ Icc L'.a L'.b
  inner : Λ * ((L'.a - L.b) * (x' - x)) < (L.b - x) * (x' - L'.a)
  outer : Λ * ((x' - x) * (L'.b - L.a)) < (x - L.a) * (L'.b - x')

variable {Λ : ℝ} {L L' M M' : Seg} {x x' y y' : ℝ}

section
variable (hΛ : 1 ≤ Λ)

/-- What is used of the two inequalities. -/
lemma Deep.bounds (h : Deep Λ L L' x x') :
    Λ * (L'.a - L.b) < L.b - x ∧ Λ * (L'.a - L.b) < x' - L'.a ∧ Λ * (x' - x) < x - L.a ∧ Λ * (x' - x) < L'.b - x' := by
  have hl : L.b < L'.a := h.left
  obtain ⟨x1, x2⟩ := h.mem
  obtain ⟨x3, x4⟩ := h.mem'
  have hxx : 0 < x' - x := by linarith
  have hda : 0 < L'.b - L.a := by have := L.lt; have := L'.lt; linarith
  have h1 := h.inner
  have h2 := h.outer
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine lt_of_mul_lt_mul_right (a := x' - x) ?_ hxx.le
    calc Λ * (L'.a - L.b) * (x' - x) = Λ * ((L'.a - L.b) * (x' - x)) := by ring
      _ < (L.b - x) * (x' - L'.a) := h1
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  · refine lt_of_mul_lt_mul_right (a := x' - x) ?_ hxx.le
    calc Λ * (L'.a - L.b) * (x' - x) = Λ * ((L'.a - L.b) * (x' - x)) := by ring
      _ < (L.b - x) * (x' - L'.a) := h1
      _ = (x' - L'.a) * (L.b - x) := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  · refine lt_of_mul_lt_mul_right (a := L'.b - L.a) ?_ hda.le
    calc Λ * (x' - x) * (L'.b - L.a) = Λ * ((x' - x) * (L'.b - L.a)) := by ring
      _ < (x - L.a) * (L'.b - x') := h2
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  · refine lt_of_mul_lt_mul_right (a := L'.b - L.a) ?_ hda.le
    calc Λ * (x' - x) * (L'.b - L.a) = Λ * ((x' - x) * (L'.b - L.a)) := by ring
      _ < (x - L.a) * (L'.b - x') := h2
      _ = (L'.b - x') * (x - L.a) := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)

lemma left_of_lt (h : Apart L M) (hne : L ≠ M) (hx : x ∈ Icc L.a L.b) (hy : y ∈ Icc M.a M.b) (hxy : x < y) : L.Left M := by
  rcases h with h | h | h
  · exact absurd h hne
  · exact h
  · have h1 : M.b < L.a := h
    exact absurd hxy (not_lt.2 (by linarith [hx.1, hy.2]))

include hΛ in
/-- **The ends of deep geodesics of different pairs do not interleave.** -/
theorem not_interleave (h : Deep Λ L L' x x') (h' : Deep Λ M M' y y') (h1 : Apart L M) (h3 : Apart L' M) (h4 : Apart L' M') (hne : ¬ (L = M ∧ L' = M')) (i1 : x < y) (i2 : y < x') (i3 : x' < y') : False := by
  obtain ⟨a1, a2, a3, a4⟩ := h.bounds
  obtain ⟨b1, b2, b3, b4⟩ := h'.bounds
  have g1 : 0 < L'.a - L.b := sub_pos.2 h.left
  have g2 : 0 < M'.a - M.b := sub_pos.2 h'.left
  have hle : ∀ {t : ℝ}, 0 ≤ t → t ≤ Λ * t := fun ht => le_mul_of_one_le_left ht hΛ
  obtain ⟨x1, x2⟩ := h.mem
  obtain ⟨x3, x4⟩ := h.mem'
  obtain ⟨y1, y2⟩ := h'.mem
  obtain ⟨y3, y4⟩ := h'.mem'
  by_cases e1 : L = M
  · -- a common left interval
    have l1 : L'.b < M'.a := left_of_lt h4 (fun e => hne ⟨e1, e⟩) h.mem' h'.mem' i3
    have e2 : L.b = M.b := by rw [e1]
    have := hle g2.le
    have := hle (show 0 ≤ x' - x by linarith)
    linarith
  have l1 : L.b < M.a := left_of_lt h1 e1 h.mem h'.mem i1
  by_cases e3 : L' = M
  · -- a common middle interval
    have e2 : L'.b = M.b := by rw [e3]
    have e4 : L'.a = M.a := by rw [e3]
    have := hle (show 0 ≤ x' - x by linarith)
    have := hle (show 0 ≤ y' - y by linarith)
    linarith
  have l2 : M.b < L'.a := left_of_lt h3.symm (Ne.symm e3) h'.mem h.mem' i2
  by_cases e4 : L' = M'
  · -- a common right interval
    have e2 : L'.a = M'.a := by rw [e4]
    have := hle g1.le
    have := hle (show 0 ≤ y' - y by linarith)
    linarith
  -- four intervals that interleave
  have l3 : L'.b < M'.a := left_of_lt h4 e4 h.mem' h'.mem' i3
  have := hle g1.le
  have := hle g2.le
  linarith

end

/-- The geodesic with the ends `x`, `x'`. -/
def geod (x x' : ℝ) : Set ℂ := {z | 0 < z.im ∧ (z.re - x) * (z.re - x') + z.im ^ 2 = 0}

/-- **The region of a pair of intervals**: the union of its deep geodesics. -/
def region (Λ : ℝ) (L L' : Seg) : Set ℂ := {z | ∃ x x', Deep Λ L L' x x' ∧ z ∈ geod x x'}

/-- A geodesic is a half circle. -/
lemma dist_of_mem_geod {z : ℂ} (h : z ∈ geod x x') (hxx : x < x') : dist z ((x + x') / 2 : ℝ) = (x' - x) / 2 := by
  have h1 : dist z ((x + x') / 2 : ℝ) ^ 2 = ((x' - x) / 2) ^ 2 := by
    rw [Complex.dist_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    linarith [h.2]
  exact (pow_left_inj₀ dist_nonneg (by linarith) two_ne_zero).1 h1

/-- Two geodesics that meet have ends that interleave, or are equal. -/
lemma interleave_of_meet {z : ℂ} (h : z ∈ geod x x') (h' : z ∈ geod y y') (hx : x < x') (hy : y < y') : (x < y ∧ y < x' ∧ x' < y') ∨ (y < x ∧ x < y' ∧ y' < x') ∨ (x = y ∧ x' = y') := by
  have d1 := dist_of_mem_geod h hx
  have d2 := dist_of_mem_geod h' hy
  rcases lt_trichotomy ((x + x') / 2) ((y + y') / 2) with hlt | heq | hlt
  · obtain ⟨i1, i2, i3⟩ := ends_interleave h.1 hlt
    rw [d1, d2] at i1 i2 i3
    exact .inl ⟨by linarith, by linarith, by linarith⟩
  · rw [heq, d2] at d1
    exact .inr (.inr ⟨by linarith, by linarith⟩)
  · obtain ⟨i1, i2, i3⟩ := ends_interleave h.1 hlt
    rw [d1, d2] at i1 i2 i3
    exact .inr (.inl ⟨by linarith, by linarith, by linarith⟩)

lemma Deep.lt (h : Deep Λ L L' x x') : x < x' := by
  have h1 : L.b < L'.a := h.left
  linarith [h.mem.2, h.mem'.1]

lemma Apart.eq_of_mem (h : Apart L M) (hx : x ∈ Icc L.a L.b) (hx' : x ∈ Icc M.a M.b) : L = M := by
  rcases h with h | h | h
  · exact h
  · exact absurd (show L.b < M.a from h) (not_lt.2 (hx'.1.trans hx.2))
  · exact absurd (show M.b < L.a from h) (not_lt.2 (hx.1.trans hx'.2))

/-- **The regions of different pairs are disjoint.** -/
theorem regions_disjoint (hΛ : 1 ≤ Λ) (h1 : Apart L M) (h2 : Apart L M') (h3 : Apart L' M) (h4 : Apart L' M') (hne : ¬ (L = M ∧ L' = M')) : Disjoint (region Λ L L') (region Λ M M') := by
  rw [disjoint_left]
  rintro z ⟨x, x', hx, hz⟩ ⟨y, y', hy, hz'⟩
  rcases interleave_of_meet hz hz' hx.lt hy.lt with ⟨i1, i2, i3⟩ | ⟨i1, i2, i3⟩ | ⟨rfl, rfl⟩
  · exact not_interleave hΛ hx hy h1 h3 h4 hne i1 i2 i3
  · exact not_interleave hΛ hy hx h1.symm h2.symm h4.symm (fun e => hne ⟨e.1.symm, e.2.symm⟩) i1 i2 i3
  · exact hne ⟨h1.eq_of_mem hx.mem hy.mem, h4.eq_of_mem hx.mem' hy.mem'⟩

/-- **Wide pairs have a large region.** The half circles around the midpoint of the gap, with radii that are large against the gap `g` and small against the shorter interval `m`, are deep. -/
theorem halfCircle_subset_region (hΛ : 1 ≤ Λ) (h : L.Left L') {r : ℝ} (h1 : 4 * Λ * (L'.a - L.b) ≤ r) (h2 : 8 * Λ * r ≤ min (L.b - L.a) (L'.b - L'.a)) :
    {z : ℂ | 0 < z.im ∧ dist z ((L.b + L'.a) / 2 : ℝ) = r} ⊆ region Λ L L' := by
  rintro z ⟨hz, hr⟩
  set g := L'.a - L.b with hg
  have hg0 : 0 < g := sub_pos.2 h
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) h1
  have m1 := h2.trans (min_le_left _ _)
  have m2 := h2.trans (min_le_right _ _)
  have q1 : r ≤ Λ * r := le_mul_of_one_le_left hr0.le hΛ
  have q2 : g ≤ Λ * g := le_mul_of_one_le_left hg0.le hΛ
  set u := (L.b + L'.a) / 2 with hu
  have e1 : L.b = u - g / 2 := by rw [hu, hg]; ring
  have e2 : L'.a = u + g / 2 := by rw [hu, hg]; ring
  refine ⟨u - r, u + r, ⟨h, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_, ?_⟩, hz, ?_⟩
  · have e3 : (L.b - (u - r)) * (u + r - L'.a) = (r - g / 2) ^ 2 := by rw [e1, e2]; ring
    have e4 : Λ * ((L'.a - L.b) * (u + r - (u - r))) = 2 * (Λ * g) * r := by rw [← hg]; ring
    rw [e3, e4]
    nlinarith
  · -- the two outer parts are at least `7 Λ r`
    set A := u - r - L.a with hA
    set B := L'.b - (u + r) with hB
    have hA' : 6 * (Λ * r) < A := by linarith
    have hB' : 6 * (Λ * r) < B := by linarith
    have e5 : Λ * ((u + r - (u - r)) * (L'.b - L.a)) = 2 * (Λ * r) * (A + B + 2 * r) := by rw [hA, hB]; ring
    rw [e5]
    have p : 0 < Λ * r := by positivity
    nlinarith [mul_pos (sub_pos.2 hA') (sub_pos.2 hB')]
  · have : dist z (u : ℂ) ^ 2 = r ^ 2 := by rw [hr]
    rw [Complex.dist_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero] at this
    linarith

/-! ### Real Möbius maps -/

/-- A real Möbius map with determinant `1`. -/
structure Moebius where
  p : ℝ
  q : ℝ
  r : ℝ
  s : ℝ
  det : p * s - q * r = 1

namespace Moebius

variable (g : Moebius)

/-- The denominator. -/
def den (x : ℝ) : ℝ := g.r * x + g.s

/-- The map on the line. -/
noncomputable def onLine (x : ℝ) : ℝ := (g.p * x + g.q) / g.den x

/-- The map on the half plane. -/
noncomputable def onPlane (z : ℂ) : ℂ := (g.p * z + g.q) / (g.r * z + g.s)

variable {g}

lemma onLine_sub {x y : ℝ} (hx : g.den x ≠ 0) (hy : g.den y ≠ 0) : g.onLine x - g.onLine y = (x - y) / (g.den x * g.den y) := by
  have h := g.det
  rw [onLine, onLine, div_sub_div _ _ hx hy]
  congr 1
  simp only [den]
  linear_combination (x - y) * h

lemma den_ne {z : ℂ} (hz : 0 < z.im) : (g.r * z + g.s : ℂ) ≠ 0 := fun h => by
  have h1 := congrArg Complex.im h
  have h2 := congrArg Complex.re h
  simp at h1 h2
  have h3 : g.r = 0 := h1.resolve_right hz.ne'
  have h4 := g.det
  rw [h3] at h2 h4
  simp at h2
  rw [h2] at h4
  simp at h4

lemma onPlane_sub {x : ℝ} {z : ℂ} (hz : 0 < z.im) (hx : g.den x ≠ 0) : g.onPlane z - g.onLine x = (z - x) / ((g.r * z + g.s) * (g.den x : ℂ)) := by
  have h : ((g.p * g.s - g.q * g.r : ℝ) : ℂ) = 1 := by rw [g.det]; simp
  push_cast at h
  have hx' : (g.den x : ℂ) ≠ 0 := by exact_mod_cast hx
  rw [onPlane, onLine, Complex.ofReal_div, div_sub_div _ _ (den_ne hz) hx']
  congr 1
  simp only [den]; push_cast
  linear_combination (z - x) * h

lemma onPlane_im {z : ℂ} (hz : 0 < z.im) : 0 < (g.onPlane z).im := by
  have h := g.det
  have h0 := Complex.normSq_pos.2 (den_ne (g := g) hz)
  have : (g.onPlane z).im = z.im / Complex.normSq (g.r * z + g.s) := by
    rw [onPlane, Complex.div_im]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.mul_re, zero_mul, add_zero, sub_zero]
    rw [← sub_div]; congr 1
    linear_combination z.im * h
  rw [this]; positivity

/-- A geodesic by one real part. -/
lemma mem_geod_iff {x x' : ℝ} {z : ℂ} : z ∈ geod x x' ↔ 0 < z.im ∧ ((z - x) * (starRingEnd ℂ) (z - x')).re = 0 := by
  simp only [geod, mem_ofPred_eq, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  refine and_congr_right fun _ => ?_
  rw [show (z.re - x) * (z.re - x') - z.im * -z.im = (z.re - x) * (z.re - x') + z.im ^ 2 by ring]

lemma map_geod {x x' : ℝ} {z : ℂ} (hz : z ∈ geod x x') (hx : g.den x ≠ 0) (hx' : g.den x' ≠ 0) : g.onPlane z ∈ geod (g.onLine x) (g.onLine x') := by
  rw [mem_geod_iff] at hz ⊢
  refine ⟨onPlane_im hz.1, ?_⟩
  rw [onPlane_sub hz.1 hx, onPlane_sub hz.1 hx', map_div₀, div_mul_div_comm]
  have e : (g.r * z + g.s) * (g.den x : ℂ) * (starRingEnd ℂ) ((g.r * z + g.s) * (g.den x' : ℂ)) = ((Complex.normSq (g.r * z + g.s) * (g.den x * g.den x') : ℝ) : ℂ) := by
    rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul, ← Complex.mul_conj]; push_cast; ring
  rw [e, Complex.div_ofReal_re, hz.2, zero_div]

/-- A map without a pole in an interval is increasing there. -/
def Fits (g : Moebius) (L : Seg) : Prop := (∀ x ∈ Icc L.a L.b, 0 < g.den x) ∨ ∀ x ∈ Icc L.a L.b, g.den x < 0

lemma Fits.mul_pos {L : Seg} (h : Fits g L) {x y : ℝ} (hx : x ∈ Icc L.a L.b) (hy : y ∈ Icc L.a L.b) : 0 < g.den x * g.den y := by
  rcases h with h | h
  · exact _root_.mul_pos (h x hx) (h y hy)
  · exact mul_pos_of_neg_of_neg (h x hx) (h y hy)

lemma Fits.ne {L : Seg} (h : Fits g L) {x : ℝ} (hx : x ∈ Icc L.a L.b) : g.den x ≠ 0 := by
  rcases h with h | h
  · exact (h x hx).ne'
  · exact (h x hx).ne

lemma Fits.mono {L : Seg} (h : Fits g L) {x y : ℝ} (hx : x ∈ Icc L.a L.b) (hy : y ∈ Icc L.a L.b) (hxy : x ≤ y) : g.onLine x ≤ g.onLine y := by
  have h1 := onLine_sub (h.ne hy) (h.ne hx)
  have h2 : 0 ≤ (y - x) / (g.den y * g.den x) := div_nonneg (sub_nonneg.2 hxy) (h.mul_pos hy hx).le
  linarith

lemma left_mem (L : Seg) : L.a ∈ Icc L.a L.b := ⟨le_rfl, L.lt.le⟩
lemma right_mem (L : Seg) : L.b ∈ Icc L.a L.b := ⟨L.lt.le, le_rfl⟩

/-- The image of an interval. -/
noncomputable def seg {L : Seg} (h : Fits g L) : Seg where
  a := g.onLine L.a
  b := g.onLine L.b
  lt := by
    have h1 := onLine_sub (h.ne (right_mem L)) (h.ne (left_mem L))
    have h2 : 0 < (L.b - L.a) / (g.den L.b * g.den L.a) := div_pos (sub_pos.2 L.lt) (h.mul_pos (right_mem L) (left_mem L))
    linarith

lemma seg_mem {L : Seg} (h : Fits g L) {x : ℝ} (hx : x ∈ Icc L.a L.b) : g.onLine x ∈ Icc (seg h).a (seg h).b :=
  ⟨h.mono (left_mem L) hx hx.1, h.mono hx (right_mem L) hx.2⟩

/-- **The regions are moved to each other by real Möbius maps.** The order of the two intervals can change. -/
theorem map_region {L L' : Seg} (h : Fits g L) (h' : Fits g L') {z : ℂ} (hz : z ∈ region Λ L L') : g.onPlane z ∈ region Λ (seg h) (seg h') ∨ g.onPlane z ∈ region Λ (seg h') (seg h) := by
  obtain ⟨x, x', hd, hg⟩ := hz
  have hgeo := map_geod (g := g) hg (h.ne hd.mem) (h'.ne hd.mem')
  have hl : L.b < L'.a := hd.left
  have hxx := hd.lt
  have na := h.ne (left_mem L)
  have nb := h.ne (right_mem L)
  have nc := h'.ne (left_mem L')
  have nd := h'.ne (right_mem L')
  have nx := h.ne hd.mem
  have nx' := h'.ne hd.mem'
  -- the sign of the product of the denominators
  have hsign : 0 < g.den x * g.den x' ∨ g.den x * g.den x' < 0 := (mul_ne_zero nx nx').lt_or_gt.symm
  have key : ∀ {y y' : ℝ}, y ∈ Icc L.a L.b → y' ∈ Icc L'.a L'.b → 0 < (g.den y * g.den y') * (g.den x * g.den x') := fun {y y'} hy hy' => by
    have := _root_.mul_pos (h.mul_pos hy hd.mem) (h'.mul_pos hy' hd.mem')
    linarith [show (g.den y * g.den x) * (g.den y' * g.den x') = (g.den y * g.den y') * (g.den x * g.den x') by ring]
  have bc := key (right_mem L) (left_mem L')
  have ad := key (left_mem L) (right_mem L')
  have bx := h.mul_pos (right_mem L) hd.mem
  have ax := h.mul_pos (left_mem L) hd.mem
  have cx := h'.mul_pos (left_mem L') hd.mem'
  have dx := h'.mul_pos (right_mem L') hd.mem'
  have inner' : Λ * ((g.onLine L'.a - g.onLine L.b) * (g.onLine x' - g.onLine x)) < (g.onLine L.b - g.onLine x) * (g.onLine x' - g.onLine L'.a) := by
    rw [onLine_sub nc nb, onLine_sub nx' nx, onLine_sub nb nx, onLine_sub nx' nc, div_mul_div_comm, div_mul_div_comm, ← mul_div_assoc]
    rw [show g.den L'.a * g.den L.b * (g.den x' * g.den x) = g.den L.b * g.den x * (g.den x' * g.den L'.a) by ring]
    exact div_lt_div_of_pos_right hd.inner (_root_.mul_pos bx (by rw [mul_comm]; exact cx))
  have outer' : Λ * ((g.onLine x' - g.onLine x) * (g.onLine L'.b - g.onLine L.a)) < (g.onLine x - g.onLine L.a) * (g.onLine L'.b - g.onLine x') := by
    rw [onLine_sub nd na, onLine_sub nx' nx, onLine_sub nx na, onLine_sub nd nx', div_mul_div_comm, div_mul_div_comm, ← mul_div_assoc]
    rw [show g.den x' * g.den x * (g.den L'.b * g.den L.a) = g.den x * g.den L.a * (g.den L'.b * g.den x') by ring]
    exact div_lt_div_of_pos_right hd.outer (_root_.mul_pos (by rw [mul_comm]; exact ax) dx)
  rcases hsign with hs | hs
  · -- the order is kept
    left
    refine ⟨g.onLine x, g.onLine x', ⟨?_, seg_mem h hd.mem, seg_mem h' hd.mem', inner', outer'⟩, hgeo⟩
    have h1 := onLine_sub nc nb
    have h2 : 0 < (L'.a - L.b) / (g.den L'.a * g.den L.b) := div_pos (sub_pos.2 hl) (by rw [mul_comm]; exact pos_of_mul_pos_left bc hs.le)
    change g.onLine L.b < g.onLine L'.a
    linarith
  · -- the order is reversed
    right
    refine ⟨g.onLine x', g.onLine x, ⟨?_, seg_mem h' hd.mem', seg_mem h hd.mem, ?_, ?_⟩, ?_⟩
    · have h1 := onLine_sub nd na
      have h2 : (L'.b - L.a) / (g.den L'.b * g.den L.a) < 0 := div_neg_of_pos_of_neg (by linarith [L.lt, L'.lt]) (by
        rw [mul_comm]
        by_contra hge
        exact absurd ad (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (not_lt.1 hge) hs.le)))
      change g.onLine L'.b < g.onLine L.a
      linarith
    · change Λ * ((g.onLine L.a - g.onLine L'.b) * (g.onLine x - g.onLine x')) < (g.onLine L'.b - g.onLine x') * (g.onLine x - g.onLine L.a)
      linarith [outer', show Λ * ((g.onLine L.a - g.onLine L'.b) * (g.onLine x - g.onLine x')) = Λ * ((g.onLine x' - g.onLine x) * (g.onLine L'.b - g.onLine L.a)) by ring, mul_comm (g.onLine L'.b - g.onLine x') (g.onLine x - g.onLine L.a)]
    · change Λ * ((g.onLine x - g.onLine x') * (g.onLine L.b - g.onLine L'.a)) < (g.onLine x' - g.onLine L'.a) * (g.onLine L.b - g.onLine x)
      linarith [inner', show Λ * ((g.onLine x - g.onLine x') * (g.onLine L.b - g.onLine L'.a)) = Λ * ((g.onLine L'.a - g.onLine L.b) * (g.onLine x' - g.onLine x)) by ring, mul_comm (g.onLine x' - g.onLine L'.a) (g.onLine L.b - g.onLine x)]
    · refine ⟨hgeo.1, ?_⟩
      have := hgeo.2
      linarith [mul_comm ((g.onPlane z).re - g.onLine x) ((g.onPlane z).re - g.onLine x')]

end Moebius

end MLC.Waves
