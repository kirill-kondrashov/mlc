import MlcUnconditional.MarkedIntervals

/-!
# The common perpendicular of two intervals

For stages 4 and 7 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal.

Every class of arcs, that is a pair of disjoint intervals `[a, b]`, `[c, d]` of the line, has a canonical representative: the geodesic that is perpendicular to the geodesics `(a, b)` and `(c, d)`. Its ends `x`, `x'` are harmonic with respect to both pairs of ends: `(x - a)(x' - b) + (x - b)(x' - a) = 0`, and the same for `c`, `d`.

* `exists_ortho`, `Ortho.unique`: it exists and is unique; the centre is `(c d - a b) / (c + d - a - b)`.
* `Links`: two pairs of points of the line separate each other, by the sign of one product, without an order; `links_moved`: real Möbius maps keep this.
* **`Ortho.not_links`**: the perpendiculars of two different pairs of intervals do not cross, if the four intervals do not separate each other. Common intervals are allowed.
* `Moebius.map_ortho`: real Möbius maps move perpendiculars to perpendiculars.
* **`eq_of_orthoArcs_meet`**: so for a covering with marks, the perpendiculars of the classes are disjoint simple arcs in the surface, as soon as the classes can be drawn disjoint.
-/

open Set Metric

namespace MLC.Waves

noncomputable section

/-- The ends of the common perpendicular. -/
structure Ortho (L L' : Seg) (x x' : ℝ) : Prop where
  left : L.Left L'
  mem : x ∈ Ioo L.a L.b
  mem' : x' ∈ Ioo L'.a L'.b
  harm : (x - L.a) * (x' - L.b) + (x - L.b) * (x' - L.a) = 0
  harm' : (x - L'.a) * (x' - L'.b) + (x - L'.b) * (x' - L'.a) = 0

variable {L L' M M' : Seg} {x x' y y' : ℝ}

theorem exists_ortho (h : L.Left L') : ∃ x x', Ortho L L' x x' := by
  have h1 := L.lt
  have h2 := L'.lt
  have h3 : L.b < L'.a := h
  set a := L.a
  set b := L.b
  set c := L'.a
  set d := L'.b
  have hs : 0 < c + d - a - b := by linarith
  set u := (c * d - a * b) / (c + d - a - b) with hu
  have hu1 : u * (c + d - a - b) = c * d - a * b := div_mul_cancel₀ _ hs.ne'
  have ub : b < u := by
    rw [hu, lt_div_iff₀ hs]; nlinarith [mul_pos (sub_pos.2 h3) (by linarith : (0 : ℝ) < d - b)]
  have uc : u < c := by
    rw [hu, div_lt_iff₀ hs]; nlinarith [mul_pos (sub_pos.2 h3) (by linarith : (0 : ℝ) < c - a)]
  have hp : 0 < (u - a) * (u - b) := mul_pos (by linarith) (by linarith)
  set r := Real.sqrt ((u - a) * (u - b)) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hp
  have hr2 : r ^ 2 = (u - a) * (u - b) := Real.sq_sqrt hp.le
  have hr2' : r ^ 2 = (c - u) * (d - u) := by rw [hr2]; linear_combination hu1
  have r1 : u - b < r := lt_of_pow_lt_pow_left₀ 2 hr0.le (by rw [hr2]; nlinarith)
  have r2 : r < u - a := lt_of_pow_lt_pow_left₀ 2 (by linarith) (by rw [hr2]; nlinarith)
  have r3 : c - u < r := lt_of_pow_lt_pow_left₀ 2 hr0.le (by rw [hr2']; nlinarith)
  have r4 : r < d - u := lt_of_pow_lt_pow_left₀ 2 (by linarith) (by rw [hr2']; nlinarith)
  exact ⟨u - r, u + r, h, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linear_combination (-2 : ℝ) * hr2, by linear_combination (-2 : ℝ) * hr2'⟩

lemma Ortho.lt (h : Ortho L L' x x') : x < x' := by
  have h1 : L.b < L'.a := h.left
  linarith [h.mem.2, h.mem'.1]

/-- The first end is nearer to the other interval than the midpoint. -/
lemma Ortho.half (h : Ortho L L' x x') : L.a + L.b < 2 * x ∧ 2 * x' < L'.a + L'.b := by
  have h0 : L.b < L'.a := h.left
  obtain ⟨m1, m2⟩ := h.mem
  obtain ⟨m3, m4⟩ := h.mem'
  constructor
  · have h1 := h.harm
    by_contra hno
    have h2 : (x - L.a) * (x' - L.b) < (L.b - x) * (x' - L.a) := by
      calc (x - L.a) * (x' - L.b) ≤ (L.b - x) * (x' - L.b) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ < _ := mul_lt_mul_of_pos_left (by linarith [L.lt]) (by linarith)
    linarith
  · have h1 := h.harm'
    by_contra hno
    have h2 : (L'.b - x') * (L'.a - x) < (x' - L'.a) * (L'.b - x) := by
      calc (L'.b - x') * (L'.a - x) ≤ (x' - L'.a) * (L'.a - x) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ < _ := mul_lt_mul_of_pos_left (by linarith [L'.lt]) (by linarith)
    linarith

/-- For a common left interval the ends are ordered in opposite ways. -/
lemma Ortho.anti (h : Ortho L L' x x') (h' : Ortho L M' y y') (hxy : x < y) : y' < x' := by
  have h1 := h.harm
  have h2 := h'.harm
  have a1 : L.b < x' := lt_trans (show L.b < L'.a from h.left) h.mem'.1
  have a2 : L.b < y' := lt_trans (show L.b < M'.a from h'.left) h'.mem'.1
  -- the difference of the two relations
  have e : (x' - y') * ((x - L.a) + (x - L.b)) = (y - x) * ((y' - L.b) + (y' - L.a)) := by linear_combination h1 - h2
  have p1 : 0 < (y - x) * ((y' - L.b) + (y' - L.a)) := mul_pos (by linarith) (by linarith [L.lt])
  have p2 : 0 < (x - L.a) + (x - L.b) := by linarith [h.half.1]
  rw [← e] at p1
  linarith [pos_of_mul_pos_left p1 p2.le]

/-- For a common right interval too. -/
lemma Ortho.anti' (h : Ortho L L' x x') (h' : Ortho M L' y y') (hxy : x' < y') : y < x := by
  have h1 := h.harm'
  have h2 := h'.harm'
  have a1 : x < L'.a := lt_trans h.mem.2 (show L.b < L'.a from h.left)
  have a2 : y < L'.a := lt_trans h'.mem.2 (show M.b < L'.a from h'.left)
  have e : (x - y) * ((L'.b - y') + (L'.a - y')) = (y' - x') * ((L'.a - x) + (L'.b - x)) := by linear_combination h2 - h1
  have p1 : 0 < (y' - x') * ((L'.a - x) + (L'.b - x)) := mul_pos (by linarith) (by linarith [L'.lt])
  have p2 : 0 < (L'.b - y') + (L'.a - y') := by linarith [h'.half.2]
  rw [← e] at p1
  linarith [pos_of_mul_pos_left p1 p2.le]

theorem Ortho.unique (h : Ortho L L' x x') (h' : Ortho L L' y y') : x = y ∧ x' = y' := by
  have h0 : L.b < L'.a := h.left
  have a1 := L.lt
  have a2 := L'.lt
  have h1 := h.harm
  have h2 := h.harm'
  have h3 := h'.harm
  have h4 := h'.harm'
  -- the sum and the product are determined
  have e1 : x + x' = y + y' := by
    have : (x + x' - (y + y')) * (L'.a + L'.b - L.a - L.b) = 0 := by linear_combination h1 - h2 - h3 + h4
    have h5 := (mul_eq_zero.1 this).resolve_right (by linarith)
    linarith
  have e2 : x * x' = y * y' := by linear_combination (1 / 2 : ℝ) * h1 - (1 / 2 : ℝ) * h3 + (L.a + L.b) / 2 * e1
  have e3 : (x - y) * (x - y') = 0 := by linear_combination x * e1 - e2
  have e4 : x = y := by
    rcases mul_eq_zero.1 e3 with h5 | h5
    · linarith
    · linarith [h.mem.2, h'.mem'.1]
  exact ⟨e4, by linarith⟩

/-- **Two pairs of points separate each other.** -/
def Links (x x' y y' : ℝ) : Prop := (x - y) * (x' - y') * ((x - y') * (x' - y)) < 0

lemma links_of_lt (h1 : x < y) (h2 : y < x') (h3 : x' < y') : Links x x' y y' := by
  have p1 : 0 < (y - x) * (y' - x') := mul_pos (by linarith) (by linarith)
  have p2 : 0 < (y' - x) * (x' - y) := mul_pos (by linarith) (by linarith)
  have := mul_pos p1 p2
  rw [Links]; linarith [show (x - y) * (x' - y') * ((x - y') * (x' - y)) = -((y - x) * (y' - x') * ((y' - x) * (x' - y))) by ring]

lemma Links.symm (h : Links x x' y y') : Links y y' x x' := by rw [Links] at h ⊢; linarith [show (y - x) * (y' - x') * ((y - x') * (y' - x)) = (x - y) * (x' - y') * ((x - y') * (x' - y)) by ring]
lemma Links.swap (h : Links x x' y y') : Links x' x y y' := by rw [Links] at h ⊢; linarith [show (x' - y) * (x - y') * ((x' - y') * (x - y)) = (x - y) * (x' - y') * ((x - y') * (x' - y)) by ring]
lemma Links.swap' (h : Links x x' y y') : Links x x' y' y := h.symm.swap.symm

/-- In order, this is interleaving. -/
lemma Links.lt_or (h : Links x x' y y') (hx : x < x') (hy : y < y') : (x < y ∧ y < x' ∧ x' < y') ∨ (y < x ∧ x < y' ∧ y' < x') := by
  rw [Links] at h
  by_contra hno
  push Not at hno
  obtain ⟨n1, n2⟩ := hno
  refine absurd h (not_lt.2 ?_)
  rcases lt_trichotomy x y with a | a | a
  · rcases le_or_gt x' y with b | b
    · -- all of the first pair on the left
      have := mul_nonneg (mul_nonneg (sub_nonneg.2 a.le) (by linarith : 0 ≤ y' - x')) (mul_nonneg (by linarith : 0 ≤ y' - x) (sub_nonneg.2 b))
      linarith [show (x - y) * (x' - y') * ((x - y') * (x' - y)) = (y - x) * (y' - x') * ((y' - x) * (y - x')) by ring]
    · have c := n1 a b
      have := mul_nonneg (mul_nonneg (sub_nonneg.2 a.le) (sub_nonneg.2 c)) (mul_nonneg (by linarith : 0 ≤ y' - x) (sub_nonneg.2 b.le))
      linarith [show (x - y) * (x' - y') * ((x - y') * (x' - y)) = (y - x) * (x' - y') * ((y' - x) * (x' - y)) by ring]
  · rw [a]; simp
  · rcases le_or_gt y' x with b | b
    · have := mul_nonneg (mul_nonneg (sub_nonneg.2 a.le) (by linarith : 0 ≤ x' - y')) (mul_nonneg (sub_nonneg.2 b) (by linarith : 0 ≤ x' - y))
      linarith
    · have c := n2 a b
      have := mul_nonneg (mul_nonneg (sub_nonneg.2 a.le) (sub_nonneg.2 c)) (mul_nonneg (sub_nonneg.2 b.le) (by linarith : 0 ≤ x' - y))
      linarith [show (x - y) * (x' - y') * ((x - y') * (x' - y)) = (x - y) * (y' - x') * ((y' - x) * (x' - y)) by ring]

/-- **Real Möbius maps keep this.** -/
lemma links_moved {g : Moebius} (hx : g.den x ≠ 0) (hx' : g.den x' ≠ 0) (hy : g.den y ≠ 0) (hy' : g.den y' ≠ 0) : Links (g.onLine x) (g.onLine x') (g.onLine y) (g.onLine y') ↔ Links x x' y y' := by
  rw [Links, Links, Moebius.onLine_sub hx hy, Moebius.onLine_sub hx' hy', Moebius.onLine_sub hx hy', Moebius.onLine_sub hx' hy]
  have e : (x - y) / (g.den x * g.den y) * ((x' - y') / (g.den x' * g.den y')) * ((x - y') / (g.den x * g.den y') * ((x' - y) / (g.den x' * g.den y))) = (x - y) * (x' - y') * ((x - y') * (x' - y)) / (g.den x * g.den x' * g.den y * g.den y') ^ 2 := by
    field_simp
  have hp : 0 < (g.den x * g.den x' * g.den y * g.den y') ^ 2 := by positivity
  rw [e, div_lt_iff₀ hp, zero_mul]

/-- **Perpendiculars do not cross**, if the intervals do not separate each other. -/
theorem Ortho.not_links (h : Ortho L L' x x') (h' : Ortho M M' y y') (h1 : Apart L M) (h2 : Apart L M') (h3 : Apart L' M) (h4 : Apart L' M') (hni : L ≠ M → L ≠ M' → L' ≠ M → L' ≠ M' → ¬ Links x x' y y') : ¬ Links x x' y y' := by
  have key : ∀ {L L' M M' : Seg} {x x' y y' : ℝ}, Ortho L L' x x' → Ortho M M' y y' → Apart L M → Apart L' M → Apart L' M' → (L ≠ M → L ≠ M' → L' ≠ M → L' ≠ M' → ¬ Links x x' y y') → x < y → y < x' → x' < y' → False := by
    intro L L' M M' x x' y y' h h' h1 h3 h4 hni i1 i2 i3
    by_cases e1 : L = M
    · subst e1; linarith [h.anti h' i1]
    by_cases e4 : L' = M'
    · subst e4; linarith [h.anti' h' i3]
    by_cases e3 : L' = M
    · subst e3; linarith [h.half.2, h'.half.1]
    have e2 : L ≠ M' := fun e => by
      have a1 : L.b < L'.a := h.left
      have a2 : M.b < M'.a := h'.left
      have a3 := h.mem.2; have a4 := h'.mem'.1; have a5 := h.mem'.1
      rw [← e] at a4
      -- `y'` would lie in `L`, on the left of `x'`
      have := h'.mem'.2; rw [← e] at this
      linarith
    exact hni e1 e2 e3 e4 (links_of_lt i1 i2 i3)
  intro hl
  rcases hl.lt_or h.lt h'.lt with ⟨i1, i2, i3⟩ | ⟨i1, i2, i3⟩
  · exact key h h' h1 h3 h4 hni i1 i2 i3
  · exact key h' h h1.symm h2.symm h4.symm (fun a b c d e => hni (Ne.symm a) (Ne.symm c) (Ne.symm b) (Ne.symm d) e.symm) i1 i2 i3

/-- Geodesics that meet link their ends, or are equal. -/
lemma links_of_meet {z : ℂ} (h : z ∈ geod x x') (h' : z ∈ geod y y') (hx : x < x') (hy : y < y') : Links x x' y y' ∨ (x = y ∧ x' = y') := by
  rcases interleave_of_meet h h' hx hy with ⟨a, b, c⟩ | ⟨a, b, c⟩ | h
  · exact .inl (links_of_lt a b c)
  · exact .inl (links_of_lt a b c).symm
  · exact .inr h

/-- **Real Möbius maps move perpendiculars to perpendiculars.** -/
theorem Moebius.map_ortho {g : Moebius} (h : g.Fits L) (h' : g.Fits L') (ho : Ortho L L' x x') : Ortho (Moebius.seg h) (Moebius.seg h') (g.onLine x) (g.onLine x') ∨ Ortho (Moebius.seg h') (Moebius.seg h) (g.onLine x') (g.onLine x) := by
  have hx := Ioo_subset_Icc_self ho.mem
  have hx' := Ioo_subset_Icc_self ho.mem'
  have nx := h.ne hx
  have nx' := h'.ne hx'
  have na := h.ne (left_mem L)
  have nb := h.ne (right_mem L)
  have nc := h'.ne (left_mem L')
  have nd := h'.ne (right_mem L')
  have smono : ∀ {A : Seg} (hA : g.Fits A) {s t : ℝ}, s ∈ Icc A.a A.b → t ∈ Icc A.a A.b → s < t → g.onLine s < g.onLine t := fun {A} hA {s t} hs ht hst =>
    lt_of_le_of_ne (hA.mono hs ht hst.le) fun e => hst.ne (Moebius.onLine_inj (hA.ne hs) (hA.ne ht) e)
  have m1 : g.onLine x ∈ Ioo (Moebius.seg h).a (Moebius.seg h).b := ⟨smono h (left_mem L) hx ho.mem.1, smono h hx (right_mem L) ho.mem.2⟩
  have m2 : g.onLine x' ∈ Ioo (Moebius.seg h').a (Moebius.seg h').b := ⟨smono h' (left_mem L') hx' ho.mem'.1, smono h' hx' (right_mem L') ho.mem'.2⟩
  have r1 : (g.onLine x - g.onLine L.a) * (g.onLine x' - g.onLine L.b) + (g.onLine x - g.onLine L.b) * (g.onLine x' - g.onLine L.a) = 0 := by
    rw [onLine_sub nx na, onLine_sub nx' nb, onLine_sub nx nb, onLine_sub nx' na]
    have e : (x - L.a) / (g.den x * g.den L.a) * ((x' - L.b) / (g.den x' * g.den L.b)) + (x - L.b) / (g.den x * g.den L.b) * ((x' - L.a) / (g.den x' * g.den L.a)) = ((x - L.a) * (x' - L.b) + (x - L.b) * (x' - L.a)) / (g.den x * g.den L.a * (g.den x' * g.den L.b)) := by field_simp
    rw [e, ho.harm, zero_div]
  have r2 : (g.onLine x - g.onLine L'.a) * (g.onLine x' - g.onLine L'.b) + (g.onLine x - g.onLine L'.b) * (g.onLine x' - g.onLine L'.a) = 0 := by
    rw [onLine_sub nx nc, onLine_sub nx' nd, onLine_sub nx nd, onLine_sub nx' nc]
    have e : (x - L'.a) / (g.den x * g.den L'.a) * ((x' - L'.b) / (g.den x' * g.den L'.b)) + (x - L'.b) / (g.den x * g.den L'.b) * ((x' - L'.a) / (g.den x' * g.den L'.a)) = ((x - L'.a) * (x' - L'.b) + (x - L'.b) * (x' - L'.a)) / (g.den x * g.den L'.a * (g.den x' * g.den L'.b)) := by field_simp
    rw [e, ho.harm', zero_div]
  -- the images are disjoint, since the map is injective
  have hc : ∀ {A : Seg} (hA : g.Fits A) {t : ℝ}, t ∈ Icc (Moebius.seg hA).a (Moebius.seg hA).b → ∃ s ∈ Icc A.a A.b, g.onLine s = t := fun {A} hA {t} ht => by
    have h1 : ContinuousOn g.onLine (Icc A.a A.b) := fun s hs => (continuousAt_onLine (hA.ne hs)).continuousWithinAt
    exact intermediate_value_Icc A.lt.le h1 ht
  have hl : L.b < L'.a := ho.left
  rcases apart_of_disjoint (L := Moebius.seg h) (M := Moebius.seg h') (fun t ht ht' => by
    obtain ⟨s, hs, e⟩ := hc h ht
    obtain ⟨s', hs', e'⟩ := hc h' ht'
    have := Moebius.onLine_inj (h.ne hs) (h'.ne hs') (e.trans e'.symm)
    linarith [hs.2, hs'.1]) with hlr | hlr
  · exact .inl ⟨hlr, m1, m2, r1, r2⟩
  · exact .inr ⟨hlr, m2, m1, by linarith [show (g.onLine x' - (Moebius.seg h').a) * (g.onLine x - (Moebius.seg h').b) + (g.onLine x' - (Moebius.seg h').b) * (g.onLine x - (Moebius.seg h').a) = (g.onLine x - g.onLine L'.a) * (g.onLine x' - g.onLine L'.b) + (g.onLine x - g.onLine L'.b) * (g.onLine x' - g.onLine L'.a) by change (g.onLine x' - g.onLine L'.a) * (g.onLine x - g.onLine L'.b) + (g.onLine x' - g.onLine L'.b) * (g.onLine x - g.onLine L'.a) = _; ring],
      by linarith [show (g.onLine x' - (Moebius.seg h).a) * (g.onLine x - (Moebius.seg h).b) + (g.onLine x' - (Moebius.seg h).b) * (g.onLine x - (Moebius.seg h).a) = (g.onLine x - g.onLine L.a) * (g.onLine x' - g.onLine L.b) + (g.onLine x - g.onLine L.b) * (g.onLine x' - g.onLine L.a) by change (g.onLine x' - g.onLine L.a) * (g.onLine x - g.onLine L.b) + (g.onLine x' - g.onLine L.b) * (g.onLine x - g.onLine L.a) = _; ring]⟩

/-- The perpendicular of a pair of intervals. -/
def orthoArc (L L' : Seg) : Set ℂ := {z | ∃ x x', Ortho L L' x x' ∧ z ∈ geod x x'}

/-- The pair `(L, L')`, moved by `g`, does not separate the pair `(M, M')`: no condition if they have an interval in common. -/
def Unlinked (g : Moebius) (L L' M M' : Seg) : Prop := ∀ x ∈ Icc L.a L.b, ∀ x' ∈ Icc L'.a L'.b, ∀ y ∈ Icc M.a M.b, ∀ y' ∈ Icc M'.a M'.b, g.den x ≠ 0 → g.den x' ≠ 0 →
  g.onLine x ∉ Icc M.a M.b → g.onLine x ∉ Icc M'.a M'.b → g.onLine x' ∉ Icc M.a M.b → g.onLine x' ∉ Icc M'.a M'.b → ¬ Links (g.onLine x) (g.onLine x') y y'

/-- Near every inner point of an interval there is a point of it that is not a pole. -/
lemma exists_not_pole (g : Moebius) (L : Seg) {x : ℝ} (hx : x ∈ Ioo L.a L.b) {O : Set ℝ} (hO : O ∈ nhds x) : ∃ t ∈ O, t ∈ Icc L.a L.b ∧ g.den t ≠ 0 := by
  by_cases h : g.den x = 0
  swap
  · exact ⟨x, mem_of_mem_nhds hO, Ioo_subset_Icc_self hx, h⟩
  -- the pole is unique
  have huniq : ∀ t, g.den t = 0 → t = x := fun t ht => by
    by_contra hne
    simp only [Moebius.den] at h ht
    have h1 : g.r = 0 := (mul_eq_zero.1 (show g.r * (t - x) = 0 by linarith)).resolve_right (sub_ne_zero.2 hne)
    have h2 : g.s = 0 := by rw [h1] at h; linarith
    have := g.det
    rw [h1, h2] at this; norm_num at this
  have h1 : ∀ᶠ t in nhdsWithin x {x}ᶜ, t ∈ O ∧ t ∈ Icc L.a L.b := nhdsWithin_le_nhds (Filter.inter_mem hO (Icc_mem_nhds hx.1 hx.2))
  obtain ⟨t, ht, ht'⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨t, ht.1, ht.2, fun h0 => ht' (huniq t h0)⟩

/-- **Perpendiculars that meet after a deck transformation belong to one class.** -/
theorem moves_of_ortho {𝓛 : Set Seg} {g : Moebius} (hg : Keeps g 𝓛) (hL : L ∈ 𝓛) (hL' : L' ∈ 𝓛) (hM : M ∈ 𝓛) (hM' : M' ∈ 𝓛) (hun : Unlinked g L L' M M') {z : ℂ} (hz : z ∈ orthoArc L L') (hw : g.onPlane z ∈ orthoArc M M') : Moves g L L' M M' := by
  obtain ⟨x, x', ho, hxz⟩ := hz
  obtain ⟨y, y', ho', hyz⟩ := hw
  obtain ⟨κ, σ, C⟩ := exists_coordinate (L' := L') (M := M) (M' := M') hg hL hM hM' ho.left
  have hzu : z ∈ upper := hxz.1
  have hx := Ioo_subset_Icc_self ho.mem
  have hx' := Ioo_subset_Icc_self ho.mem'
  have hy := Ioo_subset_Icc_self ho'.mem
  have hy' := Ioo_subset_Icc_self ho'.mem'
  have nx := C.first.ne hx
  have nx' := C.first'.ne hx'
  have ny := C.second.ne hy
  have ny' := C.second'.ne hy'
  have g1 := Moebius.map_geod (g := κ) hxz nx nx'
  have g2 := Moebius.map_geod (g := σ) hyz ny ny'
  rw [← C.plane z hzu] at g2
  -- in the new coordinate the ends are not linked
  have hnl : ¬ Links (κ.onLine x) (κ.onLine x') (σ.onLine y) (σ.onLine y') := by
    have hap1 := (C.apart hL hM C.first C.second).symm
    have hap2 := (C.apart hL hM' C.first C.second').symm
    have hap3 := (C.apart hL' hM C.first' C.second).symm
    have hap4 := (C.apart hL' hM' C.first' C.second').symm
    -- different images: use that `g` does not link the pairs
    have hni : Moebius.seg C.first ≠ Moebius.seg C.second → Moebius.seg C.first ≠ Moebius.seg C.second' → Moebius.seg C.first' ≠ Moebius.seg C.second → Moebius.seg C.first' ≠ Moebius.seg C.second' → ¬ Links (κ.onLine x) (κ.onLine x') (σ.onLine y) (σ.onLine y') := by
      intro n1 n2 n3 n4 hl
      have hopen : IsOpen {p : ℝ × ℝ | Links p.1 p.2 (σ.onLine y) (σ.onLine y')} := isOpen_lt (by fun_prop) continuous_const
      -- first move `x`, then `x'`
      have h1 : {t | Links (κ.onLine t) (κ.onLine x') (σ.onLine y) (σ.onLine y')} ∈ nhds x := by
        have hc : Continuous fun p : ℝ => (p, κ.onLine x') := by fun_prop
        exact (Moebius.continuousAt_onLine nx).eventually ((hopen.preimage hc).mem_nhds hl)
      obtain ⟨t, ht, htL, htg⟩ := exists_not_pole g L ho.mem h1
      have h2 : {t' | Links (κ.onLine t) (κ.onLine t') (σ.onLine y) (σ.onLine y')} ∈ nhds x' := by
        have hc : Continuous fun p : ℝ => (κ.onLine t, p) := by fun_prop
        exact (Moebius.continuousAt_onLine nx').eventually ((hopen.preimage hc).mem_nhds ht)
      obtain ⟨t', h3, htL', htg'⟩ := exists_not_pole g L' ho.mem' h2
      rw [mem_ofPred_eq] at h3
      obtain ⟨s1, s2⟩ := C.line t htg (C.first.ne htL)
      obtain ⟨s3, s4⟩ := C.line t' htg' (C.first'.ne htL')
      rw [s2, s4, links_moved s1 s3 ny ny'] at h3
      -- a common point would make two images equal
      have hno : ∀ {A B : Seg} (mA : A ∈ 𝓛) (mB : B ∈ 𝓛) (hA : κ.Fits A) (hB : σ.Fits B), Moebius.seg hA ≠ Moebius.seg hB → ∀ s ∈ Icc A.a A.b, g.den s ≠ 0 → g.onLine s ∉ Icc B.a B.b := by
        intro A B mA mB hA hB hne s hs hgs hin
        refine hne ((C.apart mA mB hA hB).symm.eq_of_mem (Moebius.seg_mem hA hs) ?_)
        rw [(C.line s hgs (hA.ne hs)).2]
        exact Moebius.seg_mem hB hin
      exact hun t htL t' htL' y hy y' hy' htg htg' (hno hL hM C.first C.second n1 t htL htg) (hno hL hM' C.first C.second' n2 t htL htg) (hno hL' hM C.first' C.second n3 t' htL' htg') (hno hL' hM' C.first' C.second' n4 t' htL' htg') h3
    rcases Moebius.map_ortho C.first C.first' ho with o1 | o1 <;> rcases Moebius.map_ortho C.second C.second' ho' with o2 | o2
    · exact o1.not_links o2 hap1 hap2 hap3 hap4 hni
    · exact fun hl => o1.not_links o2 hap2 hap1 hap4 hap3 (fun a b c d e => hni b a d c e.swap') hl.swap'
    · exact fun hl => o1.not_links o2 hap3 hap4 hap1 hap2 (fun a b c d e => hni c d a b e.swap) hl.swap
    · exact fun hl => o1.not_links o2 hap4 hap3 hap2 hap1 (fun a b c d e => hni d c b a e.swap.swap') hl.swap.swap'
  -- so the ends are equal
  have hends : (κ.onLine x = σ.onLine y ∧ κ.onLine x' = σ.onLine y') ∨ (κ.onLine x = σ.onLine y' ∧ κ.onLine x' = σ.onLine y) := by
    have hsymm : ∀ {s t : ℝ} {w : ℂ}, w ∈ geod s t → w ∈ geod t s := fun {s t w} h => ⟨h.1, by linarith [h.2, mul_comm (w.re - s) (w.re - t)]⟩
    have hne1 : κ.onLine x ≠ κ.onLine x' := fun e => ho.lt.ne (Moebius.onLine_inj nx nx' e)
    have hne2 : σ.onLine y ≠ σ.onLine y' := fun e => ho'.lt.ne (Moebius.onLine_inj ny ny' e)
    rcases lt_or_gt_of_ne hne1 with a | a <;> rcases lt_or_gt_of_ne hne2 with b | b
    · exact .inl ((links_of_meet g1 g2 a b).resolve_left hnl)
    · exact .inr ((links_of_meet g1 (hsymm g2) a b).resolve_left fun h => hnl h.swap')
    · obtain ⟨e1, e2⟩ := (links_of_meet (hsymm g1) g2 a b).resolve_left fun h => hnl h.swap; exact .inr ⟨e2, e1⟩
    · obtain ⟨e1, e2⟩ := (links_of_meet (hsymm g1) (hsymm g2) a b).resolve_left fun h => hnl h.swap.swap'; exact .inl ⟨e2, e1⟩
  have heq : ∀ {A B : Seg} (mA : A ∈ 𝓛) (mB : B ∈ 𝓛) (hA : κ.Fits A) (hB : σ.Fits B) {s t : ℝ}, s ∈ Icc A.a A.b → t ∈ Icc B.a B.b → κ.onLine s = σ.onLine t → ∃ h : g.Fits A, Moebius.seg h = B := by
    intro A B mA mB hA hB s t hs ht e
    exact C.same mA mB hA hB ((C.apart mA mB hA hB).eq_of_mem (e ▸ Moebius.seg_mem hB ht) (Moebius.seg_mem hA hs))
  rcases hends with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · obtain ⟨a1, a2⟩ := heq hL hM C.first C.second hx hy e1
    obtain ⟨b1, b2⟩ := heq hL' hM' C.first' C.second' hx' hy' e2
    exact ⟨a1, b1, .inl ⟨a2, b2⟩⟩
  · obtain ⟨a1, a2⟩ := heq hL hM' C.first C.second' hx hy' e1
    obtain ⟨b1, b2⟩ := heq hL' hM C.first' C.second hx' hy e2
    exact ⟨a1, b1, .inr ⟨a2, b2⟩⟩

/-- **The perpendiculars of the classes in the surface.** If the lifts of two classes are not linked, their perpendiculars have disjoint images, or the classes are equal. -/
theorem eq_of_orthoArcs_meet {Q : ℂ → ℂ} {𝓛 : Set Seg} (hQ : MarkedCover Q 𝓛) (hL : L ∈ 𝓛) (hL' : L' ∈ 𝓛) (hM : M ∈ 𝓛) (hM' : M' ∈ 𝓛) (hun : ∀ g : Moebius, IsDeck Q g → Unlinked g L L' M M') : Disjoint (Q '' orthoArc L L') (Q '' orthoArc M M') ∨ SameClass Q L L' M M' := by
  by_contra hno
  push Not at hno
  obtain ⟨h1, h2⟩ := hno
  obtain ⟨_, ⟨z, hz, rfl⟩, w, hw, e⟩ := not_disjoint_iff.1 h1
  have hzu : z ∈ upper := by obtain ⟨_, _, _, h⟩ := hz; exact h.1
  have hwu : w ∈ upper := by obtain ⟨_, _, _, h⟩ := hw; exact h.1
  obtain ⟨g, g1, -, g4, g3⟩ := hQ.deck z hzu w hwu e.symm
  exact h2 ⟨g, g4, moves_of_ortho g3 hL hL' hM hM' (hun g g4) hz (g1 ▸ hw)⟩

/-- **The perpendicular of a class that is not linked with itself is embedded.** -/
theorem injOn_orthoArc {Q : ℂ → ℂ} {𝓛 : Set Seg} (hQ : MarkedCover Q 𝓛) (hL : L ∈ 𝓛) (hL' : L' ∈ 𝓛) (hun : ∀ g : Moebius, IsDeck Q g → Unlinked g L L' L L') : InjOn Q (orthoArc L L') := by
  intro z hz w hw e
  have hzu : z ∈ upper := by obtain ⟨_, _, _, h⟩ := hz; exact h.1
  have hwu : w ∈ upper := by obtain ⟨_, _, _, h⟩ := hw; exact h.1
  obtain ⟨g, g1, g2, g4, g3⟩ := hQ.deck z hzu w hwu e
  have hl : L.b < L'.a := by obtain ⟨_, _, h, _⟩ := hz; exact h.left
  have hab := L.lt
  have hcd := L'.lt
  obtain ⟨h, h', heq | heq⟩ := moves_of_ortho g3 hL hL' hL hL' (hun g g4) hz (g1 ▸ hw)
  · have e1 : g.onLine L.a = L.a := congrArg Seg.a heq.1
    have e2 : g.onLine L.b = L.b := congrArg Seg.b heq.1
    have e3 : g.onLine L'.a = L'.a := congrArg Seg.a heq.2
    rw [← g1]
    exact (Moebius.eq_id_of_fixed hab.ne (by linarith : L.a < L'.a).ne hl.ne (h.ne (Moebius.left_mem L)) (h.ne (Moebius.right_mem L)) (h'.ne (Moebius.left_mem L')) e1 e2 e3 z hzu).symm
  · have e1 : g.onLine L'.a = L.a := congrArg Seg.a heq.2
    have e2 : g.onLine L.a = L'.a := congrArg Seg.a heq.1
    obtain ⟨v, hv, hv'⟩ := Moebius.exists_fixed_of_swap (by linarith : L.a < L'.a).ne (h.ne (Moebius.left_mem L)) (h'.ne (Moebius.left_mem L')) e2 e1
    rw [← g1]
    exact (g2 v hv hv' z hzu).symm

end

end MLC.Waves
