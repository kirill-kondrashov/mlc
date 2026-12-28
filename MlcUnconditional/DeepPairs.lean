import MlcUnconditional.ClassWidth
import MlcUnconditional.OrthoArcs

/-!
# Deep pairs of ends

For stage 7 of `docs/plans/bounded_satellites.md`: the alignment without sides and without external rays. No code of Kurik, no result of Jaswal.

A pair of ends in two marks is *deep* (`Deep`, in `GeodesicCores.lean`) if it is far from the ends of the marks, in a way that is invariant under real Möbius maps.

* **`Deep.not_links`**: deep pairs of two classes are not linked, for all choices of the ends, if the pairs of marks are different.
* **`Deep.not_links_ortho`**: a deep pair is not linked with the common perpendicular of two other marks, if the marks do not separate each other. The two pairs may have a common mark.
* **`width_shallow_le`**: the arcs between two marks whose ends are not a deep pair have width at most an absolute constant (for each `Λ`).

So up to a bounded width every arc of a class has ends that are linked with no perpendicular from outside that is disjoint from the class.
-/

open Set Metric MeasureTheory
open scoped ENNReal Real

namespace MLC.Waves

noncomputable section

variable {Λ : ℝ} {L L' M M' : Seg} {x x' y y' : ℝ}

lemma Deep.lt' (h : Deep Λ L L' x x') : x < x' := by linarith [h.mem.2, h.mem'.1, show L.b < L'.a from h.left]

/-- **Deep pairs are not linked.** -/
theorem Deep.not_links (hΛ : 1 ≤ Λ) (h : Deep Λ L L' x x') (h' : Deep Λ M M' y y') (h1 : Apart L M) (h2 : Apart L M') (h3 : Apart L' M) (h4 : Apart L' M') (hne : ¬ (L = M ∧ L' = M')) : ¬ Links x x' y y' := by
  intro hl
  rcases hl.lt_or h.lt' h'.lt' with ⟨i1, i2, i3⟩ | ⟨i1, i2, i3⟩
  · exact not_interleave hΛ h h' h1 h3 h4 hne i1 i2 i3
  · exact not_interleave hΛ h' h h1.symm h2.symm h4.symm (fun e => hne ⟨e.1.symm, e.2.symm⟩) i1 i2 i3

/-- The foot of the perpendicular in the first mark, as a ratio. -/
lemma Ortho.ratio (h : Ortho L L' x x') : (L.b - x) * (x' - L.a) = (x - L.a) * (x' - L.b) := by linarith [h.harm]

lemma Ortho.ratio' (h : Ortho L L' x x') : (x' - L'.a) * (L'.b - x) = (L'.b - x') * (L'.a - x) := by linarith [h.harm']

/-- The two orders in which a deep pair and a perpendicular could interleave. -/
lemma deep_ortho_aux (hΛ : 1 ≤ Λ) (h : Deep Λ L L' x x') (h' : Ortho M M' y y') (h1 : Apart L M) (h3 : Apart L' M) (h4 : Apart L' M') (hne : ¬ (L = M ∧ L' = M')) (hni : L ≠ M → L ≠ M' → L' ≠ M → L' ≠ M' → ¬ Links x x' y y') (i1 : x < y) (i2 : y < x') (i3 : x' < y') (h2 : L ≠ M') : False := by
  obtain ⟨a1, a2, a3, a4⟩ := h.bounds
  have hg : 0 < L'.a - L.b := sub_pos.2 h.left
  have hg' : 0 < M'.a - M.b := sub_pos.2 h'.left
  have hle : ∀ {t : ℝ}, 0 ≤ t → t ≤ Λ * t := fun ht => le_mul_of_one_le_left ht hΛ
  obtain ⟨x1, x2⟩ := h.mem
  obtain ⟨x3, x4⟩ := h.mem'
  obtain ⟨y1, y2⟩ := h'.mem
  obtain ⟨y3, y4⟩ := h'.mem'
  by_cases e1 : L = M
  · -- a common left mark
    subst e1
    have l1 : L'.b < M'.a := by
      rcases h4 with h | h | h
      · exact absurd ⟨rfl, h⟩ hne
      · exact h
      · exact absurd i3 (not_lt.2 (by have h0 : M'.b < L'.a := h; linarith))
    have r := h'.ratio
    -- `x` is not on the left of `y`
    have k1 := hle (show 0 ≤ (x' - x) * (L'.b - L.a) by nlinarith [L'.lt])
    have k2 := h.outer
    have k3 : (L.b - x) * (L'.b - L.a) < (x - L.a) * (L'.b - x') := by nlinarith [L'.lt]
    have k5 := hle (show 0 ≤ x' - x by linarith)
    have hb : L.b < L'.a := h.left
    have k6 : (x - L.a) * (L'.b - x') ≤ (x - L.a) * (L'.b - L.b) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have k7 : 0 ≤ ((x - L.a) - (L.b - x)) * (y' - L'.b) := mul_nonneg (by linarith) (by linarith)
    have k4 : (L.b - x) * (y' - L.a) < (x - L.a) * (y' - L.b) := by linarith [show (x - L.a) * (y' - L.b) - (L.b - x) * (y' - L.a) = ((x - L.a) - (L.b - x)) * (y' - L'.b) + ((x - L.a) * (L'.b - L.b) - (L.b - x) * (L'.b - L.a)) by ring]
    have k8 : (L.b - y) * (y' - L.a) ≤ (L.b - x) * (y' - L.a) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have k9 : (x - L.a) * (y' - L.b) ≤ (y - L.a) * (y' - L.b) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  by_cases e4 : L' = M'
  · subst e4
    have l1 : L.b < M.a := left_of_lt h1 e1 h.mem ⟨y1.le, y2.le⟩ i1
    have r := h'.ratio'
    have k1 := hle hg.le
    have k2 : (L'.a - y) * (L'.b - x') ≤ (x' - L'.a) * (L'.b - x') := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have k3 : (x' - L'.a) * (L'.b - x') ≤ (x' - L'.a) * (L'.b - y) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have k4 : (x' - L'.a) * (L'.b - y) < (y' - L'.a) * (L'.b - y) := mul_lt_mul_of_pos_right (by linarith) (by linarith)
    have k5 : (L'.b - y') * (L'.a - y) < (L'.b - x') * (L'.a - y) := mul_lt_mul_of_pos_right (by linarith) (by linarith)
    linarith [mul_comm (L'.a - y) (L'.b - x')]
  by_cases e3 : L' = M
  · subst e3
    have := hle (show 0 ≤ x' - x by linarith)
    linarith [h'.half.1]
  exact hni e1 h2 e3 e4 (links_of_lt i1 i2 i3)

/-- The mirror image of an interval. -/
def Seg.neg (L : Seg) : Seg := ⟨-L.b, -L.a, neg_lt_neg L.lt⟩

lemma Seg.neg_inj (h : L.neg = M.neg) : L = M := by
  have h1 := congrArg Seg.a h
  have h2 := congrArg Seg.b h
  simp only [Seg.neg] at h1 h2
  exact Seg.ext (by linarith) (by linarith)

lemma Apart.neg (h : Apart L M) : Apart L.neg M.neg := by
  rcases h with h | h | h
  · exact .inl (by rw [h])
  · exact .inr (.inr (neg_lt_neg (show L.b < M.a from h)))
  · exact .inr (.inl (neg_lt_neg (show M.b < L.a from h)))

lemma Deep.neg (h : Deep Λ L L' x x') : Deep Λ L'.neg L.neg (-x') (-x) := by
  refine ⟨neg_lt_neg (show L.b < L'.a from h.left), ⟨neg_le_neg h.mem'.2, neg_le_neg h.mem'.1⟩, ⟨neg_le_neg h.mem.2, neg_le_neg h.mem.1⟩, ?_, ?_⟩
  · have := h.inner
    simp only [Seg.neg]; linarith [show Λ * ((-L.b - -L'.a) * (-x - -x')) = Λ * ((L'.a - L.b) * (x' - x)) by ring, show (-L'.a - -x') * (-x - -L.b) = (L.b - x) * (x' - L'.a) by ring]
  · have := h.outer
    simp only [Seg.neg]; linarith [show Λ * ((-x - -x') * (-L.a - -L'.b)) = Λ * ((x' - x) * (L'.b - L.a)) by ring, show (-x' - -L'.b) * (-L.a - -x) = (x - L.a) * (L'.b - x') by ring]

lemma Ortho.neg (h : Ortho L L' x x') : Ortho L'.neg L.neg (-x') (-x) := by
  refine ⟨neg_lt_neg (show L.b < L'.a from h.left), ⟨neg_lt_neg h.mem'.2, neg_lt_neg h.mem'.1⟩, ⟨neg_lt_neg h.mem.2, neg_lt_neg h.mem.1⟩, ?_, ?_⟩
  · have := h.harm'; simp only [Seg.neg]; linarith [show (-x' - -L'.b) * (-x - -L'.a) + (-x' - -L'.a) * (-x - -L'.b) = (x - L'.a) * (x' - L'.b) + (x - L'.b) * (x' - L'.a) by ring]
  · have := h.harm; simp only [Seg.neg]; linarith [show (-x' - -L.b) * (-x - -L.a) + (-x' - -L.a) * (-x - -L.b) = (x - L.a) * (x' - L.b) + (x - L.b) * (x' - L.a) by ring]

lemma links_neg (h : Links x x' y y') : Links (-x') (-x) (-y') (-y) := by
  rw [Links] at h ⊢; linarith [show (-x' - -y') * (-x - -y) * ((-x' - -y) * (-x - -y')) = (x - y) * (x' - y') * ((x - y') * (x' - y)) by ring]

/-- **A deep pair and a perpendicular are not linked**, if they belong to different pairs of marks that do not separate each other. -/
theorem Deep.not_links_ortho (hΛ : 1 ≤ Λ) (h : Deep Λ L L' x x') (h' : Ortho M M' y y') (h1 : Apart L M) (h2 : Apart L M') (h3 : Apart L' M) (h4 : Apart L' M') (hne : ¬ (L = M ∧ L' = M')) (hni : L ≠ M → L ≠ M' → L' ≠ M → L' ≠ M' → ¬ Links x x' y y') : ¬ Links x x' y y' := by
  intro hl
  have hy := h'.lt
  rcases hl.lt_or h.lt' hy with ⟨i1, i2, i3⟩ | ⟨i1, i2, i3⟩
  · refine deep_ortho_aux hΛ h h' h1 h3 h4 hne hni i1 i2 i3 fun e => ?_
    subst e
    linarith [h'.mem'.2, h.mem'.1, show L.b < L'.a from h.left]
  · refine deep_ortho_aux hΛ h.neg h'.neg h4.neg h2.neg h1.neg (fun e => hne ⟨Seg.neg_inj e.2, Seg.neg_inj e.1⟩) (fun a b c d e => ?_) (neg_lt_neg i3) (neg_lt_neg i2) (neg_lt_neg i1) fun e => ?_
    · exact hni (fun k => d (by rw [k])) (fun k => c (by rw [k])) (fun k => b (by rw [k])) (fun k => a (by rw [k])) (by have := links_neg e; simpa only [neg_neg] using this)
    · have e' := Seg.neg_inj e
      subst e'
      linarith [h'.mem.1, h.mem.2, show L.b < L'.a from h.left]

/-! ### Shallow pairs -/

/-- If the inner inequality fails, one of the ends is next to the gap. -/
lemma near_gap (hΛ : 1 ≤ Λ) {g u w : ℝ} (hg : 0 < g) (hu : 0 ≤ u) (hw : 0 ≤ w) (h : u * w ≤ Λ * (g * (u + g + w))) : u ≤ 3 * Λ * g ∨ w ≤ 3 * Λ * g := by
  by_contra hno
  push Not at hno
  obtain ⟨h1, h2⟩ := hno
  have h3 : g ≤ Λ * g := le_mul_of_one_le_left hg.le hΛ
  have h4 : 0 < Λ * g := by positivity
  nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2)]

/-- The constant. -/
def shallowError (Λ : ℝ) : ℝ := Real.log (4 + 24 * Λ) / π + 8 * π

/-- **The arcs with an end next to the gap.** -/
theorem width_inner_le (hΛ : 1 ≤ Λ) {b c : ℝ} (hbc : b < c) : width {T | T ⊆ upper ∧ ∃ x x' : ℝ, (x : ℂ) ∈ closure T ∧ (x' : ℂ) ∈ closure T ∧ x ≤ b ∧ c ≤ x' ∧ (b - x) * (x' - c) ≤ Λ * ((c - b) * (x' - x))} ≤ ENNReal.ofReal (shallowError Λ) := by
  have hg : 0 < c - b := sub_pos.2 hbc
  set g := c - b with hg'
  set u := (b + c) / 2 with hu
  have hpos : 0 < 3 * Λ * g := by positivity
  have h1 := width_pair_le_zero (half_pos hg) (show g / 2 ≤ g / 2 + 3 * Λ * g by linarith)
  have e3 : 4 * (g / 2 + 3 * Λ * g) / (g / 2) = 4 + 24 * Λ := by field_simp; ring
  rw [e3] at h1
  refine le_trans ?_ h1
  rw [← width_eq_of_conformal (𝒯 := {T | T ⊆ upper ∧ ∃ x x' : ℝ, (x : ℂ) ∈ closure T ∧ (x' : ℂ) ∈ closure T ∧ x ≤ b ∧ c ≤ x' ∧ (b - x) * (x' - c) ≤ Λ * (g * (x' - x))}) isOpen_univ (f := fun z => z - u) (by fun_prop) (sub_left_injective (b := (u : ℂ))).injOn fun T _ => subset_univ T]
  refine width_mono ?_
  rintro _ ⟨T, ⟨hT, x, y, hxT, hyT, hx, hy, h⟩, rfl⟩
  have hc : Continuous fun z : ℂ => z - u := by fun_prop
  refine ⟨?_, x - u, y - u, ?_, ?_, by rw [hu]; linarith, by rw [hu]; linarith, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have h2 : 0 < z.im := hT hz
    change 0 < (z - u : ℂ).im
    simpa using h2
  · push_cast; exact image_closure_subset_closure_image hc (mem_image_of_mem _ hxT)
  · push_cast; exact image_closure_subset_closure_image hc (mem_image_of_mem _ hyT)
  · have h5 : (b - x) * (y - c) ≤ Λ * (g * ((b - x) + g + (y - c))) := by rw [show (b - x) + g + (y - c) = y - x by rw [hg']; ring]; exact h
    rcases near_gap hΛ hg (sub_nonneg.2 hx) (sub_nonneg.2 hy) h5 with h6 | h6
    · left; rw [hu]; linarith
    · right; rw [hu]; linarith

/-- The arcs between two marks whose ends are not a deep pair. -/
def shallowArcs (Λ : ℝ) (L L' : Seg) : Set (Set ℂ) := {T | T ⊆ upper ∧ ∃ x ∈ Icc L.a L.b, ∃ x' ∈ Icc L'.a L'.b, (x : ℂ) ∈ closure T ∧ (x' : ℂ) ∈ closure T ∧ ¬ Deep Λ L L' x x'}

/-- **The shallow arcs of a class have bounded width.** -/
theorem width_shallow_le (hΛ : 1 ≤ Λ) (h : L.Left L') : width (shallowArcs Λ L L') ≤ 2 * ENNReal.ofReal (shallowError Λ) := by
  have hbc : L.b < L'.a := h
  have hab := L.lt
  have hcd := L'.lt
  set 𝒜 := {T : Set ℂ | T ⊆ upper ∧ ∃ x x' : ℝ, (x : ℂ) ∈ closure T ∧ (x' : ℂ) ∈ closure T ∧ x ≤ L.b ∧ L'.a ≤ x' ∧ (L.b - x) * (x' - L'.a) ≤ Λ * ((L'.a - L.b) * (x' - x))} with h𝒜
  set ℬ := {T : Set ℂ | T ⊆ upper ∧ ∃ x ∈ Icc L.a L.b, ∃ x' ∈ Icc L'.a L'.b, (x : ℂ) ∈ closure T ∧ (x' : ℂ) ∈ closure T ∧ (x - L.a) * (L'.b - x') ≤ Λ * ((x' - x) * (L'.b - L.a))} with hℬ
  have hsub : shallowArcs Λ L L' ⊆ 𝒜 ∪ ℬ := by
    rintro T ⟨hT, x, hx, x', hx', h1, h2, h3⟩
    by_cases h4 : Λ * ((L'.a - L.b) * (x' - x)) < (L.b - x) * (x' - L'.a)
    · refine .inr ⟨hT, x, hx, x', hx', h1, h2, ?_⟩
      by_contra h5
      exact h3 ⟨h, hx, hx', h4, not_le.1 h5⟩
    · exact .inl ⟨hT, x, x', h1, h2, hx.2, hx'.1, not_lt.1 h4⟩
  refine (width_mono hsub).trans ((width_union_le _ _).trans ?_)
  rw [two_mul]
  refine add_le_add (width_inner_le hΛ hbc) ?_
  -- infinity is moved into the gap
  set p := (L.b + L'.a) / 2 with hp
  have hp1 : L.b < p := by rw [hp]; linarith
  have hp2 : p < L'.a := by rw [hp]; linarith
  set m : Moebius := ⟨0, -1, 1, -p, by ring⟩ with hm
  have hden : ∀ t, m.den t = t - p := fun t => by simp [hm, Moebius.den]; ring
  have hval : ∀ t, m.onLine t = -1 / (t - p) := fun t => by rw [Moebius.onLine, hden]; simp [hm]
  have hd : DifferentiableOn ℂ m.onPlane upper := fun z hz => by
    have h1 : DifferentiableAt ℂ (fun z : ℂ => (m.p * z + m.q) / (m.r * z + m.s)) z := by fun_prop (disch := exact Moebius.den_ne hz)
    exact h1.differentiableWithinAt
  have hinj : InjOn m.onPlane upper := fun z hz w hw e => by rw [← Moebius.onPlane_inv (g := m) hz, e, Moebius.onPlane_inv hw]
  rw [← width_eq_of_conformal (𝒯 := ℬ) isOpen_upper hd hinj fun T hT => hT.1]
  refine (width_mono ?_).trans (width_inner_le hΛ (b := m.onLine L'.b) (c := m.onLine L.a) ?_)
  · rintro _ ⟨T, ⟨hT, x, hx, x', hx', h1, h2, h3⟩, rfl⟩
    have a1 : x - p < 0 := by linarith [hx.2]
    have a2 : 0 < x' - p := by linarith [hx'.1]
    have a3 : L.a - p < 0 := by linarith
    have a4 : 0 < L'.b - p := by linarith
    have hcl : ∀ {t : ℝ}, t - p ≠ 0 → (t : ℂ) ∈ closure T → ((m.onLine t : ℝ) : ℂ) ∈ closure (m.onPlane '' T) := fun {t} ht htT => by
      rw [← Moebius.onPlane_ofReal]; exact mem_closure_image (Moebius.continuousAt_onPlane (by rw [hden]; exact ht)) htT
    refine ⟨by rintro _ ⟨z, hz, rfl⟩; exact Moebius.onPlane_im (hT hz), m.onLine x', m.onLine x, hcl a2.ne' h2, hcl a1.ne h1, ?_, ?_, ?_⟩
    · rw [hval, hval, div_le_div_iff₀ a2 a4]; linarith [hx'.2]
    · have e2 : m.onLine x - m.onLine L.a = (x - L.a) / ((x - p) * (L.a - p)) := by rw [hval, hval]; field_simp [a1.ne, a3.ne]; ring
      have : 0 ≤ (x - L.a) / ((x - p) * (L.a - p)) := div_nonneg (by linarith [hx.1]) (mul_pos_of_neg_of_neg a1 a3).le
      linarith
    · have e1 : m.onLine L'.b - m.onLine x' = (L'.b - x') / ((L'.b - p) * (x' - p)) := by rw [hval, hval]; field_simp; ring
      have e2 : m.onLine x - m.onLine L.a = (x - L.a) / ((x - p) * (L.a - p)) := by rw [hval, hval]; field_simp [a1.ne, a3.ne]; ring
      have e3 : m.onLine L.a - m.onLine L'.b = (L'.b - L.a) / (-(L.a - p) * (L'.b - p)) := by rw [hval, hval]; field_simp [a3.ne]; ring
      have e4 : m.onLine x - m.onLine x' = (x' - x) / (-(x - p) * (x' - p)) := by rw [hval, hval]; field_simp [a1.ne]; ring
      have hN : 0 < (L'.b - p) * (x' - p) * ((x - p) * (L.a - p)) := mul_pos (mul_pos a4 a2) (mul_pos_of_neg_of_neg a1 a3)
      rw [e1, e2, e3, e4, div_mul_div_comm, div_mul_div_comm, show -(L.a - p) * (L'.b - p) * (-(x - p) * (x' - p)) = (L'.b - p) * (x' - p) * ((x - p) * (L.a - p)) by ring, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith [show Λ * ((L'.b - L.a) * (x' - x)) = Λ * ((x' - x) * (L'.b - L.a)) by ring, mul_comm (L'.b - x') (x - L.a)]) hN.le
  · have a3 : L.a - p < 0 := by linarith
    have a4 : 0 < L'.b - p := by linarith
    rw [hval, hval]
    exact (div_neg_of_neg_of_pos (by norm_num) a4).trans (div_pos_of_neg_of_neg (by norm_num) a3)

end

end MLC.Waves
