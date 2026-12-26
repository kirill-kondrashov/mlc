import Mlc.Research.AngleItinerary

/-!
# Separation of angles by pairs with one itinerary

Let `θ` have a finite orbit under doubling and an itinerary different from those of `2^n θ`, `n ≥ 1`.

* `Arc θ w x y X Y`: the branch of the word `w` maps the arcs `(X, Y)`, `(Y, X + 1)` into the arcs `(x, y)`, `(y, x + 1)`.
* `split`: at the first difference of the itineraries of `x` and `y` one can follow `x` or `y`; the other angle becomes `θ`.
* **`exists_node_pairs`**: for each of the finitely many pairs `(θ, 2^n θ)` there are two periodic angles `t₁`, `t₂` with one itinerary, not that of a
  `2^n θ`, with infinitely many pull-backs that separate the pair.
* **`exists_sector_word`**: if `x` is periodic and no angle between `a` and `b` has the itinerary of `x`, one pair separates `x` from both `a` and `b`.
-/

open Filter Topology Set

namespace MLC.Quadratic.Itin

noncomputable section

variable {θ : ℝ}

/-- The hypotheses on `θ`. -/
structure Prep (θ : ℝ) : Prop where
  fin : FinOrb θ
  ne : ∀ n : ℕ, 1 ≤ n → ¬ Same θ (2 ^ n * θ) θ

lemma Prep.off (H : Prep θ) : Off θ θ := fun n k e => H.ne (n + 1) (by omega) (Cong.same ⟨k, e⟩)

lemma Prep.off_pow (H : Prep θ) (n : ℕ) : Off θ (2 ^ n * θ) := H.off.mul_pow n

/-- A periodic angle does not have the itinerary of `θ`. -/
lemma Prep.not_same (H : Prep θ) {x : ℝ} {q : ℕ} (hq : 1 ≤ q) (hx : Cong (2 ^ q * x) x) : ¬ Same θ x θ := fun h =>
  H.ne q hq (((h.symm.mul_pow q).trans hx.same).trans h)

/-- The branch of `w` maps the two arcs of `X, Y` into the two arcs of `x, y`. -/
def Arc (θ : ℝ) (w : List ℤ) (x y X Y : ℝ) : Prop :=
  ∃ m : ℤ, (∀ T ∈ Ioo X Y, G θ w T + m ∈ Ioo x y) ∧ ∀ T ∈ Ioo Y (X + 1), G θ w T + m ∈ Ioo y (x + 1)

lemma Arc.refl (x y : ℝ) : Arc θ [] x y x y := ⟨0, fun T hT => by simpa [G] using hT, fun T hT => by simpa [G] using hT⟩

lemma Arc.trans {w w' : List ℤ} {x y X Y X' Y' : ℝ} (h : Arc θ w x y X Y) (h' : Arc θ w' X Y X' Y') : Arc θ (w ++ w') x y X' Y' := by
  obtain ⟨m, h1, h2⟩ := h
  obtain ⟨m', h1', h2'⟩ := h'
  have e : ∀ T, G θ (w ++ w') T + ((m' + m : ℤ) : ℝ) = G θ w (G θ w' T + m') + m := fun T => by
    rw [G_append, G_add_int]; push_cast; ring
  exact ⟨m' + m, fun T hT => by rw [e]; exact h1 _ (h1' T hT), fun T hT => by rw [e]; exact h2 _ (h2' T hT)⟩

lemma Arc.shift {w : List ℤ} {x y X Y : ℝ} (h : Arc θ w x y X Y) (i j : ℤ) : Arc θ w (x + i) (y + i) (X + j) (Y + j) := by
  obtain ⟨m, h1, h2⟩ := h
  have e : ∀ T, G θ w T + ((m + i - j : ℤ) : ℝ) = G θ w (T + ((-j : ℤ) : ℝ)) + m + i := fun T => by
    rw [G_add_int]; push_cast; ring
  refine ⟨m + i - j, fun T hT => ?_, fun T hT => ?_⟩
  · have := h1 (T + ((-j : ℤ) : ℝ)) ⟨by push_cast; linarith [hT.1], by push_cast; linarith [hT.2]⟩
    rw [e]; exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · have := h2 (T + ((-j : ℤ) : ℝ)) ⟨by push_cast; linarith [hT.1], by push_cast; linarith [hT.2]⟩
    rw [e]; exact ⟨by linarith [this.1], by linarith [this.2]⟩

lemma Arc.swap {w : List ℤ} {x y X Y : ℝ} (h : Arc θ w x y X Y) : Arc θ w y (x + 1) Y (X + 1) := by
  obtain ⟨m, h1, h2⟩ := h
  refine ⟨m, h2, fun T hT => ?_⟩
  have := h1 (T + ((-1 : ℤ) : ℝ)) ⟨by push_cast; linarith [hT.1], by push_cast; linarith [hT.2]⟩
  rw [G_add_int] at this
  push_cast at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- The step along `x`, as arcs. -/
lemma arc_step {x a : ℝ} (hx : Off θ x) (ha : a ∈ Ioo x (x + 1)) : Arc θ [bit θ x] x a (up θ x) (stepPt θ x a) := by
  obtain ⟨-, h1, h2⟩ := step_spec hx ha
  exact ⟨0, fun T hT => by simpa [G] using h1 T hT, fun T hT => by simpa [G] using h2 T hT⟩

lemma cong_theta (n : ℤ) : Cong (θ + n + 1) θ := ⟨n + 1, by push_cast; ring⟩

/-- **The first difference.** One can follow `x`, and `y` becomes `θ`; or follow `y`, and `x` becomes `θ`. -/
theorem split : ∀ (n : ℕ) {x y : ℝ}, Off θ x → Off θ y → y ∈ Ioo x (x + 1) → (∀ i < n, bit θ (2 ^ i * x) = bit θ (2 ^ i * y)) →
    bit θ (2 ^ n * x) ≠ bit θ (2 ^ n * y) →
    (∃ w X Y, Arc θ w x y X Y ∧ Y ∈ Ioo X (X + 1) ∧ Cong X (2 ^ (n + 1) * x) ∧ Cong Y θ ∧ w.length = n + 1 ∧ Starts θ w x) ∧
      ∃ w X Y, Arc θ w x y X Y ∧ Y ∈ Ioo X (X + 1) ∧ Cong X θ ∧ Cong Y (2 ^ (n + 1) * y) ∧ w.length = n + 1 ∧ Starts θ w y := by
  intro n
  induction n with
  | zero =>
    intro x y hx hy hxy _ hne
    simp only [pow_zero, one_mul] at hne
    have hxy' : x + 1 ∈ Ioo y (y + 1) := ⟨hxy.2, by linarith [hxy.1]⟩
    have hb1 : bit θ (x + 1) = bit θ x := by simpa using (cong_add_int x 1).bit (θ := θ)
    refine ⟨⟨[bit θ x], _, _, arc_step hx hxy, (step_spec hx hxy).1, by simpa using cong_up x, ?_, rfl, ⟨(bit_mod _ _).symm, trivial⟩⟩, ?_⟩
    · rw [stepPt_ne hne.symm]; exact cong_theta _
    · have h1 := (arc_step hy hxy').swap.shift (-1) (-1)
      have h2 := (step_spec hy hxy').1
      refine ⟨[bit θ y], stepPt θ y (x + 1) + ((-1 : ℤ) : ℝ), up θ y + 1 + ((-1 : ℤ) : ℝ), ?_,
        ⟨by push_cast; linarith [h2.2], by push_cast; linarith [h2.1]⟩, ?_, ?_, rfl, ⟨(bit_mod _ _).symm, trivial⟩⟩
      · convert h1 using 1 <;> push_cast <;> ring
      · rw [stepPt_ne (by rw [hb1]; exact hne)]
        exact (cong_add_int _ _).trans (cong_theta _)
      · refine Cong.trans ⟨0, by push_cast; ring⟩ (by simpa using cong_up (θ := θ) y)
  | succ n ih =>
    intro x y hx hy hxy heq hne
    have h0 : bit θ y = bit θ x := by simpa using (heq 0 (by omega)).symm
    have hs := arc_step hx hxy
    have hm := (step_spec hx hxy).1
    rw [stepPt_same h0] at hs hm
    have cx : ∀ i, Cong (2 ^ i * up θ x) (2 ^ (i + 1) * x) := fun i => by
      have := (cong_up (θ := θ) x).mul_pow i; rwa [← mul_assoc, ← pow_succ] at this
    have cy : ∀ i, Cong (2 ^ i * up θ y) (2 ^ (i + 1) * y) := fun i => by
      have := (cong_up (θ := θ) y).mul_pow i; rwa [← mul_assoc, ← pow_succ] at this
    obtain ⟨⟨w, X, Y, a1, a2, a3, a4, a5, a6⟩, w', X', Y', b1, b2, b3, b4, b5, b6⟩ :=
      ih (hx.two_mul.cong (cong_up x).symm) (hy.two_mul.cong (cong_up y).symm) hm
        (fun i hi => by rw [(cx i).bit, (cy i).bit]; exact heq _ (by omega)) (by rw [(cx n).bit, (cy n).bit]; exact hne)
    refine ⟨⟨[bit θ x] ++ w, X, Y, hs.trans a1, a2, a3.trans (cx _), a4, by simp [a5], ?_⟩,
      [bit θ x] ++ w', X', Y', hs.trans b1, b2, b3, b4.trans (cy _), by simp [b5], ?_⟩
    · exact ⟨(bit_mod _ _).symm, (cong_up x).starts a6⟩
    · exact ⟨h0.trans (bit_mod _ _).symm, (cong_up y).starts b6⟩

lemma exists_first_diff {x y : ℝ} (h : ¬ Same θ x y) :
    ∃ n, (∀ i < n, bit θ (2 ^ i * x) = bit θ (2 ^ i * y)) ∧ bit θ (2 ^ n * x) ≠ bit θ (2 ^ n * y) := by
  classical
  have h' : ∃ n : ℕ, bit θ (2 ^ n * x) ≠ bit θ (2 ^ n * y) := by unfold Same at h; push Not at h; exact h
  exact ⟨Nat.find h', fun i hi => not_not.1 (Nat.find_min h' hi), Nat.find_spec h'⟩

/-! ## The nodes -/

/-- The pairs of `θ` and an angle `2^n θ`, `n ≥ 1`. -/
def IsNode (θ x y : ℝ) : Prop := y ∈ Ioo x (x + 1) ∧
  ((Cong x θ ∧ ∃ n ≥ 1, Cong y (2 ^ n * θ)) ∨ (Cong y θ ∧ ∃ n ≥ 1, Cong x (2 ^ n * θ)))

lemma IsNode.ends {x y : ℝ} (h : IsNode θ x y) : (∃ n : ℕ, Cong x (2 ^ n * θ)) ∧ ∃ n : ℕ, Cong y (2 ^ n * θ) := by
  rcases h.2 with ⟨h1, n, -, h2⟩ | ⟨h1, n, -, h2⟩
  · exact ⟨⟨0, by simpa using h1⟩, n, h2⟩
  · exact ⟨⟨n, h2⟩, 0, by simpa using h1⟩

lemma IsNode.not_same (H : Prep θ) {x y : ℝ} (h : IsNode θ x y) : ¬ Same θ x y := by
  intro hs
  rcases h.2 with ⟨h1, n, hn, h2⟩ | ⟨h1, n, hn, h2⟩
  · exact H.ne n hn ((h2.symm.same.trans hs.symm).trans h1.same)
  · exact H.ne n hn ((h2.symm.same.trans hs).trans h1.same)

lemma IsNode.off (H : Prep θ) {x y : ℝ} (h : IsNode θ x y) : Off θ x ∧ Off θ y := by
  obtain ⟨⟨n, h1⟩, m, h2⟩ := h.ends
  exact ⟨(H.off_pow n).cong h1.symm, (H.off_pow m).cong h2.symm⟩

/-- The two children of a node, with incompatible words. -/
lemma IsNode.children (H : Prep θ) {x y : ℝ} (h : IsNode θ x y) : ∃ w X Y w' X' Y', Arc θ w x y X Y ∧ IsNode θ X Y ∧
    Arc θ w' x y X' Y' ∧ IsNode θ X' Y' ∧ ∀ z, Starts θ w z → Starts θ w' z → False := by
  obtain ⟨n, hn1, hn2⟩ := exists_first_diff (h.not_same H)
  obtain ⟨ox, oy⟩ := h.off H
  obtain ⟨⟨w, X, Y, a1, a2, a3, a4, a5, a6⟩, w', X', Y', b1, b2, b3, b4, b5, b6⟩ := split n ox oy h.1 hn1 hn2
  obtain ⟨⟨i, h1⟩, j, h2⟩ := h.ends
  refine ⟨w, X, Y, w', X', Y', a1, ⟨a2, Or.inr ⟨a4, n + 1 + i, by omega, ?_⟩⟩, b1, ⟨b2, Or.inl ⟨b3, n + 1 + j, by omega, ?_⟩⟩, fun z g1 g2 => ?_⟩
  · have := a3.trans (h1.mul_pow (n + 1)); rwa [← mul_assoc, ← pow_add] at this
  · have := b4.trans (h2.mul_pow (n + 1)); rwa [← mul_assoc, ← pow_add] at this
  · exact hn2 ((starts_bits a6 g1 (by omega)).trans (starts_bits g2 b6 (by omega)))

/-- The nodes are finitely many modulo `1`. -/
lemma exists_reps (H : Prep θ) : ∃ (N : ℕ) (x y : Fin N → ℝ), (∀ a, IsNode θ (x a) (y a)) ∧
    ∀ X Y, IsNode θ X Y → ∃ (a : Fin N) (i : ℤ), X = x a + i ∧ Y = y a + i := by
  classical
  set A : Set (ℝ × ℝ) := {q | IsNode θ q.1 q.2 ∧ q.1 ∈ Ico (0 : ℝ) 1} with hA
  have hfin : A.Finite := by
    have hf := H.fin.finite
    refine Set.Finite.of_finite_image (f := fun q : ℝ × ℝ => (Int.fract q.1, Int.fract q.2)) ((hf.prod hf).subset ?_) ?_
    · rintro _ ⟨q, hq, rfl⟩
      obtain ⟨⟨n, h1⟩, m, h2⟩ := hq.1.ends
      exact ⟨⟨n, h1.fract.symm⟩, m, h2.fract.symm⟩
    · rintro ⟨x, y⟩ hq ⟨x', y'⟩ hq' e
      simp only [Prod.mk.injEq] at e
      have e1 : x = x' := by have := e.1; rwa [Int.fract_eq_self.2 hq.2, Int.fract_eq_self.2 hq'.2] at this
      subst e1
      rw [(cong_of_fract e.2).eq_of_mem hq.1.1 hq'.1.1]
  have := hfin.fintype
  let e := (Fintype.equivFin A).symm
  refine ⟨Fintype.card A, fun a => (e a).1.1, fun a => (e a).1.2, fun a => (e a).2.1, fun X Y hXY => ?_⟩
  have hc := cong_add_int X (-⌊X⌋)
  have hc' := cong_add_int Y (-⌊X⌋)
  have hq : (X + ((-⌊X⌋ : ℤ) : ℝ), Y + ((-⌊X⌋ : ℤ) : ℝ)) ∈ A := by
    refine ⟨⟨⟨by linarith [hXY.1.1], by linarith [hXY.1.2]⟩, ?_⟩, by push_cast; linarith [Int.floor_le X], by push_cast; linarith [Int.lt_floor_add_one X]⟩
    rcases hXY.2 with ⟨h1, n, hn, h2⟩ | ⟨h1, n, hn, h2⟩
    · exact Or.inl ⟨hc.trans h1, n, hn, hc'.trans h2⟩
    · exact Or.inr ⟨hc'.trans h1, n, hn, hc.trans h2⟩
  refine ⟨e.symm ⟨_, hq⟩, ⌊X⌋, ?_, ?_⟩ <;> simp

/-- In a finite transitive graph every vertex leads to a vertex from which every path can return. -/
lemma exists_recurrent {κ : Type} [Finite κ] (R : κ → κ → Prop) (hr : ∀ a, R a a) (ht : ∀ a b c, R a b → R b c → R a c) (a : κ) :
    ∃ e, R a e ∧ ∀ f, R e f → R f e := by
  classical
  have := Fintype.ofFinite κ
  obtain ⟨e, he, hmin⟩ := (Finset.univ.filter fun e => R a e).exists_min_image (fun e => (Finset.univ.filter fun f => R e f).card)
    ⟨a, by simp [hr]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he hmin
  refine ⟨e, he, fun f hf => ?_⟩
  have hsub : (Finset.univ.filter fun g => R f g) ⊆ Finset.univ.filter fun g => R e g := fun g hg => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢; exact ht _ _ _ hf hg
  have h1 := Finset.eq_of_subset_of_card_le hsub (hmin f (ht _ _ _ he hf))
  have : e ∈ Finset.univ.filter fun g => R f g := by rw [h1]; simp [hr]
  simpa using this

/-- Infinitely many different itineraries avoid a finite set. -/
lemma exists_not_same {t : ℕ → ℝ} (ht : ∀ i j, i < j → ¬ Same θ (t i) (t j)) (F : Finset ℝ) : ∃ i, ∀ f ∈ F, ¬ Same θ (t i) f := by
  by_contra hcon
  push Not at hcon
  choose f hf hs using hcon
  obtain ⟨i, -, j, -, hij, e⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo (f := f) (t := (F : Set ℝ)) (fun i _ => hf i) F.finite_toSet
  have hs' : Same θ (t i) (t j) := (hs i).trans (by rw [e]; exact (hs j).symm)
  rcases lt_or_gt_of_ne hij with h | h
  · exact ht _ _ h hs'
  · exact ht _ _ h hs'.symm

lemma arc_pw {u : List ℤ} {x y : ℝ} (h : Arc θ u x y x y) (n : ℕ) : Arc θ (pw u n) x y x y := by
  induction n with
  | zero => exact Arc.refl _ _
  | succ n ih => exact h.trans ih

/-- Two words `u^i v ⋯`, `u^j v ⋯` with `i < j` are incompatible, if `u ⋯`, `v ⋯` are. -/
lemma incomp_pw {u v : List ℤ} (h : ∀ z, Starts θ u z → Starts θ v z → False) {i j : ℕ} (hij : i < j) {z : ℝ}
    (h1 : Starts θ (pw u i ++ v) z) (h2 : Starts θ (pw u j) z) : False := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
  rw [show i + k + 1 = i + (k + 1) by ring, pw_add] at h2
  exact h _ (starts_append.1 (starts_append.1 h2).2).1 (starts_append.1 h1).2

/-- **The marked pairs.** From every node one reaches a pair of periodic angles `t₁`, `t₂` with one itinerary, different from those of the
angles `2^n θ`; it has infinitely many pull-backs that separate the node. -/
theorem exists_node_pairs (H : Prep θ) {x y : ℝ} (hxy : IsNode θ x y) : ∃ t₁ t₂ : ℝ, ∃ q ≥ 1, Cong (2 ^ q * t₁) t₁ ∧ Cong (2 ^ q * t₂) t₂ ∧
    Same θ t₁ t₂ ∧ (∀ n : ℕ, ¬ Same θ t₁ (2 ^ n * θ)) ∧ ∀ F : Finset ℝ, ∃ (w : List ℤ) (m : ℤ), G θ w t₁ + m ∈ Ioo x y ∧
      G θ w t₂ + m ∈ Ioo y (x + 1) ∧ ∀ f ∈ F, ¬ Same θ (G θ w t₁) f := by
  classical
  obtain ⟨N, xs, ys, hnode, hrep⟩ := exists_reps H
  let R : Fin N → Fin N → Prop := fun a b => ∃ w, Arc θ w (xs a) (ys a) (xs b) (ys b)
  have hto : ∀ {w : List ℤ} {x y X Y : ℝ}, Arc θ w x y X Y → IsNode θ X Y → ∃ b, Arc θ w x y (xs b) (ys b) := by
    intro w x y X Y h hN
    obtain ⟨b, i, rfl, rfl⟩ := hrep _ _ hN
    refine ⟨b, ?_⟩
    have := h.shift 0 (-i)
    convert this using 1 <;> push_cast <;> ring
  obtain ⟨a, ha⟩ := hto (Arc.refl x y) hxy
  obtain ⟨e, ⟨w₀, hw₀⟩, hrec⟩ := exists_recurrent R (fun a => ⟨[], Arc.refl _ _⟩)
    (fun a b c ⟨w, h⟩ ⟨w', h'⟩ => ⟨w ++ w', h.trans h'⟩) a
  have hpath : Arc θ ([] ++ w₀) x y (xs e) (ys e) := ha.trans hw₀
  rw [List.nil_append] at hpath
  -- two loops
  obtain ⟨u, v, hu, hv, hinc⟩ : ∃ u v, Arc θ u (xs e) (ys e) (xs e) (ys e) ∧ Arc θ v (xs e) (ys e) (xs e) (ys e) ∧
      ∀ z, Starts θ u z → Starts θ v z → False := by
    obtain ⟨w, X, Y, w', X', Y', a1, a2, b1, b2, hi⟩ := (hnode e).children H
    obtain ⟨f, hf⟩ := hto a1 a2
    obtain ⟨g, hg⟩ := hto b1 b2
    obtain ⟨r, hr⟩ := hrec f ⟨_, hf⟩
    obtain ⟨s, hs⟩ := hrec g ⟨_, hg⟩
    exact ⟨w ++ r, w' ++ s, hf.trans hr, hg.trans hs, fun z g1 g2 => hi z (starts_append.1 g1).1 (starts_append.1 g2).1⟩
  have hv0 : v ≠ [] := by
    rintro rfl
    exact hinc _ (starts_G u 0) trivial
  have hexy := (hnode e).1
  -- the periodic angles of the loops `u^i v`
  have hloop : ∀ i, ∃ t₁ t₂ : ℝ, t₁ ∈ Icc (xs e) (ys e) ∧ t₂ ∈ Icc (ys e) (xs e + 1) ∧ (∃ q ≥ 1, Cong (2 ^ q * t₁) t₁ ∧ Cong (2 ^ q * t₂) t₂) ∧
      Same θ t₁ t₂ ∧ Starts θ (pw u i ++ v) t₁ := by
    intro i
    have hne : pw u i ++ v ≠ [] := by simp [hv0]
    obtain ⟨m, h1, h2⟩ := (arc_pw hu i).trans hv
    obtain ⟨t₁, a1, a2, a3⟩ := exists_periodic_of_loop H.off hne hexy.1 h1
    obtain ⟨t₂, b1, b2, b3⟩ := exists_periodic_of_loop H.off hne hexy.2 h2
    exact ⟨t₁, t₂, a1, b1, ⟨_, List.length_pos_iff.2 hne, a2, b2⟩, same_of_pw hne a3 b3, by have := a3 1; simpa only [pw, List.append_nil] using this⟩
  choose t₁ t₂ h1 h2 h3 h4 h5 using hloop
  have hdiff : ∀ i j, i < j → ¬ Same θ (t₁ i) (t₁ j) := fun i j hij hs =>
    incomp_pw hinc hij (hs.starts (h5 i)) (starts_append.1 (h5 j)).1
  obtain ⟨i, hi⟩ := exists_not_same hdiff H.fin.finite.toFinset
  have hiθ : ∀ n : ℕ, ¬ Same θ (t₁ i) (2 ^ n * θ) := fun n hs => by
    refine hi (Int.fract (2 ^ n * θ)) (by simp) (hs.trans (Cong.same ⟨⌊(2 : ℝ) ^ n * θ⌋, ?_⟩))
    linarith [Int.fract_add_floor ((2 : ℝ) ^ n * θ)]
  obtain ⟨⟨n, e1⟩, m, e2⟩ := (hnode e).ends
  have hne : ∀ {t z : ℝ} {n : ℕ}, Same θ (t₁ i) t → Cong z (2 ^ n * θ) → t ≠ z := by
    rintro t _ n hs hz rfl
    exact hiθ n (hs.trans hz.same)
  have o1 : t₁ i ∈ Ioo (xs e) (ys e) := ⟨lt_of_le_of_ne (h1 i).1 (hne (Same.refl _) e1).symm, lt_of_le_of_ne (h1 i).2 (hne (Same.refl _) e2)⟩
  have e1' : Cong (xs e + 1) (2 ^ n * θ) := Cong.trans ⟨1, by push_cast; ring⟩ e1
  have o2 : t₂ i ∈ Ioo (ys e) (xs e + 1) := ⟨lt_of_le_of_ne (h2 i).1 (hne (h4 i) e2).symm, lt_of_le_of_ne (h2 i).2 (hne (h4 i) e1')⟩
  obtain ⟨q, hq, q1, q2⟩ := h3 i
  refine ⟨t₁ i, t₂ i, q, hq, q1, q2, h4 i, hiθ, fun F => ?_⟩
  have hdiff' : ∀ M M', M < M' → ¬ Same θ (G θ (w₀ ++ pw u M) (t₁ i)) (G θ (w₀ ++ pw u M') (t₁ i)) := by
    intro M M' hM hs
    have s1 := hs.starts (starts_G _ _)
    have hS := hs.starts (w := w₀ ++ pw u M ++ (pw u i ++ v))
      (starts_append.2 ⟨starts_G _ _, (pow_G (θ := θ) (w₀ ++ pw u M) (t₁ i)).symm.starts (h5 i)⟩)
    have hS' : Starts θ (w₀ ++ (pw u M ++ (pw u i ++ v))) (G θ (w₀ ++ pw u M') (t₁ i)) := by rwa [← List.append_assoc]
    have hT : Starts θ (w₀ ++ (pw u M' ++ (pw u i ++ v))) (G θ (w₀ ++ pw u M') (t₁ i)) := by
      rw [← List.append_assoc]
      exact starts_append.2 ⟨starts_G _ _, (pow_G (θ := θ) (w₀ ++ pw u M') (t₁ i)).symm.starts (h5 i)⟩
    have g1 := (starts_append.1 hS').2
    have g2 := (starts_append.1 hT).2
    rw [← List.append_assoc, ← pw_add] at g1 g2
    exact incomp_pw hinc (show M + i < M' + i by omega) g1 (starts_append.1 g2).1
  obtain ⟨M, hM⟩ := exists_not_same hdiff' F
  obtain ⟨m, k1, k2⟩ := hpath.trans (arc_pw hu M)
  exact ⟨w₀ ++ pw u M, m, k1 _ o1, k2 _ o2, hM⟩

/-! ## Periodic angles against finite orbits -/

/-- A periodic angle and an angle with another itinerary lead to a node. -/
theorem exists_node_of_periodic (H : Prep θ) {x y : ℝ} {q : ℕ} (hq : 1 ≤ q) (hx : Cong (2 ^ q * x) x) (hy : Off θ y)
    (hxy : y ∈ Ioo x (x + 1)) (hne : ¬ Same θ x y) : ∃ w X Y, Arc θ w x y X Y ∧ IsNode θ X Y := by
  obtain ⟨n, hn1, hn2⟩ := exists_first_diff hne
  obtain ⟨⟨w, X, Y, a1, a2, a3, a4, -, -⟩, -⟩ := split n (off_of_periodic H.off hq hx) hy hxy hn1 hn2
  have hX : Cong (2 ^ q * X) X := by
    have h1 := (a3.mul_pow q).trans (Cong.trans ⟨0, by push_cast; ring⟩ (hx.mul_pow (n + 1)))
    exact h1.trans a3.symm
  have hXY : ¬ Same θ X Y := fun h => H.not_same hq hX (h.trans a4.same)
  obtain ⟨m, hm1, hm2⟩ := exists_first_diff hXY
  obtain ⟨-, w', X', Y', b1, b2, b3, b4, -, -⟩ := split m (off_of_periodic H.off hq hX) (H.off.cong a4.symm) a2 hm1 hm2
  exact ⟨w ++ w', X', Y', a1.trans b1, b2, Or.inl ⟨b3, m + 1, by omega, b4.trans (a4.mul_pow _)⟩⟩

/-- The three arcs of `x < a ≤ b < x + 1`. -/
def Tri (θ : ℝ) (w : List ℤ) (x a b X A B : ℝ) : Prop := (∀ T ∈ Ioo X A, G θ w T ∈ Ioo x a) ∧ (∀ T ∈ Ioo A B, G θ w T ∈ Ioo a b) ∧
  ∀ T ∈ Ioo B (X + 1), G θ w T ∈ Ioo b (x + 1)

lemma Tri.trans {w w' : List ℤ} {x a b X A B X' A' B' : ℝ} (h : Tri θ w x a b X A B) (h' : Tri θ w' X A B X' A' B') :
    Tri θ (w ++ w') x a b X' A' B' :=
  ⟨fun T hT => by rw [G_append]; exact h.1 _ (h'.1 T hT), fun T hT => by rw [G_append]; exact h.2.1 _ (h'.2.1 T hT),
    fun T hT => by rw [G_append]; exact h.2.2 _ (h'.2.2 T hT)⟩

/-- **One pair for all the angles between `a` and `b`.** Let `x` be periodic, and let the angles `a ≤ b` in `(x, x + 1)` have finite orbits and
other itineraries than `x`. If no angle of the period of `x` between `a` and `b` has the itinerary of `x`, a branch maps the two arcs of a node
into the arcs `(x, a)` and `(b, x + 1)`. -/
theorem exists_sector_word (H : Prep θ) {x a b : ℝ} {q : ℕ} (hq : 1 ≤ q) (hx : Cong (2 ^ q * x) x) (ha : a ∈ Ioo x (x + 1))
    (hb : b ∈ Ioo x (x + 1)) (hab : a ≤ b) (oa : Off θ a) (ob : Off θ b) (fa : FinOrb a) (fb : FinOrb b) (sa : ¬ Same θ x a)
    (sb : ¬ Same θ x b) (hno : ∀ t ∈ Ioo a b, Cong (2 ^ q * t) t → ¬ Same θ t x) : ∃ w X Y, IsNode θ X Y ∧ ∃ m : ℤ,
      (∀ T ∈ Ioo X Y, G θ w T + m ∈ Ioo x a) ∧ ∀ T ∈ Ioo Y (X + 1), G θ w T + m ∈ Ioo b (x + 1) := by
  let Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun s => (up θ s.1, stepPt θ s.1 s.2.1, stepPt θ s.1 s.2.2)
  let st : ℕ → ℝ × ℝ × ℝ := fun n => Φ^[n] (x, a, b)
  have hst : ∀ n, st (n + 1) = Φ (st n) := fun n => Function.iterate_succ_apply' _ _ _
  -- the class of a point of the state
  let Cl : ℝ → ℝ → Prop := fun a z => (∃ i : ℕ, Cong z (2 ^ i * a)) ∨ ∃ i : ℕ, Cong z (2 ^ i * θ)
  have hInv : ∀ n, Cong (st n).1 (2 ^ n * x) ∧ ((st n).2.1 ∈ Ioo (st n).1 ((st n).1 + 1) ∧ Cl a (st n).2.1 ∧ ¬ Same θ (st n).1 (st n).2.1) ∧
      ((st n).2.2 ∈ Ioo (st n).1 ((st n).1 + 1) ∧ Cl b (st n).2.2 ∧ ¬ Same θ (st n).1 (st n).2.2) ∧ (st n).2.1 ≤ (st n).2.2 := by
    have hper : ∀ {n : ℕ} {z : ℝ}, Cong z (2 ^ n * x) → Cong (2 ^ q * z) z := fun {n z} hz => by
      have h1 := (hz.mul_pow q).trans (Cong.trans ⟨0, by push_cast; ring⟩ (hx.mul_pow n))
      exact h1.trans hz.symm
    have hoff : ∀ {a z : ℝ}, Off θ a → Cl a z → Off θ z := fun ha hz => by
      rcases hz with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact (ha.mul_pow i).cong hi.symm
      · exact (H.off_pow i).cong hi.symm
    have one : ∀ {a X z : ℝ}, Cong (2 ^ q * X) X → Off θ a → z ∈ Ioo X (X + 1) ∧ Cl a z ∧ ¬ Same θ X z →
        stepPt θ X z ∈ Ioo (up θ X) (up θ X + 1) ∧ Cl a (stepPt θ X z) ∧ ¬ Same θ (up θ X) (stepPt θ X z) := by
      rintro a X z hX oa ⟨h1, h2, h3⟩
      refine ⟨(step_spec (off_of_periodic H.off hq hX) h1).1, ?_⟩
      have hX' : Cong (2 ^ q * up θ X) (up θ X) := by
        have h1 := ((cong_up (θ := θ) X).mul_pow q).trans (Cong.trans ⟨0, by push_cast; ring⟩ hX.two_mul)
        exact h1.trans (cong_up X).symm
      by_cases h : bit θ z = bit θ X
      · rw [stepPt_same h]
        refine ⟨?_, fun hs => h3 (same_of_bit h.symm (((cong_up X).symm.same.trans hs).trans (cong_up z).same))⟩
        rcases h2 with ⟨i, hi⟩ | ⟨i, hi⟩
        · refine Or.inl ⟨i + 1, ?_⟩
          have := (cong_up (θ := θ) z).trans hi.two_mul; rwa [← mul_assoc, ← pow_succ'] at this
        · refine Or.inr ⟨i + 1, ?_⟩
          have := (cong_up (θ := θ) z).trans hi.two_mul; rwa [← mul_assoc, ← pow_succ'] at this
      · rw [stepPt_ne h]
        exact ⟨Or.inr ⟨0, by simpa using cong_theta _⟩, fun hs => H.not_same hq hX' (hs.trans (cong_theta _).same)⟩
    intro n
    induction n with
    | zero => exact ⟨by simpa [st] using Cong.refl x, ⟨ha, Or.inl ⟨0, by simpa [st] using Cong.refl a⟩, sa⟩,
        ⟨hb, Or.inl ⟨0, by simpa [st] using Cong.refl b⟩, sb⟩, hab⟩
    | succ n ih =>
      obtain ⟨i1, i2, i3, i4⟩ := ih
      rw [hst]
      refine ⟨?_, one (hper i1) oa i2, one (hper i1) ob i3, stepPt_mono (off_of_periodic H.off hq (hper i1)) i2.1 i3.1 i4⟩
      have := (cong_up (θ := θ) (st n).1).trans i1.two_mul; rwa [← mul_assoc, ← pow_succ'] at this
  have hper : ∀ n, Cong (2 ^ q * (st n).1) (st n).1 := fun n => by
    have h1 := ((hInv n).1.mul_pow q).trans (Cong.trans ⟨0, by push_cast; ring⟩ (hx.mul_pow n))
    exact h1.trans (hInv n).1.symm
  -- the word between two states
  have hword : ∀ n k, ∃ w : List ℤ, w.length = k ∧ Starts θ w (st n).1 ∧
      Tri θ w (st n).1 (st n).2.1 (st n).2.2 (st (n + k)).1 (st (n + k)).2.1 (st (n + k)).2.2 := by
    intro n k
    induction k with
    | zero => exact ⟨[], rfl, trivial, fun T hT => hT, fun T hT => hT, fun T hT => hT⟩
    | succ k ih =>
      obtain ⟨w, w1, w2, w3⟩ := ih
      obtain ⟨i1, i2, i3, i4⟩ := hInv (n + k)
      have ox := off_of_periodic H.off hq (hper (n + k))
      obtain ⟨-, a1, a2⟩ := step_spec ox i2.1
      obtain ⟨-, b1, b2⟩ := step_spec ox i3.1
      refine ⟨w ++ [bit θ (st (n + k)).1], by simp [w1], starts_append.2 ⟨w2, ?_⟩, w3.trans ?_⟩
      · have h1 : Cong (2 ^ w.length * (st n).1) (st (n + k)).1 := by
          have := (hInv n).1.mul_pow w.length
          rw [← mul_assoc, ← pow_add, w1, add_comm k n] at this
          rw [w1]
          exact this.trans i1.symm
        exact h1.symm.starts ⟨(bit_mod _ _).symm, trivial⟩
      · rw [← add_assoc, hst]
        have m1 := (step_spec ox i2.1).1
        have m2 := (step_spec ox i3.1).1
        exact ⟨a1, fun T hT => ⟨(a2 T ⟨hT.1, hT.2.trans m2.2⟩).1, (b1 T ⟨m1.1.trans hT.1, hT.2⟩).2⟩, b2⟩
  by_cases hcase : ∃ n, (st n).2.1 = (st n).2.2
  · -- `a` and `b` have become one point
    obtain ⟨n, hn⟩ := hcase
    obtain ⟨w, -, -, w1, -, w3⟩ := hword 0 n
    rw [zero_add] at w1 w3
    obtain ⟨-, ⟨i1, i2, i3⟩, -, -⟩ := hInv n
    have ho : Off θ (st n).2.1 := by
      rcases i2 with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact (oa.mul_pow i).cong hi.symm
      · exact (H.off_pow i).cong hi.symm
    obtain ⟨w', X, Y, ⟨m, h1, h2⟩, hN⟩ := exists_node_of_periodic H hq (hper n) ho i1 i3
    refine ⟨w ++ w', X, Y, hN, m, fun T hT => ?_, fun T hT => ?_⟩
    · rw [G_append, ← G_add_int]; exact w1 _ (h1 T hT)
    · rw [G_append, ← G_add_int]; exact w3 _ (by rw [← hn]; exact h2 T hT)
  · -- otherwise the states repeat
    exfalso
    push Not at hcase
    set S : Set ℝ := (range fun n : ℕ => Int.fract ((2 : ℝ) ^ n * x)) ∪ (range fun n : ℕ => Int.fract ((2 : ℝ) ^ n * a)) ∪
      (range fun n : ℕ => Int.fract ((2 : ℝ) ^ n * b)) ∪ range fun n : ℕ => Int.fract ((2 : ℝ) ^ n * θ) with hS
    have hSf : S.Finite := (((FinOrb.of_periodic hq hx).finite.union fa.finite).union fb.finite).union H.fin.finite
    obtain ⟨i, -, j, -, hij, e⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo
      (f := fun n : ℕ => (Int.fract (st n).1, Int.fract (st n).2.1, Int.fract (st n).2.2)) (t := S ×ˢ S ×ˢ S) (fun n _ => by
        obtain ⟨i1, ⟨-, i2, -⟩, ⟨-, i3, -⟩, -⟩ := hInv n
        refine ⟨Or.inl (Or.inl (Or.inl ⟨n, i1.fract.symm⟩)), ?_, ?_⟩
        · rcases i2 with ⟨k, hk⟩ | ⟨k, hk⟩
          · exact Or.inl (Or.inl (Or.inr ⟨k, hk.fract.symm⟩))
          · exact Or.inr ⟨k, hk.fract.symm⟩
        · rcases i3 with ⟨k, hk⟩ | ⟨k, hk⟩
          · exact Or.inl (Or.inr ⟨k, hk.fract.symm⟩)
          · exact Or.inr ⟨k, hk.fract.symm⟩) (hSf.prod (hSf.prod hSf))
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm e.symm (by omega)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2, e3⟩ := e
    obtain ⟨w, w1, w2, -, w3, -⟩ := hword i (k + 1)
    rw [← add_assoc] at w3
    obtain ⟨-, ⟨p1, -, p2⟩, ⟨p3, -, p4⟩, p5⟩ := hInv i
    obtain ⟨-, ⟨r1, -, -⟩, ⟨r3, -, -⟩, -⟩ := hInv (i + k + 1)
    obtain ⟨m, hm⟩ := (cong_of_fract e1).symm
    have ea : (st (i + k + 1)).2.1 = (st i).2.1 + m :=
      ((cong_of_fract e2).symm.trans (cong_add_int _ m).symm).eq_of_mem r1 ⟨by rw [hm]; linarith [p1.1], by rw [hm]; linarith [p1.2]⟩
    have eb : (st (i + k + 1)).2.2 = (st i).2.2 + m :=
      ((cong_of_fract e3).symm.trans (cong_add_int _ m).symm).eq_of_mem r3 ⟨by rw [hm]; linarith [p3.1], by rw [hm]; linarith [p3.2]⟩
    have hw0 : w ≠ [] := by rintro rfl; simp at w1
    obtain ⟨t, t1, t2, t3⟩ := exists_periodic_of_loop H.off hw0 (lt_of_le_of_ne p5 (hcase i)) (m := m) fun T hT => by
      rw [← G_add_int]
      exact w3 _ ⟨by rw [ea]; linarith [hT.1], by rw [eb]; linarith [hT.2]⟩
    have hxw : Cong (2 ^ w.length * (st i).1) (st i).1 := by
      have h1 := (hInv i).1.mul_pow w.length
      rw [← mul_assoc, ← pow_add, w1, show k + 1 + i = i + k + 1 by ring] at h1
      rw [w1]
      exact (h1.trans (hInv (i + k + 1)).1.symm).trans (cong_of_fract e1).symm
    have hts : Same θ t (st i).1 := same_of_pw hw0 t3 (starts_pw w2 hxw)
    have t1' : t ∈ Ioo (st i).2.1 (st i).2.2 := ⟨lt_of_le_of_ne t1.1 fun e => p2 (by rw [e]; exact hts.symm),
      lt_of_le_of_ne t1.2 fun e => p4 (by rw [← e]; exact hts.symm)⟩
    obtain ⟨w', w1', w2', -, w3', -⟩ := hword 0 i
    rw [zero_add] at w3'
    have hin := w3' t t1'
    have hsame : Same θ (G θ w' t) x := same_of_starts (starts_G _ _) w2' (by
      refine ((pow_G w' t).same.trans hts).trans ?_
      rw [w1']; exact (hInv i).1.same)
    refine hno _ hin (period_of_same hx ?_ hsame) hsame
    refine ⟨w'.length, w.length, List.length_pos_iff.2 hw0, ?_⟩
    have h1 := (pow_G (θ := θ) w' t)
    have h2 := (h1.mul_pow w.length).trans (t2.trans h1.symm)
    rwa [← mul_assoc, ← pow_add, add_comm] at h2

end

end MLC.Quadratic.Itin
