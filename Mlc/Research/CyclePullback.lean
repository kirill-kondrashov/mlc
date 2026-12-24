import Mlc.Research.OuterPair

/-!
# The pull-back of a characteristic pair along a parabolic cycle

Let `(a, b)` be a characteristic pair with the class of `ζ` alone on its side (`exists_outer_charPair`). The component of `f^{-i}` of this side at `f^{d-i}(ζ)` is
cut out by two pairs `(y, x')` and `(y', x + 1)`, `x < y < x' < y' < x + 1`, and `2^i` maps the arcs `(x, y)` and `(x', y')` onto `(a, b)` modulo `1`. `Quad` is
this structure.

* `Quad.one`: the first step, where the side contains `c`: the component is a strip around `0`. `Quad.step`: the next steps, where `c` is not in the component.
* `Quad.position`: as `(a, b)` is characteristic, both of `a`, `b` are in one of the arcs `[y, x']`, `[y', x + 1]`.
* `Quad.gap_zero`: for `i < d` the two arcs do not meet `(a, b)`.
* **`exists_return`**: for `i = d` the two arcs are inside `(a, b)`, and their images under `1, …, d - 1` doublings do not meet `(a, b)`.

By hand: no source was used. No improvement on the literature.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c ζ : ℂ} {N d i : ℕ} {a b x y x' y' : ℝ} {v w w' : ℂ}

/-- The component of `f^{-i}` of the side `(a, b)` at `f^{d-i}(ζ)`: the complement of the sides `(y, x')` and `(y', x + 1)`. -/
structure Quad (c ζ : ℂ) (N d : ℕ) (a b : ℝ) (v : ℂ) (i : ℕ) (x y x' y' : ℝ) (w w' : ℂ) : Prop where
  lt : x < y
  lt' : x' < y'
  p₁ : RepPair c y x' w
  p₂ : RepPair c y' (x + 1) w'
  ne : w ≠ w'
  out₁ : ¬ PtSide (psiU c) y x' w ((fc c)^[d - i] ζ)
  out₂ : ¬ PtSide (psiU c) y' (x + 1) w' ((fc c)^[d - i] ζ)
  ang : ∃ m : ℤ, (2 : ℝ) ^ i * x = a + m ∧ (2 : ℝ) ^ i * y = b + m
  ang' : ∃ m : ℤ, (2 : ℝ) ^ i * x' = a + m ∧ (2 : ℝ) ^ i * y' = b + m
  map : ∀ p, InBasin c ζ N p → ¬ PtSide (psiU c) y x' w p → ¬ PtSide (psiU c) y' (x + 1) w' p → PtSide (psiU c) a b v ((fc c)^[i] p)
  gap : ∀ j, 1 ≤ j → j < i → ∀ t, (x ≤ t ∧ t ≤ y) ∨ (x' ≤ t ∧ t ≤ y') → ∀ l : ℤ, ¬ (a < 2 ^ j * t + l ∧ 2 ^ j * t + l < b)

namespace Quad

/-- The two arcs in the other order. -/
lemma swap (T : Quad c ζ N d a b v i x y x' y' w w') : Quad c ζ N d a b v i x' y' (x + 1) (y + 1) w' w := by
  obtain ⟨m, h1, h2⟩ := T.ang
  have P := T.p₁.add_int 1
  have hiff : ∀ p, PtSide (psiU c) (y + 1) (x' + 1) w p ↔ PtSide (psiU c) y x' w p := fun p =>
    ⟨fun h => by have := h.add_int (-1); push_cast at this; simpa using this, fun h => by simpa using h.add_int 1⟩
  refine ⟨T.lt', by linarith [T.lt], T.p₂, by simpa using P, T.ne.symm, T.out₂, fun h => T.out₁ ((hiff _).1 h), T.ang',
    ⟨m + 2 ^ i, by push_cast; linear_combination h1, by push_cast; linear_combination h2⟩, fun p hp h1 h2 => T.map p hp (fun h => h2 ((hiff _).2 h)) h1,
    fun j hj hji t ht l => ?_⟩
  rcases ht with ht | ht
  · exact T.gap j hj hji t (Or.inr ht) l
  · have h := T.gap j hj hji (t - 1) (Or.inl ⟨by linarith [ht.1], by linarith [ht.2]⟩) (l + 2 ^ j)
    intro h3; exact h (by push_cast; constructor <;> linarith [h3.1, h3.2])

/-- The same arcs, shifted by `1`. -/
lemma shift (T : Quad c ζ N d a b v i x y x' y' w w') : Quad c ζ N d a b v i (x + 1) (y + 1) (x' + 1) (y' + 1) w w' := T.swap.swap

variable (T : Quad c ζ N d a b v i x y x' y' w w')

section Pos

variable (hc : c ∈ MandelbrotSet) (R : RepPair c a b v) (O : OffSector a b)
include T hc R O

omit hc in
/-- No image of `a` or `b` is in the arcs. -/
lemma not_mem_arc {s : ℝ} (hs : s = a ∨ s = b) (l : ℤ) : ¬ (x < s + l ∧ s + l < y) ∧ ¬ (x' < s + l ∧ s + l < y') := by
  have h2 : (0 : ℝ) < 2 ^ i := by positivity
  have key : ∀ {p q : ℝ} {m : ℤ}, (2 : ℝ) ^ i * p = a + m → (2 : ℝ) ^ i * q = b + m → ¬ (p < s + l ∧ s + l < q) := by
    rintro p q m h3 h4 ⟨h5, h6⟩
    have h5 := mul_lt_mul_of_pos_left h5 h2
    have h6 := mul_lt_mul_of_pos_left h6 h2
    have h7 := O i (2 ^ i * l - m)
    push_cast at h7
    rcases hs with rfl | rfl
    · exact h7.1 ⟨by linarith, by linarith⟩
    · exact h7.2 ⟨by linarith, by linarith⟩
  obtain ⟨m, h3, h4⟩ := T.ang
  obtain ⟨m', h3', h4'⟩ := T.ang'
  exact ⟨key h3 h4, key h3' h4'⟩

/-- **The position of the pair `(a, b)`.** -/
lemma position : ∃ k : ℤ, (y ≤ a + k ∧ b + k ≤ x') ∨ (y ≤ b + k - 1 ∧ a + k ≤ x') ∨ (y' ≤ a + k ∧ b + k ≤ x + 1) ∨ (y' ≤ b + k - 1 ∧ a + k ≤ x + 1) := by
  have hab := R.lt
  have hba := R.len
  have h1 := T.lt
  have h2 := T.p₁.lt
  have h3 := T.lt'
  have h4 := T.p₂.lt
  have norm : ∀ s, s = a ∨ s = b → ∃ k : ℤ, (y ≤ s + k ∧ s + k ≤ x') ∨ (y' ≤ s + k ∧ s + k ≤ x + 1) := fun s hs => by
    obtain ⟨k, k1, k2⟩ : ∃ k : ℤ, x < s + k ∧ s + k ≤ x + 1 := by
      refine ⟨⌊x - s⌋ + 1, ?_, ?_⟩ <;> push_cast <;> linarith [Int.lt_floor_add_one (x - s), Int.floor_le (x - s)]
    have g := T.not_mem_arc R O hs k
    refine ⟨k, ?_⟩
    have g1 : y ≤ s + k := by by_contra h; exact g.1 ⟨k1, not_le.1 h⟩
    by_cases g2 : s + k ≤ x'
    · exact Or.inl ⟨g1, g2⟩
    · exact Or.inr ⟨by by_contra h; exact g.2 ⟨not_le.1 g2, not_le.1 h⟩, k2⟩
  -- an end in an arc puts the landing point at the ends of the arc
  have land : ∀ {p q : ℝ} {u : ℂ} {s s' : ℝ} {k k' : ℤ}, RepPair c p q u → Lands c s v → Lands c s' v → p ≤ s + k → s + k ≤ q →
      q < s' + k' → s' + k' < p + 1 → v = u := by
    intro p q u s s' k k' Q hs hs' g1 g2 g3 g4
    rcases g1.eq_or_lt with g1 | g1
    · exact tendsto_nhds_unique (hs.add_int k) (g1 ▸ Q.left)
    rcases g2.eq_or_lt with g2 | g2
    · exact tendsto_nhds_unique (hs.add_int k) (g2 ▸ Q.right)
    by_contra hne
    obtain ⟨j, j1, j2⟩ := unlinked_of_lands hc (Ne.symm hne) Q.left Q.right (hs.add_int k) (hs'.add_int k') Q.len g1 g2
    have e1 : (j : ℝ) < 0 := by linarith
    have e2 : (-1 : ℝ) < j := by linarith
    have e1 : j < 0 := by exact_mod_cast e1
    have e2 : -1 < j := by exact_mod_cast e2
    omega
  -- the ends are not in different arcs
  have mixed : ∀ {s s' : ℝ} {k k' : ℤ}, Lands c s v → Lands c s' v → y ≤ s + k → s + k ≤ x' → y' ≤ s' + k' → s' + k' ≤ x + 1 → False := by
    intro s s' k k' hs hs' g1 g2 g3 g4
    have e1 := land T.p₁ hs hs' g1 g2 (by linarith) (by linarith)
    have e2 := land (k' := k + 1) T.p₂ hs' hs g3 g4 (by push_cast; linarith) (by push_cast; linarith)
    exact T.ne (e1.symm.trans e2)
  have ints : ∀ {k l : ℤ} {p q : ℝ}, p ≤ a + k → a + k ≤ q → p ≤ b + l → b + l ≤ q → q < p + 1 → (p ≤ a + k ∧ b + k ≤ q) ∨ (p ≤ b + k - 1 ∧ a + k ≤ q) := by
    intro k l p q g1 g2 g3 g4 g5
    have e1 : ((l - k : ℤ) : ℝ) < 1 := by push_cast; linarith
    have e2 : (-2 : ℝ) < (l - k : ℤ) := by push_cast; linarith
    have e1 : l - k < 1 := by exact_mod_cast e1
    have e2 : -2 < l - k := by exact_mod_cast e2
    rcases (by omega : l = k ∨ l = k - 1) with rfl | rfl
    · exact Or.inl ⟨g1, g4⟩
    · push_cast at g3; exact Or.inr ⟨by linarith, g2⟩
  obtain ⟨k, ha | ha⟩ := norm a (Or.inl rfl) <;> obtain ⟨l, hb | hb⟩ := norm b (Or.inr rfl)
  · rcases ints ha.1 ha.2 hb.1 hb.2 (by linarith) with h | h
    · exact ⟨k, Or.inl h⟩
    · exact ⟨k, Or.inr (Or.inl h)⟩
  · exact (mixed R.left R.right ha.1 ha.2 hb.1 hb.2).elim
  · exact (mixed R.right R.left hb.1 hb.2 ha.1 ha.2).elim
  · rcases ints ha.1 ha.2 hb.1 hb.2 (by linarith) with h | h
    · exact ⟨k, Or.inr (Or.inr (Or.inl h))⟩
    · exact ⟨k, Or.inr (Or.inr (Or.inr h))⟩

/-- **Below the return the arcs do not meet `(a, b)`.** -/
lemma gap_zero (P : ParaPt c ζ N) (h : ¬ PtSide (psiU c) a b v ((fc c)^[d - i] ζ)) {t : ℝ} (ht : (x ≤ t ∧ t ≤ y) ∨ (x' ≤ t ∧ t ≤ y')) (l : ℤ) :
    ¬ (a < t + l ∧ t + l < b) := by
  have h1 := T.lt
  have h2 := T.p₁.lt
  have h3 := T.lt'
  have h4 := T.p₂.lt
  have hop := (R.side_or hc P (P.inBasin (d - i))).resolve_left h
  -- the opposite side is not inside a cut side
  have key : ∀ {p q : ℝ} {u : ℂ} {k : ℤ}, RepPair c p q u → ¬ PtSide (psiU c) p q u ((fc c)^[d - i] ζ) → p ≤ b + k - 1 → a + k ≤ q → False := by
    intro p q u k Q g1 g2 g3
    refine g1 ((R.opp.add_int (k - 1)).mono hc Q (by push_cast; linarith) (by push_cast; linarith) (hop.add_int (k - 1)))
  have ints : ∀ {k : ℤ} {p q : ℝ}, p ≤ a + k → b + k ≤ q → q ≤ p + 1 → (q ≤ t ∧ t ≤ p + 1) ∨ (q ≤ t + 1 ∧ t + 1 ≤ p + 1) → ¬ (a < t + l ∧ t + l < b) := by
    rintro k p q g1 g2 g3 g4 ⟨g5, g6⟩
    rcases g4 with g4 | g4
    · have e1 : ((l + k : ℤ) : ℝ) < 0 := by push_cast; linarith
      have e2 : (-1 : ℝ) < (l + k : ℤ) := by push_cast; linarith
      have e1 : l + k < 0 := by exact_mod_cast e1
      have e2 : -1 < l + k := by exact_mod_cast e2
      omega
    · have e1 : ((l + k : ℤ) : ℝ) < 1 := by push_cast; linarith
      have e2 : (0 : ℝ) < (l + k : ℤ) := by push_cast; linarith
      have e1 : l + k < 1 := by exact_mod_cast e1
      have e2 : 0 < l + k := by exact_mod_cast e2
      omega
  obtain ⟨k, ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩⟩ := T.position hc R O
  · refine ints g1 g2 (by linarith) ?_
    rcases ht with ht | ht
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨ht.1, by linarith⟩
  · exact (key T.p₁ T.out₁ g1 g2).elim
  · refine ints g1 g2 (by linarith) ?_
    rcases ht with ht | ht
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  · exact (key T.p₂ T.out₂ g1 g2).elim

end Pos

/-! ## The steps -/

/-- The first step: `c` is on the side, and the component is a strip around `0`. -/
lemma one (C : CycleClasses c ζ N d) (hc : c ∈ MandelbrotSet) (R : RepPair c a b v) (hS : Single c ζ d 0 a b v) :
    ∃ w, Quad c ζ N d a b v 1 (a / 2) (b / 2) (a / 2 + 1 / 2) (b / 2 + 1 / 2) w (-w) := by
  have hab := R.lt
  have hba := R.len
  have hcs := (C.val _ _ _ R).2 hS.1
  obtain ⟨w, L, hw⟩ := R.opp.lift hc C.para (R.not_both hc hcs)
  have hiff := fun x => RepPair.side_half_iff (x := x) hc L hw R.opp.len
  have L' := L.neg hc
  have e1 : (a + 1) / 2 = a / 2 + 1 / 2 := by ring
  have e2 : a / 2 + 1 / 2 + 1 / 2 = a / 2 + 1 := by ring
  simp only [e1, e2] at L L' hiff
  have hz : ¬ PtSide (psiU c) b (a + 1) v (fc c ((fc c)^[d - 1] ζ)) := by
    rw [← Function.iterate_succ_apply' (fc c), show (d - 1).succ = d by have := C.two; omega]
    exact R.not_both hc (C.same 0 d (by rw [Nat.ModEq, Nat.mod_self, Nat.zero_mod]) _ _ _ R hS.1)
  rw [hiff, not_or] at hz
  refine ⟨w, by linarith, by linarith, L, L', fun h => L.iterate_ne_zero hc C.para 0 (self_eq_neg.1 h), hz.1, hz.2, ⟨0, by push_cast; ring, by push_cast; ring⟩,
    ⟨1, by push_cast; ring, by push_cast; ring⟩, fun p hp h1 h2 => ?_, fun j h1 h2 => by omega⟩
  refine (R.side_or hc C.para (hp.iterate 1)).resolve_right fun h => ?_
  rcases (hiff p).1 h with h | h
  · exact h1 h
  · exact h2 h

/-- The pull-back step, with the two lifts given. -/
lemma step_core (C : CycleClasses c ζ N d) (hc : c ∈ MandelbrotSet) (R : RepPair c a b v) (hS : Single c ζ d 0 a b v) (O : OffSector a b)
    (T : Quad c ζ N d a b v i x y x' y' w w') (h1 : 1 ≤ i) (hi : i < d) {W W' : ℂ} (L : RepPair c (x' / 2) ((y + 1) / 2) W) (hW : fc c W = w)
    (L' : RepPair c (y' / 2) ((x + 1) / 2) W') (hW' : fc c W' = w') (hz : PtSide (psiU c) (x' / 2) ((y + 1) / 2) W ((fc c)^[d - (i + 1)] ζ)) :
    Quad c ζ N d a b v (i + 1) (x' / 2) (y' / 2) ((x + 1) / 2) ((y + 1) / 2) W' W := by
  have g1 := T.lt
  have g2 := T.p₁.lt
  have g3 := T.lt'
  have g4 := T.p₂.lt
  have hiff := fun p => RepPair.side_half_iff (x := p) hc L hW (by linarith)
  have hiff' := fun p => RepPair.side_half_iff (x := p) hc L' hW' (by linarith)
  have hfz : fc c ((fc c)^[d - (i + 1)] ζ) = (fc c)^[d - i] ζ := by
    rw [← Function.iterate_succ_apply' (fc c), show (d - (i + 1)).succ = d - i by omega]
  have hsing : ¬ PtSide (psiU c) a b v ((fc c)^[d - i] ζ) := fun h => by
    have := hS.2 _ h
    rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at this; omega
  have G : ∀ j < i, ∀ s, (x ≤ s ∧ s ≤ y) ∨ (x' ≤ s ∧ s ≤ y') → ∀ l : ℤ, ¬ (a < 2 ^ j * s + l ∧ 2 ^ j * s + l < b) := fun j hj s hs l => by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simpa using T.gap_zero hc R O C.para hsing hs l
    · exact T.gap j hj0 hj s hs l
  refine ⟨by linarith, by linarith, L', by simpa using L.opp, fun h => T.ne (by rw [← hW, ← hW', h]), fun h => T.out₂ ?_, L.not_both hc hz, ?_, ?_, ?_, ?_⟩
  · rw [← hfz]; exact (hiff' _).2 (Or.inl h)
  · obtain ⟨m, e1, e2⟩ := T.ang'
    exact ⟨m, by rw [pow_succ]; linear_combination e1, by rw [pow_succ]; linear_combination e2⟩
  · obtain ⟨m, e1, e2⟩ := T.ang
    exact ⟨m + 2 ^ i, by push_cast; rw [pow_succ]; linear_combination e1, by push_cast; rw [pow_succ]; linear_combination e2⟩
  · intro p hp h2 h3
    have h4 := (L.side_or hc C.para hp).resolve_right h3
    rw [Function.iterate_succ_apply]
    refine T.map _ (hp.iterate 1) (fun h => T.p₁.not_both hc h ((hiff p).2 (Or.inl h4))) fun h => ?_
    rcases (hiff' p).1 h with h | h
    · exact h2 h
    · have h5 := (L'.neg hc).mono hc (L.neg hc) (by linarith) (by linarith) h
      have h6 := (h5.neg (isInvBottcher_psiU hc) hc).add_int (-1)
      push_cast at h6
      rw [neg_neg, show x' / 2 + 1 / 2 + 1 / 2 + -1 = x' / 2 by ring, show (y + 1) / 2 + 1 / 2 + 1 / 2 + -1 = (y + 1) / 2 by ring] at h6
      exact L.not_neg hc (by linarith) h4 h6
  · intro j hj hji t ht l
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rcases ht with ht | ht
    · have := G j (by omega) (2 * t) (Or.inr ⟨by linarith [ht.1], by linarith [ht.2]⟩) l
      rwa [← mul_assoc, ← pow_succ] at this
    · have := G j (by omega) (2 * t - 1) (Or.inl ⟨by linarith [ht.1], by linarith [ht.2]⟩) (l + 2 ^ j)
      push_cast at this
      rwa [show 2 ^ j * (2 * t - 1) + ((l : ℝ) + 2 ^ j) = 2 ^ (j + 1) * t + l by rw [pow_succ]; ring] at this

/-- **The pull-back step.** A property `Φ` of the arcs is carried along: `hΦ` is the step for the case that `c` is in the first cut side. -/
theorem step (C : CycleClasses c ζ N d) (hc : c ∈ MandelbrotSet) (R : RepPair c a b v) (hS : Single c ζ d 0 a b v) (O : OffSector a b)
    {Φ Ψ : ℝ → ℝ → ℝ → ℝ → Prop} (hsw : ∀ x y x' y', Φ x y x' y' → Φ x' y' (x + 1) (y + 1))
    (hΦ : ∀ x y x' y' w w' W, Quad c ζ N d a b v i x y x' y' w w' → PtSide (psiU c) y x' w c → RepPair c (x' / 2) ((y + 1) / 2) W →
      PtSide (psiU c) (x' / 2) ((y + 1) / 2) W ((fc c)^[d - (i + 1)] ζ) → Φ x y x' y' → Ψ (x' / 2) (y' / 2) ((x + 1) / 2) ((y + 1) / 2))
    (h1 : 1 ≤ i) (hi : i < d) (T : Quad c ζ N d a b v i x y x' y' w w') (hT : Φ x y x' y') :
    ∃ x y x' y' w w', Quad c ζ N d a b v (i + 1) x y x' y' w w' ∧ Ψ x y x' y' := by
  -- the case that `c` is in the first cut side
  have main : ∀ {x y x' y' w w'}, Quad c ζ N d a b v i x y x' y' w w' → Φ x y x' y' → PtSide (psiU c) y x' w c →
      ∃ x y x' y' w w', Quad c ζ N d a b v (i + 1) x y x' y' w w' ∧ Ψ x y x' y' := by
    intro x y x' y' w w' T hT hcs
    have g1 := T.lt
    have g2 := T.p₁.lt
    have g3 := T.lt'
    have g4 := T.p₂.lt
    obtain ⟨W, L, hW⟩ := T.p₁.opp.lift hc C.para (T.p₁.not_both hc hcs)
    obtain ⟨W', L', hW'⟩ := T.p₂.lift hc C.para fun h => T.p₁.not_both hc hcs (T.p₂.mono hc T.p₁.opp (by linarith) (by linarith) h)
    have hfz : fc c ((fc c)^[d - (i + 1)] ζ) = (fc c)^[d - i] ζ := by
      rw [← Function.iterate_succ_apply' (fc c), show (d - (i + 1)).succ = d - i by omega]
    have hz := (T.p₁.side_or hc C.para (C.para.inBasin (d - i))).resolve_left T.out₁
    rw [← hfz, RepPair.side_half_iff hc L hW (by linarith)] at hz
    have hn : ∀ z, fc c (-z) = fc c z := fun z => by rw [fc_eq, fc_eq, neg_sq]
    rcases hz with hz | hz
    · exact ⟨_, _, _, _, _, _, step_core C hc R hS O T h1 hi L hW L' hW' hz, hΦ _ _ _ _ _ _ _ T hcs L hz hT⟩
    · have M := L.neg hc
      have M' := L'.neg hc
      have e1 : ∀ s : ℝ, s / 2 + 1 / 2 = (s + 1) / 2 := fun s => by ring
      simp only [e1] at M M' hz
      have hcs' : PtSide (psiU c) (y + 1) (x' + 1) w c := by simpa using hcs.add_int 1
      exact ⟨_, _, _, _, _, _, step_core C hc R hS O T.shift h1 hi M ((hn W).trans hW) M' ((hn W').trans hW') hz,
        hΦ _ _ _ _ _ _ _ T.shift hcs' M hz (hsw _ _ _ _ (hsw _ _ _ _ hT))⟩
  by_cases h2 : PtSide (psiU c) y x' w c
  · exact main T hT h2
  by_cases h3 : PtSide (psiU c) y' (x + 1) w' c
  · exact main T.swap (hsw _ _ _ _ hT) h3
  exfalso
  have h4 := T.map ζ (C.para.inBasin 0) (fun h => h2 ((C.val _ _ _ T.p₁).2 h)) fun h => h3 ((C.val _ _ _ T.p₂).2 h)
  have := hS.2 _ h4
  rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt hi] at this; omega

end Quad

/-! ## The return -/

/-- The pull-back `(x, y')` of the pair `(a, b)` under `f^d` at `ζ`, with the cut `(y, x')`. -/
structure Return (c ζ : ℂ) (d : ℕ) (a b x y x' y' : ℝ) (w w' : ℂ) (m m' : ℤ) : Prop where
  h₁ : a ≤ x
  h₂ : x < y
  h₃ : x' < y'
  h₄ : y' ≤ b
  cut : RepPair c y x' w
  outer : RepPair c x y' w'
  not_cut : ¬ PtSide (psiU c) y x' w ζ
  mem : PtSide (psiU c) x y' w' ζ
  ex : (2 : ℝ) ^ d * x = a + m
  ey : (2 : ℝ) ^ d * y = b + m
  ex' : (2 : ℝ) ^ d * x' = a + m'
  ey' : (2 : ℝ) ^ d * y' = b + m'
  gap : ∀ j, 1 ≤ j → j < d → ∀ t, (x ≤ t ∧ t ≤ y) ∨ (x' ≤ t ∧ t ≤ y') → ∀ l : ℤ, ¬ (a < 2 ^ j * t + l ∧ 2 ^ j * t + l < b)

/-- **The return to the first side**, with a property `Φ` of the arcs that is carried along the steps. -/
theorem exists_return_ind (C : CycleClasses c ζ N d) (hc : c ∈ MandelbrotSet) (R : RepPair c a b v) (hS : Single c ζ d 0 a b v) (O : OffSector a b)
    {Φ : ℕ → ℝ → ℝ → ℝ → ℝ → Prop} (h₁ : Φ 1 (a / 2) (b / 2) (a / 2 + 1 / 2) (b / 2 + 1 / 2))
    (hsw : ∀ i x y x' y', Φ i x y x' y' → Φ i x' y' (x + 1) (y + 1))
    (hΦ : ∀ i x y x' y' w w' W, 1 ≤ i → i < d → Quad c ζ N d a b v i x y x' y' w w' → PtSide (psiU c) y x' w c →
      RepPair c (x' / 2) ((y + 1) / 2) W → PtSide (psiU c) (x' / 2) ((y + 1) / 2) W ((fc c)^[d - (i + 1)] ζ) → Φ i x y x' y' →
      Φ (i + 1) (x' / 2) (y' / 2) ((x + 1) / 2) ((y + 1) / 2)) :
    ∃ x y x' y' w w' m m', Return c ζ d a b x y x' y' w w' m m' ∧ ∃ k : ℤ, Φ d (x - k) (y - k) (x' - k) (y' - k) := by
  have hd := C.two
  have hT : ∀ i, 1 ≤ i → i ≤ d → ∃ x y x' y' w w', Quad c ζ N d a b v i x y x' y' w w' ∧ Φ i x y x' y' := by
    intro i h1
    induction i, h1 using Nat.le_induction with
    | base => exact fun _ => by obtain ⟨w, T⟩ := Quad.one C hc R hS; exact ⟨_, _, _, _, _, _, T, h₁⟩
    | succ i h1 ih =>
      exact fun h => by
        obtain ⟨x, y, x', y', w, w', T, hT⟩ := ih (by omega)
        exact T.step C hc R hS O (hsw i) (fun _ _ _ _ _ _ _ => hΦ i _ _ _ _ _ _ _ h1 (by omega)) h1 (by omega) hT
  obtain ⟨x, y, x', y', w, w', T, hT⟩ := hT d (by omega) le_rfl
  have main : ∀ {x y x' y' w w'} {k : ℤ}, Quad c ζ N d a b v d x y x' y' w w' → Φ d x y x' y' → y' ≤ b + k - 1 → a + k ≤ x + 1 →
      ∃ x y x' y' w w' m m', Return c ζ d a b x y x' y' w w' m m' ∧ ∃ k : ℤ, Φ d (x - k) (y - k) (x' - k) (y' - k) := by
    intro x y x' y' w w' k T hT g1 g2
    obtain ⟨m, e1, e2⟩ := T.ang
    obtain ⟨m', e1', e2'⟩ := T.ang'
    have h1 := T.out₁
    have h2 := T.out₂
    rw [Nat.sub_self, Function.iterate_zero, id] at h1 h2
    have h3 := ((T.p₂.side_or hc C.para (C.para.inBasin 0)).resolve_left h2).add_int (-k)
    have P := T.p₂.opp.add_int (-k)
    have f1 : x + 1 + ((-k : ℤ) : ℝ) = x + ((1 - k : ℤ) : ℝ) := by push_cast; ring
    have f2 : y' + 1 + ((-k : ℤ) : ℝ) = y' + ((1 - k : ℤ) : ℝ) := by push_cast; ring
    rw [f1, f2] at P h3
    refine ⟨x + ((1 - k : ℤ) : ℝ), y + ((1 - k : ℤ) : ℝ), x' + ((1 - k : ℤ) : ℝ), y' + ((1 - k : ℤ) : ℝ), w, w', m + 2 ^ d * (1 - k), m' + 2 ^ d * (1 - k),
      ⟨by push_cast; linarith, by linarith [T.lt], by linarith [T.lt'], by push_cast; linarith, T.p₁.add_int _, P, fun h => h1 ?_, h3,
      by push_cast; linear_combination e1, by push_cast; linear_combination e2, by push_cast; linear_combination e1', by push_cast; linear_combination e2',
      fun j hj hjd t ht l => ?_⟩, 1 - k, by simpa only [add_sub_cancel_right] using hT⟩
    · have h5 := h.add_int (-(1 - k))
      push_cast at h5
      rwa [show y + (1 - (k : ℝ)) + -(1 - (k : ℝ)) = y by ring, show x' + (1 - (k : ℝ)) + -(1 - (k : ℝ)) = x' by ring] at h5
    · have := T.gap j hj hjd (t - ((1 - k : ℤ) : ℝ)) (ht.imp (fun h => ⟨by linarith [h.1], by linarith [h.2]⟩) fun h => ⟨by linarith [h.1], by linarith [h.2]⟩)
        (l + 2 ^ j * (1 - k))
      push_cast at this
      rwa [show 2 ^ j * (t - (1 - (k : ℝ))) + ((l : ℝ) + 2 ^ j * (1 - k)) = 2 ^ j * t + l by ring] at this
  have o₁ := T.out₁
  have o₂ := T.out₂
  rw [Nat.sub_self, Function.iterate_zero, id] at o₁ o₂
  obtain ⟨k, ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩⟩ := T.position hc R O
  · exact (o₁ ((R.add_int k).mono hc T.p₁ g1 g2 (hS.1.add_int k))).elim
  · exact main (k := k + 1) T.swap (hsw _ _ _ _ _ hT) (by push_cast; linarith) (by push_cast; linarith)
  · exact (o₂ ((R.add_int k).mono hc T.p₂ g1 g2 (hS.1.add_int k))).elim
  · exact main T hT g1 g2

/-- **The return to the first side.** -/
theorem exists_return (C : CycleClasses c ζ N d) (hc : c ∈ MandelbrotSet) (R : RepPair c a b v) (hS : Single c ζ d 0 a b v) (O : OffSector a b) :
    ∃ x y x' y' w w' m m', Return c ζ d a b x y x' y' w w' m m' := by
  obtain ⟨x, y, x', y', w, w', m, m', T, -⟩ := exists_return_ind C hc R hS O (Φ := fun _ _ _ _ _ => True) trivial (fun _ _ _ _ _ _ => trivial)
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  exact ⟨x, y, x', y', w, w', m, m', T⟩

end

end MLC.Quadratic
