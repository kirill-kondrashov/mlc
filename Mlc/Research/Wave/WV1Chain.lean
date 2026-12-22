import Mathlib

/-!
# The numeric structure of the virtual chain

The canonical chain of satellite copies `M = M(0) ⊋ M(1) ⊋ ⋯ ⊋ M(n+1)` of Dudko's §4.5 (arXiv:2512.24171)
is a finite sequence of rotation numbers `p_s / q_s`, and the relative period of `M(s)` over
`M(s-1)` is the denominator `q_s`. Kahn–Kapiamba–Lyubich (arXiv:2606.27272, §1.3) measure the
complexity of `p/q = [0; a_1, …, a_k]` by `h = max a_i` and `d = k` (and the chain by its length
`l`). This module proves the numeric dictionary between the two languages.

* **The continuant** `cont [a_1, …, a_k]` is the denominator of `[0; a_1, …, a_k]`
  (`cfVal_den`): for `a_i ≥ 1` the rational `cfVal [a_1, …, a_k]` has numerator
  `cont [a_2, …, a_k]` and denominator `cont [a_1, …, a_k]`, in lowest terms.
* **Bounded relative period if and only if bounded `(h, d)`** (`cont_le_pow`, `bounded_of_cont_le`):
  `max a_i ≤ cont ≤ ∏ (a_i + 1) ≤ (h + 1)^d` and `d ≤ cont`. So a family of satellite steps has
  bounded relative periods exactly when `h` and `d` are bounded, and the survey's "bounded relative
  periods" is the KKL condition `h, d < ∞`.
* **The period of the chain** `M(n+1)` is the product of the relative periods
  (`chainPeriod`): at least `2^(n+1)` (`two_pow_le_chainPeriod`), at most `Q^(n+1)` when all steps
  are at most `Q` (`chainPeriod_le_pow`). A big period comes from a long chain or from a large step
  (`length_or_large_of_period_big`), and each of the two makes the period big
  (`period_big_of_large_step`, `period_big_of_long_chain`): the numeric form of "the copy `M_1` is
  close to the Molecule if and only if the period of `M(n+1)` is big", which the survey states
  without proof.
* **The cusp gap** (`cusp_gap`): the rotation numbers `p/q` with `0 < p < q ≤ P` stay at distance
  at least `1/P` from `0` and `1`, and there are at most `P²` of them (`card_satTypes_le`): the
  combinatorial input of the compactness argument of Dudko–Lyubich (arXiv:2309.02107, proof of
  Proposition 2.7), which cuts a neighborhood of the cusp off every satellite copy of period at
  most `p̄`.

Not proved: that the denominator of the combinatorial rotation number is the relative period of the
satellite copy (a statement about the Mandelbrot set), and anything about the geometry of the copies.
-/

namespace MLC.Research.WV1

open Finset

/-- The continuant of a list of positive integers: `cont [] = 1`, `cont [a] = a` and
`cont (a :: b :: l) = a · cont (b :: l) + cont l`. For `[a_1, …, a_k]` it is the denominator
`q_k` of the continued fraction `[0; a_1, …, a_k]`. -/
def cont : List ℕ → ℕ
  | [] => 1
  | [a] => a
  | a :: b :: l => a * cont (b :: l) + cont l

/-- The value of the continued fraction `[0; a_1, …, a_k]`. -/
def cfVal : List ℕ → ℚ
  | [] => 0
  | a :: l => 1 / ((a : ℚ) + cfVal l)

theorem cont_nil : cont [] = 1 := rfl

theorem cont_single (a : ℕ) : cont [a] = a := rfl

theorem cont_cons_two (a b : ℕ) (l : List ℕ) :
    cont (a :: b :: l) = a * cont (b :: l) + cont l := rfl

theorem cont_pos : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → 1 ≤ cont l
  | [], _ => le_rfl
  | [a], h => h a (by simp)
  | a :: b :: l, h => by
    have ha := h a (by simp)
    have ih := cont_pos (b :: l) (fun x hx => h x (List.mem_cons_of_mem a hx))
    rw [cont_cons_two]
    nlinarith

/-- The continuant is at least the product. -/
theorem prod_le_cont : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → l.prod ≤ cont l
  | [], _ => by simp [cont]
  | [a], _ => by simp [cont]
  | a :: b :: l, h => by
    have ih := prod_le_cont (b :: l) (fun x hx => h x (List.mem_cons_of_mem a hx))
    rw [cont_cons_two, List.prod_cons]
    calc a * (b :: l).prod ≤ a * cont (b :: l) := Nat.mul_le_mul_left a ih
      _ ≤ a * cont (b :: l) + cont l := Nat.le_add_right _ _

theorem cont_le_cons (b : ℕ) (hb : 1 ≤ b) : ∀ l : List ℕ, cont l ≤ cont (b :: l)
  | [] => by
    show 1 ≤ b
    exact hb
  | x :: l' => by
    rw [cont_cons_two]
    have : cont (x :: l') ≤ b * cont (x :: l') := Nat.le_mul_of_pos_left _ hb
    omega

/-- The continuant is at most the product of the entries plus one. -/
theorem cont_le_prod_succ : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → cont l ≤ (l.map (· + 1)).prod
  | [], _ => by simp [cont]
  | [a], _ => by simp [cont]
  | a :: b :: l, h => by
    have hb : 1 ≤ b := h b (by simp)
    have ih := cont_le_prod_succ (b :: l) (fun x hx => h x (List.mem_cons_of_mem a hx))
    have hcl := cont_le_cons b hb l
    rw [cont_cons_two, List.map_cons, List.prod_cons]
    calc a * cont (b :: l) + cont l ≤ a * cont (b :: l) + cont (b :: l) :=
          Nat.add_le_add_left hcl _
      _ = (a + 1) * cont (b :: l) := by ring
      _ ≤ (a + 1) * ((b :: l).map (· + 1)).prod := Nat.mul_le_mul_left _ ih

/-- Every partial quotient is at most the continuant (`h ≤ q`). -/
theorem le_cont_of_mem {l : List ℕ} (h : ∀ x ∈ l, 1 ≤ x) {x : ℕ} (hx : x ∈ l) : x ≤ cont l := by
  have hpos : 0 < l.prod := List.prod_pos (fun y hy => h y hy)
  exact (Nat.le_of_dvd hpos (List.dvd_prod hx)).trans (prod_le_cont l h)

/-- The length of the continued fraction is at most the continuant (`d ≤ q`). -/
theorem length_le_cont : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → l.length ≤ cont l
  | [], _ => by simp [cont]
  | [a], h => by simpa [cont] using h a (by simp)
  | a :: b :: l, h => by
    have ha := h a (by simp)
    have ih := length_le_cont (b :: l) (fun x hx => h x (List.mem_cons_of_mem a hx))
    have h1 := cont_pos l (fun x hx => h x (List.mem_cons_of_mem a (List.mem_cons_of_mem b hx)))
    rw [cont_cons_two]
    simp only [List.length_cons] at ih ⊢
    have : cont (b :: l) ≤ a * cont (b :: l) := Nat.le_mul_of_pos_left _ ha
    omega

/-- **Bounded `(h, d)` gives a bounded relative period.** -/
theorem cont_le_pow (H D : ℕ) (l : List ℕ) (h1 : ∀ x ∈ l, 1 ≤ x) (hH : ∀ x ∈ l, x ≤ H)
    (hD : l.length ≤ D) : cont l ≤ (H + 1) ^ D := by
  calc cont l ≤ (l.map (· + 1)).prod := cont_le_prod_succ l h1
    _ ≤ (H + 1) ^ (l.map (· + 1)).length :=
        List.prod_le_pow_length _ _ (fun x hx => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          exact Nat.succ_le_succ (hH y hy))
    _ = (H + 1) ^ l.length := by rw [List.length_map]
    _ ≤ (H + 1) ^ D := Nat.pow_le_pow_right (Nat.succ_pos H) hD

/-- **A bounded relative period gives bounded `(h, d)`.** -/
theorem bounded_of_cont_le (Q : ℕ) {l : List ℕ} (h1 : ∀ x ∈ l, 1 ≤ x) (h : cont l ≤ Q) :
    (∀ x ∈ l, x ≤ Q) ∧ l.length ≤ Q :=
  ⟨fun _ hx => (le_cont_of_mem h1 hx).trans h, (length_le_cont l h1).trans h⟩

/-- **The continuant is the denominator.** For positive partial quotients the continued fraction
`[0; a_1, …, a_k]` is `cont [a_2, …, a_k] / cont [a_1, …, a_k]`, in lowest terms. -/
theorem cfVal_eq : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → l ≠ [] →
    cfVal l = (cont l.tail : ℚ) / (cont l : ℚ) ∧ Nat.Coprime (cont l.tail) (cont l)
  | [], _, h => absurd rfl h
  | [a], h, _ => by
    refine ⟨?_, ?_⟩
    · simp [cfVal, cont]
    · simp [cont]
  | a :: b :: l, h, _ => by
    have ha : 1 ≤ a := h a (by simp)
    obtain ⟨ih1, ih2⟩ := cfVal_eq (b :: l) (fun x hx => h x (List.mem_cons_of_mem a hx)) (by simp)
    have hc : 1 ≤ cont (b :: l) :=
      cont_pos _ (fun x hx => h x (List.mem_cons_of_mem a hx))
    have hcq : (cont (b :: l) : ℚ) ≠ 0 := by exact_mod_cast (by omega : cont (b :: l) ≠ 0)
    have hc' : 1 ≤ cont l :=
      cont_pos l (fun x hx => h x (List.mem_cons_of_mem a (List.mem_cons_of_mem b hx)))
    simp only [List.tail_cons] at ih1 ih2 ⊢
    refine ⟨?_, ?_⟩
    · rw [cfVal, ih1, cont_cons_two]
      have hpos : (0 : ℚ) < (a : ℚ) * (cont (b :: l) : ℚ) + (cont l : ℚ) := by
        have : (1 : ℚ) ≤ (cont l : ℚ) := by exact_mod_cast hc'
        have : (0 : ℚ) ≤ (a : ℚ) * (cont (b :: l) : ℚ) := by positivity
        linarith
      push_cast
      field_simp
    · rw [cont_cons_two]
      exact (Nat.coprime_mul_right_add_right _ _ _).2 ih2.symm

/-- **The relative period of a satellite step is the continuant.** The denominator of the reduced
rational `[0; a_1, …, a_k]` is `cont [a_1, …, a_k]`. -/
theorem cfVal_den {l : List ℕ} (h : ∀ x ∈ l, 1 ≤ x) (hl : l ≠ []) :
    (cfVal l).den = cont l := by
  obtain ⟨h1, h2⟩ := cfVal_eq l h hl
  have hpos : 0 < cont l := cont_pos l h
  have key := Rat.den_div_eq_of_coprime (a := (cont l.tail : ℤ)) (b := (cont l : ℤ))
    (by exact_mod_cast hpos) (by simpa using h2)
  rw [h1]
  have e : ((cont l.tail : ℚ) / (cont l : ℚ)) =
      (((cont l.tail : ℤ) : ℚ) / ((cont l : ℤ) : ℚ)) := by push_cast; rfl
  rw [e]
  exact_mod_cast key

/-- **The survey's bounded relative periods are the KKL condition `h, d < ∞`.** For a family `S` of
satellite steps, given by the lists of partial quotients, the relative periods are bounded exactly
when `h` and `d` are bounded. -/
theorem bounded_period_iff_bounded_hd (S : Set (List ℕ)) (hS : ∀ l ∈ S, ∀ x ∈ l, 1 ≤ x) :
    (∃ Q : ℕ, ∀ l ∈ S, cont l ≤ Q) ↔
      ∃ H D : ℕ, ∀ l ∈ S, (∀ x ∈ l, x ≤ H) ∧ l.length ≤ D := by
  constructor
  · rintro ⟨Q, hQ⟩
    exact ⟨Q, Q, fun l hl => bounded_of_cont_le Q (hS l hl) (hQ l hl)⟩
  · rintro ⟨H, D, hHD⟩
    exact ⟨(H + 1) ^ D, fun l hl => cont_le_pow H D l (hS l hl) (hHD l hl).1 (hHD l hl).2⟩

/-! ### The chain and its period -/

/-- The period of `M(n+1)`: the product of the relative periods `q_1, …, q_{n+1}` of the steps. -/
def chainPeriod (qs : List ℕ) : ℕ := qs.prod

theorem two_pow_le_chainPeriod : ∀ qs : List ℕ, (∀ q ∈ qs, 2 ≤ q) →
    2 ^ qs.length ≤ chainPeriod qs
  | [], _ => by simp [chainPeriod]
  | q :: qs, h => by
    have ih := two_pow_le_chainPeriod qs (fun x hx => h x (List.mem_cons_of_mem q hx))
    have hq := h q (by simp)
    unfold chainPeriod at ih ⊢
    rw [List.prod_cons, List.length_cons, pow_succ]
    calc 2 ^ qs.length * 2 ≤ qs.prod * q := Nat.mul_le_mul ih hq
      _ = q * qs.prod := by ring

theorem chainPeriod_le_pow {Q : ℕ} {qs : List ℕ} (h : ∀ q ∈ qs, q ≤ Q) :
    chainPeriod qs ≤ Q ^ qs.length :=
  List.prod_le_pow_length _ _ h

/-- A big period comes from a large step or from a long chain. -/
theorem length_or_large_of_period_big {N Q : ℕ} {qs : List ℕ} (hN : N ≤ chainPeriod qs) :
    (∃ q ∈ qs, Q < q) ∨ N ≤ Q ^ qs.length := by
  by_cases h : ∃ q ∈ qs, Q < q
  · exact Or.inl h
  · push Not at h
    exact Or.inr (hN.trans (chainPeriod_le_pow h))

/-- A large step makes the period big. -/
theorem period_big_of_large_step {qs : List ℕ} (h : ∀ q ∈ qs, 1 ≤ q) {q : ℕ} (hq : q ∈ qs) :
    q ≤ chainPeriod qs :=
  Nat.le_of_dvd (List.prod_pos (fun y hy => h y hy)) (List.dvd_prod hq)

/-- A long chain makes the period big. -/
theorem period_big_of_long_chain {qs : List ℕ} (h : ∀ q ∈ qs, 2 ≤ q) :
    2 ^ qs.length ≤ chainPeriod qs :=
  two_pow_le_chainPeriod qs h

/-! ### The cusp gap and the finiteness of the types of bounded period -/

/-- The satellite types of period at most `P`: the pairs `(p, q)` with `0 < p < q ≤ P` coprime. -/
def satTypes (P : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 P) ×ˢ (Finset.Icc 1 P)).filter fun pq => pq.1 < pq.2 ∧ Nat.Coprime pq.1 pq.2

theorem card_satTypes_le (P : ℕ) : (satTypes P).card ≤ P * P :=
  (Finset.card_filter_le _ _).trans (by simp [Finset.card_product])

/-- **The cusp gap.** A rotation number `p/q` with `0 < p < q ≤ P` is at distance at least `1/P` from
`0` and from `1`: the types of bounded period stay away from the cusps of the main cardioid. -/
theorem cusp_gap {P p q : ℕ} (hq : q ≤ P) (hp : 0 < p) (hpq : p < q) :
    (1 : ℚ) / P ≤ (p : ℚ) / q ∧ (1 : ℚ) / P ≤ 1 - (p : ℚ) / q := by
  have hqpos : (0 : ℚ) < q := by exact_mod_cast (hp.trans hpq)
  have hPpos : (0 : ℚ) < P := by exact_mod_cast (hp.trans (hpq.trans_le hq))
  have hqP : (q : ℚ) ≤ P := by exact_mod_cast hq
  constructor
  · rw [div_le_div_iff₀ hPpos hqpos]
    have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast hp
    nlinarith
  · have e : (1 : ℚ) - p / q = ((q : ℚ) - p) / q := by field_simp
    rw [e, div_le_div_iff₀ hPpos hqpos]
    have h1 : (1 : ℚ) ≤ (q : ℚ) - p := by
      have : (p + 1 : ℚ) ≤ q := by exact_mod_cast hpq
      linarith
    nlinarith

end MLC.Research.WV1
