import Mlc.Research.Degeneration
import Mathlib

/-!
# The arithmetic of unbounded relative periods

A satellite renormalization of relative period `q` has a rotation number `p/q`, with a continued
fraction `[0; a₁, …, a_k]`. Kahn–Kapiamba–Lyubich (arXiv:2606.27272, §1.3) sort families of types by the
height `h = sup aᵢ` and the depth `d = k` of this expansion: *near-parabolic* if the heights are
unbounded, *near-neutral* if the depths are unbounded (with the other data bounded). This module
proves the arithmetic fact that makes the case split exhaustive for towers of unbounded relative
periods, and fixes the growth conditions under which Levin and Cheraghi–Shishikura prove MLC without
a priori bounds.

* `cf` and `cfDen`: the numerator and denominator of `[0; a₁, …, a_k]` by the standard recurrence
  `[0; a :: l] = (cf l).2 / (a (cf l).2 + (cf l).1)`.
* `le_cfDen_of_mem`: the denominator is at least every partial quotient (`q ≥ h`);
  `fib_succ_length_le_cfDen`: it is at least the Fibonacci number `F_{d+1}` (`q ≥ F_{d+1}`);
  `cfDen_le_pow`: it is at most `(h+1)^d`.
* **`unbounded_rel_iff`**: for a width tower whose relative periods are the denominators of
  continued fractions, the periods are unbounded exactly when the heights or the depths are
  unbounded (`HasCFData`). So at the levels of large relative period either a partial quotient is
  large (near-parabolic) or the expansion is long (near-neutral), and every tower of the class of
  Problem 4.3 has levels of one of these two kinds infinitely often.
* **The gap**: `QuadraticGrowth` (Cheraghi–Shishikura, the case `m_i = 1`, `p_i = ±1` of the class
  `QG_N`), `LevinRelativeGrowth` and `LevinExpGrowth` (the growth conditions of Levin, as quoted by
  Cheraghi–Shishikura and as stated in the abstract of arXiv:0710.4406) are conditions on the
  relative periods `q_i`. `unbounded_not_covered` exhibits a sequence of unbounded relative
  periods, `q_i = i + 2`, that satisfies none of them, so the unbounded satellite class is not
  exhausted by the published growth classes.

What is not proved: the theorems of Levin and Cheraghi–Shishikura themselves, and any claim about the
dictionary between the sequences `q_i` and parameters of `M`. The growth conditions are definitions
of classes of sequences of integers, transcribed from the sources; the statement that a sequence
outside them is the type sequence of some `c ∈ M` is the (standard) existence of nested satellite
copies, not formalized here.
-/

namespace MLC.Research.WAL

open Finset Filter

noncomputable section

/-! ### Continued fractions -/

/-- Numerator and denominator of `[0; a₁, …, a_k]`: the pair `(num, den)` of the recurrence
`[0; a :: l] = den l / (a * den l + num l)`, with `[0; ] = 0 / 1`. -/
def cf : List ℕ → ℕ × ℕ
  | [] => (0, 1)
  | a :: l => ((cf l).2, a * (cf l).2 + (cf l).1)

/-- The denominator of `[0; a₁, …, a_k]`: the relative period of the satellite step with that
rotation number. -/
def cfDen (l : List ℕ) : ℕ := (cf l).2

@[simp] theorem cf_nil : cf [] = (0, 1) := rfl

@[simp] theorem cf_cons (a : ℕ) (l : List ℕ) :
    cf (a :: l) = ((cf l).2, a * (cf l).2 + (cf l).1) := rfl

/-- The denominator is positive when all partial quotients are positive. -/
theorem cfDen_pos {l : List ℕ} (h : ∀ x ∈ l, 1 ≤ x) : 0 < cfDen l := by
  induction l with
  | nil => simp [cfDen]
  | cons a l ih =>
    have ha := h a (List.mem_cons_self ..)
    have ih' := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [cfDen, cf_cons]
    have : 0 < (cf l).2 := ih'
    nlinarith

/-- The numerator is at most the denominator. -/
theorem cf_num_le_den {l : List ℕ} (h : ∀ x ∈ l, 1 ≤ x) : (cf l).1 ≤ (cf l).2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (List.mem_cons_self ..)
    have ih' := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [cf_cons]
    nlinarith [cfDen_pos (l := l) fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- The denominator of a tail is at most the denominator of the whole expansion. -/
theorem cfDen_tail_le {a : ℕ} {l : List ℕ} (h : ∀ x ∈ a :: l, 1 ≤ x) :
    cfDen l ≤ cfDen (a :: l) := by
  have ha := h a (List.mem_cons_self ..)
  simp only [cfDen, cf_cons]
  nlinarith [Nat.zero_le (cf l).1, Nat.zero_le (cf l).2]

/-- **The denominator is at least every partial quotient**: `q ≥ h`. -/
theorem le_cfDen_of_mem {l : List ℕ} (h : ∀ x ∈ l, 1 ≤ x) {x : ℕ} (hx : x ∈ l) : x ≤ cfDen l := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    have hl : ∀ y ∈ l, 1 ≤ y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    rcases List.mem_cons.mp hx with rfl | hx'
    · have hpos : 0 < (cf l).2 := cfDen_pos hl
      simp only [cfDen, cf_cons]
      nlinarith [Nat.zero_le (cf l).1]
    · exact (ih hl hx').trans (cfDen_tail_le h)

/-- **The denominator is at most `∏ (aᵢ + 1)`.** -/
theorem cfDen_le_prod {l : List ℕ} (h : ∀ x ∈ l, 1 ≤ x) :
    cfDen l ≤ (l.map (· + 1)).prod := by
  induction l with
  | nil => simp [cfDen]
  | cons a l ih =>
    have hl : ∀ y ∈ l, 1 ≤ y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have ih' := ih hl
    have hnum := cf_num_le_den hl
    simp only [cfDen, cf_cons, List.map_cons, List.prod_cons]
    have : a * (cf l).2 + (cf l).1 ≤ (a + 1) * (cf l).2 := by nlinarith
    exact this.trans (Nat.mul_le_mul_left _ ih')

/-- **A bound by height and depth**: if all partial quotients are at most `H` and there are at most
`D` of them, the denominator is at most `(H + 1)^D`. -/
theorem cfDen_le_pow {l : List ℕ} (h : ∀ x ∈ l, 1 ≤ x) {H D : ℕ} (hH : ∀ x ∈ l, x ≤ H)
    (hD : l.length ≤ D) : cfDen l ≤ (H + 1) ^ D := by
  refine (cfDen_le_prod h).trans ?_
  have h1 : (l.map (· + 1)).prod ≤ (H + 1) ^ (l.map (· + 1)).length :=
    List.prod_le_pow_length _ _ fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact Nat.succ_le_succ (hH x hx)
  rw [List.length_map] at h1
  exact h1.trans (Nat.pow_le_pow_right (Nat.succ_pos H) hD)

/-- The Fibonacci bound by strong induction on the length. -/
theorem fib_succ_length_le_cfDen_aux (n : ℕ) :
    ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → l.length = n → Nat.fib (n + 1) ≤ cfDen l := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l h hn
    rcases l with _ | ⟨a, _ | ⟨b, l'⟩⟩
    · simp at hn
      subst hn
      simp [cfDen]
    · simp at hn
      subst hn
      have ha := h a (List.mem_cons_self ..)
      simpa [cfDen] using ha
    · have hn' : n = l'.length + 2 := by simp at hn; omega
      subst hn'
      have hl1 : ∀ y ∈ b :: l', 1 ≤ y := fun y hy => h y (List.mem_cons_of_mem _ hy)
      have hl2 : ∀ y ∈ l', 1 ≤ y := fun y hy => hl1 y (List.mem_cons_of_mem _ hy)
      have ha := h a (List.mem_cons_self ..)
      have i1 := ih (l'.length + 1) (by omega) (b :: l') hl1 (by simp)
      have i2 := ih l'.length (by omega) l' hl2 rfl
      simp only [cfDen, cf_cons] at i1 i2 ⊢
      rw [show l'.length + 2 + 1 = (l'.length + 1) + 2 from rfl, Nat.fib_add_two]
      have hle : b * (cf l').2 + (cf l').1 ≤ a * (b * (cf l').2 + (cf l').1) :=
        Nat.le_mul_of_pos_left _ ha
      omega

/-- **The denominator is at least a Fibonacci number of the depth**: `q ≥ F_{d+1}`. -/
theorem fib_succ_length_le_cfDen {l : List ℕ} (h : ∀ x ∈ l, 1 ≤ x) :
    Nat.fib (l.length + 1) ≤ cfDen l :=
  fib_succ_length_le_cfDen_aux l.length l h rfl

/-! ### The case split for unbounded relative periods -/

/-- The relative periods of a width tower are the denominators of the continued fractions `a k` of
the rotation numbers of its satellite steps, with positive partial quotients. -/
def HasCFData (T : WidthTower) (a : ℕ → List ℕ) : Prop :=
  (∀ k, ∀ x ∈ a k, 1 ≤ x) ∧ ∀ k, T.rel k = cfDen (a k)

/-- **Unbounded relative periods are unbounded heights or unbounded depths.** For a tower whose
relative periods are the denominators of continued fractions, the periods are unbounded exactly
when the partial quotients are unbounded (near-parabolic levels) or the lengths are unbounded
(near-neutral levels). -/
theorem unbounded_rel_iff {T : WidthTower} {a : ℕ → List ℕ} (h : HasCFData T a) :
    (∀ P : ℕ, ∃ k, P < T.rel k) ↔
      (∀ H : ℕ, ∃ k, ∃ x ∈ a k, H < x) ∨ (∀ D : ℕ, ∃ k, D < (a k).length) := by
  obtain ⟨hpos, hrel⟩ := h
  constructor
  · intro hunb
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨H, hH⟩, ⟨D, hD⟩⟩ := hcon
    obtain ⟨k, hk⟩ := hunb ((H + 1) ^ D)
    have := cfDen_le_pow (hpos k) (fun x hx => hH k x hx) (hD k)
    rw [hrel k] at hk
    omega
  · rintro (hH | hD) P
    · obtain ⟨k, x, hx, hlt⟩ := hH P
      exact ⟨k, by rw [hrel k]; exact lt_of_lt_of_le hlt (le_cfDen_of_mem (hpos k) hx)⟩
    · obtain ⟨k, hk⟩ := hD (P + 5)
      refine ⟨k, ?_⟩
      rw [hrel k]
      have h1 := fib_succ_length_le_cfDen (hpos k)
      have h2 : (a k).length + 1 ≤ Nat.fib ((a k).length + 1) := Nat.le_fib_self (by omega)
      omega

/-! ### The growth classes of the published theorems -/

/-- The total period `q₀ ⋯ q_{n-1}` of the first `n` satellite renormalizations. -/
def totalPeriod (q : ℕ → ℕ) (n : ℕ) : ℕ := ∏ k ∈ range n, q k

/-- **Quadratic growth** (Cheraghi–Shishikura, arXiv:1509.07843, the remark after Theorem D): the
type sequence `⟨±1/q_i⟩` belongs to `QG_N` when `q₀ ≥ N` and `q_{i+1} ≥ q_i²`. (The class `QG_N` also
allows rotation numbers with longer modified continued fractions; this is its case `m_i = 1`.) -/
def QuadraticGrowth (N : ℕ) (q : ℕ → ℕ) : Prop := N ≤ q 0 ∧ ∀ i, q i ^ 2 ≤ q (i + 1)

/-- **Levin's relative growth condition**, as quoted by Cheraghi–Shishikura (arXiv:1509.07843, after
Theorem D): `limsup q_{n+1} / (q₁ ⋯ q_n)² > 0`. -/
def LevinRelativeGrowth (q : ℕ → ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ᶠ n in atTop, c * ((totalPeriod q n : ℝ)) ^ 2 ≤ q n

/-- **Levin's exponential growth condition for satellite renormalizations** (arXiv:0710.4406,
Theorem 1, condition (2)): `limsup log q_m / n_m > 0`, where `n_m` is the total period. -/
def LevinExpGrowth (q : ℕ → ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ᶠ n in atTop, c * (totalPeriod q n : ℝ) ≤ Real.log (q n)

/-- The sequence `i + 2` has the total periods `(n+1)!`. -/
theorem totalPeriod_succ_add_two (n : ℕ) : totalPeriod (fun i => i + 2) n = (n + 1).factorial := by
  induction n with
  | zero => simp [totalPeriod]
  | succ n ih =>
    unfold totalPeriod at ih ⊢
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ (n + 1)]
    ring

/-- **The unbounded satellite class is not exhausted by the published growth classes.** The relative
periods `q_i = i + 2` are unbounded, and they satisfy neither the quadratic growth condition for
any `N`, nor Levin's relative growth condition, nor Levin's exponential growth condition. -/
theorem unbounded_not_covered :
    (∀ i, 2 ≤ (fun i : ℕ => i + 2) i) ∧ (∀ P : ℕ, ∃ i, P < (fun i : ℕ => i + 2) i) ∧
      (∀ N, ¬ QuadraticGrowth N fun i => i + 2) ∧ ¬ LevinRelativeGrowth (fun i => i + 2) ∧
      ¬ LevinExpGrowth (fun i => i + 2) := by
  refine ⟨fun i => by simp, fun P => ⟨P, by simp⟩, ?_, ?_, ?_⟩
  · intro N hN
    have := hN.2 0
    simp at this
  · rintro ⟨c, hc, hfreq⟩
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / c)
    have hev : ∀ᶠ n in atTop, M ≤ n := eventually_ge_atTop M
    obtain ⟨n, hn, hMn⟩ := (hfreq.and_eventually hev).exists
    rw [totalPeriod_succ_add_two] at hn
    have hfac : n + 1 ≤ (n + 1).factorial := Nat.self_le_factorial (n + 1)
    have h1 : (n + 1 : ℝ) ≤ ((n + 1).factorial : ℝ) := by exact_mod_cast hfac
    have hcM : 2 < c * (M : ℝ) := by
      have := (div_lt_iff₀ hc).mp hM
      linarith
    have hMn' : (M : ℝ) ≤ n := by exact_mod_cast hMn
    have h2 : 2 < c * (n + 1 : ℝ) := by nlinarith
    have hsq : (n + 1 : ℝ) ^ 2 ≤ ((n + 1).factorial : ℝ) ^ 2 := by
      exact pow_le_pow_left₀ (by positivity) h1 2
    have hq : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
    simp only [hq] at hn
    nlinarith
  · rintro ⟨c, hc, hfreq⟩
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / c)
    have hev : ∀ᶠ n in atTop, M + 1 ≤ n := eventually_ge_atTop (M + 1)
    obtain ⟨n, hn, hMn⟩ := (hfreq.and_eventually hev).exists
    rw [totalPeriod_succ_add_two] at hn
    have hfac : (n + 1) * n ≤ (n + 1).factorial := by
      have := Nat.factorial_succ n
      have h2 : n ≤ n.factorial := Nat.self_le_factorial n
      calc (n + 1) * n ≤ (n + 1) * n.factorial := Nat.mul_le_mul_left _ h2
        _ = (n + 1).factorial := this.symm
    have h1 : ((n + 1 : ℝ)) * n ≤ ((n + 1).factorial : ℝ) := by exact_mod_cast hfac
    have hcM : 2 < c * (M : ℝ) := by
      have := (div_lt_iff₀ hc).mp hM
      linarith
    have hMn' : (M : ℝ) + 1 ≤ n := by exact_mod_cast hMn
    have hq : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
    simp only [hq] at hn
    have hlog : Real.log ((n : ℝ) + 2) ≤ (n : ℝ) + 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) + 2 by positivity)
      linarith
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h3 : 2 < c * n := by nlinarith
    nlinarith

end

end MLC.Research.WAL
