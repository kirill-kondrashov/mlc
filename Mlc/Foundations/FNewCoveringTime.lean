import Mlc.Foundations.FNewPrimitiveMatrix
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Covering twice without primitivity: row sums of the side matrix

This file gives a second route to part (d) of register entry R30 (the "covering time" of the Wave
Lemma of Dudko–Lyubich, arXiv:2309.02107, Lemma 5.1), which needs a weaker dynamical input than
primitivity.

Let `A` be the nonnegative integer matrix of the sides (`A i j` = the number of times `f` maps the
side `i` over the side `j`), so that `∑ j, (A ^ N) i j` is the number of times `f^N` covers sides
with the side `i`.

* `exists_reach_lt_card`: a walk can be shortened to length `< card V` (pigeonhole).
* `two_le_rowSum_pow`: if every side covers at least one side (row sums `≥ 1`) and from the side
  `ι` one reaches a side that covers at least twice (row sum `≥ 2`), then
  `∑ j, (A ^ N) ι j ≥ 2` for every `N ≥ M` (`M` the number of sides).
* `wave_covering_time`: if moreover the sides are owned by the members of the collection, `f`
  maps sides of `K` over sides of `f(K)` only, and `K` has period `p`, then some `N` with
  `p ∣ N` and `M ≤ N ≤ M + p - 1` makes `f^N` on the side `ι` cover the sides of the **same**
  `K` at least twice. With `p ≤ M` this is `N ≤ 2M - 1 ≤ M ^ 3`.

So the covering-twice statement of the Wave Lemma follows from two dynamical inputs: every side
maps over some side, and the forward orbit of the side `ι` meets a side mapped over two sides (the
critical side). A rotation of the sides has all row sums `1` and violates the second input.
-/

namespace MLC.Foundations.New

open Matrix Finset

section walks

variable {V : Type*} {R : V → V → Prop}

/-- A walk along a sequence, with the steps known only up to time `d`. -/
theorem reach_of_seq_le (c : ℕ → V) {d : ℕ} (hc : ∀ i < d, R (c i) (c (i + 1))) (i m : ℕ)
    (h : i + m ≤ d) : Reach R m (c i) (c (i + m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    exact ⟨c (i + m), ih (by omega), by simpa [Nat.add_assoc] using hc (i + m) (by omega)⟩

/-- **Shortening walks.** In a finite type every walk can be replaced by one of length
`< card V` with the same ends. -/
theorem exists_reach_lt_card [Fintype V] {d : ℕ} {x y : V} (h : Reach R d x y) :
    ∃ d' < Fintype.card V, Reach R d' x y := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases Nat.lt_or_ge d (Fintype.card V) with hd | hd
    · exact ⟨d, hd, h⟩
    · obtain ⟨c, hc0, hcd, hc⟩ := exists_seq_of_reach h
      obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun i : Fin (d + 1) => c i.val) (by simp; omega)
      have key : ∀ i j : Fin (d + 1), i.val < j.val → c i.val = c j.val →
          ∃ d' < Fintype.card V, Reach R d' x y := by
        intro i j hij hc'
        have h1 := reach_of_seq_le c hc 0 i.val (by omega)
        have h2 := reach_of_seq_le c hc j.val (d - j.val) (by omega)
        rw [Nat.zero_add, hc0] at h1
        rw [show j.val + (d - j.val) = d by omega, hcd] at h2
        rw [hc'] at h1
        exact ih (i.val + (d - j.val)) (by omega) (h1.trans h2)
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hl | hl
      · exact key a b hl heq
      · exact key b a hl heq.symm

end walks

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Row sums of the next power. -/
theorem rowSum_pow_succ (A : Matrix n n ℤ) (N : ℕ) (i : n) :
    ∑ j, (A ^ (N + 1)) i j = ∑ l, (A ^ N) i l * ∑ j, A l j := by
  simp only [pow_succ, mul_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- **Row sums grow along a branching side.** -/
theorem two_le_rowSum_pow {A : Matrix n n ℤ} (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ l, 1 ≤ ∑ j, A l j) {ι l₀ : n} {d : ℕ}
    (hreach : Reach (fun a b => 0 < A a b) d ι l₀) (h2 : 2 ≤ ∑ j, A l₀ j) {N : ℕ}
    (hN : d + 1 ≤ N) : 2 ≤ ∑ j, (A ^ N) ι j := by
  have mono : ∀ N, ∑ j, (A ^ N) ι j ≤ ∑ j, (A ^ (N + 1)) ι j := by
    intro N
    rw [rowSum_pow_succ]
    refine Finset.sum_le_sum fun l _ => ?_
    have := pow_apply_nonneg hA N ι l
    nlinarith [hrow l]
  have mono' : ∀ a b, a ≤ b → ∑ j, (A ^ a) ι j ≤ ∑ j, (A ^ b) ι j := by
    intro a b hab
    induction b with
    | zero => have : a = 0 := by omega
              subst this; exact le_rfl
    | succ b ih =>
      rcases Nat.lt_or_ge a (b + 1) with h | h
      · exact (ih (by omega)).trans (mono b)
      · have : a = b + 1 := by omega
        subst this; exact le_rfl
  have r0 : ∑ j, (A ^ 0) ι j = 1 := by simp [Matrix.one_apply]
  have rd : 1 ≤ ∑ j, (A ^ d) ι j := r0 ▸ mono' 0 d (Nat.zero_le d)
  have hl₀ : 1 ≤ (A ^ d) ι l₀ := (pow_pos_iff_reach hA d ι l₀).2 hreach
  have step : 2 ≤ ∑ j, (A ^ (d + 1)) ι j := by
    rw [rowSum_pow_succ]
    have hsplit : ∑ l, (A ^ d) ι l * ∑ j, A l j =
        ∑ l, (A ^ d) ι l + ∑ l, (A ^ d) ι l * (∑ j, A l j - 1) := by
      rw [← Finset.sum_add_distrib]; congr 1; funext l; ring
    have hrest : (A ^ d) ι l₀ * (∑ j, A l₀ j - 1) ≤ ∑ l, (A ^ d) ι l * (∑ j, A l j - 1) :=
      Finset.single_le_sum (f := fun l => (A ^ d) ι l * (∑ j, A l j - 1))
        (fun l _ => mul_nonneg (pow_apply_nonneg hA d ι l) (by linarith [hrow l]))
        (Finset.mem_univ l₀)
    have : 1 ≤ (A ^ d) ι l₀ * (∑ j, A l₀ j - 1) := by nlinarith
    linarith
  exact step.trans (mono' _ _ hN)

/-- The same with the bound `N ≥ M` independent of the walk. -/
theorem two_le_rowSum_pow_of_card {A : Matrix n n ℤ} (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ l, 1 ≤ ∑ j, A l j) {ι l₀ : n} {d : ℕ}
    (hreach : Reach (fun a b => 0 < A a b) d ι l₀) (h2 : 2 ≤ ∑ j, A l₀ j) {N : ℕ}
    (hN : Fintype.card n ≤ N) : 2 ≤ ∑ j, (A ^ N) ι j := by
  obtain ⟨d', hd', hr⟩ := exists_reach_lt_card hreach
  exact two_le_rowSum_pow hA hrow hr h2 (by omega)

omit [Fintype n] [DecidableEq n] in
/-- Walks in the side digraph follow the dynamics of the owners. -/
theorem owner_of_reach {κ : Type*} {A : Matrix n n ℤ} (owner : n → κ) (σ : κ → κ)
    (hown : ∀ i j, 0 < A i j → owner j = σ (owner i)) {N : ℕ} {i j : n}
    (h : Reach (fun a b => 0 < A a b) N i j) : owner j = σ^[N] (owner i) := by
  induction N generalizing j with
  | zero => exact (show i = j from h) ▸ rfl
  | succ N ih =>
    obtain ⟨l, hl, hlj⟩ := h
    rw [hown l j hlj, ih hl, Function.iterate_succ_apply']

/-- **Covering time of the Wave Lemma.** Sides `n` (`M` of them) are owned by the members `κ` of
a forward invariant collection with dynamics `σ`; `f` maps sides of `K` over sides of `σ K` only;
the side `ι` belongs to a member of period `p`; every side covers some side, and the orbit of `ι`
meets a side covering at least twice. Then some `N`, a multiple of `p` with `M ≤ N ≤ M + p - 1`,
makes `f^N` on `ι` cover the sides of the owner of `ι` at least twice. -/
theorem wave_covering_time {κ : Type*} [DecidableEq κ] {A : Matrix n n ℤ} (hA : ∀ i j, 0 ≤ A i j)
    (owner : n → κ) (σ : κ → κ) (hown : ∀ i j, 0 < A i j → owner j = σ (owner i))
    (hrow : ∀ l, 1 ≤ ∑ j, A l j) {ι l₀ : n} {d : ℕ}
    (hreach : Reach (fun a b => 0 < A a b) d ι l₀) (h2 : 2 ≤ ∑ j, A l₀ j)
    {p : ℕ} (hp : 0 < p) (hper : σ^[p] (owner ι) = owner ι) :
    ∃ N, p ∣ N ∧ Fintype.card n ≤ N ∧ N ≤ Fintype.card n + p - 1 ∧
      2 ≤ ∑ j ∈ univ.filter (fun j => owner j = owner ι), (A ^ N) ι j := by
  set M := Fintype.card n
  set N := p * ((M + p - 1) / p) with hNdef
  have hdm := Nat.div_add_mod (M + p - 1) p
  have hml := Nat.mod_lt (M + p - 1) hp
  have hNle : N ≤ M + p - 1 := by rw [hNdef]; omega
  have hNge : M ≤ N := by rw [hNdef]; omega
  refine ⟨N, Dvd.intro _ rfl, hNge, hNle, ?_⟩
  have hfull := two_le_rowSum_pow_of_card hA hrow hreach h2 hNge
  have hzero : ∀ j, owner j ≠ owner ι → (A ^ N) ι j = 0 := by
    intro j hj
    rcases (pow_apply_nonneg hA N ι j).lt_or_eq with hl | he
    · exfalso; apply hj
      rw [owner_of_reach owner σ hown ((pow_pos_iff_reach hA N ι j).1 hl), hNdef,
        Function.iterate_mul]
      exact Function.iterate_fixed hper _
    · exact he.symm
  rw [Finset.sum_filter_of_ne fun j _ hj => by
    by_contra hne; exact hj (hzero j hne)]
  exact hfull

/-- The threshold `M + p - 1` is at most `M ^ 3` when `1 ≤ p ≤ M` and `M ≥ 2`. -/
theorem covering_time_le_cube {M p : ℕ} (hp : p ≤ M) (hM : 2 ≤ M) : M + p - 1 ≤ M ^ 3 := by
  have h1 : M + p - 1 ≤ 2 * M := by omega
  have h4 : 2 ≤ M * M := by nlinarith
  have h5 : 2 * M ≤ M * (M * M) := by nlinarith
  rw [pow_three]
  omega

/-- Non-vacuity of the hypotheses of `wave_covering_time`: two sides of one fixed member, each
covering both sides once. -/
theorem wave_covering_time_example :
    ∃ N, 1 ∣ N ∧ 2 ≤ N ∧ N ≤ 2 ∧
      2 ≤ ∑ j ∈ univ.filter (fun j : Fin 2 => (fun _ => ()) j = (fun _ => ()) (0 : Fin 2)),
        ((Matrix.of fun _ _ : Fin 2 => (1 : ℤ)) ^ N) 0 j := by
  obtain ⟨N, h1, h2, h3, h4⟩ := wave_covering_time (A := Matrix.of fun _ _ : Fin 2 => (1 : ℤ))
    (fun _ _ => by simp) (fun _ => ()) id (fun _ _ _ => rfl) (fun l => by simp) (ι := 0)
    (l₀ := 0) (d := 0) rfl (by simp) one_pos rfl
  exact ⟨N, h1, by simpa using h2, by simpa using h3, h4⟩

end MLC.Foundations.New
