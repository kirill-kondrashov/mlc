import Mathlib

/-!
# Bounded topology: the graph-theoretic lemmas of the tame case

Route C (Kahn–Kapiamba–Lyubich, arXiv:2606.27272, §§3–5) removes the dependence of the thresholds on
the period `p = q + O(1)` by replacing the surface `U ∖ 𝕂`, of topology of order `p`, with a
subsurface of bounded topology: only the boundedly many components of `𝕂` near the fixed point `α`
and the combinatorics of the Hubbard tree matter. The bounds are elementary counts on trees, proved
here.

* `tree_edges_le` (Lemma `graph edges`): a finite tree whose vertices outside a set `V₁` of at most
  `b + 1` vertices all have valence at least `3` has at most `2 b - 1` edges (handshake lemma and
  the edge count of a tree).
* `limb_size_le` (the arithmetic of Lemma `comb size of limbs`): with `|E| ≤ 2 b - 1` and
  `|V₁| ≤ b + 1`, the bound `2 (|E| + |V₁| - 1) ≤ 6 b` on the number of sides of a limb.
* `half_le_card_compl` (Lemma `intersection with H`): if the `n + 1` pieces `α₀, …, αₙ` into which
  the Hubbard arcs cut a path are such that no two consecutive pieces lie in the discarded
  region `D`, at least `⌊(n + 1)/2⌋ ≥ n/2` pieces lie outside it, so a path of combinatorial length
  `n` restricts to at least `n/2` paths in `U ∖ 𝕋`.
* `exists_le_avg`: the averaging step of Lemma `I-typical`: among `k` disjoint intervals whose bad
  weights add up to at most `S`, one has bad weight at most `S / k`;
* `backward_walks_lt`: fewer than `(6 b)^m` backward walks of length `< m` (Proposition
  `most-well-dominated`);
* `heaviest_remaining`: the pigeonhole step of the proof of the tame case: among `m` classes that
  carry the total `s`, one carries at least `s / m`;
* `translation_classes_le` (Lemma `bounded good`): the planarity count of arcs bounds the number of
  translation classes. Each translation class of a good set of arcs of combinatorial length at most
  `L` has at least `q - (2 b + 3 L)` arcs, and an arc diagram on the surface with at most `b q` small
  Julia sets has at most `3 b q` arcs (D.2.2.3), so `k (q - (2 b + 3 L)) ≤ 3 b q` forces `k ≤ 3 b` as
  soon as `q > (6 b + 1)(2 b + 3 L)`;
* `bounded_good_of_children`: the edge of Lemma `bounded good` (classes, planarity, arithmetic);
* `tame_induction`: the induction over the `N = 3 b` translation classes in the proof of Proposition
  `controlled WAD`, with the step (Corollary `length-bound-from-weight` plus Lemma `hammer`) as a
  hypothesis.

What is not proved: the translation markings, the cloning of cross sections and the Wanderers
Theorem, which are the analytic content of Route C; the module has the combinatorial counts only.
-/

namespace MLC.Research.WD1

open Finset SimpleGraph

/-- **A tree with few special vertices has few edges** (Kahn–Kapiamba–Lyubich, Lemma `graph edges`).
If the vertices of the finite tree `G` outside `V₁` all have degree at least `3` and
`|V₁| ≤ b + 1` with `b ≥ 1`, then `G` has at most `2 b - 1` edges. -/
theorem tree_edges_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsTree) (V₁ : Finset V) {b : ℕ} (hb : 1 ≤ b)
    (h1 : V₁.card ≤ b + 1) (h2 : ∀ v, v ∉ V₁ → 3 ≤ G.degree v) :
    G.edgeFinset.card ≤ 2 * b - 1 := by
  have hcard := hG.card_edgeFinset
  have hsum := G.sum_degrees_eq_twice_card_edges
  by_cases hn : Fintype.card V ≤ 1
  · omega
  · push_neg at hn
    haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 hn
    have hmin := hG.isConnected.preconnected.minDegree_pos_of_nontrivial
    have hdeg1 : ∀ v, 1 ≤ G.degree v := fun v => le_trans hmin (G.minDegree_le_degree v)
    have hA : V₁.card • 1 ≤ ∑ v ∈ V₁, G.degree v :=
      Finset.card_nsmul_le_sum _ _ _ (fun v _ => hdeg1 v)
    have hB : V₁ᶜ.card • 3 ≤ ∑ v ∈ V₁ᶜ, G.degree v :=
      Finset.card_nsmul_le_sum _ _ _ (fun v hv => h2 v (Finset.mem_compl.1 hv))
    have hsplit := Finset.sum_add_sum_compl V₁ (fun v => G.degree v)
    have hcompl : V₁ᶜ.card = Fintype.card V - V₁.card := Finset.card_compl V₁
    have hle : V₁.card ≤ Fintype.card V := Finset.card_le_univ V₁
    simp only [smul_eq_mul, mul_one] at hA hB
    omega

/-- The arithmetic of the bound on the combinatorial size of a limb (Lemma `comb size of
limbs`): `2 (|E| + |V₁| - 1) ≤ 6 b` when `|E| ≤ 2 b - 1` and `|V₁| ≤ b + 1`. -/
theorem limb_size_le {E V₁ b : ℕ} (hb : 1 ≤ b) (hE : E ≤ 2 * b - 1) (hV : V₁ ≤ b + 1) :
    2 * (E + V₁ - 1) ≤ 6 * b := by omega

/-- **A path cut into `n + 1` pieces by the Hubbard arcs restricts to at least `n/2` paths in the
complement of the tree** (Lemma `intersection with H`): if no two consecutive pieces lie in the
discarded region `D`, at least `⌊(n + 1)/2⌋` of the pieces `0, …, n` lie outside it. -/
theorem half_le_card_compl (n : ℕ) (D : Finset ℕ) (hadj : ∀ i ∈ D, i + 1 ∉ D) :
    (n + 1) / 2 ≤ (Finset.range (n + 1) \ D).card := by
  classical
  let f : ℕ → ℕ := fun j => if 2 * j ∈ D then 2 * j + 1 else 2 * j
  have hf : ∀ j ∈ Finset.range ((n + 1) / 2), f j ∈ Finset.range (n + 1) \ D := by
    intro j hj
    have hj' : j < (n + 1) / 2 := Finset.mem_range.1 hj
    simp only [f]
    split_ifs with h
    · exact Finset.mem_sdiff.2 ⟨Finset.mem_range.2 (by omega), hadj _ h⟩
    · exact Finset.mem_sdiff.2 ⟨Finset.mem_range.2 (by omega), h⟩
  have hinj : Set.InjOn f (Finset.range ((n + 1) / 2)) := by
    intro a _ b _ hab
    simp only [f] at hab
    split_ifs at hab <;> omega
  calc (n + 1) / 2 = (Finset.range ((n + 1) / 2)).card := (Finset.card_range _).symm
    _ ≤ (Finset.range (n + 1) \ D).card := Finset.card_le_card_of_injOn f hf hinj

/-- **Typical interval (averaging).** Among the pairwise disjoint intervals `i ∈ s` the weights `w_i`
add up to at most `S`, so some interval has `|s| w_i ≤ S`: the choice of a typical interval in the
proof of Lemma `I-typical`, applied to the intervals `U_I` of length `L₁` that cover half of the
translation region. -/
theorem exists_le_avg {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (w : ι → ℝ) {S : ℝ}
    (hsum : ∑ i ∈ s, w i ≤ S) : ∃ i ∈ s, (s.card : ℝ) * w i ≤ S := by
  by_contra hcon
  push_neg at hcon
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have h1 : ∑ _i ∈ s, S < ∑ i ∈ s, (s.card : ℝ) * w i :=
    Finset.sum_lt_sum_of_nonempty hs fun i hi => hcon i hi
  have h2 : ∑ _i ∈ s, S = s.card * S := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have h3 : ∑ i ∈ s, (s.card : ℝ) * w i = s.card * ∑ i ∈ s, w i := by
    rw [Finset.mul_sum]
  have h4 : (s.card : ℝ) * ∑ i ∈ s, w i ≤ s.card * S := mul_le_mul_of_nonneg_left hsum hcard.le
  linarith

/-- **Backward walks of bounded length.** At most `(6 b)^k` oriented walks of `k` good arcs end at a
given component of `𝕂` (at most `6 b` good arcs end at a component, Lemma `limb_size_le`), so the walks
of length `k < m` number fewer than `(6 b)^m` in total: the count behind the constant `(12 b)^m` in
the choice `ε < δ / (9 (12 b)^m)` of Proposition `most-well-dominated`. -/
theorem backward_walks_lt {b m : ℕ} (hb : 1 ≤ b) :
    ∑ k ∈ Finset.range m, (6 * b) ^ k < (6 * b) ^ m :=
  Nat.geomSum_lt (by omega) fun k hk => Finset.mem_range.1 hk

/-- **Pigeonhole for the translation classes**: among the classes `i ∈ s`, which carry the total
weight `∑ w_i ≥ t`, one carries at least `t / |s|`. -/
theorem heaviest_remaining {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (w : ι → ℝ) {t : ℝ}
    (ht : t ≤ ∑ i ∈ s, w i) : ∃ i ∈ s, t / s.card ≤ w i := by
  by_contra hcon
  push_neg at hcon
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have : ∑ i ∈ s, w i < ∑ _i ∈ s, t / s.card :=
    Finset.sum_lt_sum_of_nonempty hs fun i hi => hcon i hi
  have h2 : ∑ _i ∈ s, t / (s.card : ℝ) = t := by
    rw [Finset.sum_const, nsmul_eq_mul]
    field_simp
  linarith

/-- **Planarity bounds the number of translation classes** (Kahn–Kapiamba–Lyubich, proof of Lemma
`bounded good`). If `k` translation classes of at least `q - (2 b + 3 L)` arcs each fit into an arc
diagram of at most `3 b q` arcs, and `q > (6 b + 1)(2 b + 3 L)`, then `k ≤ 3 b`. The bound does not
depend on `q`: the planarity count is of order `b q` and each class has of order `q` arcs. -/
theorem translation_classes_le {k b L q : ℕ} (hq : (6 * b + 1) * (2 * b + 3 * L) < q)
    (h : k * (q - (2 * b + 3 * L)) ≤ 3 * b * q) : k ≤ 3 * b := by
  by_contra hk
  push_neg at hk
  set m := 2 * b + 3 * L with hm
  have hmq : m ≤ q := le_trans (Nat.le_mul_of_pos_left m (by omega)) hq.le
  obtain ⟨t, rfl⟩ : ∃ t, q = m + t := ⟨q - m, by omega⟩
  have ht : m + t - m = t := by omega
  rw [ht] at h
  have h1 : (3 * b + 1) * t ≤ k * t := Nat.mul_le_mul_right t (Nat.succ_le_of_lt hk)
  have h2 : (3 * b + 1) * t ≤ 3 * b * (m + t) := h1.trans h
  have h3 : t ≤ 3 * b * m := by nlinarith
  nlinarith [Nat.zero_le (b * m)]

/-- **The edge of Lemma `bounded good`**: the classes give `k (q - (2b + 3L))` pairwise disjoint arcs
(`hcls`), the planarity count bounds the arcs of an arc diagram by `3 b q` (`hplanar`), and the
arithmetic of `translation_classes_le` finishes. -/
theorem bounded_good_of_children {k b L q arcs : ℕ} (hq : (6 * b + 1) * (2 * b + 3 * L) < q)
    (hcls : k * (q - (2 * b + 3 * L)) ≤ arcs) (hplanar : arcs ≤ 3 * b * q) : k ≤ 3 * b :=
  translation_classes_le hq (hcls.trans hplanar)

/-- **The induction of Proposition `controlled WAD`** (Kahn–Kapiamba–Lyubich). Let `T = ‖X‖`, let
`w_0 ≥ w_1 ≥ ⋯ ≥ w_{N-1}` be the weights of the `N = 3b` translation classes, in decreasing order, with
total weight more than `(1 - δ) T`, and let `ε_0 = 1` and `ε_n ≥ 2 δ`. The step `hstep` packages
Corollary `length-bound-from-weight` and Lemma `hammer`: if the first `n` classes carry at most
`(1 - ε_n) T` and the next class carries at least `ε_n T / (2 (N - n))`, then the first `n + 1` classes
carry at most `(1 - ε_{n+1}) T`. These are contradictory: the constants `L_n`, `ε_n` are chosen
alternately and only the number `N` of classes enters, not the period. -/
theorem tame_induction {N : ℕ} {T δ : ℝ} (w ε : ℕ → ℝ) (hT : 0 < T) (hδ : 0 < δ)
    (hanti : ∀ i j, i ≤ j → j < N → w j ≤ w i) (hε0 : ε 0 = 1) (hεδ : ∀ n ≤ N, 2 * δ ≤ ε n)
    (hsum : (1 - δ) * T < ∑ i ∈ range N, w i)
    (hstep : ∀ n < N, ∑ i ∈ range n, w i ≤ (1 - ε n) * T →
      ε n * T / (2 * ((N : ℝ) - n)) ≤ w n → ∑ i ∈ range (n + 1), w i ≤ (1 - ε (n + 1)) * T) :
    False := by
  have key : ∀ n ≤ N, ∑ i ∈ range n, w i ≤ (1 - ε n) * T := by
    intro n
    induction n with
    | zero => intro _; simp [hε0]
    | succ n ih =>
      intro hn
      have hnN : n < N := Nat.lt_of_succ_le hn
      have hS := ih hnN.le
      have hcard : ((N : ℝ) - n) = ((Ico n N).card : ℝ) := by
        rw [Nat.card_Ico]; push_cast [Nat.cast_sub hnN.le]; ring
      have hpos : (0 : ℝ) < (N : ℝ) - n := by
        have : (n : ℝ) < N := by exact_mod_cast hnN
        linarith
      have htail : ∑ i ∈ Ico n N, w i ≤ ((N : ℝ) - n) * w n := by
        rw [hcard, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun i hi => by
          rw [Finset.mem_Ico] at hi
          exact hanti n i hi.1 hi.2
      have hsplit : ∑ i ∈ range N, w i = ∑ i ∈ range n, w i + ∑ i ∈ Ico n N, w i := by
        rw [Finset.sum_range_add_sum_Ico _ hnN.le]
      have hεn : 2 * δ ≤ ε n := hεδ n hnN.le
      have hw : ε n * T / (2 * ((N : ℝ) - n)) ≤ w n := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_pos hδ hT]
      exact hstep n hnN hS hw
  have h := key N le_rfl
  have h2 := hεδ N le_rfl
  nlinarith [mul_pos hδ hT]

end MLC.Research.WD1
