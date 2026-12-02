import Mathlib

/-!
# Where the thresholds of the Quasi-Additivity Law and of the Covering Lemma blow up

The Quasi-Additivity (QA) Law of Kahn–Lyubich (Ann. of Math. 169 (2009), arXiv:math/0505191):
for a family of archipelagos of topological complexity `Top` with `N` islands there is `K` depending
only on `Top` such that `Y ≥ K` implies `Y² ≤ 2 X Z`. The proof removes two buffers of width `4`
from each of the `s` rectangles of the routes, which costs `8 s` of the total width, so
`K = 16 s / δ` with `s` the number of routes, `δ = 1/6` for the constant `2`, that is `K = 96 s`.
The number of routes is at most `s(Top, N) = N! (108 Top³)^{N+1}` (Lemma `route count`).

The General Quasi-Invariance (QI) Law, from which the Covering Lemma follows, applies the QA Law not
to the surface `U` but to the Galois cover `S → V` of the covering `f : U → V` of degree `D` (the
group-theoretic Proposition `galois`: the cover has degree at most `D!`). The `N_S` archipelagos of
`S` are the orbits of the hulls under the deck group `Γ`, and `N_S ≥ p D / d`. Kahn applies the
Covering Lemma to the iterate `f^{8p}` of degree `D = 2^{8p}` with `p` hulls of degree `d = 2^8`,
so the QA threshold of the cover is at least `96 · (p 2^{8p-8})!`, doubly exponential in `p`.

This module proves the arithmetic and the group theory of that count.

* `index_normalCore_dvd_factorial`: the group-theoretic core of the Galois cover: the normal core of
  a subgroup of index `N` has index dividing `N!`;
* `routeSum_le_routeCount`: the sum displayed in the proof of the route count is at most
  `N! (108 Top³)^{N+1}`; `parClasses_eq`: `4 · 3|χ(S)| · (3|χ(S ∖ A)|)² = 108 |χ(S)| χ(S ∖ A)²`;
* `orbit_size_lb`: each hull has at least `D / d` images under the deck group, so the cover has
  `N_S ≥ p D / d` islands;
* `qaThreshold_ge`, `kahn_qi_threshold_ge`, `kahn_qi_threshold_doubly_exp`: the threshold `96 s`
  with `s = N!(108 Top³)^{N+1}` and `N ≥ p 2^{8(p-1)}` is at least `2^{2^p}`.

What is not proved: the covering-space statements (the existence of the Galois cover as a branched
cover of Riemann surfaces, the Riemann–Hurwitz count of `Top_S`), and the QA Law itself. The doubly
exponential bound is a statement about the threshold that the proof produces, which is not
claimed to be the least threshold for which the law holds: the paper states only that `K` depends on
`Top` and `D`.
-/

namespace MLC.Research.WD1

open Finset
open scoped Nat

/-! ### The group theory of the Galois closure -/

/-- **The normal core of a subgroup of index `N` has index dividing `N!`** (Kahn–Lyubich, Lemma
`group action`: the coset action maps `G` to the permutations of `G / H`, with kernel the normal
core). It bounds the degree of the Galois cover of a covering of degree `D` by `D!`. -/
theorem index_normalCore_dvd_factorial {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex] :
    H.normalCore.index ∣ H.index ! := by
  rw [Subgroup.normalCore_eq_ker, Subgroup.index_ker, Subgroup.index_eq_card, ← Nat.card_perm]
  exact Subgroup.card_subgroup_dvd_card (MulAction.toPermHom G (G ⧸ H)).range

theorem index_normalCore_le_factorial {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex] :
    H.normalCore.index ≤ H.index ! :=
  Nat.le_of_dvd (Nat.factorial_pos _) (index_normalCore_dvd_factorial H)

/-! ### The count of routes -/

/-- The bound of Kahn–Lyubich, Lemma `route count`, for the number of routes of disjoint good
paths: `s(Top, N) = N! (108 Top³)^{N+1}`. -/
def routeCount (T N : ℕ) : ℕ := N ! * (108 * T ^ 3) ^ (N + 1)

/-- The number of parallel classes of Kahn–Lyubich, Lemma `number of par classes`: at most `3|χ(S)|`
homotopy classes of the paths, at most `3|χ(S ∖ A)|` for each of the initial and the terminal
segment, and at most `4` parallel classes for given homotopy classes. -/
def parClasses (a b : ℕ) : ℕ := 4 * (3 * a) * (3 * b) * (3 * b)

theorem parClasses_eq (a b : ℕ) : parClasses a b = 108 * a * b ^ 2 := by
  unfold parClasses
  ring

theorem parClasses_le_cube {a b T : ℕ} (ha : a ≤ T) (hb : b ≤ T) : parClasses a b ≤ 108 * T ^ 3 := by
  rw [parClasses_eq]
  calc 108 * a * b ^ 2 ≤ 108 * T * T ^ 2 := by gcongr
    _ = 108 * T ^ 3 := by ring

theorem descFactorial_le_factorial' (n k : ℕ) : n.descFactorial k ≤ n ! := by
  rcases le_or_gt k n with h | h
  · calc n.descFactorial k ≤ (n - k)! * n.descFactorial k :=
          Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
      _ = n ! := Nat.factorial_mul_descFactorial h
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 h]
    exact Nat.zero_le _

/-- The sum displayed in the proof of the route count, `∑_{k=1}^N N!/(N-k)! (108 Top³)^k`, is at most
`s(Top, N)` as soon as `N ≤ 108 Top³`. -/
theorem routeSum_le_routeCount {T N : ℕ} (hT : 1 ≤ T) (hN : N ≤ 108 * T ^ 3) :
    ∑ k ∈ Finset.Icc 1 N, N.descFactorial k * (108 * T ^ 3) ^ k ≤ routeCount T N := by
  set x := 108 * T ^ 3 with hx
  have hx1 : 1 ≤ x := by
    have : 1 ≤ T ^ 3 := Nat.one_le_pow _ _ hT
    omega
  calc ∑ k ∈ Finset.Icc 1 N, N.descFactorial k * x ^ k
      ≤ ∑ _k ∈ Finset.Icc 1 N, N ! * x ^ N := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' := Finset.mem_Icc.1 hk
        exact Nat.mul_le_mul (descFactorial_le_factorial' N k) (Nat.pow_le_pow_right hx1 hk'.2)
    _ = N * (N ! * x ^ N) := by simp
    _ ≤ x * (N ! * x ^ N) := Nat.mul_le_mul_right _ hN
    _ = routeCount T N := by unfold routeCount; ring

/-- The number of routes is at least `N!`. -/
theorem factorial_le_routeCount {T : ℕ} (hT : 1 ≤ T) (N : ℕ) : N ! ≤ routeCount T N := by
  unfold routeCount
  have : 1 ≤ (108 * T ^ 3) ^ (N + 1) := Nat.one_le_pow _ _ (by
    have : 1 ≤ T ^ 3 := Nat.one_le_pow _ _ hT
    omega)
  exact Nat.le_mul_of_pos_right _ this

/-! ### The islands of the Galois cover -/

/-- **Each hull has many images under the deck group.** Let `f : U → V` have degree `D` and let
`g = f ∘ h : S → V` be the Galois cover, of degree `|Γ| = D · H` with `H = deg h`. The stabilizer
of a hull `A_j'` in `Γ` has `d_j m_j` elements, where `d_j ≤ d` is the degree of `f` on the hull and
`m_j ≤ H` the degree of `h` on it. The orbit of the hull has `L_j = |Γ| / (d_j m_j)` elements, and
`D ≤ d · L_j`: at least `D / d` islands for each hull. -/
theorem orbit_size_lb {G H D d dj mj Lj : ℕ} (hG : G = D * H) (hH : 0 < H)
    (horbit : G = Lj * (dj * mj)) (hdj : dj ≤ d) (hmj : mj ≤ H) : D ≤ d * Lj := by
  have h1 : D * H ≤ (d * Lj) * H := by
    calc D * H = G := hG.symm
      _ = Lj * (dj * mj) := horbit
      _ ≤ Lj * (d * H) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hdj hmj)
      _ = (d * Lj) * H := by ring
  exact Nat.le_of_mul_le_mul_right h1 hH

/-- With `p` hulls, the cover has at least `p · (D / d)` islands. -/
theorem islands_lb {p D d : ℕ} {L : Fin p → ℕ} (hL : ∀ j, D ≤ d * L j) (hd : 0 < d) :
    p * (D / d) ≤ ∑ j, L j := by
  calc p * (D / d) = ∑ _j : Fin p, D / d := by simp
    _ ≤ ∑ j, L j := Finset.sum_le_sum fun j _ => by
        rw [Nat.div_le_iff_le_mul_add_pred hd]
        have := hL j
        nlinarith [Nat.sub_add_cancel hd]

/-! ### The thresholds -/

/-- The threshold of the QA Law that the proof produces: `K = 16 s / δ` with `δ = 1/6`
(`WD1Harmonic.qa_conclusion`, `buffer_loss`), that is `96 s`, `s` the route count. -/
def qaThreshold (T N : ℕ) : ℕ := 96 * routeCount T N

theorem two_pow_pred_le_factorial {N : ℕ} (hN : 1 ≤ N) : 2 ^ (N - 1) ≤ N ! := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    calc 2 ^ (n + 1 - 1) = 2 * 2 ^ (n - 1) := by
          rw [Nat.add_sub_cancel, ← pow_succ']
          congr 1
          omega
      _ ≤ (n + 1) * n ! := Nat.mul_le_mul (by omega) ih
      _ = (n + 1)! := (Nat.factorial_succ n).symm

theorem qaThreshold_ge {T : ℕ} (hT : 1 ≤ T) {N : ℕ} (hN : 1 ≤ N) :
    2 ^ (N - 1) ≤ qaThreshold T N := by
  unfold qaThreshold
  calc 2 ^ (N - 1) ≤ N ! := two_pow_pred_le_factorial hN
    _ ≤ routeCount T N := factorial_le_routeCount hT N
    _ ≤ 96 * routeCount T N := Nat.le_mul_of_pos_left _ (by norm_num)

/-- **Kahn's application of the Covering Lemma.** The covering `f^{8p} : U^{8p} → U` has degree
`D = 2^{8p}`, and the `p` hulls have degree `d = 2^8`: the Galois cover has `N ≥ p 2^{8(p-1)}`
islands, and the threshold of the QA Law of the cover is at least `2^{2^{8(p-1)} - 1}`. -/
theorem kahn_qi_threshold_ge {p : ℕ} (hp : 2 ≤ p) {T N : ℕ} (hT : 1 ≤ T)
    (hN : p * 2 ^ (8 * (p - 1)) ≤ N) : 2 ^ (2 ^ (8 * (p - 1)) - 1) ≤ qaThreshold T N := by
  have h1 : 2 ^ (8 * (p - 1)) ≤ N := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hN
  have hpos : 1 ≤ 2 ^ (8 * (p - 1)) := Nat.one_le_two_pow
  calc 2 ^ (2 ^ (8 * (p - 1)) - 1) ≤ 2 ^ (N - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ qaThreshold T N := qaThreshold_ge hT (by omega)

/-- The exponent `2^{8(p-1)} - 1` is at least `2^p`, so the threshold is at least `2^{2^p}`: doubly
exponential in the number `p` of small Julia sets. -/
theorem kahn_qi_threshold_doubly_exp {p : ℕ} (hp : 2 ≤ p) {T N : ℕ} (hT : 1 ≤ T)
    (hN : p * 2 ^ (8 * (p - 1)) ≤ N) : 2 ^ (2 ^ p) ≤ qaThreshold T N := by
  refine le_trans (Nat.pow_le_pow_right (by norm_num) ?_) (kahn_qi_threshold_ge hp hT hN)
  have h8 : p + 1 ≤ 8 * (p - 1) := by omega
  have h2 : 2 ^ (p + 1) ≤ 2 ^ (8 * (p - 1)) := Nat.pow_le_pow_right (by norm_num) h8
  have h3 : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [pow_succ]; ring
  have : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  omega

/-- If a published threshold `M(p)` must dominate the QA threshold of the Galois cover, it is
doubly exponential. -/
theorem published_threshold_doubly_exp {p : ℕ} (hp : 2 ≤ p) {T N : ℕ} (hT : 1 ≤ T)
    (hN : p * 2 ^ (8 * (p - 1)) ≤ N) {M : ℕ} (hM : qaThreshold T N ≤ M) : 2 ^ (2 ^ p) ≤ M :=
  le_trans (kahn_qi_threshold_doubly_exp hp hT hN) hM

end MLC.Research.WD1
