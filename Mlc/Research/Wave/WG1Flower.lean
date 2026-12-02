import Mathlib

/-!
# Combinatorics of the satellite flower: critical visits and degrees, uniformly in `q`

A satellite renormalization of relative period `q` and rotation number `p/q` (`gcd p q = 1`) permutes
the `q` petals `K_0, …, K_{q-1}` of the satellite flower by `K_i ↦ K_{i+p}` (indices in `ℤ/q`); the
petal `K_0` contains the critical point, and `f : K_0 → K_p` has degree `2`. The degree of `f^n`
on a connected set `Λ ⊂ K_k` whose images `f^j (Λ)` stay in single petals is therefore
`2^{v}`, where `v = #{j < n : k + p j ≡ 0 (mod q)}` is the number of visits of the orbit of the
index to the critical petal.

The proofs of Dudko–Lyubich (arXiv:2309.02107) lose a factor `2^{n}` with `n ≤ M³` in the Wave Lemma
(`M` the number of sides of the petals, `≍ q`) and bound the degrees in the Covering Lemma by
`4^{λ}` for a window of `λ` neighbouring petals, constants that depend on the bound `p̄` of the
relative periods. This module proves that the *combinatorial* count of critical visits does not
depend on `q` or `p`, only on the number of passes `n / q` through the cycle:

* `visits_le_card`: within `n ≤ q` steps, the orbit meets a set `W ⊆ ℤ/q` at most `|W|` times
  (the orbit of the rotation by a unit `p` is injective on one period).
* `visits_le_div`: within `n` steps, at most `(n / q + 1) |W|` times.
* `critical_degree_le`: the degree `2^{visits}` of `f^n` on a petal-piece is at most `2^{n/q + 1}`: for
  the iterates `n ≤ 3 q` of the Wave Lemma at most `16`, independent of `q`, against the factor `2^{n}`
  of the published proof.
* `window_visits_le`: for a window of `2 r + 1` neighbouring petals, the degree is at most
  `2^{(n/q + 1)(2 r + 1)}`, absolute for `n ≤ q` and fixed `r` (the degree `d` of the Covering Lemma).
* `image_range_eq_univ`: in `q` steps the orbit meets every petal exactly once.

Not proved: that the degree of the dynamical iterate on the relevant domains equals `2^{visits}` (it
holds when each image is a topological disk that maps properly onto the next and contains the
critical point exactly when the petal is the critical one), or the other `q`-dependences of the
Wave Lemma (the additive errors).
-/

namespace MLC.Research.WG1

open Finset

/-- The number of visits, within `n` steps, of the orbit `k + p j` of the rotation by `p` on `ℤ/q`
to the set `W` of petal indices. -/
def visits (q p k n : ℕ) (W : Finset (ZMod q)) : ℕ :=
  ((range n).filter (fun j : ℕ => ((k : ZMod q) + (p : ZMod q) * (j : ZMod q)) ∈ W)).card

theorem orbit_inj {q p k j j' : ℕ} (hp : IsUnit (p : ZMod q))
    (h : (k : ZMod q) + p * j = k + p * j') : (j : ZMod q) = j' := by
  have h1 : (p : ZMod q) * j = p * j' := add_left_cancel h
  exact (hp.mul_right_inj).1 h1

/-- **At most `|W|` visits per period.** Within `n ≤ q` steps the orbit of the rotation by a unit `p`
meets `W` at most `|W|` times. -/
theorem visits_le_card {q p k n : ℕ} (W : Finset (ZMod q)) (hp : IsUnit (p : ZMod q))
    (hn : n ≤ q) : visits q p k n W ≤ W.card := by
  unfold visits
  refine Finset.card_le_card_of_injOn (fun j : ℕ => (k : ZMod q) + (p : ZMod q) * (j : ZMod q))
    (fun j hj => Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2) ?_
  intro j hj j' hj' h
  have hjlt : j < q :=
    lt_of_lt_of_le (mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).1) hn
  have hjlt' : j' < q :=
    lt_of_lt_of_le (mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hj')).1) hn
  have h1 := orbit_inj hp h
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  simpa [Nat.mod_eq_of_lt hjlt, Nat.mod_eq_of_lt hjlt'] using h1

/-- **At most `(n / q + 1) |W|` visits in `n` steps.** -/
theorem visits_le_div {q p k n : ℕ} (W : Finset (ZMod q)) (hp : IsUnit (p : ZMod q)) :
    visits q p k n W ≤ (n / q + 1) * W.card := by
  unfold visits
  calc ((range n).filter (fun j : ℕ => ((k : ZMod q) + (p : ZMod q) * (j : ZMod q)) ∈ W)).card
      ≤ (range (n / q + 1) ×ˢ W).card := by
        refine Finset.card_le_card_of_injOn
          (fun j : ℕ => (j / q, (k : ZMod q) + (p : ZMod q) * (j : ZMod q))) ?_ ?_
        · intro j hj
          have hj' := Finset.mem_filter.1 (Finset.mem_coe.1 hj)
          refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨mem_range.2 ?_, hj'.2⟩)
          have : j / q ≤ n / q := Nat.div_le_div_right (mem_range.1 hj'.1).le
          show j / q < n / q + 1
          omega
        · intro j _ j' _ h
          have h1 : j / q = j' / q := congrArg Prod.fst h
          have h2 := orbit_inj hp (congrArg Prod.snd h)
          rw [ZMod.natCast_eq_natCast_iff'] at h2
          calc j = q * (j / q) + j % q := (Nat.div_add_mod j q).symm
            _ = q * (j' / q) + j' % q := by rw [h1, h2]
            _ = j' := Nat.div_add_mod j' q
    _ = (n / q + 1) * W.card := by simp [Finset.card_product]

/-- **The degree of an iterate on a petal-piece, uniformly in `q`.** The degree `2^{v}` of `f^n`, with
`v` the number of visits to the critical petal `0` of the orbit of the index `k`, is at most
`2^{n/q + 1}`. -/
theorem critical_degree_le {q p k n : ℕ} (hp : IsUnit (p : ZMod q)) :
    2 ^ visits q p k n {0} ≤ 2 ^ (n / q + 1) := by
  have h := visits_le_div (k := k) (n := n) ({0} : Finset (ZMod q)) hp
  simp only [Finset.card_singleton, mul_one] at h
  exact pow_le_pow_right₀ (by norm_num) h

/-- For the iterates `n ≤ 3 q` of the Wave Lemma the degree is at most `16`, for every `q`. -/
theorem critical_degree_le_sixteen {q p k n : ℕ} (hq : 0 < q) (hp : IsUnit (p : ZMod q))
    (hn : n ≤ 3 * q) : 2 ^ visits q p k n {0} ≤ 16 := by
  refine le_trans (critical_degree_le hp) ?_
  have h1 : n / q ≤ 3 := by
    rw [Nat.div_le_iff_le_mul_add_pred hq]
    omega
  calc 2 ^ (n / q + 1) ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = 16 := by norm_num

/-- The window of `2 r + 1` consecutive petal indices around the critical petal. -/
def window (q r : ℕ) : Finset (ZMod q) :=
  (Finset.Icc (-(r : ℤ)) r).image (fun t : ℤ => (t : ZMod q))

theorem window_card_le (q r : ℕ) : (window q r).card ≤ 2 * r + 1 := by
  unfold window
  refine le_trans Finset.card_image_le ?_
  have : ((Finset.Icc (-(r : ℤ)) r).card : ℤ) = 2 * r + 1 := by
    rw [Int.card_Icc]
    omega
  exact_mod_cast this.le

/-- **Window visits.** In `n ≤ q` steps the orbit visits a window of `2 r + 1` neighbouring petals
at most `2 r + 1` times, so the degree of the iterate on a piece that meets the window is at most
`2^{2 r + 1}`: the degree `d` of the Covering Lemma, independent of `q` and `p`. -/
theorem window_visits_le {q p k n : ℕ} (r : ℕ) (hp : IsUnit (p : ZMod q)) (hn : n ≤ q) :
    2 ^ visits q p k n (window q r) ≤ 2 ^ (2 * r + 1) := by
  have h := visits_le_card (k := k) (window q r) hp hn
  exact pow_le_pow_right₀ (by norm_num) (h.trans (window_card_le q r))

/-- **In one period the orbit meets every petal exactly once.** -/
theorem image_range_eq_univ {q p k : ℕ} [NeZero q] (hp : IsUnit (p : ZMod q)) :
    (range q).image (fun j : ℕ => (k : ZMod q) + (p : ZMod q) * (j : ZMod q)) = Finset.univ := by
  have hinj : Set.InjOn (fun j : ℕ => (k : ZMod q) + (p : ZMod q) * (j : ZMod q))
      (range q : Finset ℕ) := by
    intro j hj j' hj' h
    have hjlt := mem_range.1 hj
    have hjlt' := mem_range.1 hj'
    have h1 := orbit_inj hp h
    rw [ZMod.natCast_eq_natCast_iff'] at h1
    simpa [Nat.mod_eq_of_lt hjlt, Nat.mod_eq_of_lt hjlt'] using h1
  apply Finset.eq_univ_of_card
  rw [Finset.card_image_of_injOn hinj, Finset.card_range, ZMod.card]

/-- **The critical petal returns to itself first after exactly `q` steps.** For `0 < j < q` the petal
index `p j` is not the critical index `0`: `f^j` maps the critical petal to another petal, so no
iterate `f^t`, `0 < t < q`, of a petal-piece away from the critical petal passes through a critical
point before time `q`, and `f^t` is injective on a thin disk around the postcritical set for
`t ≤ q`, apart from the critical point itself. -/
theorem rotation_ne_zero {q p j : ℕ} (hp : IsUnit (p : ZMod q)) (hj0 : 0 < j) (hjq : j < q) :
    (p : ZMod q) * (j : ZMod q) ≠ 0 := by
  intro h
  have h1 : (j : ZMod q) = 0 := (hp.mul_right_eq_zero).1 h
  rw [ZMod.natCast_eq_zero_iff] at h1
  have := Nat.le_of_dvd hj0 h1
  omega

end MLC.Research.WG1
