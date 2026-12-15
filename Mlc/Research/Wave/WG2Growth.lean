import Mlc.Research.Wave.WG2Closure
/-!
# Route C: what the quadratic growth condition buys, and the Cantor mechanism of rigidity

Cheraghi–Shishikura (arXiv:1509.07843) prove the rigidity of the satellite classes `QG_N` in two
steps. (1) *Location* (Proposition 6.10, from the Pommerenke–Levin–Yoccoz inequality and
Proposition 6.7): for every parameter of the class the complex rotations of the cycles lie in the
cone `A(r₃)`, so the near-parabolic renormalization can be iterated. (2) *Rigidity from location*
(Proposition 6.11, which holds for every sequence of rationals): if every parameter of the class is
infinitely near-parabolic renormalizable with all complex rotations in `A(r₃)`, the nested copies
`M(⟨p_i/q_i⟩_{i ≤ n})`, which are connected, lie in a Cantor set (Theorem 5.1) and so shrink to a
point. This module proves the arithmetic of step (1) that carries the growth condition and the
topological skeleton of step (2).

* `plyLoss_le_of_quadraticGrowth`: for `q_{i+1} ≥ q_i²` and `q_1 ≥ 2` the ratio `k_i / q_i`, where
  `k_i = q_1 ⋯ q_{i-1}` is the period of the previous cycle (the loss of the Pommerenke–Levin–Yoccoz
  inequality for a cycle of period `k_i`, whose radius is `(log 2 / 2π) k_i / q_i`), is at most
  `1 / q_1`.
* `plyLoss_unbounded_of_bounded`: for bounded denominators the ratio is unbounded, so the
  inequality gives no location at deep levels.
* `doubly_exponential_of_plyLoss_bdd`: a bounded ratio `k_i / q_i ≤ M` forces
  `k_{i+1} / M ≥ (k_i / M)²`, a doubly exponential growth of the periods. Any location argument
  that needs this ratio to be small is therefore limited to doubly exponential growth of the
  denominators; the content of the quadratic growth condition is exactly this.
* `nest_shrinks_of_kernel_totallyDisconnected`: nested compact connected sets whose kernel lies in
  a totally disconnected set have diameters tending to `0`; `rigidBounded_of_cantor` is the
  corresponding discharge of the rigidity hypothesis (R) of `WG2Closure.lean`.

What is not modelled: the Pommerenke–Levin–Yoccoz inequality, the near-parabolic renormalization,
and the statement that the set of infinitely renormalizable parameters of a fixed type is a Cantor
set (Theorem 5.1 of Cheraghi–Shishikura). These enter as hypotheses.
-/

namespace MLC.Research.WG2

open Finset Set Filter Topology

noncomputable section

/-- The period of the cycle created before the level `i`: `k_i = q_1 ⋯ q_{i-1}`. -/
def prevPeriod (q : ℕ → ℝ) (i : ℕ) : ℝ := ∏ l ∈ Finset.Ico 1 i, q l

/-- The loss `k_i / q_i` of the Pommerenke–Levin–Yoccoz inequality for the cycle of level `i`: the
radius of the disk that contains the complex rotation is `(log 2 / 2π)` times this ratio. -/
def plyLoss (q : ℕ → ℝ) (i : ℕ) : ℝ := prevPeriod q i / q i

theorem prevPeriod_one (q : ℕ → ℝ) : prevPeriod q 1 = 1 := by
  simp [prevPeriod]

theorem prevPeriod_succ (q : ℕ → ℝ) {i : ℕ} (hi : 1 ≤ i) :
    prevPeriod q (i + 1) = prevPeriod q i * q i := by
  unfold prevPeriod
  exact Finset.prod_Ico_succ_top hi q

theorem plyLoss_succ (q : ℕ → ℝ) {i : ℕ} (hi : 1 ≤ i) (hq : 0 < q i) (hq' : 0 < q (i + 1)) :
    plyLoss q (i + 1) = plyLoss q i * (q i ^ 2 / q (i + 1)) := by
  unfold plyLoss
  rw [prevPeriod_succ q hi]
  field_simp

/-- Under the quadratic growth condition all denominators are at least `2`. -/
theorem two_le_of_quadraticGrowth (q : ℕ → ℝ) (h1 : 2 ≤ q 1)
    (hgrow : ∀ i, 1 ≤ i → q i ^ 2 ≤ q (i + 1)) : ∀ i, 1 ≤ i → 2 ≤ q i := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact h1
  | succ i hi ih =>
    have := hgrow i hi
    nlinarith

/-- **The quadratic growth condition bounds the loss.** If `q_1 ≥ 2` and `q_{i+1} ≥ q_i²`, then the
ratio `k_i / q_i` is at most `1 / q_1` for every `i ≥ 1`: the disk of the Pommerenke–Levin–Yoccoz
inequality has a radius at most `(log 2 / 2π) / q_1`. -/
theorem plyLoss_le_of_quadraticGrowth (q : ℕ → ℝ) (h1 : 2 ≤ q 1)
    (hgrow : ∀ i, 1 ≤ i → q i ^ 2 ≤ q (i + 1)) : ∀ i, 1 ≤ i → plyLoss q i ≤ 1 / q 1 := by
  have h2 := two_le_of_quadraticGrowth q h1 hgrow
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => simp [plyLoss, prevPeriod_one]
  | succ i hi ih =>
    have hqi : 0 < q i := by linarith [h2 i hi]
    have hqi' : 0 < q (i + 1) := by linarith [h2 (i + 1) (by omega)]
    rw [plyLoss_succ q hi hqi hqi']
    have hloss : 0 ≤ plyLoss q i := by
      unfold plyLoss prevPeriod
      refine div_nonneg (Finset.prod_nonneg fun l hl => ?_) hqi.le
      have hl1 : 1 ≤ l := (Finset.mem_Ico.1 hl).1
      linarith [h2 l hl1]
    have hr : q i ^ 2 / q (i + 1) ≤ 1 := by
      rw [div_le_one hqi']
      exact hgrow i hi
    calc plyLoss q i * (q i ^ 2 / q (i + 1)) ≤ plyLoss q i * 1 :=
          mul_le_mul_of_nonneg_left hr hloss
      _ ≤ 1 / q 1 := by simpa using ih

theorem prevPeriod_ge_two_pow (q : ℕ → ℝ) (h2 : ∀ i, 1 ≤ i → 2 ≤ q i) (i : ℕ) :
    (2 : ℝ) ^ (i - 1) ≤ prevPeriod q i := by
  unfold prevPeriod
  have hcard : (Finset.Ico 1 i).card = i - 1 := by simp
  calc (2 : ℝ) ^ (i - 1) = ∏ _l ∈ Finset.Ico 1 i, (2 : ℝ) := by
        rw [Finset.prod_const, hcard]
    _ ≤ ∏ l ∈ Finset.Ico 1 i, q l :=
        Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun l hl => h2 l (Finset.mem_Ico.1 hl).1

/-- **Bounded denominators give an unbounded loss.** If `2 ≤ q_i ≤ Q` for all `i ≥ 1`, then
`k_i / q_i ≥ 2^{i-1} / Q` is unbounded: the Pommerenke–Levin–Yoccoz inequality, applied to the
cycle of period `k_i`, locates the complex rotation in a disk of unbounded radius. -/
theorem plyLoss_unbounded_of_bounded (q : ℕ → ℝ) (h2 : ∀ i, 1 ≤ i → 2 ≤ q i) {Q : ℝ}
    (hQ : ∀ i, 1 ≤ i → q i ≤ Q) (M : ℝ) : ∃ i, 1 ≤ i ∧ M < plyLoss q i := by
  have hQ0 : 0 < Q := by linarith [h2 1 le_rfl, hQ 1 le_rfl]
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (|M| * Q) (by norm_num : (1 : ℝ) < 2)
  refine ⟨j + 1, by omega, ?_⟩
  have hqpos : 0 < q (j + 1) := by linarith [h2 (j + 1) (by omega)]
  have hge := prevPeriod_ge_two_pow q h2 (j + 1)
  simp only [Nat.add_sub_cancel] at hge
  unfold plyLoss
  rw [lt_div_iff₀ hqpos]
  have hq := hQ (j + 1) (by omega)
  have hM : M * q (j + 1) ≤ |M| * Q := by
    calc M * q (j + 1) ≤ |M| * q (j + 1) := mul_le_mul_of_nonneg_right (le_abs_self M) hqpos.le
      _ ≤ |M| * Q := mul_le_mul_of_nonneg_left hq (abs_nonneg M)
  linarith

/-- **A bounded loss forces doubly exponential growth.** If `k_i / q_i ≤ M` for all `i ≥ 1`, then
`k_{i+1} / M ≥ (k_i / M)²`. -/
theorem sq_le_prevPeriod_succ (q : ℕ → ℝ) (hq : ∀ i, 1 ≤ i → 0 < q i) {M : ℝ} (hM : 0 < M)
    (hbd : ∀ i, 1 ≤ i → plyLoss q i ≤ M) {i : ℕ} (hi : 1 ≤ i) :
    (prevPeriod q i / M) ^ 2 ≤ prevPeriod q (i + 1) / M := by
  have h1 := hbd i hi
  have hqi := hq i hi
  have hk : 0 ≤ prevPeriod q i := by
    unfold prevPeriod
    exact Finset.prod_nonneg fun l hl => (hq l (Finset.mem_Ico.1 hl).1).le
  unfold plyLoss at h1
  rw [div_le_iff₀ hqi] at h1
  rw [prevPeriod_succ q hi, div_pow, div_le_div_iff₀ (by positivity) hM]
  nlinarith [mul_le_mul_of_nonneg_left h1 hk]

/-- Once `k_{i₀} ≥ 2 M`, a bounded loss gives `k_{i₀+j} ≥ M · 2^{2^j}`. -/
theorem doubly_exponential_of_plyLoss_bdd (q : ℕ → ℝ) (hq : ∀ i, 1 ≤ i → 0 < q i) {M : ℝ}
    (hM : 0 < M) (hbd : ∀ i, 1 ≤ i → plyLoss q i ≤ M) {i₀ : ℕ} (hi₀ : 1 ≤ i₀)
    (h0 : 2 ≤ prevPeriod q i₀ / M) :
    ∀ j, (2 : ℝ) ^ (2 ^ j) ≤ prevPeriod q (i₀ + j) / M := by
  intro j
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    have hstep := sq_le_prevPeriod_succ q hq hM hbd (show 1 ≤ i₀ + j by omega)
    calc (2 : ℝ) ^ (2 ^ (j + 1)) = ((2 : ℝ) ^ (2 ^ j)) ^ 2 := by
          rw [← pow_mul, pow_succ]
      _ ≤ (prevPeriod q (i₀ + j) / M) ^ 2 := by gcongr
      _ ≤ prevPeriod q (i₀ + j + 1) / M := hstep
      _ = prevPeriod q (i₀ + (j + 1)) / M := by rw [add_assoc]

/-! ### The Cantor mechanism of rigidity -/

/-- **The topological skeleton of Proposition 6.11 of Cheraghi–Shishikura.** Nested compact
connected sets (the copies `M(⟨p_i/q_i⟩_{i ≤ n})`) whose kernel lies in a totally disconnected set
(the Cantor set of infinitely near-parabolic renormalizable parameters of a fixed type) have
diameters that tend to `0`. -/
theorem nest_shrinks_of_kernel_totallyDisconnected {X : Type*} [MetricSpace X] {K : ℕ → Set X}
    (hK : ∀ n, IsCompact (K n)) (hconn : ∀ n, IsConnected (K n)) (hanti : Antitone K)
    {D : Set X} (hD : IsTotallyDisconnected D) (hsub : (⋂ n, K n) ⊆ D) :
    Tendsto (fun n => Metric.diam (K n)) atTop (𝓝 0) := by
  obtain ⟨-, hc⟩ := Nest.isConnected_iInter hK hconn hanti
  exact (Nest.tendsto_diam_zero_iff hK hanti).2 (hD _ hsub hc.isPreconnected)

/-- The rigidity hypothesis (R) of the closure follows when the prefix classes are connected and the
class of every member with a priori bounds lies in a totally disconnected set. -/
theorem rigidBounded_of_cantor {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (S : PrefixSystem Y) (hconn : ∀ n x, IsConnected (S.cls n x))
    (hD : ∀ y, (S.tow y).APrioriBounds →
      ∃ D : Set Y, IsTotallyDisconnected D ∧ (⋂ n, S.cls n y) ⊆ D) : S.RigidBounded := by
  rw [rigidBounded_iff_shrinks]
  intro y hy
  obtain ⟨D, hD1, hD2⟩ := hD y hy
  exact nest_shrinks_of_kernel_totallyDisconnected (fun n => (S.isClosed n y).isCompact)
    (fun n => hconn n y) (S.cls_antitone y) hD1 hD2

end

end MLC.Research.WG2
