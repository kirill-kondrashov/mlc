import Mlc.Foundations.FHypDomain
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# A definite gap gives a definite hyperbolic diameter

Let `Ω` be a domain with a disc chart (a Riemann map `φ : Ω → 𝔻`), and let `E ⊆ Ω` be a bounded
preconnected set (for example a continuum) with `B(x, κ diam E) ⊆ Ω` for every `x ∈ E`
(equivalently `dist(E, ∂Ω) ≥ κ diam E`, `ball_subset_of_infDist`). Then
(**`dist_le_of_gap`**)

  `d_Ω(z, w) ≤ 2 (4/κ + 1)² log 3` for all `z, w ∈ E`.

The proof is the classical one (Beardon–Minda, §8): points of `E` at Euclidean distance
`< κ diam E / 2` are at hyperbolic distance `≤ log 3` in the disc `B(x, κ diam E) ⊆ Ω`, hence in
`Ω` by monotonicity (`DiscChart.dist_mono`); a shortest chain of such steps inside the connected set
`E` (`exists_isChain`) has its even-numbered points `ε`-separated (`IsChain.shortcut`), so that a
packing argument with Lebesgue measure (`card_mul_sq_le_of_separated`) bounds its length by
`2 (4/κ + 1)²`.
-/

namespace MLC.Foundations.Hyp

open Complex Metric Set Real Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

/-! ### Packing -/

/-- **Packing in the plane**: an `ε`-separated finite set in a closed disc of radius `D` has at most
`((D + ε/2) / (ε/2))²` points. -/
theorem card_mul_sq_le_of_separated {S : Finset ℂ} {c : ℂ} {D ε : ℝ} (hε : 0 < ε)
    (hS : ∀ s ∈ S, ‖s - c‖ ≤ D) (hsep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ε ≤ ‖s - t‖) :
    (S.card : ℝ) * (ε / 2) ^ 2 ≤ (D + ε / 2) ^ 2 := by
  have hdisj : (S : Set ℂ).PairwiseDisjoint fun s => ball s (ε / 2) := by
    intro s hs t ht hst
    refine Set.disjoint_left.2 fun y hys hyt => ?_
    have h1 := hsep s hs t ht hst
    rw [Metric.mem_ball, dist_eq_norm] at hys hyt
    have : ‖s - t‖ < ε := by
      calc ‖s - t‖ = ‖(y - t) - (y - s)‖ := by congr 1; ring
        _ ≤ ‖y - t‖ + ‖y - s‖ := norm_sub_le _ _
        _ < ε / 2 + ε / 2 := by linarith
        _ = ε := by ring
    linarith
  have hsub : (⋃ s ∈ S, ball s (ε / 2)) ⊆ ball c (D + ε / 2) := by
    intro y hy
    simp only [mem_iUnion] at hy
    obtain ⟨s, hs, hys⟩ := hy
    rw [Metric.mem_ball, dist_eq_norm] at hys ⊢
    calc ‖y - c‖ = ‖(y - s) + (s - c)‖ := by congr 1; ring
      _ ≤ ‖y - s‖ + ‖s - c‖ := norm_add_le _ _
      _ < ε / 2 + D := by linarith [hS s hs]
      _ = D + ε / 2 := by ring
  have hmeas := measure_biUnion_finset (μ := volume) hdisj (fun s _ => measurableSet_ball)
  have hle := measure_mono (μ := volume) hsub
  rw [hmeas] at hle
  simp only [Complex.volume_ball, Finset.sum_const, nsmul_eq_mul] at hle
  have hpi : (NNReal.pi : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 NNReal.pi_pos.ne'
  have hpi' : (NNReal.pi : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  rw [← mul_assoc, ENNReal.mul_le_mul_iff_left hpi hpi'] at hle
  obtain rfl | ⟨s, hs⟩ := S.eq_empty_or_nonempty
  · simp only [Finset.card_empty, Nat.cast_zero, zero_mul]; positivity
  have hD : 0 ≤ D + ε / 2 := by linarith [hS s hs, norm_nonneg (s - c)]
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow hD,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  exact hle

/-! ### Chains in a connected set -/

/-- An `ε`-chain of length `n` in `E` from `z` to `w`. -/
def IsChain (E : Set ℂ) (ε : ℝ) (n : ℕ) (z w : ℂ) : Prop :=
  ∃ x : ℕ → ℂ, x 0 = z ∧ x n = w ∧ (∀ i ≤ n, x i ∈ E) ∧ ∀ i < n, ‖x (i + 1) - x i‖ < ε

variable {E : Set ℂ} {ε : ℝ}

theorem IsChain.trans {n m : ℕ} {z y w : ℂ} (h1 : IsChain E ε n z y) (h2 : IsChain E ε m y w) :
    IsChain E ε (n + m) z w := by
  obtain ⟨x, hx0, hxn, hxE, hxs⟩ := h1
  obtain ⟨x', hx'0, hx'n, hx'E, hx's⟩ := h2
  refine ⟨fun i => if i ≤ n then x i else x' (i - n), by simp [hx0], ?_, fun i hi => ?_,
    fun i hi => ?_⟩
  · by_cases hm : m = 0
    · subst hm; simp [hxn, ← hx'0, hx'n]
    · simp [show ¬ (n + m ≤ n) by omega, hx'n]
  · by_cases hin : i ≤ n
    · simp [hin, hxE i hin]
    · simp only [hin, ite_false]; exact hx'E _ (by omega)
  · by_cases hin : i + 1 ≤ n
    · simp [hin, show i ≤ n by omega, hxs i (by omega)]
    · by_cases hin' : i = n
      · subst hin'
        have := hx's 0 (by omega)
        simp only [le_refl, ite_true, show ¬ (i + 1 ≤ i) by omega, ite_false,
          show i + 1 - i = 1 by omega, hxn, ← hx'0]
        simpa using this
      · simp only [hin, show ¬ (i ≤ n) by omega, ite_false]
        have := hx's (i - n) (by omega)
        rwa [show i - n + 1 = i + 1 - n by omega] at this

theorem isChain_one {z w : ℂ} (hz : z ∈ E) (hw : w ∈ E) (h : ‖w - z‖ < ε) :
    IsChain E ε 1 z w :=
  ⟨fun i => if i = 0 then z else w, by simp, by simp, fun i hi => by
    by_cases h0 : i = 0 <;> simp [h0, hz, hw], fun i hi => by
    obtain rfl : i = 0 := by omega
    simpa using h⟩

/-- **Chains exist in a preconnected set.** -/
theorem exists_isChain (hE : IsPreconnected E) (hε : 0 < ε) {z w : ℂ} (hz : z ∈ E)
    (hw : w ∈ E) : ∃ n, IsChain E ε n z w := by
  refine hE.induction₂' (fun a b => ∃ n, IsChain E ε n a b) (fun x hx => ?_)
    (fun a b c _ _ _ ⟨n, hn⟩ ⟨m, hm⟩ => ⟨n + m, hn.trans hm⟩) hz hw
  have hball : ball x ε ∈ 𝓝[E] x := mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hε)
  filter_upwards [hball, self_mem_nhdsWithin] with y hy hyE
  rw [Metric.mem_ball, dist_eq_norm] at hy
  exact ⟨⟨1, isChain_one hx hyE hy⟩, ⟨1, isChain_one hyE hx (by rwa [norm_sub_rev])⟩⟩

/-- **Shortcut**: two points of a chain with indices `i + 2 ≤ j` at distance `< ε` give a
shorter chain. -/
theorem IsChain.shortcut {n : ℕ} {z w : ℂ} {x : ℕ → ℂ} (hx0 : x 0 = z) (hxn : x n = w)
    (hxE : ∀ i ≤ n, x i ∈ E) (hxs : ∀ i < n, ‖x (i + 1) - x i‖ < ε) {i j : ℕ} (hij : i + 2 ≤ j)
    (hjn : j ≤ n) (h : ‖x j - x i‖ < ε) : IsChain E ε (n - (j - i - 1)) z w := by
  set δ := j - i - 1 with hδ
  refine ⟨fun k => if k ≤ i then x k else x (k + δ), by simp [hx0], ?_, fun k hk => ?_,
    fun k hk => ?_⟩
  · simp only [show ¬ (n - δ ≤ i) by omega, ite_false, show n - δ + δ = n by omega, hxn]
  · by_cases hki : k ≤ i
    · simp [hki, hxE k (by omega)]
    · simp only [hki, ite_false]; exact hxE _ (by omega)
  · by_cases hki : k + 1 ≤ i
    · simp [hki, show k ≤ i by omega, hxs k (by omega)]
    · by_cases hk' : k = i
      · subst hk'
        simp only [le_refl, ite_true, hki, ite_false, show k + 1 + δ = j by omega]
        exact h
      · simp only [hki, show ¬ (k ≤ i) by omega, ite_false, show k + 1 + δ = k + δ + 1 by omega]
        exact hxs _ (by omega)

/-- **Hyperbolic length of a chain**: if every step of a chain of length `n` has hyperbolic length
at most `C`, the endpoints are at distance at most `n C`. -/
theorem dist_le_of_chain {Ω : Set ℂ} (φ : DiscChart Ω) (hEΩ : E ⊆ Ω) {C : ℝ}
    (hstep : ∀ a ∈ E, ∀ b ∈ E, ‖b - a‖ < ε → φ.dist a b ≤ C) {n : ℕ} {z w : ℂ}
    (h : IsChain E ε n z w) : φ.dist z w ≤ n * C := by
  obtain ⟨x, hx0, hxn, hxE, hxs⟩ := h
  have key : ∀ k ≤ n, φ.dist z (x k) ≤ k * C := by
    intro k
    induction k with
    | zero => intro _; simp [← hx0]
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hstep _ (hxE k (by omega)) _ (hxE (k + 1) hk) (hxs k (by omega))
      calc φ.dist z (x (k + 1)) ≤ φ.dist z (x k) + φ.dist (x k) (x (k + 1)) :=
            φ.dist_triangle (hEΩ (hx0 ▸ hxE 0 (by omega))) (hEΩ (hxE k (by omega)))
              (hEΩ (hxE (k + 1) hk))
        _ ≤ k * C + C := add_le_add h1 h2
        _ = ((k + 1 : ℕ) : ℝ) * C := by push_cast; ring
  simpa [hxn] using key n le_rfl

/-- **Length of a shortest chain**: in a set of diameter `≤ D`, a shortest `ε`-chain has length
`n` with `(n / 2 + 1) (ε/2)² ≤ (D + ε/2)²`. -/
theorem shortest_chain_bound (hε : 0 < ε) {D : ℝ} (hD : ∀ a ∈ E, ∀ b ∈ E, ‖a - b‖ ≤ D)
    {z w : ℂ} (hex : ∃ n, IsChain E ε n z w) :
    ∃ n, IsChain E ε n z w ∧ ((n / 2 + 1 : ℕ) : ℝ) * (ε / 2) ^ 2 ≤ (D + ε / 2) ^ 2 := by
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  set n := Nat.find hex with hn
  obtain ⟨x, hx0, hxn, hxE, hxs⟩ := Nat.find_spec hex
  -- the points of a shortest chain with indices two apart are `ε`-separated
  have hsep : ∀ i j, i + 2 ≤ j → j ≤ n → ε ≤ ‖x j - x i‖ := by
    intro i j hij hjn
    by_contra hlt
    push Not at hlt
    have hc := IsChain.shortcut hx0 hxn hxE hxs hij hjn hlt
    have := Nat.find_min' hex hc
    omega
  set S := (Finset.range (n / 2 + 1)).image fun k => x (2 * k) with hS
  have hinj : Set.InjOn (fun k => x (2 * k)) (Finset.range (n / 2 + 1) : Set ℕ) := by
    intro k hk l hl hkl
    simp only [Finset.coe_range, mem_Iio] at hk hl
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hsep (2 * k) (2 * l) (by omega) (by omega)
      simp only at hkl
      rw [hkl, sub_self, norm_zero] at this
      linarith
    · have := hsep (2 * l) (2 * k) (by omega) (by omega)
      simp only at hkl
      rw [hkl, sub_self, norm_zero] at this
      linarith
  have hcard : S.card = n / 2 + 1 := by
    rw [hS, Finset.card_image_of_injOn hinj, Finset.card_range]
  have hz : z ∈ E := hx0 ▸ hxE 0 (by omega)
  have h := card_mul_sq_le_of_separated (S := S) (c := z) (D := D) hε
    (fun s hs => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hs
      simp only [Finset.mem_range] at hk
      exact hD _ (hxE _ (by omega)) _ hz)
    (fun s hs t ht hst => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 ht
      simp only [Finset.mem_range] at hk hl
      have hkl : k ≠ l := fun h => hst (by rw [h])
      rcases lt_or_gt_of_ne hkl with h | h
      · rw [norm_sub_rev]; exact hsep _ _ (by omega) (by omega)
      · exact hsep _ _ (by omega) (by omega))
  rwa [hcard] at h

/-! ### The gap theorem -/

/-- A step of Euclidean length `< r/2` inside `E`, with `B(a, r) ⊆ Ω`, has hyperbolic length
`≤ log 3` in `Ω`. -/
theorem dist_le_log_three {Ω : Set ℂ} (φ : DiscChart Ω) {r : ℝ} (hr : 0 < r) {a b : ℂ}
    (hball : ball a r ⊆ Ω) (hab : ‖b - a‖ < r / 2) : φ.dist a b ≤ Real.log 3 := by
  have ha : a ∈ ball a r := mem_ball_self hr
  have hb : b ∈ ball a r := by rw [Metric.mem_ball, dist_eq_norm]; linarith
  have h1 := (DiscChart.ball a hr).dist_mono φ hball ha hb
  rw [DiscChart.ball_dist_center a hr hb] at h1
  refine h1.trans (Real.log_le_log ?_ ?_)
  · have : ‖b - a‖ / r < 1 := by rw [div_lt_one hr]; linarith
    have : 0 ≤ ‖b - a‖ / r := by positivity
    exact div_pos (by linarith) (by linarith)
  · have ht : ‖b - a‖ / r < 1 / 2 := by rw [div_lt_iff₀ hr]; linarith
    have ht0 : 0 ≤ ‖b - a‖ / r := by positivity
    rw [div_le_iff₀ (by linarith)]
    linarith

/-- The gap hypothesis in terms of the distance to the complement. -/
theorem ball_subset_of_infDist {Ω : Set ℂ} {x : ℂ} {r : ℝ}
    (h : r ≤ Metric.infDist x Ωᶜ) : ball x r ⊆ Ω := by
  intro y hy
  by_contra hyΩ
  have := Metric.infDist_le_dist_of_mem (x := x) (show y ∈ Ωᶜ from hyΩ)
  rw [Metric.mem_ball, dist_comm] at hy
  linarith

/-- **A definite gap gives a definite hyperbolic diameter.** If `E ⊆ Ω` is bounded and
preconnected and `B(x, κ diam E) ⊆ Ω` for all `x ∈ E` (`κ > 0`), then the hyperbolic diameter of
`E` in `Ω` is at most `2 (4/κ + 1)² log 3`. -/
theorem dist_le_of_gap {Ω : Set ℂ} (φ : DiscChart Ω) (hE : IsPreconnected E)
    (hEb : Bornology.IsBounded E) {κ : ℝ} (hκ : 0 < κ)
    (hgap : ∀ x ∈ E, ball x (κ * Metric.diam E) ⊆ Ω) {z w : ℂ} (hz : z ∈ E) (hw : w ∈ E) :
    φ.dist z w ≤ 2 * (4 / κ + 1) ^ 2 * Real.log 3 := by
  set D := Metric.diam E with hDdef
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hD0 : 0 ≤ D := Metric.diam_nonneg
  have hdiam : ∀ a ∈ E, ∀ b ∈ E, ‖a - b‖ ≤ D := fun a ha b hb => by
    rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hEb ha hb
  rcases hD0.lt_or_eq with hDpos | hD0'
  swap
  · have : z = w := by
      have := hdiam z hz w hw
      rw [← hD0'] at this
      exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
    subst this
    rw [DiscChart.dist_self]
    positivity
  set r := κ * D with hr
  have hrpos : 0 < r := mul_pos hκ hDpos
  set ε := r / 2 with hε
  have hεpos : 0 < ε := by positivity
  have hEΩ : E ⊆ Ω := fun x hx => hgap x hx (mem_ball_self hrpos)
  obtain ⟨n, hchain, hbound⟩ := shortest_chain_bound hεpos hdiam (exists_isChain hE hεpos hz hw)
  have hd := dist_le_of_chain φ hEΩ (C := Real.log 3)
    (fun a ha b _ hab => dist_le_log_three φ hrpos (hgap a ha) hab) hchain
  -- `n + 1 ≤ 2 (n/2 + 1) ≤ 2 ((D + ε/2)/(ε/2))² = 2 (4/κ + 1)²`
  have hq : (D + ε / 2) ^ 2 / (ε / 2) ^ 2 = (4 / κ + 1) ^ 2 := by
    rw [← div_pow]
    congr 1
    rw [hε, hr]
    field_simp
    ring
  have hm : ((n / 2 + 1 : ℕ) : ℝ) ≤ (4 / κ + 1) ^ 2 := by
    rw [← hq, le_div_iff₀ (by positivity)]
    exact hbound
  have hn : (n : ℝ) ≤ 2 * ((n / 2 + 1 : ℕ) : ℝ) := by
    have : n ≤ 2 * (n / 2 + 1) := by omega
    exact_mod_cast this
  calc φ.dist z w ≤ n * Real.log 3 := hd
    _ ≤ 2 * (4 / κ + 1) ^ 2 * Real.log 3 := by
      apply mul_le_mul_of_nonneg_right _ hlog3
      linarith

end

end MLC.Foundations.Hyp
