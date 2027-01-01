import MlcUnconditional.Windows
import Mlc.Research.CardioidRetraction

/-!
# Satellite copies of large period are small, without the size estimates

* **`diam_satellite_le`**: a prime satellite copy of period `q` has diameter at most `9 / q`. The proof is the inequality of Yoccoz of this repository. The retraction of `M` onto the main
  cardioid is constant on the copy: off the root the fixed point `α` repels, so the values are roots of unity, they are countably many, and the copy is connected. So the root of unity of
  the rays at `α` is primitive of order `q` on the whole copy, and the multiplier of `α` is within `4 log 2 / q` of it.
* `exists_fast`: after any word `v`, the satellite copies of large enough period are as small as wanted (the tuning map of `v` is uniformly continuous).
* **`shrinks_of_fast`**: a nest shrinks if infinitely many of its levels are satellite of a period that is large with respect to the levels before. The other levels are arbitrary, primitive or
  satellite. With `exists_slow_growth` this is the second class of nests with unbounded periods for which the shrinking does not need Jaswal's estimates.

How large is not explicit for `v ≠ []`.
-/

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Necklace

open Quadratic Dictionary MLC.Research.WG1

/-- **The inequality of Yoccoz for a root of unity of order `q`**: the multiplier is within `4 n log 2 / q` of it. -/
lemma norm_sub_le_of_primitive {c z x : ℂ} {n q : ℕ} (hc : c ∈ MandelbrotSet) (hz : (fc c)^[n] z = z) (hrep : 1 < ‖deriv ((fc c)^[n]) z‖) (hx : CycleRoot c z n x)
    (hq : IsPrimitiveRoot x q) (hq0 : 0 < q) (hn : 2 * n * Real.log 2 ≤ q) : ‖x - deriv ((fc c)^[n]) z‖ ≤ 4 * n * Real.log 2 / q := by
  obtain ⟨θ, m, w, hm, hper, hmin, hl, hw, rfl⟩ := hx
  obtain ⟨h1, h2⟩ := rayTurn_spec hc hz hrep hm hper hmin hl hw
  set l := deriv ((fc c)^[n]) z
  have hq0' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hqm : (q : ℝ) ≤ m := by exact_mod_cast Nat.le_of_dvd (by omega) (hq.dvd_of_pow_eq_one _ h1)
  have h4 : ‖l * exp (-(w / m))‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h1 (by omega)
  have hl0 : 0 < ‖l‖ := by linarith
  -- the real part of `w / m` is `log |λ|`
  have h5 : Real.log ‖l‖ = (w / m).re := by
    rw [norm_mul, Complex.norm_exp, neg_re, Real.exp_neg, mul_inv_eq_one₀ (Real.exp_pos _).ne'] at h4
    rw [h4, Real.log_exp]
  have h6 : (w / m).re * m = w.re := by rw [Complex.div_natCast_re, div_mul_cancel₀ _ hm0.ne']
  have hL : 0 ≤ 2 * n * Real.log 2 := mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  have h7 : ‖w‖ ≤ 2 * n * Real.log 2 := by
    have h8 : ‖w‖ ^ 2 ≤ 2 * n * Real.log 2 * w.re := by rw [← h6, ← h5]; linarith
    have h9 := (Complex.re_le_norm w)
    rcases (norm_nonneg w).eq_or_lt with h | h
    · rw [← h]; exact hL
    · nlinarith
  have h8 : ‖w / m‖ ≤ 2 * n * Real.log 2 / q := by
    rw [norm_div, Complex.norm_natCast]; gcongr
  have h9 : l * exp (-(w / m)) - l = -(l * exp (-(w / m)) * (exp (w / m) - 1)) := by
    rw [mul_sub, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]; ring
  rw [h9, norm_neg, norm_mul, h4, one_mul]
  refine (Complex.norm_exp_sub_one_le (h8.trans ((div_le_one hq0').2 hn))).trans ?_
  calc 2 * ‖w / m‖ ≤ 2 * (2 * n * Real.log 2 / q) := by gcongr
    _ = _ := by ring

/-- The rotation numbers of the satellite types. -/
lemma satellite_root {i : T.P} (hi : T.satellite i) : ∃ l : ℂ, IsPrimitiveRoot l (T.period i) ∧ T.root [i] = paramOfMultiplier l :=
  ⟨_, Free.Tn.Sys.rot (Free.Tn.sys Free.Tn.dht) i hi⟩

/-- Off its root a prime copy has parameters whose fixed point `α` repels. -/
lemma one_lt_mult {i : T.P} {x : M} (hx : (x : ℂ) ≠ 1 / 4) : 1 < ‖Quadratic.mult (T.τ i x : M)‖ := by
  have S := Free.Tn.sys Free.Tn.dht
  have h := Fbr.ren_repels (Free.Tn.renorm_off (S.po i) (S.mem i x) (Tn.Sys.ne_root hx)) one_pos (T.two_le_period i) (fc_alpha _)
  rwa [show deriv (f (T.τ i x : M))^[1] (Quadratic.mult (T.τ i x : M) / 2) = Quadratic.mult (T.τ i x : M) from deriv_iterate_one_alpha _] at h

/-- The parameter as a point of the Mandelbrot set of this repository. -/
def toQ (c : M) : MandelbrotSet := ⟨c, M_eq ▸ c.2⟩

/-- **The retraction onto the main cardioid is constant on a prime satellite copy.** -/
theorem cardioidMap_eq {i : T.P} {l : ℂ} (hl : IsPrimitiveRoot l (T.period i)) (hr : T.root [i] = paramOfMultiplier l) (x : M) : cardioidMap (toQ (T.τ i x)) = l := by
  have h2 := T.two_le_period i
  have hn : ‖l‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hl.pow_eq_one (by omega)
  let g : M → ℂ := fun x => cardioidMap (toQ (T.τ i x))
  have hg : Continuous g := continuous_cardioidMap.comp ((continuous_subtype_val.comp (T.cont i)).subtype_mk _)
  have h0 : g ⟨1 / 4, quarter_mem_M⟩ = l := by
    have e : ((T.τ i ⟨1 / 4, quarter_mem_M⟩ : M) : ℂ) = paramOfMultiplier l := hr
    have e2 : Quadratic.mult (toQ (T.τ i ⟨1 / 4, quarter_mem_M⟩)) = l := by
      show Quadratic.mult ((T.τ i ⟨1 / 4, quarter_mem_M⟩ : M) : ℂ) = l
      rw [e, mult_paramOfMultiplier hn.le]
    show cardioidMap _ = l
    rw [cardioidMap_of_le (by rw [e2, hn]), e2]
  have hcount : (range g).Countable := by
    have h3 : range g ⊆ {l} ∪ ⋃ Q : ℕ, {z : ℂ | z ^ (Q + 1) = 1} := by
      rintro _ ⟨x, rfl⟩
      by_cases hx : (x : ℂ) = 1 / 4
      · left; rw [show x = ⟨1 / 4, quarter_mem_M⟩ from Subtype.ext hx]; exact h0
      · right
        obtain ⟨Q, hQ, e⟩ := cardioidMap_pow (c := toQ (T.τ i x)) (one_lt_mult hx)
        exact mem_iUnion.2 ⟨Q - 1, by rw [mem_ofPred_eq, Nat.sub_add_cancel hQ]; exact e⟩
    refine ((countable_singleton l).union (countable_iUnion fun Q => ?_)).mono h3
    refine ((Polynomial.nthRoots (Q + 1) (1 : ℂ)).toFinset.finite_toSet.subset fun z hz => ?_).countable
    simpa [Polynomial.mem_nthRoots] using hz
  have hconn : IsPreconnected (range g) := by
    have : PreconnectedSpace M := isPreconnected_iff_preconnectedSpace.1 Btt.conn_M.isPreconnected
    exact isPreconnected_range hg
  exact (hcount.isTotallyDisconnected _ subset_rfl hconn ⟨x, rfl⟩ ⟨_, rfl⟩).trans h0

/-- The bound for a prime copy on which the retraction is constant, a root of unity of order `q`. -/
lemma diam_le_of_const {i : T.P} {l : ℂ} {q : ℕ} (h2 : 2 ≤ q) (hl : IsPrimitiveRoot l q) (hc : ∀ x, cardioidMap (toQ (T.τ i x)) = l)
    (hrep : ∀ x, ((T.τ i x : M) : ℂ) = paramOfMultiplier l ∨ 1 < ‖Quadratic.mult (T.τ i x : M)‖) : diam (T.copy [i]) ≤ 9 / q := by
  have h2' : (2 : ℝ) ≤ q := by exact_mod_cast h2
  have hq : (0 : ℝ) < q := by linarith
  have hn : ‖l‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hl.pow_eq_one (by omega)
  have hlog := Real.log_two_lt_d9
  have key : ∀ x : M, ‖((T.τ i x : M) : ℂ) - paramOfMultiplier l‖ ≤ 4.5 / q := by
    intro x
    rcases hrep x with hx | h3
    · rw [hx, sub_self, norm_zero]; positivity
    · set c : ℂ := ((T.τ i x : M) : ℂ) with hcx
      have h4 : 1 < ‖deriv ((fc c)^[1]) (Quadratic.mult c / 2)‖ := by rwa [deriv_iterate_one_alpha]
      have h5 : CycleRoot c (Quadratic.mult c / 2) 1 l := by
        have h := cycleRoot_cycleMap (ζ := fun c => Quadratic.mult c / 2) (c := toQ (T.τ i x)) (n := 1) h4 (alpha_fixed c).1 (alpha_fixed c).2
        rwa [show cycleMap (fun c => Quadratic.mult c / 2) 1 (toQ (T.τ i x)) = l from hc x] at h
      have h6 := norm_sub_le_of_primitive (c := c) (toQ (T.τ i x)).2 (alpha_fixed c).1 h4 h5 hl (by omega) (by push_cast; linarith)
      rw [deriv_iterate_one_alpha, norm_sub_rev] at h6
      have h7 : ‖Quadratic.mult c - l‖ ≤ 2.8 / q := h6.trans (by gcongr; push_cast; linarith)
      have h8 : (2.8 : ℝ) / q ≤ 1.4 := by rw [div_le_iff₀ hq]; linarith
      have h9 : c - paramOfMultiplier l = (Quadratic.mult c - l) * (2 - 2 * l - (Quadratic.mult c - l)) / 4 := by
        conv_lhs => rw [← paramOfMultiplier_mult c]
        simp only [paramOfMultiplier]; ring
      have h10 : ‖2 - 2 * l - (Quadratic.mult c - l)‖ ≤ 5.4 := by
        calc ‖2 - 2 * l - (Quadratic.mult c - l)‖ ≤ ‖(2 : ℂ)‖ + ‖2 * l‖ + ‖Quadratic.mult c - l‖ := (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
          _ ≤ _ := by rw [norm_mul, hn, Complex.norm_two]; linarith
      rw [h9, norm_div, norm_mul, show ‖(4 : ℂ)‖ = 4 by simp]
      calc ‖Quadratic.mult c - l‖ * ‖2 - 2 * l - (Quadratic.mult c - l)‖ / 4 ≤ 2.8 / q * 5.4 / 4 := by gcongr
        _ ≤ _ := by rw [div_mul_eq_mul_div, div_div, div_le_div_iff₀ (by positivity) hq]; nlinarith
  refine diam_le_of_forall_dist_le (by positivity) ?_
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  rw [Subtype.dist_eq, dist_eq_norm]
  calc ‖((T.τ i x : M) : ℂ) - (T.τ i y : M)‖ = ‖(((T.τ i x : M) : ℂ) - paramOfMultiplier l) - (((T.τ i y : M) : ℂ) - paramOfMultiplier l)‖ := by congr 1; ring
    _ ≤ 4.5 / q + 4.5 / q := (norm_sub_le _ _).trans (add_le_add (key x) (key y))
    _ = _ := by ring

/-- **A prime satellite copy of period `q` has diameter at most `9 / q`.** -/
theorem diam_satellite_le {i : T.P} (hi : T.satellite i) : diam (T.copy [i]) ≤ 9 / T.period i := by
  obtain ⟨l, hl, hr⟩ := satellite_root hi
  refine diam_le_of_const (T.two_le_period i) hl (cardioidMap_eq hl hr) fun x => ?_
  by_cases hx : (x : ℂ) = 1 / 4
  · left; rw [show x = ⟨1 / 4, quarter_mem_M⟩ from Subtype.ext hx]; exact hr
  · exact Or.inr (one_lt_mult hx)

/-- After a word, small prime copies give small copies: the tuning map of the word is uniformly continuous. -/
theorem exists_small (v : List T.P) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ i, diam (T.copy [i]) < δ → diam (T.copy (v ++ [i])) < ε := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  have hc : ∀ w : List T.P, Continuous (T.comp w) := by
    intro w
    induction w with
    | nil => exact continuous_id
    | cons i w ih => exact (T.cont i).comp ih
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous (hc v)) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun i hi => lt_of_le_of_lt (diam_le_of_forall_dist_le (half_pos hε).le ?_) (half_lt_self hε)⟩
  rw [TuningData.copy, T.comp_append]
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact (h ((dist_le_diam_of_mem (isCompact_copy [i]).isBounded ⟨x, rfl⟩ ⟨y, rfl⟩).trans_lt hi)).le

/-- **After a word, satellite copies of large period are small.** -/
theorem exists_fast (v : List T.P) {ε : ℝ} (hε : 0 < ε) : ∃ Q : ℕ, ∀ i, T.satellite i → Q ≤ T.period i → diam (T.copy (v ++ [i])) < ε := by
  obtain ⟨δ, hδ, h⟩ := exists_small v hε
  obtain ⟨Q, hQ⟩ := exists_nat_gt (9 / δ)
  refine ⟨Q, fun i hi hQi => h i ((diam_satellite_le hi).trans_lt ?_)⟩
  have hq : (0 : ℝ) < T.period i := by have := T.two_le_period i; exact_mod_cast (by omega : 0 < T.period i)
  rw [div_lt_iff₀ hq]
  have h1 : 9 < δ * Q := by rwa [div_lt_iff₀' hδ] at hQ
  have h2 : (Q : ℝ) ≤ T.period i := by exact_mod_cast hQi
  nlinarith

/-- **Nests with fast satellite levels shrink.** There is a function `Q` of a word and a number such that a nest shrinks if for every `k` it has a satellite level whose period is at least
`Q (the levels before) k`. The other levels are arbitrary. -/
theorem shrinks_of_fast : ∃ Q : List T.P → ℕ → ℕ, ∀ l : ℕ → T.P, (∀ k, ∃ m, T.satellite (l m) ∧ Q (T.pre l m) k ≤ T.period (l m)) →
    Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) := by
  choose Q hQ using fun (v : List T.P) (k : ℕ) => exists_fast v (ε := 1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
  refine ⟨Q, fun l h => shrinks_of_forall fun k => ?_⟩
  obtain ⟨m, h1, h2⟩ := h k
  refine ⟨m + 1, ?_⟩
  rw [T.pre_add]
  exact hQ _ k _ h1 h2

end MLC.Necklace
