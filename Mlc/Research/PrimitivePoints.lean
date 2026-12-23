import Mlc.Research.PrimitiveCycle

/-!
# The two points near a cycle with the multiplier `1`

Let `z₀` have the exact period `n` for `f_{c₀}`, with the multiplier `1` over `n`.

* **`exists_two_fixed`**: for `c ≠ c₀` near `c₀` the map `f_c^n` has exactly two fixed points in a small disc around `z₀`.
* `TwoPts`, `exists_twoPts`: the exact period of these points is `n`, the disc contains one point of their cycles, and their multipliers are near `1` and
  are not `1`.
* `PrimRoot`: the data of a primitive root: the parameter rays `θ`, `θ'` land at `c₀`, and the dynamical rays land at `z₀`.
* **`PrimRoot.exists_local`**: if `θ`, `θ'` land together for `c ∈ M` near `c₀` in the wake, then one of the two points is on the cycle of the landing
  point `w`, and the other one, `y`, is not (`PrimLocal.exists_other`, `PrimLocal.other_unique`).
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c c₀ z₀ w y y' : ℂ} {n : ℕ} {θ θ' R r : ℝ} {m : ℤ}

/-! ## The two points -/

/-- **For `c ≠ c₀` near `c₀` there are exactly two fixed points of `f_c^n` near `z₀`.** -/
theorem exists_two_fixed (hn : 1 ≤ n) (hmin : Function.minimalPeriod (fc c₀) z₀ = n) (hd : deriv ((fc c₀)^[n]) z₀ = 1) :
    ∃ R > 0, (∀ ε > 0, ∀ᶠ c in 𝓝 c₀, ∀ y, ‖y - z₀‖ < R → (fc c)^[n] y = y → ‖y - z₀‖ < ε) ∧
      ∀ᶠ c in 𝓝 c₀, c ≠ c₀ → ∃ y₁ y₂, y₁ ≠ y₂ ∧ ∀ y, (‖y - z₀‖ < R ∧ (fc c)^[n] y = y) ↔ y = y₁ ∨ y = y₂ := by
  classical
  obtain ⟨R, hR, hnear, hcount⟩ := exists_disc_count (q := 1) hn le_rfl hmin (by rw [hd]; exact IsPrimitiveRoot.one)
  simp only [mul_one] at hnear hcount
  refine ⟨R, hR, hnear, ?_⟩
  have hf := (finite_parabolic hn).subset (sdiff_subset (t := {c₀}))
  filter_upwards [hcount, hf.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl] with c ⟨h0, hsum⟩ h2 hne
  set g : ℂ → ℂ := fun x => (fc c)^[n] x - x with hg
  have hga := analyticOnNhd_iterate_sub c n (closedBall z₀ R)
  -- every zero is simple
  have hone : ∀ x ∈ closedBall z₀ R, g x = 0 → MeromorphicOn.divisor g (closedBall z₀ R) x = 1 := fun x hx hx0 => by
    have h1 : analyticOrderAt g x = ((1 : ℕ) : ℕ∞) := by
      refine (hga x hx).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hx0 ?_
      have h2' : HasDerivAt g _ x := (differentiable_iterate_fc c n x).hasDerivAt.sub (hasDerivAt_id' x)
      rw [h2'.deriv]; exact sub_ne_zero.2 fun h => h2 ⟨⟨x, sub_eq_zero.1 hx0, h⟩, hne⟩
    rw [MeromorphicOn.divisor_apply hga.meromorphicOn hx, (hga x hx).meromorphicOrderAt_eq, h1]; rfl
  have hsupp : ∀ x, MeromorphicOn.divisor g (closedBall z₀ R) x ≠ 0 ↔ x ∈ closedBall z₀ R ∧ g x = 0 := fun x => by
    refine ⟨fun h => ?_, fun h => by rw [hone x h.1 h.2]; exact one_ne_zero⟩
    have hx : x ∈ closedBall z₀ R := by
      by_contra hx; exact h ((MeromorphicOn.divisor g (closedBall z₀ R)).apply_eq_zero_of_notMem hx)
    refine ⟨hx, by_contra fun h3 => h ?_⟩
    rw [MeromorphicOn.divisor_apply hga.meromorphicOn hx, (hga x hx).meromorphicOrderAt_eq, (hga x hx).analyticOrderAt_eq_zero.2 h3]; rfl
  have hfin := (MeromorphicOn.divisor g (closedBall z₀ R)).finiteSupport (isCompact_closedBall z₀ R)
  rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ (by rw [Finite.coe_toFinset]),
    Finset.sum_congr rfl fun x hx => by
      have := (hsupp x).1 (by simpa using hx)
      exact hone x this.1 this.2] at hsum
  have hcard : hfin.toFinset.card = 2 := by exact_mod_cast (by simpa using hsum : (hfin.toFinset.card : ℤ) = 2)
  obtain ⟨y₁, y₂, h12, e⟩ := Finset.card_eq_two.1 hcard
  refine ⟨y₁, y₂, h12, fun y => ?_⟩
  have h3 : y ∈ hfin.toFinset ↔ y = y₁ ∨ y = y₂ := by rw [e]; simp
  rw [← h3, Finite.mem_toFinset, Function.mem_support, hsupp, mem_closedBall, dist_eq_norm]
  exact ⟨fun h => ⟨h.1.le, sub_eq_zero.2 h.2⟩, fun h => ⟨lt_of_le_of_ne h.1 fun e => h0 y (by rw [mem_sphere, dist_eq_norm, e]) h.2, sub_eq_zero.1 h.2⟩⟩

/-- The two fixed points of `f_c^n` in the disc of radius `R` around `z₀`, for `|c - c₀| < r`. -/
structure TwoPts (c₀ z₀ : ℂ) (n : ℕ) (R r : ℝ) : Prop where
  r_pos : 0 < r
  two : ∀ c ∈ ball c₀ r, c ≠ c₀ → ∃ y₁ y₂, y₁ ≠ y₂ ∧ ∀ y, (‖y - z₀‖ < R ∧ (fc c)^[n] y = y) ↔ y = y₁ ∨ y = y₂
  alone : ∀ c ∈ ball c₀ r, ∀ y, ‖y - z₀‖ < R → (fc c)^[n] y = y → ∀ i ∈ Finset.Ico 1 n, ¬ ‖(fc c)^[i] y - z₀‖ < R
  mult : ∀ c ∈ ball c₀ r, ∀ y, ‖y - z₀‖ < R → (fc c)^[n] y = y → ‖deriv ((fc c)^[n]) y - 1‖ < 1
  mult_ne : ∀ c ∈ ball c₀ r, c ≠ c₀ → ∀ y, (fc c)^[n] y = y → deriv ((fc c)^[n]) y ≠ 1
  tendsto : ∀ η > 0, ∀ᶠ c in 𝓝 c₀, ∀ y, ‖y - z₀‖ < R → (fc c)^[n] y = y → ‖deriv ((fc c)^[n]) y - 1‖ < η

lemma TwoPts.mono (T : TwoPts c₀ z₀ n R r) {r' : ℝ} (h0 : 0 < r') (h : r' ≤ r) : TwoPts c₀ z₀ n R r' :=
  have hs := ball_subset_ball (x := c₀) h
  ⟨h0, fun c hc => T.two c (hs hc), fun c hc => T.alone c (hs hc), fun c hc => T.mult c (hs hc), fun c hc => T.mult_ne c (hs hc), T.tendsto⟩

/-- A property of `(c, y)` near `(c₀, z₀)` holds for the fixed points in the disc. -/
lemma eventually_of_near (hnear : ∀ ε > 0, ∀ᶠ c in 𝓝 c₀, ∀ y, ‖y - z₀‖ < R → (fc c)^[n] y = y → ‖y - z₀‖ < ε) {P : ℂ × ℂ → Prop}
    (hP : ∀ᶠ p in 𝓝 (c₀, z₀), P p) : ∀ᶠ c in 𝓝 c₀, ∀ y, ‖y - z₀‖ < R → (fc c)^[n] y = y → P (c, y) := by
  rw [nhds_prod_eq] at hP
  obtain ⟨p₁, hp₁, p₂, hp₂, hp⟩ := Filter.eventually_prod_iff.1 hP
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 hp₂
  filter_upwards [hp₁, hnear ε hε] with c h1 h2 y hy hfix using hp h1 (H (by rw [dist_eq_norm]; exact h2 y hy hfix))

theorem exists_twoPts (hn : 1 ≤ n) (hmin : Function.minimalPeriod (fc c₀) z₀ = n) (hd : deriv ((fc c₀)^[n]) z₀ = 1) :
    ∃ R > 0, ∃ r, TwoPts c₀ z₀ n R r ∧ ∀ ε > 0, ∀ᶠ c in 𝓝 c₀, ∀ y, ‖y - z₀‖ < R → (fc c)^[n] y = y → ‖y - z₀‖ < ε := by
  obtain ⟨R, hR, hnear, htwo⟩ := exists_two_fixed hn hmin hd
  have hmul : ∀ η > 0, ∀ᶠ c in 𝓝 c₀, ∀ y, ‖y - z₀‖ < R → (fc c)^[n] y = y → ‖deriv ((fc c)^[n]) y - 1‖ < η := fun η hη =>
    eventually_of_near hnear (P := fun p => ‖deriv ((fc p.1)^[n]) p.2 - 1‖ < η) (by
      have e : (fun p : ℂ × ℂ => ‖deriv ((fc p.1)^[n]) p.2 - 1‖) = fun p => ‖iterDeriv n p - 1‖ :=
        funext fun p => by rw [MLC.Foundations.Form.deriv_iterate_fc]; rfl
      have h1 : ContinuousAt (fun p : ℂ × ℂ => ‖deriv ((fc p.1)^[n]) p.2 - 1‖) (c₀, z₀) := by
        rw [e]; exact ((continuous_iterDeriv n).sub continuous_const).norm.continuousAt
      exact h1.eventually_lt continuousAt_const (by simpa [hd] using hη))
  have halone : ∀ᶠ c in 𝓝 c₀, ∀ i ∈ Finset.Ico 1 n, ∀ y, ‖y - z₀‖ < R → (fc c)^[n] y = y → ¬ ‖(fc c)^[i] y - z₀‖ < R :=
    (Filter.eventually_all_finset _).2 fun i hi => by
      have hi := Finset.mem_Ico.1 hi
      have h0 : 0 < ‖(fc c₀)^[i] z₀ - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => by
        have := Function.IsPeriodicPt.minimalPeriod_le (by omega) (show Function.IsPeriodicPt (fc c₀) i z₀ from e)
        omega)
      filter_upwards [eventually_of_near hnear (P := fun p => ‖(fc c₀)^[i] z₀ - z₀‖ / 2 < ‖(fc p.1)^[i] p.2 - z₀‖)
        (continuousAt_const.eventually_lt ((continuous_iterate_joint i).sub continuous_const).norm.continuousAt (half_lt_self h0)),
        hnear _ (half_pos h0)] with c h1 h2 y hy hfix h3
      exact lt_asymm (h1 y hy hfix) (h2 _ h3 (iterate_cycle hfix i))
  have hf := (finite_parabolic hn).subset (sdiff_subset (t := {c₀}))
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff_ball.1 (htwo.and (halone.and ((hmul 1 one_pos).and
    (hf.isClosed.isOpen_compl.eventually_mem fun h => h.2 rfl))))
  exact ⟨R, hR, r, ⟨hr, fun c hc => (H c hc).1, fun c hc y hy hfix i hi => (H c hc).2.1 i hi y hy hfix, fun c hc => (H c hc).2.2.1,
    fun c hc hne y hfix e => (H c hc).2.2.2 ⟨⟨y, hfix, e⟩, hne⟩, hmul⟩, hnear⟩

namespace TwoPts

variable (T : TwoPts c₀ z₀ n R r)
include T

lemma period (hn : 1 ≤ n) (hc : c ∈ ball c₀ r) (hy : ‖y - z₀‖ < R) (hfix : (fc c)^[n] y = y) : Function.minimalPeriod (fc c) y = n := by
  have hp : Function.IsPeriodicPt (fc c) n y := hfix
  by_contra h
  refine T.alone c hc y hy hfix _ (Finset.mem_Ico.2 ⟨hp.minimalPeriod_pos (by omega), lt_of_le_of_ne (hp.minimalPeriod_le (by omega)) h⟩) ?_
  rwa [Function.iterate_minimalPeriod]

/-- The disc contains one point of the cycle. -/
lemma eq_of_iterate (hn : 1 ≤ n) (hc : c ∈ ball c₀ r) (hy : ‖y - z₀‖ < R) (hfix : (fc c)^[n] y = y) {i : ℕ} (hi : ‖(fc c)^[i] y - z₀‖ < R) :
    (fc c)^[i] y = y := by
  have e : (fc c)^[i % n] y = (fc c)^[i] y := Function.IsPeriodicPt.iterate_mod_apply (show Function.IsPeriodicPt (fc c) n y from hfix) i
  rcases Nat.eq_zero_or_pos (i % n) with h | h
  · rw [← e, h]; rfl
  · rw [← e] at hi
    exact absurd hi (T.alone c hc y hy hfix _ (Finset.mem_Ico.2 ⟨h, Nat.mod_lt _ (by omega)⟩))

end TwoPts

/-! ## The data of a primitive root -/

/-- **The root `c₀` of a primitive component of period `n`**: the parameter rays `θ`, `θ'` land at `c₀`, and the dynamical rays land at the point `z₀` of
the exact period `n` and the multiplier `1`. -/
structure PrimRoot (c₀ z₀ : ℂ) (n : ℕ) (θ θ' : ℝ) (m : ℤ) : Prop where
  hn : 1 ≤ n
  hmin : Function.minimalPeriod (fc c₀) z₀ = n
  mult : deriv ((fc c₀)^[n]) z₀ = 1
  lt : θ < θ'
  len : θ' < θ + 1
  per : (2 : ℝ) ^ n * θ = θ + m
  per' : (2 : ℝ) ^ n * θ' = θ' + (m + 1 : ℤ)
  exact : ∀ i : ℕ, (∃ j : ℤ, (2 : ℝ) ^ i * θ = θ + j) → n ∣ i
  land : Lands c₀ θ z₀
  land' : Lands c₀ θ' z₀
  para : Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 c₀)
  para' : Tendsto (paraRay θ') (𝓝[>] 1) (𝓝 c₀)

namespace PrimRoot

variable (D : PrimRoot c₀ z₀ n θ θ' m)
include D

lemma mem : c₀ ∈ MandelbrotSet := mem_mandelbrot_of_tendsto D.para

lemma fix : (fc c₀)^[n] z₀ = z₀ := by rw [← D.hmin]; exact Function.iterate_minimalPeriod

lemma isOpen_wake : IsOpen (wake θ θ' c₀) := MLC.Quadratic.isOpen_wake D.para D.para'

omit D in
lemma not_mem_wake : c₀ ∉ wake θ θ' c₀ := fun h => wake_subset_compl h (Or.inl rfl)

lemma ne_add_int (l : ℤ) : θ' ≠ θ + l := fun e => by
  have h1 := D.lt; have h2 := D.len
  rw [e] at h1 h2
  have h3 : (0 : ℝ) < l := by linarith
  have h4 : (l : ℝ) < 1 := by linarith
  have h3 : 0 < l := by exact_mod_cast h3
  have h4 : l < 1 := by exact_mod_cast h4
  omega

end PrimRoot

/-- The rays `θ`, `θ'` of `f_c`, for `c ∈ M` in the wake, land together at the repelling point `w`. -/
structure WakePt (c₀ : ℂ) (n : ℕ) (θ θ' : ℝ) (c w : ℂ) : Prop where
  mem : c ∈ MandelbrotSet
  wake : c ∈ wake θ θ' c₀
  land : Lands c θ w
  land' : Lands c θ' w
  rep : 1 < ‖deriv ((fc c)^[n]) w‖
  fix : (fc c)^[n] w = w

/-- `y` is the fixed point of `f_c^n` near `z₀` that is not on the cycle of the landing point of the ray `θ`. -/
def OtherFix (c₀ z₀ : ℂ) (n : ℕ) (θ θ' R : ℝ) (c y : ℂ) : Prop :=
  c ∈ wake θ θ' c₀ ∧ ‖y - z₀‖ < R ∧ (fc c)^[n] y = y ∧ ∀ w, Lands c θ w → ∀ i : ℕ, (fc c)^[i] w ≠ y

/-- The dynamics of `f_c^n` near `z₀`, for `|c - c₀| < r`. -/
structure PrimLocal (c₀ z₀ : ℂ) (n : ℕ) (θ θ' R r : ℝ) : Prop extends TwoPts c₀ z₀ n R r where
  point : ∀ c ∈ ball c₀ r, c ∈ MandelbrotSet → c ∈ wake θ θ' c₀ → ∃ w, WakePt c₀ n θ θ' c w
  place : ∀ c ∈ ball c₀ r, ∀ w, WakePt c₀ n θ θ' c w → ∃ i : ℕ, ‖(fc c)^[i] w - z₀‖ < R
  root : ∀ c ∈ ball c₀ r, ∀ w, WakePt c₀ n θ θ' c w → ∀ y, OtherFix c₀ z₀ n θ θ' R c y → 1 < ‖deriv ((fc c)^[n]) y‖ → ¬ CycleRoot c y n 1

/-- **The dynamics near a primitive root**, if `θ`, `θ'` land together in the wake near `c₀`. -/
theorem PrimRoot.exists_local (D : PrimRoot c₀ z₀ n θ θ' m) (H : ∀ᶠ c in 𝓝 c₀, c ∈ MandelbrotSet → c ∈ wake θ θ' c₀ → ∀ w w', Lands c θ w →
    Lands c θ' w' → 1 < ‖deriv ((fc c)^[n]) w‖ → 1 < ‖deriv ((fc c)^[n]) w'‖ → w = w') : ∃ R r, PrimLocal c₀ z₀ n θ θ' R r := by
  have hn := D.hn
  obtain ⟨R, hR, r₀, T, hnear⟩ := exists_twoPts hn D.hmin D.mult
  have hθ : ∃ j : ℤ, (2 : ℝ) ^ n * θ = θ + j := ⟨m, D.per⟩
  have hθ' : ∃ j : ℤ, (2 : ℝ) ^ n * θ' = θ' + j := ⟨m + 1, D.per'⟩
  -- the point `f^{n-i}(w)` is in the disc
  have hret : ∀ i ∈ Finset.range n, ∃ δ > 0, ∀ᶠ c in 𝓝 c₀, ∀ w, ‖w - (fc c₀)^[i] z₀‖ < δ → ‖(fc c)^[n - i] w - z₀‖ < R := fun i hi => by
    have h1 : ∀ᶠ p : ℂ × ℂ in 𝓝 (c₀, (fc c₀)^[i] z₀), ‖(fc p.1)^[n - i] p.2 - z₀‖ < R := by
      refine ((continuous_iterate_joint (n - i)).sub continuous_const).norm.continuousAt.eventually_lt continuousAt_const ?_
      show ‖(fc c₀)^[n - i] ((fc c₀)^[i] z₀) - z₀‖ < R
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Finset.mem_range.1 hi).le, D.fix, sub_self, norm_zero]; exact hR
    rw [nhds_prod_eq] at h1
    obtain ⟨p₁, hp₁, p₂, hp₂, hp⟩ := Filter.eventually_prod_iff.1 h1
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 hp₂
    exact ⟨δ, hδ, hp₁.mono fun c h3 w hw => hp h3 (h2 (by rwa [dist_eq_norm]))⟩
  choose! δ hδ hδ' using hret
  obtain ⟨δ₀, hδ₀, hle⟩ : ∃ δ₀ > 0, ∀ i ∈ Finset.range n, δ₀ ≤ δ i :=
    ⟨(Finset.range n).inf' ⟨0, Finset.mem_range.2 hn⟩ δ, (Finset.lt_inf'_iff _).2 fun i hi => hδ i hi, fun i hi => Finset.inf'_le _ hi⟩
  obtain ⟨ε, hε, hroot⟩ := eventually_not_cycleRoot_one D.mem hn D.hmin D.mult hθ hθ' D.ne_add_int D.land D.land'
  have hf := (finite_parabolic hn).subset (sdiff_subset (t := {c₀}))
  obtain ⟨r, hr, K⟩ := Metric.eventually_nhds_iff_ball.1 (H.and ((hf.isClosed.isOpen_compl.eventually_mem fun h => h.2 rfl).and
    ((eventually_near_cycle D.mem hn D.fix D.mult hθ D.exact hθ' D.ne_add_int D.land D.land' hδ₀).and
    (((Filter.eventually_all_finset _).2 hδ').and (hroot.and (hnear ε hε))))))
  have hs := ball_subset_ball (x := c₀) (min_le_right r₀ r)
  refine ⟨R, min r₀ r, T.mono (lt_min T.r_pos hr) (min_le_left _ _), fun c hc hcM hcW => ?_, fun c hc w W => ?_, fun c hc w W y hy hrep => ?_⟩
  · obtain ⟨h1, h2, -⟩ := K c (hs hc)
    have hpar : c ∉ {c : ℂ | ∃ z, (fc c)^[n] z = z ∧ deriv ((fc c)^[n]) z = 1} := fun h => h2 ⟨h, fun e => PrimRoot.not_mem_wake (e ▸ hcW)⟩
    obtain ⟨w, hw, hfix, hrep⟩ := landing_repelling_of_not_parabolic hcM hn D.per hpar
    obtain ⟨w', hw', -, hrep'⟩ := landing_repelling_of_not_parabolic hcM hn D.per' hpar
    obtain rfl := h1 hcM hcW w w' hw hw' hrep hrep'
    exact ⟨w, hcM, hcW, hw, hw', hrep, hfix⟩
  · obtain ⟨-, -, h3, h4, -⟩ := K c (hs hc)
    obtain ⟨i, hi⟩ := h3 W.mem w W.land W.land'
    have e : (fc c₀)^[i % n] z₀ = (fc c₀)^[i] z₀ := Function.IsPeriodicPt.iterate_mod_apply (show Function.IsPeriodicPt (fc c₀) n z₀ from D.fix) i
    have hi' : i % n ∈ Finset.range n := Finset.mem_range.2 (Nat.mod_lt _ (by omega))
    rw [← e] at hi
    exact ⟨n - i % n, h4 _ hi' w (hi.trans_le (hle _ hi'))⟩
  · obtain ⟨-, -, -, -, h5, h6⟩ := K c (hs hc)
    exact h5 W.mem w W.land W.land' y (h6 y hy.2.1 hy.2.2.1) (hy.2.2.2 w W.land) hy.2.2.1 hrep

/-! ## The other point -/

namespace PrimLocal

variable (L : PrimLocal c₀ z₀ n θ θ' R r) (hn : 1 ≤ n) (hc : c ∈ ball c₀ r) (W : WakePt c₀ n θ θ' c w)
include L hn hc W

/-- One of the two points is on the cycle of `w`, and only that one. -/
lemma exists_pair (hne : c ≠ c₀) : ∃ y₁ y₂, y₁ ≠ y₂ ∧ (∀ y, (‖y - z₀‖ < R ∧ (fc c)^[n] y = y) ↔ y = y₁ ∨ y = y₂) ∧ (∃ i : ℕ, (fc c)^[i] w = y₁) ∧
    ∀ i : ℕ, (fc c)^[i] w ≠ y₂ := by
  obtain ⟨i, hi⟩ := L.place c hc w W
  have hfix := iterate_cycle W.fix i
  have key : ∀ y₂, (fc c)^[i] w ≠ y₂ → ‖y₂ - z₀‖ < R → ∀ j : ℕ, (fc c)^[j] w ≠ y₂ := fun y₂ hne' hy₂ j e => hne' (by
    have h1 : (fc c)^[(n * i - i) + j] ((fc c)^[i] w) = y₂ := by
      have h2 := Nat.le_mul_of_pos_left i hn
      rw [← Function.iterate_add_apply, show n * i - i + j + i = j + n * i by omega, Function.iterate_add_apply, Function.iterate_mul,
        Function.iterate_fixed W.fix, e]
    rw [← h1]
    exact (L.eq_of_iterate hn hc hi hfix (by rw [h1]; exact hy₂)).symm)
  obtain ⟨y₁, y₂, h12, h⟩ := L.two c hc hne
  rcases (h _).1 ⟨hi, hfix⟩ with e | e
  · exact ⟨y₁, y₂, h12, h, ⟨i, e⟩, key y₂ (by rw [e]; exact h12) ((h y₂).2 (Or.inr rfl)).1⟩
  · exact ⟨y₂, y₁, h12.symm, fun y => (h y).trans or_comm, ⟨i, e⟩, key y₁ (by rw [e]; exact h12.symm) ((h y₁).2 (Or.inl rfl)).1⟩

lemma exists_other (hne : c ≠ c₀) : ∃ y, OtherFix c₀ z₀ n θ θ' R c y := by
  obtain ⟨y₁, y₂, -, h, -, h2⟩ := L.exists_pair hn hc W hne
  obtain ⟨h3, h4⟩ := (h y₂).2 (Or.inr rfl)
  exact ⟨y₂, W.wake, h3, h4, fun w' hw' => by rw [tendsto_nhds_unique hw' W.land]; exact h2⟩

lemma other_unique (hne : c ≠ c₀) (hy : OtherFix c₀ z₀ n θ θ' R c y) (hy' : OtherFix c₀ z₀ n θ θ' R c y') : y = y' := by
  obtain ⟨y₁, y₂, -, h, ⟨i, h1⟩, -⟩ := L.exists_pair hn hc W hne
  have key : ∀ {x}, OtherFix c₀ z₀ n θ θ' R c x → x = y₂ := fun {x} hx =>
    ((h x).1 ⟨hx.2.1, hx.2.2.1⟩).resolve_left fun e => hx.2.2.2 w W.land i (h1.trans e.symm)
  rw [key hy, key hy']

/-- The continuation of the other point. -/
lemma continuation (hne : c ≠ c₀) (hO : IsOpen (wake θ θ' c₀)) (hθ : ∃ j : ℤ, (2 : ℝ) ^ n * θ = θ + j) (hy : OtherFix c₀ z₀ n θ θ' R c y) :
    ∃ ζ : ℂ → ℂ, ζ c = y ∧ AnalyticAt ℂ ζ c ∧ (∀ᶠ c' in 𝓝 c, (fc c')^[n] (ζ c') = ζ c' ∧ ‖ζ c' - z₀‖ < R) ∧
      ∀ᶠ c' in 𝓝 c, c' ∈ MandelbrotSet → OtherFix c₀ z₀ n θ θ' R c' (ζ c') := by
  obtain ⟨ζ, h1, h2, h3⟩ := exists_cycle_continuation hy.2.2.1 (L.mult_ne c hc hne y hy.2.2.1)
  obtain ⟨ξ, g1, g2, g3⟩ := exists_cycle_continuation W.fix (L.mult_ne c hc hne w W.fix)
  have h4 : ∀ᶠ c' in 𝓝 c, ‖ζ c' - z₀‖ < R :=
    (h2.continuousAt.sub (continuousAt_const (y := z₀))).norm.eventually_lt continuousAt_const (by simpa [h1] using hy.2.1)
  have h5 : ∀ᶠ c' in 𝓝 c, ∀ i ∈ Finset.range n, (fc c')^[i] (ξ c') - ζ c' ≠ 0 := (Filter.eventually_all_finset _).2 fun i _ => by
    have h6 : ContinuousAt (fun c' => (fc c')^[i] (ξ c') - ζ c') c :=
      (ContinuousAt.comp (g := fun q : ℂ × ℂ => (fc q.1)^[i] q.2) (f := fun c' => (c', ξ c')) (continuous_iterate_joint i).continuousAt
        (continuousAt_id.prodMk g2.continuousAt)).sub h2.continuousAt
    exact h6.eventually_ne (by rw [g1, h1]; exact sub_ne_zero.2 (hy.2.2.2 w W.land i))
  have hland := lands_eventually W.mem g2.continuousAt hn hθ (by rw [g1]; exact W.rep) g3 (by rw [g1]; exact W.land)
  refine ⟨ζ, h1, h2, h3.and h4, ?_⟩
  filter_upwards [h3, h4, h5, g3, hO.mem_nhds W.wake, hland] with c' a1 a2 a3 a4 a5 a6 hc'
  refine ⟨a5, a2, a1, fun w' hw' i => ?_⟩
  rw [tendsto_nhds_unique hw' (a6 hc'),
    ← Function.IsPeriodicPt.iterate_mod_apply (show Function.IsPeriodicPt (fc c') n (ξ c') from a4) i]
  exact sub_ne_zero.1 (a3 _ (Finset.mem_range.2 (Nat.mod_lt _ (by omega))))

end PrimLocal

end

end MLC.Quadratic
