import Mlc.Research.CyclePortrait
import Mlc.Foundations.FWindHurwitz
import Mlc.Foundations.FDynPetal

/-!
# The cycle that comes out of a parabolic cycle of a satellite root

Let `z₀` have the exact period `n` for `f_{c₀}`, with a multiplier that is a primitive `q`-th root of unity, `q ≥ 2`. Let `ζ(c)` be the continuation of
`z₀`. **For `c ≠ c₀` near `c₀` there is exactly one more cycle of `f_c^{nq}` near `z₀`** (`exists_satellite`): its points near `z₀` have the exact period
`nq`, they are one orbit of `f_c^n`, and the multiplier `μ(c)` of this cycle is holomorphic at `c₀` with `μ(c₀) = 1`, and `μ(c) ≠ 1` for `c ≠ c₀`.

Proof. `f_c^{nq}(x) - x` has `q + 1` zeros in a small disc (`parabolic_order` and Rouché). One is `ζ(c)`, a simple zero. If `y` is another one, its orbit
under `f_c^n` has `q` points in the disc, so there is no further one.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c₀ z₀ : ℂ} {n q : ℕ}

/-! ## The number of zeros -/

lemma analyticOnNhd_iterate_sub (c : ℂ) (N : ℕ) (S : Set ℂ) : AnalyticOnNhd ℂ (fun x => (fc c)^[N] x - x) S := fun x _ =>
  ((differentiable_iterate_fc c N).analyticAt x).sub analyticAt_id

/-- The number of zeros in a disc of a function without zeros on the circle bounds the number of distinct zeros. -/
lemma card_le_divisor {f : ℂ → ℂ} {a : ℂ} {R : ℝ} (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall a R)) (h0 : ∀ x ∈ sphere a R, f x ≠ 0)
    (T : Finset ℂ) (hT : ∀ x ∈ T, x ∈ closedBall a R ∧ f x = 0) : (T.card : ℤ) ≤ ∑ᶠ z, MeromorphicOn.divisor f (closedBall a R) z := by
  classical
  obtain ⟨p, hp⟩ := (NormedSpace.sphere_nonempty (x := a)).2 hR.le
  have hfin := (MeromorphicOn.divisor f (closedBall a R)).finiteSupport (isCompact_closedBall a R)
  have hnn : ∀ z, 0 ≤ MeromorphicOn.divisor f (closedBall a R) z := fun z => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf z
  have hpos : ∀ x ∈ T, 1 ≤ MeromorphicOn.divisor f (closedBall a R) x := fun x hx => by
    refine MLC.Foundations.Wind.divisor_pos_of_eq_zero hf (hT x hx).1 (hT x hx).2 ?_
    rw [(hf x (hT x hx).1).meromorphicOrderAt_eq]
    have h1 := hf.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall a R).isPreconnected (sphere_subset_closedBall hp) (hT x hx).1
      (by rw [(hf p (sphere_subset_closedBall hp)).analyticOrderAt_eq_zero.2 (h0 p hp)]; exact ENat.zero_ne_top)
    simpa using h1
  rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset ∪ T) _ (by intro x hx; simp only [Finset.coe_union, Finite.coe_toFinset]; exact Or.inl hx)]
  calc (T.card : ℤ) = ∑ x ∈ T, 1 := by simp
    _ ≤ ∑ x ∈ T, MeromorphicOn.divisor f (closedBall a R) x := Finset.sum_le_sum hpos
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun x _ _ => hnn x

/-- A single zero of order `k`. -/
lemma divisor_eq_of_single {f : ℂ → ℂ} {a x : ℂ} {R : ℝ} (hf : AnalyticOnNhd ℂ f (closedBall a R)) (hx : x ∈ closedBall a R)
    (h1 : ∀ y ∈ closedBall a R, f y = 0 → y = x) {k : ℕ} (hk : analyticOrderAt f x = k) :
    ∑ᶠ z, MeromorphicOn.divisor f (closedBall a R) z = k := by
  rw [finsum_eq_single _ x fun y hy => ?_]
  · rw [MeromorphicOn.divisor_apply hf.meromorphicOn hx, (hf x hx).meromorphicOrderAt_eq, hk]; rfl
  · by_cases hyB : y ∈ closedBall a R
    · rw [MeromorphicOn.divisor_apply hf.meromorphicOn hyB, (hf y hyB).meromorphicOrderAt_eq,
        (hf y hyB).analyticOrderAt_eq_zero.2 fun h => hy (h1 y hyB h)]; rfl
    · exact (MeromorphicOn.divisor f (closedBall a R)).apply_eq_zero_of_notMem hyB

/-- Near a fixed point with a multiplier `≠ 1` there is one fixed point. -/
lemma eventually_unique_fixed {m : ℕ} (h1 : deriv ((fc c₀)^[m]) z₀ ≠ 1) : ∃ ρ > 0, ∀ᶠ c in 𝓝 c₀, ∀ x y : ℂ, ‖x - z₀‖ ≤ ρ → ‖y - z₀‖ ≤ ρ →
    (fc c)^[m] x = x → (fc c)^[m] y = y → x = y := by
  set l := deriv ((fc c₀)^[m]) z₀ with hl
  have hp : 0 < ‖1 - l‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm h1))
  obtain ⟨ρ, hρ, δ, hδ, H⟩ := iterate_sub_near c₀ z₀ m (half_pos hp)
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [ball_mem_nhds c₀ hδ] with c hc x y hx hy hfx hfy
  have h2 := H c (by rwa [mem_ball, dist_eq_norm] at hc) x y hx hy
  rw [hfx, hfy, ← hl, show x - y - l * (x - y) = (1 - l) * (x - y) by ring, norm_mul] at h2
  have h3 : ‖x - y‖ ≤ 0 := by by_contra h4; push Not at h4; nlinarith
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h3)

/-- **The number of the fixed points of `f_c^{nq}` near a parabolic point**: in a small disc there are `q + 1`, with multiplicity, for `c` near `c₀`, and they
are near `z₀`. -/
theorem exists_disc_count (hn : 1 ≤ n) (hq : 1 ≤ q) (hmin : Function.minimalPeriod (fc c₀) z₀ = n) (hroot : IsPrimitiveRoot (deriv ((fc c₀)^[n]) z₀) q) :
    ∃ R > 0, (∀ ε > 0, ∀ᶠ c in 𝓝 c₀, ∀ y, ‖y - z₀‖ < R → (fc c)^[n * q] y = y → ‖y - z₀‖ < ε) ∧
      ∀ᶠ c in 𝓝 c₀, (∀ x ∈ sphere z₀ R, (fc c)^[n * q] x - x ≠ 0) ∧
        ∑ᶠ z, MeromorphicOn.divisor (fun x => (fc c)^[n * q] x - x) (closedBall z₀ R) z = ((q + 1 : ℕ) : ℤ) := by
  obtain ⟨A, hA, hA0, hG⟩ := parabolic_order hn hq hmin hroot
  -- the disc
  obtain ⟨R, hR, hR1⟩ : ∃ R > 0, ∀ x ∈ closedBall z₀ R, (fc c₀)^[n * q] x - x = 0 → x = z₀ := by
    obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff_ball.1 (hG.and (hA.continuousAt.eventually_ne hA0))
    refine ⟨r / 2, half_pos hr, fun x hx h => ?_⟩
    have h1 := H (x - z₀) (by
      rw [mem_ball, dist_zero_right, ← dist_eq_norm]; exact (mem_closedBall.1 hx).trans_lt (half_lt_self hr))
    rw [add_sub_cancel] at h1
    rw [h1.1, add_sub_cancel_left] at h
    exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero ((mul_eq_zero.1 h).resolve_right h1.2))
  have hjc : Continuous fun p : ℂ × ℂ => (fc p.1)^[n * q] p.2 - p.2 := (continuous_iterate_joint _).sub continuous_snd
  -- the zeros are near `z₀`
  have hnear : ∀ ε > 0, ∀ᶠ c in 𝓝 c₀, ∀ y, ‖y - z₀‖ < R → (fc c)^[n * q] y = y → ‖y - z₀‖ < ε := fun ε hε => by
    have h1 := ((isCompact_closedBall z₀ R).diff (isOpen_ball (x := z₀) (ε := ε))).eventually_forall_of_forall_eventually (x₀ := c₀)
      (P := fun c y => (fc c)^[n * q] y - y ≠ 0) fun y hy => hjc.continuousAt.eventually_ne fun h => hy.2 (by
        rw [hR1 y hy.1 h]; exact mem_ball_self hε)
    filter_upwards [h1] with c h2 y hy hfix
    by_contra h3
    exact h2 y ⟨by rw [mem_closedBall, dist_eq_norm]; exact hy.le, fun h => h3 (by rwa [mem_ball, dist_eq_norm] at h)⟩ (sub_eq_zero.2 hfix)
  refine ⟨R, hR, hnear, ?_⟩
  -- the number of zeros
  have hord : analyticOrderAt (fun x => (fc c₀)^[n * q] x - x) z₀ = ((q + 1 : ℕ) : ℕ∞) := by
    refine (analyticOnNhd_iterate_sub c₀ (n * q) univ z₀ (mem_univ _)).analyticOrderAt_eq_natCast.2
      ⟨fun x => A (x - z₀), ?_, by simpa using hA0, ?_⟩
    · exact AnalyticAt.comp (g := A) (by simpa using hA) (analyticAt_id.sub analyticAt_const)
    · have h1 : Tendsto (fun x : ℂ => x - z₀) (𝓝 z₀) (𝓝 0) := by simpa using (continuous_sub_right z₀).tendsto z₀
      filter_upwards [h1.eventually hG] with x hx
      rw [add_sub_cancel] at hx
      rw [hx, smul_eq_mul]; ring
  have hsum := divisor_eq_of_single (analyticOnNhd_iterate_sub c₀ (n * q) _) (mem_closedBall_self hR.le) hR1 hord
  have h1 := (isCompact_sphere z₀ R).eventually_forall_of_forall_eventually (x₀ := c₀)
    (P := fun c x => ‖((fc c)^[n * q] x - x) - ((fc c₀)^[n * q] x - x)‖ < ‖(fc c₀)^[n * q] x - x‖) fun x hx => by
      have h0 : (fc c₀)^[n * q] x - x ≠ 0 := fun h => by
        have := hR1 x (sphere_subset_closedBall hx) h
        rw [this, mem_sphere, dist_self] at hx; exact hR.ne hx
      have h2 : Continuous fun p : ℂ × ℂ => (fc c₀)^[n * q] p.2 - p.2 := hjc.comp (continuous_const.prodMk continuous_snd)
      exact ((hjc.sub h2).norm.continuousAt (x := (c₀, x))).eventually_lt h2.norm.continuousAt (by simpa using h0)
  filter_upwards [h1] with c hc
  refine ⟨fun x hx h => ?_, ?_⟩
  · have := hc x hx; rw [h, zero_sub, norm_neg] at this; exact lt_irrefl _ this
  · rw [← hsum]
    exact MLC.Foundations.Wind.rouche_disc hR (analyticOnNhd_iterate_sub c _ _) (analyticOnNhd_iterate_sub c₀ _ _) hc

/-! ## The new cycle -/

/-- `y` is a point of the new cycle in the disc of radius `R`. -/
def NewPt (z₀ : ℂ) (N : ℕ) (R : ℝ) (ζ : ℂ → ℂ) (c y : ℂ) : Prop := ‖y - z₀‖ < R ∧ (fc c)^[N] y = y ∧ y ≠ ζ c

/-- The points of the new cycle, without the multiplier. -/
lemma exists_newPt (hn : 1 ≤ n) (hq : 2 ≤ q) (hmin : Function.minimalPeriod (fc c₀) z₀ = n) (hroot : IsPrimitiveRoot (deriv ((fc c₀)^[n]) z₀) q)
    {ζ : ℂ → ℂ} (hζ0 : ζ c₀ = z₀) (hζa : AnalyticAt ℂ ζ c₀) (hζf : ∀ᶠ c in 𝓝 c₀, (fc c)^[n] (ζ c) = ζ c) :
    ∃ R > 0, (∀ ε > 0, ∀ᶠ c in 𝓝 c₀, ∀ y, ‖y - z₀‖ < R → (fc c)^[n * q] y = y → ‖y - z₀‖ < ε) ∧
      ∀ᶠ c in 𝓝 c₀, c ≠ c₀ → (∃ y, NewPt z₀ (n * q) R ζ c y) ∧ ∀ y, NewPt z₀ (n * q) R ζ c y →
        Function.minimalPeriod (fc c) y = n * q ∧ ∀ y', NewPt z₀ (n * q) R ζ c y' → ∃ i : ℕ, ((fc c)^[n])^[i] y = y' := by
  classical
  have hz : (fc c₀)^[n] z₀ = z₀ := by rw [← hmin]; exact Function.iterate_minimalPeriod
  have hN : 1 ≤ n * q := Nat.mul_pos hn (by omega)
  obtain ⟨R, hR, hnear, hcount⟩ := exists_disc_count hn (by omega) hmin hroot
  refine ⟨R, hR, hnear, ?_⟩
  -- the periods
  have hper : ∀ i ∈ Finset.Ico 1 (n * q), ∃ ρ > 0, ∀ᶠ c in 𝓝 c₀, ∀ y, ‖y - z₀‖ < ρ → (fc c)^[i] y = y → y = ζ c := fun i hi => by
    have hi := Finset.mem_Ico.1 hi
    by_cases hfi : (fc c₀)^[i] z₀ = z₀
    · obtain ⟨k, rfl⟩ : n ∣ i := by rw [← hmin]; exact Function.IsPeriodicPt.minimalPeriod_dvd hfi
      have hkq : k < q := lt_of_mul_lt_mul_left hi.2 (Nat.zero_le n)
      have hk0 : k ≠ 0 := by rintro rfl; simp at hi
      obtain ⟨ρ, hρ, H⟩ := eventually_unique_fixed (c₀ := c₀) (z₀ := z₀) (m := n * k) (by
        rw [Function.iterate_mul, (HasDerivAt.iterate _ (differentiable_iterate_fc c₀ n _).hasDerivAt hz k).deriv]
        exact hroot.pow_ne_one_of_pos_of_lt hk0 hkq)
      refine ⟨ρ, hρ, ?_⟩
      have h1 : ∀ᶠ c in 𝓝 c₀, ‖ζ c - z₀‖ < ρ := by
        have := (hζa.continuousAt.sub (continuousAt_const (y := z₀))).norm
        exact this.eventually_lt continuousAt_const (by simpa [hζ0] using hρ)
      filter_upwards [H, h1, hζf] with c h2 h3 h4 y hy hfy
      exact h2 y (ζ c) hy.le h3.le hfy (by rw [Function.iterate_mul]; exact Function.iterate_fixed h4 k)
    · have h1 : ∀ᶠ p : ℂ × ℂ in 𝓝 (c₀, z₀), (fc p.1)^[i] p.2 - p.2 ≠ 0 :=
        ((continuous_iterate_joint i).sub continuous_snd).continuousAt.eventually_ne (sub_ne_zero.2 hfi)
      rw [nhds_prod_eq] at h1
      obtain ⟨p₁, hp₁, p₂, hp₂, hp⟩ := Filter.eventually_prod_iff.1 h1
      obtain ⟨ρ, hρ, H⟩ := Metric.eventually_nhds_iff.1 hp₂
      exact ⟨ρ, hρ, hp₁.mono fun c hc y hy hfy => absurd (sub_eq_zero.2 hfy) (hp hc (H (by rwa [dist_eq_norm])))⟩
  choose! ρ hρ hρ' using hper
  have hper' : ∀ᶠ c in 𝓝 c₀, ∀ i ∈ Finset.Ico 1 (n * q), ∀ y, ‖y - z₀‖ < R → (fc c)^[n * q] y = y → (fc c)^[i] y = y → y = ζ c :=
    (Filter.eventually_all_finset _).2 fun i hi => by
      filter_upwards [hρ' i hi, hnear (ρ i) (hρ i hi)] with c h1 h2 y hy hfN hfi using h1 y (h2 y hy hfN) hfi
  -- the orbit under `f^n` stays in the disc
  obtain ⟨ε, hε, horb⟩ : ∃ ε > 0, ∀ᶠ c in 𝓝 c₀, ∀ y, ‖y - z₀‖ < ε → ∀ i ∈ Finset.range q, ‖((fc c)^[n])^[i] y - z₀‖ < R := by
    have h1 : ∀ᶠ p : ℂ × ℂ in 𝓝 (c₀, z₀), ∀ i ∈ Finset.range q, ‖(fc p.1)^[n * i] p.2 - z₀‖ < R :=
      (Filter.eventually_all_finset _).2 fun i _ =>
        (((continuous_iterate_joint (n * i)).sub continuous_const).norm.continuousAt).eventually_lt continuousAt_const (by
          show ‖(fc c₀)^[n * i] z₀ - z₀‖ < R
          rw [Function.iterate_mul, Function.iterate_fixed hz, sub_self, norm_zero]; exact hR)
    rw [nhds_prod_eq] at h1
    obtain ⟨p₁, hp₁, p₂, hp₂, hp⟩ := Filter.eventually_prod_iff.1 h1
    obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 hp₂
    exact ⟨ε, hε, hp₁.mono fun c hc y hy i hi => by rw [← Function.iterate_mul]; exact hp hc (H (by rwa [dist_eq_norm])) i hi⟩
  -- `ζ(c)` is a simple zero
  have hsimple : ∀ᶠ c in 𝓝 c₀, c ≠ c₀ → deriv ((fc c)^[n * q]) (ζ c) ≠ 1 := by
    have hf := (finite_parabolic hN).subset (sdiff_subset (t := {c₀}))
    filter_upwards [hf.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl, hζf] with c h2 h3 hne h4
    exact h2 ⟨⟨ζ c, by rw [Function.iterate_mul]; exact Function.iterate_fixed h3 q, h4⟩, hne⟩
  have hζR : ∀ᶠ c in 𝓝 c₀, ‖ζ c - z₀‖ < R :=
    (hζa.continuousAt.sub (continuousAt_const (y := z₀))).norm.eventually_lt continuousAt_const (by simpa [hζ0] using hR)
  filter_upwards [hcount, hper', horb, hsimple, hζR, hζf, hnear ε hε] with c hcnt hp ho hs hζB hζn hnr hne
  have hζN : (fc c)^[n * q] (ζ c) = ζ c := by rw [Function.iterate_mul]; exact Function.iterate_fixed hζn q
  refine ⟨?_, fun y hy => ?_⟩
  · by_contra hno
    push Not at hno
    have h1 : analyticOrderAt (fun x => (fc c)^[n * q] x - x) (ζ c) = ((1 : ℕ) : ℕ∞) := by
      refine (analyticOnNhd_iterate_sub c (n * q) univ _ (mem_univ _)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero (sub_eq_zero.2 hζN) ?_
      have h2 : HasDerivAt (fun x => (fc c)^[n * q] x - x) _ (ζ c) := (differentiable_iterate_fc c (n * q) (ζ c)).hasDerivAt.sub (hasDerivAt_id' (ζ c))
      rw [h2.deriv]; exact sub_ne_zero.2 (hs hne)
    have h2 := divisor_eq_of_single (R := R) (a := z₀) (analyticOnNhd_iterate_sub c (n * q) _) (by rw [mem_closedBall, dist_eq_norm]; exact hζB.le)
      (fun y hy h => by
        by_contra h3
        refine hno y ⟨lt_of_le_of_ne (by rwa [mem_closedBall, dist_eq_norm] at hy) fun h4 => ?_, sub_eq_zero.1 h, h3⟩
        exact hcnt.1 y (by rw [mem_sphere, dist_eq_norm, h4]) h) h1
    rw [hcnt.2] at h2
    have : q + 1 = 1 := by exact_mod_cast h2
    omega
  · have hpery : Function.IsPeriodicPt (fc c) (n * q) y := hy.2.1
    have hmy : Function.minimalPeriod (fc c) y = n * q := by
      by_contra h1
      exact hy.2.2 (hp _ (Finset.mem_Ico.2 ⟨hpery.minimalPeriod_pos (by omega), lt_of_le_of_ne (hpery.minimalPeriod_le (by omega)) h1⟩) y hy.1 hy.2.1
        Function.iterate_minimalPeriod)
    refine ⟨hmy, fun y' hy' => ?_⟩
    by_contra hno
    push Not at hno
    have hO := ho y (hnr y hy.1 hy.2.1)
    set O := (Finset.range q).image fun i => ((fc c)^[n])^[i] y with hOd
    have hOc : O.card = q := by
      rw [hOd, Finset.card_image_of_injOn, Finset.card_range]
      intro i hi j hj e
      have hi : i < q := by simpa using hi
      have hj : j < q := by simpa using hj
      have e' : (fc c)^[n * i] y = (fc c)^[n * j] y := by rw [Function.iterate_mul, Function.iterate_mul]; exact e
      have h2 := Function.iterate_injOn_Iio_minimalPeriod (f := fc c) (x := y) (by rw [hmy]; exact Nat.mul_lt_mul_of_pos_left hi hn)
        (by rw [hmy]; exact Nat.mul_lt_mul_of_pos_left hj hn) e'
      exact Nat.eq_of_mul_eq_mul_left hn h2
    have hfixO : ∀ i, (fc c)^[n * q] (((fc c)^[n])^[i] y) = ((fc c)^[n])^[i] y := fun i => by rw [← Function.iterate_mul]; exact iterate_cycle hy.2.1 _
    have hζO : ζ c ∉ insert y' O := by
      rw [Finset.mem_insert, not_or]
      refine ⟨hy'.2.2.symm, fun h => ?_⟩
      obtain ⟨i, hi, e⟩ := Finset.mem_image.1 h
      have hi : i < q := Finset.mem_range.1 hi
      refine hy.2.2 ?_
      have h3 : ((fc c)^[n])^[q - i] (((fc c)^[n])^[i] y) = y := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi.le, ← Function.iterate_mul]; exact hy.2.1
      rw [← h3]
      have e : ((fc c)^[n])^[i] y = ζ c := e
      rw [e]; exact Function.iterate_fixed hζn _
    have hyO : y' ∉ O := fun h => by
      obtain ⟨i, -, e⟩ := Finset.mem_image.1 h
      exact hno i e
    have h4 := card_le_divisor hR (analyticOnNhd_iterate_sub c (n * q) _) hcnt.1 (insert (ζ c) (insert y' O)) (by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hx
      · exact ⟨by rw [mem_closedBall, dist_eq_norm]; exact hζB.le, sub_eq_zero.2 hζN⟩
      · exact ⟨by rw [mem_closedBall, dist_eq_norm]; exact hy'.1.le, sub_eq_zero.2 hy'.2.1⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
        exact ⟨by rw [mem_closedBall, dist_eq_norm]; exact (hO i hi).le, sub_eq_zero.2 (hfixO i)⟩)
    rw [hcnt.2, Finset.card_insert_of_notMem hζO, Finset.card_insert_of_notMem hyO, hOc] at h4
    have : q + 1 + 1 ≤ q + 1 := by exact_mod_cast h4
    omega

/-- The cycle of `ζ(c)`, its multiplier, and the new cycle with the multiplier `μ(c)`, for `|c - c₀| < r`. -/
structure Satellite (c₀ z₀ : ℂ) (n q : ℕ) (ζ μ : ℂ → ℂ) (r R : ℝ) : Prop where
  r_pos : 0 < r
  zeta : ζ c₀ = z₀
  analytic : ∀ c ∈ ball c₀ r, AnalyticAt ℂ ζ c
  fixed : ∀ c ∈ ball c₀ r, (fc c)^[n] (ζ c) = ζ c ∧ Function.minimalPeriod (fc c) (ζ c) = n
  isolated : ∀ c ∈ ball c₀ r, deriv ((fc c)^[n]) (ζ c) = deriv ((fc c₀)^[n]) z₀ → c = c₀
  mu_analytic : ∀ c ∈ ball c₀ r, AnalyticAt ℂ μ c
  mu_self : μ c₀ = 1
  mu_ne : ∀ c ∈ ball c₀ r, c ≠ c₀ → μ c ≠ 1
  exists_pt : ∀ c ∈ ball c₀ r, c ≠ c₀ → ∃ y, NewPt z₀ (n * q) R ζ c y
  period : ∀ c ∈ ball c₀ r, c ≠ c₀ → ∀ y, NewPt z₀ (n * q) R ζ c y → Function.minimalPeriod (fc c) y = n * q
  orbit : ∀ c ∈ ball c₀ r, c ≠ c₀ → ∀ y, NewPt z₀ (n * q) R ζ c y → ∀ y', NewPt z₀ (n * q) R ζ c y' → ∃ i : ℕ, (fc c)^[i] y = y'
  multiplier : ∀ c ∈ ball c₀ r, c ≠ c₀ → ∀ y, NewPt z₀ (n * q) R ζ c y → deriv ((fc c)^[n * q]) y = μ c
  near : ∀ ε > 0, ∀ᶠ c in 𝓝 c₀, ∀ y, NewPt z₀ (n * q) R ζ c y → ‖y - z₀‖ < ε
  continuation : ∀ c ∈ ball c₀ r, c ≠ c₀ → ∀ y, NewPt z₀ (n * q) R ζ c y →
    ∃ ζ₁ : ℂ → ℂ, ζ₁ c = y ∧ ContinuousAt ζ₁ c ∧ ∀ᶠ c' in 𝓝 c, NewPt z₀ (n * q) R ζ c' (ζ₁ c')

/-- **The new cycle at a satellite root.** -/
theorem exists_satellite (hn : 1 ≤ n) (hq : 2 ≤ q) (hmin : Function.minimalPeriod (fc c₀) z₀ = n)
    (hroot : IsPrimitiveRoot (deriv ((fc c₀)^[n]) z₀) q) : ∃ (ζ μ : ℂ → ℂ) (r R : ℝ), Satellite c₀ z₀ n q ζ μ r R := by
  classical
  have hz : (fc c₀)^[n] z₀ = z₀ := by rw [← hmin]; exact Function.iterate_minimalPeriod
  have hN : 1 ≤ n * q := Nat.mul_pos hn (by omega)
  have hl1 : ‖deriv ((fc c₀)^[n]) z₀‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hroot.pow_eq_one (by omega)
  obtain ⟨ζ, hζ0, hζa, hζf⟩ := exists_cycle_continuation hz (hroot.ne_one (by omega))
  obtain ⟨R, hR, hnear, hnew⟩ := exists_newPt hn hq hmin hroot hζ0 hζa hζf
  have hdN : deriv ((fc c₀)^[n * q]) z₀ = 1 := by
    rw [Function.iterate_mul, (HasDerivAt.iterate _ (differentiable_iterate_fc c₀ n _).hasDerivAt hz q).deriv, hroot.pow_eq_one]
  -- the multipliers near `z₀` are near `1`
  have hder : ∀ η > 0, ∀ᶠ c in 𝓝 c₀, ∀ y, NewPt z₀ (n * q) R ζ c y → ‖deriv ((fc c)^[n * q]) y - 1‖ < η := fun η hη => by
    have h1 : ∀ᶠ p : ℂ × ℂ in 𝓝 (c₀, z₀), ‖iterDeriv (n * q) p - 1‖ < η := by
      refine (((continuous_iterDeriv (n * q)).sub continuous_const).norm.continuousAt).eventually_lt continuousAt_const ?_
      show ‖iterDeriv (n * q) (c₀, z₀) - 1‖ < η
      rw [show iterDeriv (n * q) (c₀, z₀) = deriv ((fc c₀)^[n * q]) z₀ from (MLC.Foundations.Form.deriv_iterate_fc _ _ _).symm, hdN]
      simpa using hη
    rw [nhds_prod_eq] at h1
    obtain ⟨p₁, hp₁, p₂, hp₂, hp⟩ := Filter.eventually_prod_iff.1 h1
    obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 hp₂
    filter_upwards [hp₁, hnear ε hε] with c h2 h3 y hy
    have h4 := hp h2 (H (y := y) (by rw [dist_eq_norm]; exact h3 y hy.1 hy.2.1))
    rwa [show iterDeriv (n * q) (c, y) = deriv ((fc c)^[n * q]) y from (MLC.Foundations.Form.deriv_iterate_fc _ _ _).symm] at h4
  have hiso : ∀ᶠ c in 𝓝 c₀, (fc c)^[n] (ζ c) = ζ c → deriv ((fc c)^[n]) (ζ c) = deriv ((fc c₀)^[n]) z₀ → c = c₀ := by
    have hf := (finite_multiplier hn (w := deriv ((fc c₀)^[n]) z₀) (norm_pos_iff.1 (by rw [hl1]; exact one_pos))
      (by rw [hl1]; exact (one_lt_pow₀ (by norm_num) (by omega)).ne)).subset (sdiff_subset (t := {c₀}))
    filter_upwards [hf.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl] with c h2 h3 h4
    by_contra h5; exact h2 ⟨⟨ζ c, h3, h4⟩, h5⟩
  have hpar : ∀ᶠ c in 𝓝 c₀, c ≠ c₀ → ∀ y, (fc c)^[n * q] y = y → deriv ((fc c)^[n * q]) y ≠ 1 := by
    have hf := (finite_parabolic hN).subset (sdiff_subset (t := {c₀}))
    filter_upwards [hf.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl] with c h2 hne y h3 h4
    exact h2 ⟨⟨y, h3, h4⟩, hne⟩
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff_ball.1 (hζa.eventually_analyticAt.and
    ((eventually_minimalPeriod hn hζa.continuousAt (by rw [hζ0]; exact hmin) hζf).and (hiso.and (hpar.and (hnew.and (hder 1 one_pos))))))
  have hd0 : ∀ c ∈ ball c₀ r, ∀ y, NewPt z₀ (n * q) R ζ c y → deriv ((fc c)^[n * q]) y ≠ 0 := fun c hc y hy h0 => by
    have := (H c hc).2.2.2.2.2 y hy
    rw [h0] at this; norm_num at this
  set μ : ℂ → ℂ := fun c => if h : c ≠ c₀ ∧ ∃ y, NewPt z₀ (n * q) R ζ c y then deriv ((fc c)^[n * q]) h.2.choose else 1 with hμ
  have hμ0 : μ c₀ = 1 := by simp [hμ]
  have horb : ∀ c ∈ ball c₀ r, c ≠ c₀ → ∀ y, NewPt z₀ (n * q) R ζ c y → ∀ y', NewPt z₀ (n * q) R ζ c y' → ∃ i : ℕ, (fc c)^[i] y = y' :=
    fun c hc hne y hy y' hy' => by
      obtain ⟨i, hi⟩ := (((H c hc).2.2.2.2.1 hne).2 y hy).2 y' hy'
      exact ⟨n * i, by rw [Function.iterate_mul]; exact hi⟩
  have hmul : ∀ c ∈ ball c₀ r, c ≠ c₀ → ∀ y, NewPt z₀ (n * q) R ζ c y → deriv ((fc c)^[n * q]) y = μ c := fun c hc hne y hy => by
    have h : c ≠ c₀ ∧ ∃ y, NewPt z₀ (n * q) R ζ c y := ⟨hne, y, hy⟩
    obtain ⟨i, hi⟩ := horb c hc hne y hy _ h.2.choose_spec
    have e : μ c = deriv ((fc c)^[n * q]) h.2.choose := dite_eq_left h
    rw [e, ← hi, deriv_iterate_cycle hN hy.2.1 (hd0 c hc y hy)]
  have hcont : ∀ c ∈ ball c₀ r, c ≠ c₀ → ∀ y, NewPt z₀ (n * q) R ζ c y →
      ∃ ζ₁ : ℂ → ℂ, ζ₁ c = y ∧ AnalyticAt ℂ ζ₁ c ∧ ∀ᶠ c' in 𝓝 c, NewPt z₀ (n * q) R ζ c' (ζ₁ c') := fun c hc hne y hy => by
    obtain ⟨ζ₁, h1, h2, h3⟩ := exists_cycle_continuation hy.2.1 ((H c hc).2.2.2.1 hne y hy.2.1)
    refine ⟨ζ₁, h1, h2, ?_⟩
    have h4 : ∀ᶠ c' in 𝓝 c, ‖ζ₁ c' - z₀‖ < R :=
      (h2.continuousAt.sub (continuousAt_const (y := z₀))).norm.eventually_lt continuousAt_const (by simpa [h1] using hy.1)
    have h5 : ∀ᶠ c' in 𝓝 c, ζ₁ c' - ζ c' ≠ 0 :=
      (h2.continuousAt.sub (H c hc).1.continuousAt).eventually_ne (sub_ne_zero.2 (by rw [h1]; exact hy.2.2))
    filter_upwards [h3, h4, h5] with c' g1 g2 g3 using ⟨g2, g1, sub_ne_zero.1 g3⟩
  have hμa : ∀ c ∈ ball c₀ r, c ≠ c₀ → AnalyticAt ℂ μ c := fun c hc hne => by
    obtain ⟨y, hy⟩ := ((H c hc).2.2.2.2.1 hne).1
    obtain ⟨ζ₁, -, h2, h3⟩ := hcont c hc hne y hy
    refine (analyticAt_multiplier (n * q) h2).congr ?_
    filter_upwards [h3, isOpen_ball.mem_nhds hc, isOpen_ne.mem_nhds hne] with c' g1 g2 g3 using hmul c' g2 g3 _ g1
  have hμc : ContinuousAt μ c₀ := by
    refine Metric.continuousAt_iff'.2 fun η hη => ?_
    filter_upwards [hder η hη, ball_mem_nhds c₀ hr] with c h1 hc
    rw [hμ0, dist_eq_norm]
    by_cases hne : c = c₀
    · rw [hne, hμ0, sub_self, norm_zero]; exact hη
    · obtain ⟨y, hy⟩ := ((H c hc).2.2.2.2.1 hne).1
      rw [← hmul c hc hne y hy]; exact h1 y hy
  refine ⟨ζ, μ, r, R, hr, hζ0, fun c hc => (H c hc).1, fun c hc => (H c hc).2.1, fun c hc => (H c hc).2.2.1 (H c hc).2.1.1, fun c hc => ?_, hμ0,
    fun c hc hne => ?_, fun c hc hne => ((H c hc).2.2.2.2.1 hne).1, fun c hc hne y hy => (((H c hc).2.2.2.2.1 hne).2 y hy).1, horb, hmul,
    fun ε hε => (hnear ε hε).mono fun c h y hy => h y hy.1 hy.2.1, fun c hc hne y hy => ?_⟩
  · by_cases hne : c = c₀
    · subst hne
      refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ hμc
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds c hr)] with c' h1 h2 using (hμa c' h2 h1).differentiableAt
    · exact hμa c hc hne
  · obtain ⟨y, hy⟩ := ((H c hc).2.2.2.2.1 hne).1
    rw [← hmul c hc hne y hy]; exact (H c hc).2.2.2.1 hne y hy.2.1
  · obtain ⟨ζ₁, h1, h2, h3⟩ := hcont c hc hne y hy
    exact ⟨ζ₁, h1, h2.continuousAt, h3⟩

end

end MLC.Quadratic
