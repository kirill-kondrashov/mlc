import Mlc.Research.IterateSide
import Mlc.Research.OddPull
import Mlc.Research.RealPrimitive

/-!
# Lemma T at a primitive root from angles alone, for any winding

Let `(a_k, b_k)` be the pull-backs of a characteristic pair `(a_0, b_0)` along a characteristic pair `(θ, θ')` of periodic angles (`OddPull`), with the
wakes `W_k ⊃ W` of `OddPull.exists_roots`. `OddRoots` names the landing points `x_k` and `c₀`.

* **`OddPull.iterate_not_side`**: for `c ∈ M ∩ W_1` off `W` the points `f_c^j(c)`, `1 ≤ j < n`, are not inside the pair `0`. The set of the other `c` is open,
  as for `c = R_ξ(r) ∉ M` near it the angle `ξ` is in `(a_1, θ] ∪ [θ', b_1)`, whose images do not meet `(a_0, b_0)`; and its frontier is finite, as
  there `f_c^j(c)` is the landing point of the ray `a_0`.
* **`OddPull.land_together`**: so the rays `θ`, `θ'` land together for `c ∈ M ∩ ⋂ W_k` (`PairNest.limits_land_together`).
* `OddPull.false_of_common_root`: the parameter rays `a_k`, `θ`, `θ'` do not land at one point, if `θ` has the exact period `n` and `θ'` is not in its orbit:
  otherwise the ray `a_k` would fall on the parabolic cycle, whose rays are in the orbits of `θ` and `θ'`.
* `OddPull.exists_shift`: from some `K` on the points `x_k` are in `W_0`, so they are Misiurewicz parameters. (The point `x_0` may be parabolic.)
* **`OddPull.exists_primRoot`**, **`OddPull.nonempty_parameterRealization_of_angles`**: `c₀` is a primitive root of period `n`, and Lemma T holds there. All hypotheses
  are on angles.

By hand: the local connectivity of `M` at these parameters is classical (Schleicher, <https://arxiv.org/abs/math/9902155>); the proof here is another one.
No improvement on the literature.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c c₀ : ℂ} {n r q : ℕ} {a b : ℕ → ℝ} {θ θ' : ℝ} {m m' : ℤ} {x : ℕ → ℂ}

/-- The parameter rays `a_k`, `b_k` land at `x_k`, and `θ`, `θ'` land at `c₀`. -/
structure OddRoots (a b : ℕ → ℝ) (θ θ' : ℝ) (x : ℕ → ℂ) (c₀ : ℂ) : Prop where
  left : ∀ k, Tendsto (paraRay (a k)) (𝓝[>] 1) (𝓝 (x k))
  right : ∀ k, Tendsto (paraRay (b k)) (𝓝[>] 1) (𝓝 (x k))
  lim : Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 c₀)
  lim' : Tendsto (paraRay θ') (𝓝[>] 1) (𝓝 c₀)

/-- A point of `M` in the closure of a wake is the root or in the wake. -/
lemma mem_wake_of_mem_closure {u v : ℝ} {y : ℂ} (h₁ : Tendsto (paraRay u) (𝓝[>] 1) (𝓝 y)) (h₂ : Tendsto (paraRay v) (𝓝[>] 1) (𝓝 y))
    (hc : c ∈ MandelbrotSet) (hcl : c ∈ closure (wake u v y)) (hne : c ≠ y) : c ∈ wake u v y := by
  by_contra h
  exact hne (frontier_wake_inter_mandelbrot h₁ h₂ ⟨⟨hcl, by rwa [(isOpen_wake h₁ h₂).interior_eq]⟩, hc⟩)

namespace OddPull

variable (D : OddPull n r q a b θ θ' m m')
include D

/-! ## Angles -/

lemma pow_tail (k : ℕ) : ∃ L : ℤ, (2 : ℝ) ^ (n * k + r) * a k = 2 ^ r * a 0 + L := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨L, h⟩ := ih
    refine ⟨L + 2 ^ (n * k + r) * m, ?_⟩
    rw [show n * (k + 1) + r = n + (n * k + r) by ring, D.pow_add_left, h]; push_cast; ring

/-- The angle `a_1` is not periodic: `a_0` is one of its images, and no image of `a_0` is in `(a_0, b_0)`. -/
lemma not_per_one {Q : ℕ} (hQ : 1 ≤ Q) (l : ℤ) : (2 : ℝ) ^ Q * a 1 ≠ a 1 + l := by
  intro h
  obtain ⟨j, hj⟩ := exists_period_mul (Q := Q) ⟨l, h⟩ n
  have hn := D.lim.hp
  have hle : n ≤ Q * n := Nat.le_mul_of_pos_left n hQ
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hle
  rw [hi, D.pow_add_left 0 i] at hj
  refine (D.base.off i (2 ^ i * m - j)).1 ?_
  have e : (2 : ℝ) ^ i * a 0 + ((2 ^ i * m - j : ℤ) : ℝ) = a 1 := by push_cast at hj ⊢; linarith
  rw [e]
  exact ⟨D.step_left 0, (D.lt_k 1).trans (D.step_right 0)⟩

/-! ## The wakes -/

variable (X : OddRoots a b θ θ' x c₀)
include X

lemma wake_succ (k : ℕ) : wake (a (k + 1)) (b (k + 1)) (x (k + 1)) ⊆ wake (a k) (b k) (x k) :=
  wake_subset_wake (X.left k) (X.right k) (X.left (k + 1)) (X.right (k + 1)) (D.lt_k _) (D.step_left k) (D.step_right k) (D.len_k k)

lemma wake_anti : Antitone fun k => wake (a k) (b k) (x k) := antitone_nat_of_succ_le (D.wake_succ X)

lemma wake_lim (k : ℕ) : wake θ θ' c₀ ⊆ wake (a k) (b k) (x k) :=
  wake_subset_wake (X.left k) (X.right k) X.lim X.lim' D.lim.lt (D.left_k k) (D.right_k k) (D.len_k k)

lemma data (k : ℕ) (hc : c ∈ MandelbrotSet) (hcW : c ∈ wake (a k) (b k) (x k)) :
    SideIn (a k) (b k) (a k) (b k) c ∧ SideData (a k) (b k) c ∧ TailLands c (a k) (b k) (n * k + r) q :=
  (D.pairAngles k).data_of_mem_wake (X.left k) (X.right k) hc hcW

/-- **The images `f_c^j(c)`, `1 ≤ j < n`, are not inside the pair `0`**, for `c ∈ M ∩ W_1` off `W`. -/
theorem iterate_not_side {j : ℕ} (hj : 1 ≤ j) (hjn : j < n) (hc : c ∈ MandelbrotSet) (hc1 : c ∈ wake (a 1) (b 1) (x 1)) (hcW : c ∉ wake θ θ' c₀)
    {z : ℂ} (hz : Lands c (a 0) z) : ¬ PtSide (psiU c) (a 0) (b 0) z ((fc c)^[j] c) := by
  intro hS
  have h12 := D.base.lt
  have h21 := D.base.len
  have hWo := isOpen_wake X.lim X.lim'
  have hW1 := isOpen_wake (X.left 1) (X.right 1)
  -- the images of the angles of `W_1` off `W`
  have hang : ∀ ξ : ℝ, AngleIn (a 1) (b 1) ξ → ¬ AngleIn θ θ' ξ → ¬ AngleIn (a 0) (b 0) (2 ^ j * ξ) := by
    rintro ξ ⟨l, h1, h2⟩ h3 ⟨k, h4, h5⟩
    have e : (2 : ℝ) ^ j * (ξ + l) + ((k - 2 ^ j * l : ℤ) : ℝ) = 2 ^ j * ξ + k := by push_cast; ring
    rcases le_or_gt (ξ + l) θ with h | h
    · exact D.gap_left j hj hjn _ h1.le h (k - 2 ^ j * l) (by rw [e]; exact ⟨h4, h5⟩)
    · exact D.gap_right j hj hjn _ (not_lt.1 fun h' => h3 ⟨l, h, h'⟩) h2.le (k - 2 ^ j * l) (by rw [e]; exact ⟨h4, h5⟩)
  set S : Set ℂ := {d | d ∈ MandelbrotSet ∧ d ∈ wake (a 1) (b 1) (x 1) ∧ d ∉ wake θ θ' c₀ ∧
    ∃ z, Lands d (a 0) z ∧ PtSide (psiU d) (a 0) (b 0) z ((fc d)^[j] d)} with hSdef
  have key : ∀ d ∈ S, ∀ᶠ e in 𝓝 d, (e ∈ MandelbrotSet → ∃ z, Lands e (a 0) z ∧ PtSide (psiU e) (a 0) (b 0) z ((fc e)^[j] e)) ∧
      ∀ ξ ρ : ℝ, 1 < ρ → paraRay ξ ρ = e → AngleIn (a 0) (b 0) (2 ^ j * ξ) := by
    rintro d ⟨hd, hd1, -, z, hz, φ, s₀, hs₀, hφ1, hφ2, hJ⟩
    filter_upwards [iterate_side_eventually hd h12 h21 (D.data X 0 hd (D.wake_anti X (Nat.zero_le 1) hd1)).2.1 hz j hs₀ hJ] with e ⟨h1, h2⟩
    refine ⟨fun he => ?_, fun ξ ρ hρ heξ => h2 (heξ ▸ paraRay_mem hρ) hφ1 hφ2 ξ ρ hρ heξ⟩
    obtain ⟨v, g1, -, g3⟩ := h1 he
    exact ⟨v, g1, φ, s₀, hs₀, hφ1, hφ2, g3⟩
  have hθ0 : ¬ AngleIn (a 0) (b 0) (2 ^ j * θ) := fun ⟨l, hl⟩ => D.gap_left j hj hjn θ (D.left_k 1).le le_rfl l hl
  have hSc : ∀ d ∈ S, d ≠ c₀ := by
    rintro d hd rfl
    obtain ⟨ρ, h1, hρ⟩ := ((X.lim.eventually (key d hd)).and self_mem_nhdsWithin).exists
    exact hθ0 (h1.2 θ ρ hρ rfl)
  have hSo : IsOpen S := isOpen_iff_mem_nhds.2 fun d hd => by
    have hdcl : d ∉ closure (wake θ θ' c₀) := fun h => hd.2.2.1 (mem_wake_of_mem_closure X.lim X.lim' hd.1 h (hSc d hd))
    obtain ⟨hs1, hs2, -⟩ := D.data X 1 hd.1 hd.2.1
    filter_upwards [key d hd, hW1.mem_nhds hd.2.1, isClosed_closure.isOpen_compl.mem_nhds hdcl,
      sideOn_eventually_of_mem (D.lt_k 1) (D.len_k 1) (Or.inl ⟨rfl, rfl⟩) hd.1 hs2 (Or.inl ⟨hd.1, hs1⟩)] with e h1 h2 h3 h4
    rcases h4 with ⟨heM, -⟩ | ⟨heM, ξ, ρ, hρ, heξ, hin⟩
    · exact ⟨heM, h2, fun h => h3 (subset_closure h), h1.1 heM⟩
    · refine (hang ξ hin (fun ⟨l, hl1, hl2⟩ => h3 (subset_closure ?_)) (h1.2 ξ ρ hρ heξ)).elim
      exact paraSector_subset_wake D.lim.lt D.lim.len (mem_mandelbrot_of_tendsto X.lim) ⟨(ξ + l, ρ), ⟨⟨hl1, hl2⟩, hρ⟩,
        (paraRay_add_int ξ l hρ).trans heξ⟩
  have hSf : (frontier S).Finite := by
    refine ((finite_misiurewicz (j + r) D.base.hp).insert (x 1)).subset fun d hd => ?_
    rw [hSo.frontier_eq] at hd
    have hdM : d ∈ MandelbrotSet := isClosed_mandelbrot.closure_subset (closure_mono (fun e (he : e ∈ S) => he.1) hd.1)
    by_cases hdx : d = x 1
    · exact Or.inl hdx
    refine Or.inr ?_
    have hd1 := mem_wake_of_mem_closure (X.left 1) (X.right 1) hdM (closure_mono (fun e (he : e ∈ S) => he.2.1) hd.1) hdx
    have hdW : d ∉ wake θ θ' c₀ := fun h => by
      obtain ⟨e, he1, he2⟩ := mem_closure_iff.1 hd.1 _ hWo h
      exact he2.2.2.1 he1
    obtain ⟨hs1, hs2, α, hα, -, hrep⟩ := D.data X 0 hdM (D.wake_anti X (Nat.zero_le 1) hd1)
    obtain ⟨z, z₁, z₂, -⟩ := sideIn_iff_ptSide.1 hs1
    have l₁ : Lands d (a 0) z := tendsto_dynRay_of_extRay z₁
    have l₂ : Lands d (b 0) z := tendsto_dynRay_of_extRay z₂
    have hdK : (fc d)^[j] d ∈ K d := by
      have : ∀ i : ℕ, (fc d)^[i] d ∈ K d := fun i => by
        induction i with
        | zero => exact critical_value_mem_K hdM
        | succ i ih => rw [Function.iterate_succ_apply']; exact fc_mem_K_iff.2 ih
      exact this j
    by_cases hg : (fc d)^[j] d ∈ rayGraph (psiU d) (a 0) (b 0) z
    · -- `f^j(d)` is the landing point, which falls on a cycle
      have e := rayGraph_inter_K hdM hg hdK
      obtain ⟨l, hl⟩ := D.base.per₁
      rw [mul_zero, zero_add] at hα
      have h1 : (fc d)^[r] z = α := tendsto_nhds_unique (l₁.iterate hdM r) hα
      have h2 := iterate_fixed_of_landing hdM hl hα
      show (fc d)^[j + r + q] d = (fc d)^[j + r] d
      rw [show j + r + q = q + (r + j) by ring, add_comm j r, Function.iterate_add_apply, Function.iterate_add_apply (fc d) r j, e, h1, h2]
    · exfalso
      rcases side_or_opposite hdM h12 h21 l₁ l₂ hg with h | h
      · exact hd.2 ⟨hdM, hd1, hdW, z, l₁, h⟩
      · obtain ⟨φ, s₀, hs₀, hφ1, hφ2, hJ⟩ := h
        rw [rayGraph_opposite] at hJ
        obtain ⟨e, he1, he2⟩ := mem_closure_iff_nhds.1 hd.1 _ (iterate_side_eventually hdM h12 h21 hs2 l₁ j hs₀ hJ)
        obtain ⟨v, g1, g2, g3⟩ := he1.1 he2.1
        obtain ⟨z', hz', hS'⟩ := he2.2.2.2
        obtain rfl := tendsto_nhds_unique g1 hz'
        exact not_side_opposite he2.1 h12 h21 g1 g2 hS' ⟨φ, s₀, hs₀, hφ1, hφ2, by rwa [rayGraph_opposite]⟩
  have h0 := eq_empty_of_finite_frontier hSo (isCompact_mandelbrot.isBounded.subset fun e (he : e ∈ S) => he.1) hSf
  have : c ∈ S := ⟨hc, hc1, hcW, z, hz, hS⟩
  rw [h0] at this
  exact this

/-- **In the intersection of the wakes the rays `θ`, `θ'` land together.** -/
theorem land_together (hc : c ∈ MandelbrotSet) (hcW : ∀ k, c ∈ wake (a k) (b k) (x k)) {w w' : ℂ} (hw : Lands c θ w) (hw' : Lands c θ' w') :
    w = w' := by
  by_cases hW : c ∈ wake θ θ' c₀
  · obtain ⟨v, -, -, h1, h2, -⟩ := (D.lim.data_of_mem_wake X.lim X.lim' hc hW).1
    exact (tendsto_nhds_unique hw h1).trans (tendsto_nhds_unique h2 hw')
  have hn := D.lim.hp
  choose z z₁ z₂ hz using fun k => sideIn_iff_ptSide.1 (D.data X (k + 1) hc (hcW (k + 1))).1
  have l₁ : ∀ k, Lands c (a (k + 1)) (z k) := fun k => tendsto_dynRay_of_extRay (z₁ k)
  have l₂ : ∀ k, Lands c (b (k + 1)) (z k) := fun k => tendsto_dynRay_of_extRay (z₂ k)
  have hit : ∀ k, (fc c)^[n * k] (z k) = z 0 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      have := tendsto_nhds_unique ((l₁ (k + 1)).iterate hc n) (tendsto_dynRay_add_int m (D.rec_left (k + 1)) (l₁ k))
      rw [mul_add, mul_one, Function.iterate_add_apply, this, ih]
  -- the point `z_0` is not periodic
  have hnp : ∀ N, 1 ≤ N → (fc c)^[N] (z 0) ≠ z 0 := fun N hN hper => by
    obtain ⟨l, hl⟩ := (D.pairAngles 1).per₁
    obtain ⟨α, hα, -, hrep⟩ := (D.data X 1 hc (hcW 1)).2.2
    have hfix := iterate_fixed_of_landing hc hl hα
    have e : (fc c)^[n * 1 + r] (z 0) = α := tendsto_nhds_unique ((l₁ 0).iterate hc _) hα
    obtain ⟨Q, hQ, l', hl'⟩ := per_of_lands_periodic hc D.base.hp hl (l₁ 0) hN hper fun i h0 => by
      set t := n * 1 + r with ht
      have h1 : t ≤ N * t := Nat.le_mul_of_pos_left t hN
      have h2 : (fc c)^[i + (N * t - t)] α = 0 := by
        rw [← e, ← Function.iterate_add_apply, show i + (N * t - t) + t = i + N * t by omega, Function.iterate_add_apply, Function.iterate_mul,
          Function.iterate_fixed hper, h0]
      refine deriv_iterate_ne_zero D.base.hp hfix (fun h => by rw [h, norm_zero] at hrep; linarith) (i + (N * t - t) + 1) ?_
      exact (MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c α _).2 ⟨_, Nat.lt_succ_self _, h2⟩
    exact D.not_per_one hQ l' hl'
  have N : PairNest c n (fun k => a (k + 1)) (fun k => b (k + 1)) z θ θ' m m' :=
    ⟨hc, hn, D.left_k 1, D.lim.lt.le, D.right_k 1, D.len_k 1, fun k => D.rec_left (k + 1), fun k => D.rec_right (k + 1), D.per, D.per', l₁, l₂,
      fun k e => hnp (n * (k + 1)) (Nat.mul_pos hn k.succ_pos) (by have := hit (k + 1); rwa [e] at this)⟩
  refine N.limits_land_together ?_ hw hw'
  rintro j hj ⟨hin, hout⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hout
    exact not_side_opposite hc (D.lt_k (k + 1)) (D.len_k (k + 1)) (l₁ k) (l₂ k) (hz k) hk
  · obtain ⟨v, v₁, v₂, -⟩ := sideIn_iff_ptSide.1 (D.data X 0 hc (hcW 0)).1
    exact D.iterate_not_side X hj0 hj hc (hcW 1) hW (tendsto_dynRay_of_extRay v₁)
      (PtSide.mono (isInvBottcher_psiU hc) hc (D.step_left 0) (D.step_right 0) (D.len_k 0) (z₁ 0) (z₂ 0) v₂ hin)

/-! ## The roots of the wakes -/

variable (hex : ∀ i : ℕ, (∃ j : ℤ, (2 : ℝ) ^ i * θ = θ + j) → n ∣ i) (horb : ∀ (j : ℕ) (l : ℤ), θ' ≠ 2 ^ j * θ + l)

omit X in
include horb in
/-- **The parameter rays `a_k`, `θ`, `θ'` do not land at one point.** -/
theorem false_of_common_root {y : ℂ} {k : ℕ} (h : Tendsto (paraRay (a k)) (𝓝[>] 1) (𝓝 y)) (h₁ : Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 y))
    (h₂ : Tendsto (paraRay θ') (𝓝[>] 1) (𝓝 y)) : False := by
  have hn := D.lim.hp
  have hy := mem_mandelbrot_of_tendsto h
  have P := D.pairAngles k
  have hq := P.hp
  set t := n * k + r with ht
  obtain ⟨z, hz, hfix, hd⟩ := rayAccum_periodic_parabolic hn D.per (mem_rayAccum_of_tendsto h₁)
  obtain ⟨z', hz', hfix', hd'⟩ := rayAccum_periodic_parabolic hn D.per' (mem_rayAccum_of_tendsto h₂)
  obtain ⟨l, hl⟩ := P.per₁
  obtain ⟨u, hu, hufix, hge⟩ := dynRay_lands_periodic hy hq hl
  rcases hge.lt_or_eq with hrep | h1
  · -- `y` would be a Misiurewicz parameter
    have hd1 : Lands y (a k) y := dynRay_lands_at_paraRay_landing hq (m := l) (by rw [pow_add, mul_assoc, mul_left_comm]; exact hl) h hu hrep
    have e : (fc y)^[t] y = u := tendsto_nhds_unique (hd1.iterate hy t) hu
    obtain ⟨z₁, g1, -, g3⟩ := exists_landing_repelling_of_preperiodic hy hq (k := t)
      (by rw [add_comm, Function.iterate_add_apply, e, hufix]) hn D.per
    rw [tendsto_nhds_unique g1 hz, hd, norm_one] at g3
    exact lt_irrefl _ g3
  have hud := dynRay_deriv_eq_one hy hq hl hu hufix h1.symm
  -- one parabolic cycle
  obtain ⟨e, rfl⟩ := parabolic_same_cycle hn hfix hd hfix' hd'
  have hnq : 1 ≤ n * q := Nat.mul_pos hn hq
  obtain ⟨f, rfl⟩ := parabolic_same_cycle hnq (by rw [Function.iterate_mul]; exact Function.iterate_fixed hfix q)
    (by rw [norm_deriv_iterate_mul hfix, hd, one_pow]) (by rw [mul_comm, Function.iterate_mul]; exact Function.iterate_fixed hufix n)
    (by rw [mul_comm, norm_deriv_iterate_mul hufix, hud, one_pow])
  have R := rayPortrait_of_cycle hy hn hq hfix (by rw [hd]; exact one_ne_zero)
  have hθ : ∃ j : ℤ, (2 : ℝ) ^ (n * q) * θ = θ + j := exists_period_mul ⟨m, D.per⟩ q
  have hθ' : ∃ j : ℤ, (2 : ℝ) ^ (n * q) * θ' = θ' + j := exists_period_mul ⟨m', D.per'⟩ q
  have hs : ∃ j : ℤ, (2 : ℝ) ^ (n * q) * (2 ^ t * a k) = 2 ^ t * a k + j := by rw [mul_comm n q]; exact exists_period_mul ⟨l, hl⟩ n
  have hzS : z ∈ {w | ∃ i : ℕ, (fc y)^[i] z = w} := ⟨0, rfl⟩
  -- a ray of the orbit of `θ'` at `z`
  have hle : e ≤ n * e := Nat.le_mul_of_pos_left e hn
  have hφ : Lands y (2 ^ (n * e - e) * θ') z := by
    have h3 := Lands.iterate hy hz' (n * e - e)
    rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hle, Function.iterate_mul, Function.iterate_fixed hfix] at h3
  obtain ⟨g, hg⟩ := exists_period_mul (Q := n) ⟨m', D.per'⟩ e
  have hne : ∀ i : ℤ, 2 ^ (n * e - e) * θ' ≠ θ + i := fun i h3 => horb e (2 ^ e * i - g) (by
    have h4 : (2 : ℝ) ^ (n * e) = 2 ^ e * 2 ^ (n * e - e) := by rw [← pow_add]; congr 1; omega
    rw [h4, mul_assoc, h3] at hg
    push_cast; linarith)
  have G := R.gapPortrait hzS (θ := θ) (θ' := 2 ^ (n * e - e) * θ') ⟨hθ, hz⟩ ⟨by
    obtain ⟨j, hj⟩ := hθ'
    exact ⟨2 ^ (n * e - e) * j, by push_cast; linear_combination (2 : ℝ) ^ (n * e - e) * hj⟩, hφ⟩ hne
  -- `θ` or `θ'` would be an image of `a_k`
  have fin : ∀ {ϑ : ℝ} {M : ℤ}, (2 : ℝ) ^ n * ϑ = ϑ + M → a k < ϑ → ϑ < b k → ∀ (j : ℕ) (i : ℤ), 2 ^ t * a k ≠ 2 ^ j * ϑ + i := by
    intro ϑ M hϑ g1 g2 j i h3
    obtain ⟨g, hg⟩ := exists_period_mul (Q := n) ⟨M, hϑ⟩ j
    have h5 : j ≤ n * j := Nat.le_mul_of_pos_left j hn
    have h4 : (2 : ℝ) ^ (n * j) = 2 ^ (n * j - j) * 2 ^ j := by rw [← pow_add]; congr 1; omega
    refine (P.off (n * j - j + t) (-(2 ^ (n * j - j) * i + g))).1 ?_
    have e : (2 : ℝ) ^ (n * j - j + t) * a k + ((-(2 ^ (n * j - j) * i + g) : ℤ) : ℝ) = ϑ := by
      rw [pow_add, mul_assoc, h3]; push_cast; rw [h4] at hg; linear_combination hg
    rw [e]; exact ⟨g1, g2⟩
  rcases G.two_orbits hzS ⟨e, rfl⟩ ⟨f, rfl⟩ (θ₁ := θ) (θ₂ := θ') (θ₃ := 2 ^ t * a k) ⟨hθ, hz⟩ ⟨hθ', hz'⟩ ⟨hs, hu⟩ with ⟨j, i, h3⟩ | ⟨j, i, h3⟩ | ⟨j, i, h3⟩
  · exact horb j i h3
  · exact fin D.per (D.left_k k) (D.lim.lt.trans (D.right_k k)) j i h3
  · exact fin D.per' ((D.left_k k).trans D.lim.lt) (D.right_k k) j i h3

include horb

/-- The root `c₀` is in all the wakes. -/
lemma mem_wake_root (k : ℕ) : c₀ ∈ wake (a k) (b k) (x k) :=
  mem_wake_of_tendsto (X.left k) (X.right k) (D.lt_k k) (D.len_k k) ⟨D.left_k k, D.lim.lt.trans (D.right_k k)⟩ X.lim
    fun e => D.false_of_common_root horb (X.left k) (e ▸ X.lim) (e ▸ X.lim')

/-- **From some `K` on the roots `x_k` are in the wake `W_0`.** -/
theorem exists_shift : ∃ K, ∀ k, x (K + k) ∈ wake (a 0) (b 0) (x 0) := by
  have hxcl : ∀ k, x k ∈ closure (wake (a k) (b k) (x k)) := fun k => root_mem_closure_wake (X.left k) (D.lt_k k) (D.len_k k)
  have hxM : ∀ k, x k ∈ MandelbrotSet := fun k => mem_mandelbrot_of_tendsto (X.left k)
  by_cases h : ∃ K, x K ≠ x 0
  · obtain ⟨K, hK⟩ := h
    have h1 := mem_wake_of_mem_closure (X.left 0) (X.right 0) (hxM K) (closure_mono (D.wake_anti X (Nat.zero_le K)) (hxcl K)) hK
    refine ⟨K, fun k => ?_⟩
    by_cases h2 : x (K + k) = x K
    · rw [h2]; exact h1
    · exact D.wake_anti X (Nat.zero_le K) (mem_wake_of_mem_closure (X.left K) (X.right K) (hxM _)
        (closure_mono (D.wake_anti X (Nat.le_add_right K k)) (hxcl _)) h2)
  · exfalso
    push Not at h
    have hI := outer_fibre_of_finite X.left X.right (fun i j hij => inter_subset_inter_right _ (closure_mono (D.wake_anti X hij))) D.lim.hp D.lim.lt
      D.lim.len D.per D.per' (D.lim.odd D.per D.per') X.lim X.lim' (fun k => subset_closure (D.mem_wake_root X horb k)) (finite_singleton (x 0))
      fun c hc hcl hne w w' hw hw' => D.land_together X hc (fun k => mem_wake_of_mem_closure (X.left k) (X.right k) hc (hcl k)
        (by rw [h k]; exact hne)) hw hw'
    have h0 : x 0 ∈ ({c₀} : Set ℂ) := by
      rw [← hI]
      refine mem_iInter.2 fun k => ⟨⟨hxM 0, ?_⟩, fun h => wake_subset_compl (D.wake_lim X 0 h) (Or.inl rfl)⟩
      have h1 := hxcl k
      rw [h k] at h1 ⊢
      exact h1
    have h0 : x 0 = c₀ := h0
    exact D.false_of_common_root horb (X.left 0) (h0 ▸ X.lim) (h0 ▸ X.lim')

omit horb in
/-- A root in `W_0` falls on a repelling cycle. -/
lemma tail_root {k : ℕ} (hk : x k ∈ wake (a 0) (b 0) (x 0)) (i : ℕ) : ∃ α, Lands (x k) (2 ^ (n * i + r) * a i) α ∧ 1 < ‖deriv ((fc (x k))^[q]) α‖ := by
  obtain ⟨α, hα, -, hrep⟩ := (D.data X 0 (mem_mandelbrot_of_tendsto (X.left k)) hk).2.2
  rw [mul_zero, zero_add] at hα
  obtain ⟨L, hL⟩ := D.pow_tail i
  exact ⟨α, tendsto_dynRay_add_int L hL hα, hrep⟩

omit horb in
lemma root_ne_succ {k : ℕ} (hk : x k ∈ wake (a 0) (b 0) (x 0)) : x (k + 1) ≠ x k := by
  intro e
  have hM := mem_mandelbrot_of_tendsto (X.left k)
  have land : ∀ i, Tendsto (paraRay (a i)) (𝓝[>] 1) (𝓝 (x k)) → Lands (x k) (a i) (x k) := fun i hi => by
    obtain ⟨α, hα, hrep⟩ := D.tail_root X hk i
    obtain ⟨l, hl⟩ := (D.pairAngles i).per₁
    exact dynRay_lands_at_paraRay_landing D.base.hp (m := l) (by rw [pow_add _ _ q, mul_assoc, mul_left_comm]; exact hl) hi hα hrep
  have d1 := land k (X.left k)
  have d2 := land (k + 1) (e ▸ X.left (k + 1))
  have e1 : (fc (x k))^[n] (x k) = x k := tendsto_nhds_unique (d2.iterate hM n) (tendsto_dynRay_add_int m (D.rec_left k) d1)
  obtain ⟨α, hα, hrep⟩ := D.tail_root X hk k
  obtain ⟨l, hl⟩ := (D.pairAngles k).per₁
  refine iterate_ne_self_of_repelling D.base.hp (iterate_fixed_of_landing hM hl hα) (tendsto_nhds_unique (d1.iterate hM (n * k + r)) hα) hrep (n - 1) ?_
  rwa [Nat.sub_add_cancel D.lim.hp]

/-! ## The theorem -/

include hex

/-- **`c₀` is a primitive root of period `n`.** -/
theorem exists_primRoot : ∃ z₀, PrimRoot c₀ z₀ n θ θ' m := by
  have hn := D.lim.hp
  have hM := mem_mandelbrot_of_tendsto X.lim
  obtain ⟨z, hz, hfix, hd⟩ := rayAccum_periodic_parabolic hn D.per (mem_rayAccum_of_tendsto X.lim)
  obtain ⟨z', hz', -, -⟩ := rayAccum_periodic_parabolic hn D.per' (mem_rayAccum_of_tendsto X.lim')
  obtain rfl := D.land_together X hM (D.mem_wake_root X horb) hz hz'
  exact ⟨z, hn, minimalPeriod_of_two_rays hM hn hfix (by rw [hd]; exact one_ne_zero) ⟨m, D.per⟩ hex ⟨m', D.per'⟩ horb hz hz', hd, D.lim.lt, D.lim.len,
    D.per, ⟨m', D.per'⟩, hex, hz, hz', X.lim, X.lim'⟩

omit hex in
/-- The nest of the wakes from a certain index on. -/
theorem exists_shift_wakeNest : ∃ K, (∀ k, x (K + k) ∈ wake (a 0) (b 0) (x 0)) ∧
    WakeNest n (fun k => a (K + k)) (fun k => b (K + k)) (fun k => x (K + k)) := by
  obtain ⟨K, hK⟩ := D.exists_shift X horb
  exact ⟨K, hK,
    { land_left := fun k => X.left _
      land_right := fun k => X.right _
      ne := fun k => D.root_ne_succ X (hK k)
      sub := fun k => D.wake_succ X (K + k)
      side := fun k c hc hcW => (D.data X _ hc hcW).1
      data := fun k c hc hcW => (D.data X _ hc hcW).2.1
      chain := fun k c hc hcW i _ => by
        obtain ⟨w, w₁, w₂, -⟩ := sideIn_iff_ptSide.1 (D.data X _ hc hcW).1
        exact ⟨_, Lands.iterate hc (tendsto_dynRay_of_extRay w₁) i, Lands.iterate hc (tendsto_dynRay_of_extRay w₂) i⟩ }⟩

omit hex in
/-- **The only parameter in all the wakes off `W` is `c₀`.** -/
theorem root_fibre {K : ℕ} (W : WakeNest n (fun k => a (K + k)) (fun k => b (K + k)) (fun k => x (K + k))) :
    ⋂ k, (MandelbrotSet ∩ closure (wake (a (K + k)) (b (K + k)) (x (K + k)))) \ wake θ θ' c₀ = {c₀} :=
  W.outer_fibre D.lim.hp D.lim.lt D.lim.len D.per D.per' (D.lim.odd D.per D.per') X.lim X.lim' (fun _ => D.mem_wake_root X horb _)
    fun _ hc hcW _ _ hw hw' => D.land_together X hc (fun k => D.wake_anti X (Nat.le_add_left k K) (hcW k)) hw hw'

omit hex in
/-- A parameter in all the wakes is `c₀` or in `W`. -/
theorem eq_root_or_mem_wake (hc : c ∈ MandelbrotSet) (hcW : ∀ k, c ∈ wake (a k) (b k) (x k)) : c = c₀ ∨ c ∈ wake θ θ' c₀ := by
  obtain ⟨K, -, W⟩ := D.exists_shift_wakeNest X horb
  by_cases h : c ∈ wake θ θ' c₀
  · exact Or.inr h
  · exact Or.inl ((D.root_fibre X horb W).subset (mem_iInter.2 fun k => ⟨⟨hc, subset_closure (hcW _)⟩, h⟩))

/-- **Small connected neighbourhoods at `c₀`.** -/
theorem exists_open_connected {ε : ℝ} (hε : 0 < ε) : ∃ U : Set ℂ, IsOpen U ∧ c₀ ∈ U ∧ IsConnected (U ∩ MandelbrotSet) ∧ U ⊆ ball c₀ ε := by
  obtain ⟨z₀, R⟩ := D.exists_primRoot X hex horb
  obtain ⟨K, hK, W⟩ := D.exists_shift_wakeNest X horb
  have h0 : ∀ k, c₀ ∈ wake (a (K + k)) (b (K + k)) (x (K + k)) := fun k => D.mem_wake_root X horb _
  have hI := D.root_fibre X horb W
  refine R.exists_open_connected_of_nest W.land_left W.land_right h0 (fun ε hε => W.outer_shrink X.lim X.lim' hI hε)
    (fun c hc hcW w w' hw hw' => D.land_together X hc (fun k => D.wake_lim X k hcW) hw hw') (fun k => ?_) hε
  obtain ⟨α, hα, hrep⟩ := D.tail_root X (hK k) (K + k)
  obtain ⟨l, hl⟩ := (D.pairAngles (K + k)).per₁
  exact goodParam_of_tail D.base.hp hl (X.left _) hα hrep

omit X in
/-- **Lemma T at a primitive root, from angles alone.** Let `(a_k, b_k)` be the pull-backs of a characteristic pair along a characteristic pair `(θ, θ')` of
angles of the period `n`, with any winding (`OddPull`), let `θ` have the exact period `n`, and let `θ'` be not in its orbit. Then the parameter rays `θ`,
`θ'` land at one parameter `c₀`, `f_{c₀}` has a cycle of the exact period `n` with the multiplier `1`, and Lemma T holds at `c₀`. -/
theorem nonempty_parameterRealization_of_angles : ∃ c₀, Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 c₀) ∧ Tendsto (paraRay θ') (𝓝[>] 1) (𝓝 c₀) ∧
    (∃ z₀, Function.minimalPeriod (fc c₀) z₀ = n ∧ deriv ((fc c₀)^[n]) z₀ = 1) ∧
    ∀ β : MLC.Research.ReturnBudget, Nonempty (MLC.Research.ParameterRealization MandelbrotSet c₀ β) := by
  obtain ⟨x, c₀, hx, h, -⟩ := D.exists_roots
  have X : OddRoots a b θ θ' x c₀ := ⟨fun k => (hx k).1, fun k => (hx k).2, h.1, h.2⟩
  obtain ⟨z₀, R⟩ := D.exists_primRoot X hex horb
  exact ⟨c₀, h.1, h.2, ⟨z₀, R.hmin, R.mult⟩, fun β =>
    MLC.Research.nonempty_parameterRealization_of_openBasis (fun _ hε => D.exists_open_connected X hex horb hε) β⟩

end OddPull

end

end MLC.Quadratic
