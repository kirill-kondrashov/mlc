import Mlc.Research.BoundedWindows

/-!
# Where the published criteria sit among the fast words

`BoundedWindows.lean` reduces Lemma G (and Lemmas VT1, VG2) to the *fast* towers: those in which,
for a window length `m`, every window of `m` consecutive relative periods contains a large period
from some level on. This file puts the published criteria for satellite parameters of unbounded
type on that map, and shows that a very simple tower, the periods `k + 2`, lies in the fast part
and outside all of them.

**The published criteria, as predicates on the relative periods** (`rel k = q_k`, the denominator
of the rotation number at the level `k`; the encodings are this file's reading of the statements).

* *Quadratic growth* (Cheraghi–Shishikura, arXiv:1509.07843, Theorem D). For the sequences with
  `b_{1,1} ≥ N`, `b_{i,j+1} ≥ b_{i,j}²` and `b_{i+1,1} ≥ q_i²` the parameter pieces have diameter
  `≤ C λⁿ` and `M` is locally connected at `c`. Since `q_{i+1} ≥ b_{i+1,1}`, membership gives
  `q_{i+1} ≥ q_i²` at every level, which is `QuadGrowthTail` (a finite prefix does not matter:
  tuning identifies the copy with `M`).
* *Levin, Theorem 1(2)* (arXiv:0710.4406): along a subsequence of satellite renormalizations with
  absolute periods `n_m`, `limsup log q_m / n_m > 0` gives local connectivity of `M` at `c`.
  This is `LevinGrowth`, with `n_m = period 0 m`: the relative period is exponential in the
  absolute period at infinitely many levels. It is of the form "infinitely often fast" of
  `FastSatellite.lean`, with the threshold `exp(−ε·period)` of the prefix.
* *Levin, Theorem 2* (rotation numbers `±1/q_m`): `limsup |t_{m+1}|^{1/q_m} < 1` is
  `log q_{m+1} ≥ ε q_m` at every level from some level on, `LevinExpTail`.

**What is proved.**

* `lt_period_of_not_hasBoundedWindows`: if no window of length `m ≥ 1` is bounded infinitely
  often, the geometric mean of the relative periods tends to infinity, `L ^ n < period 0 n` for
  every `L` from some `n` on. Contrapositively, a geometric mean bounded along a subsequence gives
  bounded windows (`hasBoundedWindows_of_frequently_period_le_pow`), so the criterion on
  geometric means of `aPrioriBounds_of_period_bound` is contained in the window criterion
  (`aPrioriBounds_of_geometric_mean`).
* `quadGrowthTail_not_hasBoundedWindows`: the quadratic-growth towers are fast.
* `exists_fast_tower_outside_published`: the tower `rel k = k + 2` (rotation numbers `1/(k+2)`,
  all satellite) is fast, so it has an infinite geometric mean, and it has neither quadratic
  growth, nor Levin's growth at infinitely many levels, nor Levin's exponential tail.

**What this means for Problem 4.3.** The part of the class of unbounded satellite type that none
of the published criteria and none of the reductions of `BoundedWindows.lean` reaches is not
empty and not exotic: it contains polynomial growth of the denominators. The window-local
constants would give a priori bounds there only with a rate that the source does not state
(`ROADMAP.md`, the section on bounded windows).
-/

namespace MLC.Research

open Filter Finset

noncomputable section

namespace WidthTower

variable (T : WidthTower)

/-- **Quadratic growth** of the denominators from some level on (the condition
`b_{i+1,1} ≥ q_i²` of Cheraghi–Shishikura, Theorem D, which gives `q_{i+1} ≥ q_i²`). -/
def QuadGrowthTail : Prop := ∃ n₀ : ℕ, ∀ k, n₀ ≤ k → T.rel k ^ 2 ≤ T.rel (k + 1)

/-- **Levin's growth condition** (Theorem 1(2) of arXiv:0710.4406): at infinitely many satellite
levels `m` the logarithm of the relative period is at least `ε` times the absolute period
`n_m = period 0 m`. -/
def LevinGrowth : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ m in atTop,
    T.kind m = LevelKind.satellite ∧ ε * (T.period 0 m : ℝ) ≤ Real.log (T.rel m)

/-- **Levin's exponential tail** (Theorem 2 of arXiv:0710.4406 for rotation numbers `±1/q`):
`log q_{m+1} ≥ ε q_m` from some level on. -/
def LevinExpTail : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ m, n₀ ≤ m → ε * (T.rel m : ℝ) ≤ Real.log (T.rel (m + 1))

variable {T}

/-- A tower whose relative periods tend to infinity has no bounded window. -/
theorem not_hasBoundedWindows_of_tendsto {m : ℕ} (hm : 1 ≤ m)
    (h : ∀ P : ℕ, ∀ᶠ k in atTop, P < T.rel k) : ¬ T.HasBoundedWindows m := by
  rintro ⟨P, hP⟩
  obtain ⟨k, hk1, hk2⟩ := (hP.and_eventually (h P)).exists
  have := hk1 0 (by omega)
  simp only [Nat.add_zero] at this
  omega

/-- Quadratic growth makes the relative periods tend to infinity. -/
theorem tendsto_rel_of_quadGrowthTail (h : T.QuadGrowthTail) :
    ∀ P : ℕ, ∀ᶠ k in atTop, P < T.rel k := by
  obtain ⟨n₀, hn⟩ := h
  have key : ∀ j, j + 2 ≤ T.rel (n₀ + j) := by
    intro j
    induction j with
    | zero => simpa using T.two_le n₀
    | succ j ih =>
      have h1 := hn (n₀ + j) (Nat.le_add_right _ _)
      have h2 : (j + 2) ^ 2 ≤ T.rel (n₀ + j) ^ 2 := Nat.pow_le_pow_left ih 2
      have h3 : j + 1 + 2 ≤ (j + 2) ^ 2 := by nlinarith
      calc j + 1 + 2 ≤ (j + 2) ^ 2 := h3
        _ ≤ T.rel (n₀ + j) ^ 2 := h2
        _ ≤ T.rel (n₀ + j + 1) := h1
  intro P
  filter_upwards [eventually_ge_atTop (n₀ + P)] with k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right n₀ P) hk)
  have := key j
  omega

/-- **The towers of quadratic growth are fast.** -/
theorem quadGrowthTail_not_hasBoundedWindows {m : ℕ} (hm : 1 ≤ m) (h : T.QuadGrowthTail) :
    ¬ T.HasBoundedWindows m :=
  not_hasBoundedWindows_of_tendsto hm (tendsto_rel_of_quadGrowthTail h)

/-- **Fast towers have an infinite geometric mean.** If no window of `m ≥ 1` relative periods
is bounded infinitely often, then for every `L` the period of the level `n` exceeds `L ^ n` from
some `n` on: among `n` levels, a proportion at least `1/m` of disjoint blocks each carry a period
above any given bound. -/
theorem lt_period_of_not_hasBoundedWindows {m : ℕ} (hm : 1 ≤ m) (h : ¬ T.HasBoundedWindows m)
    (L : ℕ) : ∀ᶠ n in atTop, L ^ n < T.period 0 n := by
  set c : ℕ := L + 1 with hc
  set P : ℕ := c ^ (2 * m) with hP
  have hbig : ∀ᶠ k in atTop, ∃ j < m, P < T.rel (k + j) := by
    by_contra hcon
    exact h ⟨P, by simpa only [Filter.not_eventually, not_exists, not_and, not_lt] using hcon⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hbig
  have hrel1 : ∀ j, 1 ≤ T.rel j := fun j => le_trans (by norm_num) (T.two_le j)
  have hper : ∀ n, T.period 0 n = ∏ j ∈ range n, T.rel j := fun n => by
    simp [WidthTower.period]
  have hper1 : ∀ n, 1 ≤ T.period 0 n := fun n =>
    le_trans (Nat.one_le_two_pow) (T.two_pow_le_period 0 n)
  have claim : ∀ s : ℕ, P ^ s ≤ T.period 0 (N + s * m) := by
    intro s
    induction s with
    | zero => simpa using hper1 N
    | succ s ih =>
      have hsplit : T.period 0 (N + (s + 1) * m) =
          T.period 0 (N + s * m) * ∏ x ∈ range m, T.rel (N + s * m + x) := by
        rw [hper, hper, show N + (s + 1) * m = (N + s * m) + m by ring, Finset.prod_range_add]
      obtain ⟨j, hj, hjP⟩ := hN (N + s * m) (Nat.le_add_right _ _)
      have hone : P ≤ ∏ x ∈ range m, T.rel (N + s * m + x) :=
        le_trans hjP.le (Finset.single_le_prod' (f := fun x => T.rel (N + s * m + x))
          (fun x _ => hrel1 _) (Finset.mem_range.2 hj))
      rw [hsplit, pow_succ]
      exact Nat.mul_le_mul ih hone
  have hmono : ∀ a b, a ≤ b → T.period 0 a ≤ T.period 0 b := by
    intro a b hab
    rw [hper, hper]
    exact Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_subset_range.2 hab)
      (fun j _ _ => hrel1 j)
  filter_upwards [eventually_ge_atTop (2 * N + 2 * m + 1)] with n hn
  set s := (n - N) / m with hs
  have hs1 : s * m ≤ n - N := Nat.div_mul_le_self _ _
  have hs2 : n - N < s * m + m := Nat.lt_div_mul_add (by omega)
  have h2ms : n ≤ 2 * m * s := by
    have : 2 * m * s = 2 * (s * m) := by ring
    omega
  calc L ^ n < c ^ n := Nat.pow_lt_pow_left (by omega) (by omega)
    _ ≤ c ^ (2 * m * s) := Nat.pow_le_pow_right (by omega) h2ms
    _ = P ^ s := by rw [hP, ← pow_mul]
    _ ≤ T.period 0 (N + s * m) := claim s
    _ ≤ T.period 0 n := hmono _ _ (by omega)

/-- A geometric mean of the relative periods bounded along a subsequence gives bounded windows,
whatever the length `m ≥ 1` of the window. -/
theorem hasBoundedWindows_of_frequently_period_le_pow {m : ℕ} (hm : 1 ≤ m) {L : ℕ}
    (h : ∃ᶠ n in atTop, T.period 0 n ≤ L ^ n) : T.HasBoundedWindows m := by
  by_contra hb
  obtain ⟨n, hn, hlt⟩ := (h.and_eventually (lt_period_of_not_hasBoundedWindows hm hb L)).exists
  exact absurd hn (not_le.2 hlt)

/-- **The window criterion contains the criterion on geometric means.** Given the linear
dichotomy and the window-local growth, a geometric mean of the relative periods bounded along a
subsequence gives a priori bounds. -/
theorem aPrioriBounds_of_geometric_mean {m : ℕ} (hm : 1 ≤ m) (hD : T.LinearDichotomy)
    (hG : T.WindowGrowth m) {L : ℕ} (h : ∃ᶠ n in atTop, T.period 0 n ≤ L ^ n) :
    T.APrioriBounds :=
  aPrioriBounds_of_frequently_bounded_window hD hG
    (hasBoundedWindows_of_frequently_period_le_pow hm h)

end WidthTower

/-- The tower with relative periods `k + 2`: the rotation numbers `1/(k + 2)`, all satellite. -/
def polyTower : WidthTower where
  rel k := k + 2
  two_le k := by omega
  kind _ := LevelKind.satellite
  width _ := 1
  width_pos _ := one_pos

theorem polyTower_tendsto : ∀ P : ℕ, ∀ᶠ k in atTop, P < polyTower.rel k := fun P => by
  filter_upwards [eventually_ge_atTop P] with k hk
  show P < k + 2
  omega

theorem polyTower_not_quadGrowthTail : ¬ polyTower.QuadGrowthTail := by
  rintro ⟨n₀, hn⟩
  have := hn n₀ le_rfl
  change (n₀ + 2) ^ 2 ≤ n₀ + 1 + 2 at this
  nlinarith [sq_nonneg n₀]

theorem polyTower_not_levinGrowth : ¬ polyTower.LevinGrowth := by
  rintro ⟨ε, hε, hfr⟩
  have hev : ∀ᶠ m : ℕ in atTop, Real.log ((m : ℝ) + 2) < ε * (2 : ℝ) ^ m := by
    have h1 := (tendsto_pow_const_div_const_pow_of_one_lt 1
      (by norm_num : (1 : ℝ) < 2)).eventually (gt_mem_nhds (half_pos hε))
    filter_upwards [h1, eventually_ge_atTop 1] with m hm1 hm2
    have h2pos : (0 : ℝ) < 2 ^ m := by positivity
    rw [pow_one, div_lt_iff₀ h2pos] at hm1
    have hm3 : (1 : ℝ) ≤ m := by exact_mod_cast hm2
    calc Real.log ((m : ℝ) + 2) ≤ (m : ℝ) + 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = m + 1 := by ring
      _ < ε * 2 ^ m := by nlinarith
  obtain ⟨m, ⟨-, hm1⟩, hm2⟩ := (hfr.and_eventually hev).exists
  have h2 : ε * (2 : ℝ) ^ m ≤ ε * (polyTower.period 0 m : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast polyTower.two_pow_le_period 0 m) hε.le
  have h3 : Real.log (polyTower.rel m : ℝ) = Real.log ((m : ℝ) + 2) := by
    congr 1
    show ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2
    push_cast
    ring
  linarith

theorem polyTower_not_levinExpTail : ¬ polyTower.LevinExpTail := by
  rintro ⟨ε, hε, n₀, hn⟩
  have h1 : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ (ε / 2) * ‖x‖ :=
    Real.isLittleO_log_id_atTop.def (half_pos hε)
  have h2 := (tendsto_atTop_add_const_right atTop (3 : ℝ) tendsto_natCast_atTop_atTop).eventually h1
  obtain ⟨m, hm1, hm2⟩ := (eventually_ge_atTop n₀).and h2 |>.exists
  have h3 := hn m hm1
  have h4 : ε * ((m : ℝ) + 2) ≤ Real.log ((m : ℝ) + 3) := by
    have e1 : ((polyTower.rel m : ℕ) : ℝ) = (m : ℝ) + 2 := by
      show ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2
      push_cast
      ring
    have e2 : ((polyTower.rel (m + 1) : ℕ) : ℝ) = (m : ℝ) + 3 := by
      show ((m + 1 + 2 : ℕ) : ℝ) = (m : ℝ) + 3
      push_cast
      ring
    rw [e1, e2] at h3
    exact h3
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h5 : Real.log ((m : ℝ) + 3) ≤ (ε / 2) * ((m : ℝ) + 3) := by
    have := le_trans (le_abs_self _) hm2
    rwa [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 3)] at this
  nlinarith [mul_pos hε (by linarith : (0 : ℝ) < (m : ℝ) + 1)]

/-- **A fast tower outside the published criteria.** The tower of relative periods `k + 2`
(rotation numbers `1/(k + 2)`) has no bounded window of any length, so it is fast and its
geometric mean of the relative periods is infinite; it has no quadratic growth
(Cheraghi–Shishikura), no growth `log q_m ≥ ε n_m` at infinitely many levels and no exponential
tail `log q_{m+1} ≥ ε q_m` (Levin). Problem 4.3 therefore contains the polynomial towers. -/
theorem exists_fast_tower_outside_published :
    ∃ T : WidthTower, (∀ m : ℕ, 1 ≤ m → ¬ T.HasBoundedWindows m) ∧
      (∀ L : ℕ, ∀ᶠ n in atTop, L ^ n < T.period 0 n) ∧
      ¬ T.QuadGrowthTail ∧ ¬ T.LevinGrowth ∧ ¬ T.LevinExpTail :=
  ⟨polyTower, fun _ hm => WidthTower.not_hasBoundedWindows_of_tendsto hm polyTower_tendsto,
    fun L => WidthTower.lt_period_of_not_hasBoundedWindows le_rfl
      (WidthTower.not_hasBoundedWindows_of_tendsto le_rfl polyTower_tendsto) L,
    polyTower_not_quadGrowthTail, polyTower_not_levinGrowth, polyTower_not_levinExpTail⟩

end

end MLC.Research
