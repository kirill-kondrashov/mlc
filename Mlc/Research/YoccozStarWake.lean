import Mlc.Research.YoccozStarOut

/-!
# The star over a wake

Let `a < b < a + 1` be a characteristic pair whose ends are in one cycle of doubling, and let all the angles `2^i a` be in one half of the circle cut by
`φ/2`, `φ/2 + 1/2` for `a < φ < b` (`AlphaPair`). This is the pair next to the critical value at a fixed point `α` (`exists_alphaPair`).

* **`AlphaPair.exists_star_of_mem_wake`**: over the whole wake of the pair, inside `M` and outside, `f_c` has the star of the angles `2^i a`.

Part of `docs/plans/yoccoz_theorem.md`, step Y2. By hand: classical.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c c₀ d α y : ℂ} {a b u : ℝ} {p : ℕ}

/-- **The angles at a fixed point.** -/
structure AlphaPair (a b : ℝ) (p : ℕ) (y : ℂ) : Prop where
  pair : PairAngles a b 0 p
  cyc : ∃ (j : ℕ) (l : ℤ), b = 2 ^ j * a + l
  half : ∀ φ, a < φ → φ < b → ∀ i j : ℕ, SameHalf φ (2 ^ i * a) (2 ^ j * a)
  land₁ : Tendsto (paraRay a) (𝓝[>] 1) (𝓝 y)
  land₂ : Tendsto (paraRay b) (𝓝[>] 1) (𝓝 y)

/-- Rays that land together, with doubles off the sector of the critical value, are in one half. This is `sameHalf_of_side` for any two rays. -/
theorem sameHalf_of_lands (hc : c ∈ MandelbrotSet) {a b x₁ x₂ : ℝ} {w v : ℂ} (ha : Lands c a w) (hb : Lands c b w)
    (hs : PtSide (psiU c) a b w c) (hx₁ : Lands c x₁ v) (hx₂ : Lands c x₂ v) (hv : v ≠ 0)
    (o1 : ∀ l : ℤ, ¬ (a < 2 * x₁ + l ∧ 2 * x₁ + l < b)) (o2 : ∀ l : ℤ, ¬ (a < 2 * x₂ + l ∧ 2 * x₂ + l < b)) {φ : ℝ} (h1 : a < φ) (h2 : φ < b) :
    SameHalf φ x₁ x₂ := by
  have norm : ∀ x : ℝ, (∀ l : ℤ, ¬ (a < 2 * x + l ∧ 2 * x + l < b)) → ∃ (k : ℤ) (κ : ℝ), (κ = 0 ∨ κ = 1 / 2) ∧
      φ / 2 < x + k - κ ∧ x + k - κ < φ / 2 + 1 / 2 := by
    intro x hx
    obtain ⟨k, hk1, hk2⟩ : ∃ k : ℤ, φ / 2 < x + k ∧ x + k ≤ φ / 2 + 1 := by
      refine ⟨⌊φ / 2 - x⌋ + 1, ?_, ?_⟩ <;> push_cast <;> linarith [Int.lt_floor_add_one (φ / 2 - x), Int.floor_le (φ / 2 - x)]
    have n1 : x + k ≠ φ / 2 + 1 := fun e => hx (2 * k - 2) (by push_cast; constructor <;> linarith)
    have n2 : x + k ≠ φ / 2 + 1 / 2 := fun e => hx (2 * k - 1) (by push_cast; constructor <;> linarith)
    rcases lt_or_gt_of_ne n2 with h | h
    · exact ⟨k, 0, Or.inl rfl, by linarith, by linarith⟩
    · exact ⟨k, 1 / 2, Or.inr rfl, by linarith, by linarith [lt_of_le_of_ne hk2 n1]⟩
  obtain ⟨k, κ, hκ, k1, k2⟩ := norm _ o1
  obtain ⟨l, κ', hκ', l1, l2⟩ := norm _ o2
  have la := hx₁.add_int k
  have lb := hx₂.add_int l
  have shift : ∀ {x : ℝ} (k : ℤ), (∀ l : ℤ, ¬ (a < 2 * x + l ∧ 2 * x + l < b)) → ∀ l : ℤ, ¬ (a < 2 * (x + k) + l ∧ 2 * (x + k) + l < b) :=
    fun {x} k h l => by
      have := h (2 * k + l)
      push_cast at this
      rwa [show 2 * (x + k) + (l : ℝ) = 2 * x + (2 * k + l) by ring]
  by_cases e : κ = κ'
  · subst e
    exact ⟨k, l, κ, hκ, ⟨k1, k2⟩, l1, l2⟩
  exfalso
  rcases hκ with rfl | rfl <;> rcases hκ' with rfl | rfl
  · exact e rfl
  · exact false_of_halves hc ha hb hs h1 h2 la lb hv (shift k o1) (shift l o2) (by linarith) (by linarith) (by linarith) (by linarith)
  · exact false_of_halves hc ha hb hs h1 h2 lb la hv (shift l o2) (shift k o1) (by linarith) (by linarith) (by linarith) (by linarith)
  · exact e rfl

/-- `|(f^n)'(z)| > 1` at a fixed point. -/
lemma two_mul_fixed_of_rep {z : ℂ} {n : ℕ} (hz : fc c z = z) (h : 1 < ‖deriv ((fc c)^[n]) z‖) : 1 < ‖2 * z‖ := by
  have hd : HasDerivAt (fc c) (2 * z) z := by
    have h : HasDerivAt (fun z : ℂ => z ^ 2 + c) (2 * z) z := by simpa using (hasDerivAt_pow 2 z).add_const c
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun z => fc_eq c z)
  rw [(HasDerivAt.iterate z hd hz n).deriv, norm_pow] at h
  by_contra h'
  exact absurd (pow_le_one₀ (norm_nonneg _) (not_lt.1 h')) (not_le.2 h)

lemma rep_iterate_fixed {z : ℂ} {n : ℕ} (hn : 1 ≤ n) (hz : fc c z = z) (h : 1 < ‖2 * z‖) : 1 < ‖deriv ((fc c)^[n]) z‖ := by
  have hd : HasDerivAt (fc c) (2 * z) z := by
    have h : HasDerivAt (fun z : ℂ => z ^ 2 + c) (2 * z) z := by simpa using (hasDerivAt_pow 2 z).add_const c
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun z => fc_eq c z)
  rw [(HasDerivAt.iterate z hd hz n).deriv, norm_pow]
  exact one_lt_pow₀ h (by omega)

/-- **The pair next to the critical value at a repelling fixed point** at which at least two rays of a cycle land. -/
theorem exists_alphaPair (hc : c₀ ∈ MandelbrotSet) (hp : 1 ≤ p) {m : ℤ} (hm : (2 : ℝ) ^ p * u = u + m) (hα : fc c₀ α = α) (hrep : 1 < ‖2 * α‖)
    (hl : Lands c₀ u α) {j : ℕ} (hj : ∀ l : ℤ, 2 ^ j * u ≠ u + l) (hcα : c₀ ≠ α) :
    ∃ a b y, AlphaPair a b p y ∧ (∃ (i : ℕ) (l : ℤ), a = 2 ^ i * u + l) ∧ c₀ ∈ wake a b y := by
  have hit : ∀ n, (fc c₀)^[n] α = α := fun n => Function.iterate_fixed hα n
  have hα0 : α ≠ 0 := fun e => by rw [e, mul_zero, norm_zero] at hrep; linarith
  have hlu : ∀ i, Lands c₀ (2 ^ i * u) α := fun i => by have := hl.iterate hc i; rwa [hit] at this
  have hper : ∀ i : ℕ, (2 : ℝ) ^ p * (2 ^ i * u) = 2 ^ i * u + ((2 ^ i * m : ℤ) : ℝ) := fun i => by push_cast; linear_combination (2 : ℝ) ^ i * hm
  obtain ⟨a, b, v, S, hs, O⟩ := exists_charPair (k := 0) hc hp (m := m) (m' := 2 ^ j * m) (u := u) (u' := 2 ^ j * u) (w := α) (by simpa using hm)
    (by simpa using hper j) hj hl (hlu j) (fun i => by rw [hit]; exact hα0) (fun i => by rw [hit]; exact hcα.symm)
  have hv : v = α := by obtain ⟨i, hi⟩ := S.mem; rw [hi, hit]
  subst hv
  have orb : ∀ {x : ℝ}, InOrb u (2 ^ j * u) x → ∃ (i : ℕ) (l : ℤ), x = 2 ^ i * u + l := by
    rintro x ⟨i, l, h | h⟩
    · exact ⟨i, l, h⟩
    · exact ⟨i + j, l, by rw [h, pow_add, mul_assoc]⟩
  obtain ⟨i, l, ha⟩ := orb S.orb₁
  obtain ⟨i', l', hb⟩ := orb S.orb₂
  have hpa : ∃ n : ℤ, (2 : ℝ) ^ p * a = a + n := ⟨2 ^ i * m + (2 ^ p - 1) * l, by rw [ha]; push_cast; linear_combination (2 : ℝ) ^ i * hm⟩
  have hpb : ∃ n : ℤ, (2 : ℝ) ^ p * b = b + n := ⟨2 ^ i' * m + (2 ^ p - 1) * l', by rw [hb]; push_cast; linear_combination (2 : ℝ) ^ i' * hm⟩
  have hcyc : ∃ (j : ℕ) (l : ℤ), b = 2 ^ j * a + l := by
    -- `i' + p i ≥ i`
    have hpk : ∀ k : ℕ, ∃ n : ℤ, (2 : ℝ) ^ (p * k) * u = u + n := fun k => by
      induction k with
      | zero => exact ⟨0, by simp⟩
      | succ k ih =>
        obtain ⟨n, hn⟩ := ih
        exact ⟨n + 2 ^ (p * k) * m, by rw [Nat.mul_succ, pow_add, mul_assoc, hm]; push_cast; linear_combination hn⟩
    obtain ⟨n, hn⟩ := hpk i
    have hle : i ≤ i' + p * i := by nlinarith
    refine ⟨i' + p * i - i, l' - 2 ^ i' * n - 2 ^ (i' + p * i - i) * l, ?_⟩
    have e : (2 : ℝ) ^ (i' + p * i - i) * (2 ^ i * u) = 2 ^ i' * u + 2 ^ i' * n := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle, pow_add, mul_assoc, hn]; ring
    rw [ha, hb]; push_cast; linear_combination -e
  have hhalf : ∀ φ, a < φ → φ < b → ∀ i j : ℕ, SameHalf φ (2 ^ i * a) (2 ^ j * a) := fun φ h1 h2 i j => by
    have hla : ∀ n : ℕ, Lands c₀ (2 ^ n * a) v := fun n => by have := S.land₁.iterate hc n; rwa [hit] at this
    have ho : ∀ n : ℕ, ∀ l : ℤ, ¬ (a < 2 * (2 ^ n * a) + l ∧ 2 * (2 ^ n * a) + l < b) := fun n l => by
      have := (O (n + 1) l).1
      rwa [pow_succ', mul_assoc] at this
    exact sameHalf_of_lands hc S.land₁ S.land₂ hs (hla i) (hla j) hα0 (ho i) (ho j) h1 h2
  have P : PairAngles a b 0 p := ⟨hp, S.lt, by linarith [S.len], by simpa using hpa, by simpa using hpb, O, fun φ h2 h3 j =>
    sameHalf_of_side hc S.land₁ S.land₂ hs O (fun j => by rw [hit]; exact hα0) h2 h3 j⟩
  have good : ∀ {x : ℝ}, Lands c₀ x v → GoodRay c₀ x 0 p := fun hx =>
    ⟨v, v, by simpa using hx, rep_iterate_fixed hp hα hrep, hx, fun j _ => by rw [hit]; exact hcα.symm⟩
  obtain ⟨y, h₁, h₂⟩ := P.land_together
  exact ⟨a, b, y, ⟨P, hcyc, hhalf, h₁, h₂⟩, ⟨i, l, ha⟩, P.mem_wake_of_sideIn h₁ h₂ hc (good S.land₁) (good S.land₂)
    (sideIn_iff_ptSide.2 ⟨_, tendsto_extRay_of_dynRay S.land₁, tendsto_extRay_of_dynRay S.land₂, hs⟩)⟩

namespace AlphaPair

variable (H : AlphaPair a b p y)
include H

lemma per : ∃ m : ℤ, (2 : ℝ) ^ p * a = a + m := by simpa using H.pair.per₁

lemma per_iterate (i : ℕ) : ∃ m : ℤ, (2 : ℝ) ^ p * (2 ^ i * a) = 2 ^ i * a + m := by
  obtain ⟨m, hm⟩ := H.per
  exact ⟨2 ^ i * m, by push_cast; linear_combination (2 : ℝ) ^ i * hm⟩

/-- A parameter of the wake outside `M` is on a parameter ray of the sector. -/
lemma exists_paraRay (hcW : c ∈ wake a b y) (hc : c ∉ MandelbrotSet) : ∃ ξ r, a < ξ ∧ ξ < b ∧ 1 < r ∧ paraRay ξ r = c := by
  have : c ∈ paraSector a b := by rw [← wake_diff_M H.land₁ H.land₂ H.pair.lt H.pair.len]; exact ⟨hcW, hc⟩
  obtain ⟨⟨ξ, r⟩, ⟨h1, h2⟩, e⟩ := this
  exact ⟨ξ, r, h1.1, h1.2, h2, e⟩

/-- The star outside `M`. -/
lemma exists_star_of_not_mem (hcW : c ∈ wake a b y) (hc : c ∉ MandelbrotSet) : ∃ E α, Star c a p E α := by
  obtain ⟨ξ, r, h1, h2, hr, e⟩ := H.exists_paraRay hcW hc
  obtain ⟨m, hm⟩ := H.per
  obtain ⟨k₀, l₀, κ, hκ, ⟨k1, k2⟩, -⟩ := H.half ξ h1 h2 0 0
  refine exists_star_of_exterior hr e H.pair.hp hm hκ fun i => ?_
  obtain ⟨k, l, κ', hκ', ⟨k1', k2'⟩, l1, l2⟩ := H.half ξ h1 h2 0 i
  have e : κ' = κ := by
    have key : ∀ n : ℤ, (0 : ℝ) < n → (n : ℝ) < 1 → False := fun n h1 h2 => by
      have h1 : 0 < n := by exact_mod_cast h1
      have h2 : n < 1 := by exact_mod_cast h2
      omega
    rcases hκ with rfl | rfl <;> rcases hκ' with rfl | rfl
    · rfl
    · exact (key (k - k₀) (by push_cast; linarith) (by push_cast; linarith)).elim
    · exact (key (k₀ - k) (by push_cast; linarith) (by push_cast; linarith)).elim
    · rfl
  exact ⟨l, e ▸ l1, e ▸ l2⟩

/-- The rays `2^i a` of a parameter of `M` in the wake land at repelling points. -/
lemma lands_of_mem (hc : c ∈ MandelbrotSet) (hcW : c ∈ wake a b y) (i : ℕ) :
    ∃ z, Lands c (2 ^ i * a) z ∧ 1 < ‖deriv ((fc c)^[p]) z‖ := by
  obtain ⟨m, hm⟩ := H.per
  obtain ⟨⟨z, w, T⟩, -⟩ := H.pair.good_of_mem_wake H.land₁ H.land₂ hc hcW
  have hfix := iterate_fixed_of_landing hc (p := p) (m := m) (by simpa using hm) T.tail
  have hl : Lands c a z := by simpa using T.tail
  refine ⟨_, hl.iterate hc i, ?_⟩
  rw [deriv_iterate_cycle H.pair.hp hfix (fun h => by have := T.rep; rw [h, norm_zero] at this; linarith) i]
  exact T.rep

/-- **All the rays `2^i a` land together over the wake.** -/
theorem land_together (hcW₀ : c₀ ∈ wake a b y) {α : ℂ} (h₀ : ∀ i : ℕ, Lands c₀ (2 ^ i * a) α)
    (hc : c ∈ MandelbrotSet) (hcW : c ∈ wake a b y) (i j : ℕ) {w w' : ℂ} (hw : Lands c (2 ^ i * a) w) (hw' : Lands c (2 ^ j * a) w') : w = w' := by
  have hWo := isOpen_wake H.land₁ H.land₂
  have key := PairAngles.forall_of_locally_constant isPreconnected_wake
    (S := fun d => d ∈ MandelbrotSet → ∀ w w', Lands d (2 ^ i * a) w → Lands d (2 ^ j * a) w' → w = w') (fun d hd => ?_) hcW₀
    (fun _ w w' hw hw' => (tendsto_nhds_unique hw (h₀ i)).trans (tendsto_nhds_unique hw' (h₀ j)).symm) c hcW
  · exact key hc w w' hw hw'
  by_cases hdM : d ∈ MandelbrotSet
  swap
  · filter_upwards [isClosed_mandelbrot.isOpen_compl.mem_nhds hdM] with e he
    exact ⟨fun _ h => (hdM h).elim, fun _ h => (he h).elim⟩
  obtain ⟨z, hz, hr⟩ := H.lands_of_mem hdM hd i
  obtain ⟨z', hz', hr'⟩ := H.lands_of_mem hdM hd j
  obtain ⟨m, hm⟩ := H.per_iterate i
  obtain ⟨m', hm'⟩ := H.per_iterate j
  obtain ⟨δ, hδ, L⟩ := landing_together_locally_constant_preperiodic (k := 0) hdM H.pair.hp (m1 := m) (m2 := m') (by simpa using hm)
    (by simpa using hm') (by simpa using hz) (by simpa using hz') hr hr' hz hz' (by simp)
  by_cases e : z = z'
  · filter_upwards [ball_mem_nhds d hδ] with x hx
    refine ⟨fun _ _ w w' h1 h2 => ?_, fun _ hxM w w' h1 h2 => (L x hxM (by simpa [dist_eq_norm] using hx) w w' h1 h2).2 e⟩
    rw [tendsto_nhds_unique h1 hz, tendsto_nhds_unique h2 hz', e]
  · filter_upwards [ball_mem_nhds d hδ, hWo.mem_nhds hd, eventually_not_sameHalf_periodic hdM H.pair.hp hm hm' hz hz' hr hr' e] with x hx hxW hS
    refine ⟨fun h => ?_, fun h => (e (h hdM z z' hz hz')).elim⟩
    by_cases hxM : x ∈ MandelbrotSet
    · obtain ⟨v, hv, -⟩ := H.lands_of_mem hxM hxW i
      obtain ⟨v', hv', -⟩ := H.lands_of_mem hxM hxW j
      exact (e ((L x hxM (by simpa [dist_eq_norm] using hx) v v' hv hv').1 (h hxM v v' hv hv'))).elim
    · obtain ⟨ξ, r, h1, h2, h3, h4⟩ := H.exists_paraRay hxW hxM
      refine (hS ξ r h3 h4 fun n => ?_).elim
      rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
      exact H.half ξ h1 h2 _ _

/-- **The star over the whole wake.** -/
theorem exists_star_of_mem_wake (hcW₀ : c₀ ∈ wake a b y) {α : ℂ} (h₀ : ∀ i : ℕ, Lands c₀ (2 ^ i * a) α) (hcW : c ∈ wake a b y) :
    ∃ E α, Star c a p E α := by
  by_cases hc : c ∈ MandelbrotSet
  swap
  · exact H.exists_star_of_not_mem hcW hc
  obtain ⟨m, hm⟩ := H.per
  obtain ⟨z, hz, hr⟩ := H.lands_of_mem hc hcW 0
  have hall : ∀ i : ℕ, Lands c (2 ^ i * a) z := fun i => by
    obtain ⟨v, hv, -⟩ := H.lands_of_mem hc hcW i
    exact H.land_together hcW₀ h₀ hc hcW i 0 hv hz ▸ hv
  have hfix : fc c z = z := by
    have := (hall 0).iterate hc 1
    rw [Function.iterate_one, ← mul_assoc, ← pow_add] at this
    exact tendsto_nhds_unique this (hall _)
  have hG0 : green_function c 0 = 0 := (green_function_eq_zero_iff_mem_K c 0).2 (zero_mem_K hc)
  have hG : eG c = 1 := by unfold eG; rw [hG0, Real.exp_zero]
  refine ⟨fun i => dynRay c (2 ^ i * a), z, fun i => ?_, hall, fun _ _ _ => rfl, fun i s hs => ?_, fun i s hs => ?_, fun i s hs e => ?_,
    two_mul_fixed_of_rep hfix hr⟩
  · have := continuousOn_dynRay_level c (2 ^ i * a); rwa [hG] at this
  · rw [fc_dynRay (show eG c < s by rwa [hG]), ← mul_assoc, ← pow_succ']
  · show dynRay c (2 ^ (i + p) * a) s = _
    rw [pow_add, mul_assoc, hm, mul_add, show (2 : ℝ) ^ i * (m : ℝ) = ((2 ^ i * m : ℤ) : ℝ) by push_cast; ring]
    exact dynRay_add_int c _ _ (by linarith)
  · have h4 := green_dynRay (c := c) (ξ := 2 ^ i * a) (show eG c < s by rwa [hG])
    rw [e, hG0] at h4
    exact (Real.log_pos hs).ne h4

end AlphaPair

end

end MLC.Quadratic
