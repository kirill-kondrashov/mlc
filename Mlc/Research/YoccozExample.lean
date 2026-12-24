import Mlc.Research.YoccozReal

/-!
# Real parameters with an infinite critical orbit that satisfy the hypotheses of the theorem of Yoccoz

For a sequence `s` of `0` and `1` there is a real parameter `x ∈ [-2, -1.92]` whose critical orbit has the letters `A B B`, then the blocks `C A`
(`s n = 0`) and `C A B` (`s n = 1`); see `YoccozReal.lean` for the letters. It is found by nested intervals and the intermediate value theorem; the
theory of Milnor and Thurston is not used.

* `exists_first_hit`, `exists_crossing`: the intermediate value theorem in the form that is used.
* `Itin s x`, `exists_itin`: the letters in the closed parts, and the existence of `x`.
* `Itin.yoccozParam`: the hypotheses of the theorem of Yoccoz, if `s n = 1` infinitely often.
* `Itin.infinite_orbit`: the critical orbit is infinite, if `s` also has arbitrarily long runs of `0`.
* `Itin.unique`: `x` determines `s`.
* **`not_countable_yoccozParam`**, **`not_countable_real_parameterRealization`**: uncountably many real parameters with an infinite critical orbit
  satisfy the hypotheses, and Lemma T holds at them.

Steps X4 and X5 of `docs/plans/yoccoz_example.md`.
-/

open Filter Topology Set

namespace MLC.Quadratic

noncomputable section

/-! ## The intermediate value theorem -/

/-- The first point of the way from `u` to `v` where `h = a`. -/
lemma exists_first_hit {h : ℝ → ℝ} {u v a : ℝ} (hc : ContinuousOn h (uIcc u v)) (hu : a ≤ h u) (hv : h v ≤ a) :
    ∃ w ∈ uIcc u v, h w = a ∧ ∀ c ∈ uIcc u w, a ≤ h c := by
  set φ : ℝ → ℝ := fun t => u + t * (v - u) with hφ
  have hφc : Continuous φ := by fun_prop
  have hφm : ∀ t ∈ Icc (0 : ℝ) 1, φ t ∈ uIcc u v := fun t ht => by
    rw [← segment_eq_uIcc, segment_eq_image']; exact ⟨t, ht, by simp [hφ]⟩
  have hg : ContinuousOn (fun t => h (φ t)) (Icc 0 1) := hc.comp hφc.continuousOn hφm
  have hZ : IsCompact (Icc (0 : ℝ) 1 ∩ (fun t => h (φ t)) ⁻¹' Iic a) :=
    isCompact_Icc.of_isClosed_subset (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨t₀, ⟨ht₀, h1⟩, hmin⟩ := hZ.exists_isLeast ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa [hφ] using hv⟩
  have h2 : ∀ t ∈ Icc (0 : ℝ) t₀, a ≤ h (φ t) := fun t ht => by
    by_contra hcon
    push Not at hcon
    have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans ht₀.2⟩
    obtain ⟨r, hr, e⟩ := intermediate_value_Icc' ht.1 (hg.mono (Icc_subset_Icc_right ht1.2)) (show a ∈ Icc (h (φ t)) (h (φ 0)) from
      ⟨hcon.le, by simpa [hφ] using hu⟩)
    have h3 := hmin ⟨⟨hr.1, hr.2.trans ht1.2⟩, (show h (φ r) ≤ a from e.le)⟩
    have : r = t := le_antisymm hr.2 (ht.2.trans h3)
    rw [this] at e; exact hcon.ne e
  refine ⟨φ t₀, hφm t₀ ht₀, le_antisymm h1 (h2 t₀ ⟨ht₀.1, le_rfl⟩), fun c hc' => ?_⟩
  rw [← segment_eq_uIcc, segment_eq_image'] at hc'
  obtain ⟨r, hr, rfl⟩ := hc'
  have := h2 (r * t₀) ⟨mul_nonneg hr.1 ht₀.1, mul_le_of_le_one_left ht₀.1 hr.2⟩
  convert this using 2
  simp only [hφ, smul_eq_mul]; ring

/-- A part of the interval on which `h` goes from `0` to `1` and stays in `[0, 1]`. -/
lemma exists_crossing {h : ℝ → ℝ} {u v : ℝ} (hc : ContinuousOn h (uIcc u v)) (hu : 1 ≤ h u) (hv : h v ≤ 0) :
    ∃ u' v', uIcc u' v' ⊆ uIcc u v ∧ h u' = 0 ∧ h v' = 1 ∧ ∀ c ∈ uIcc u' v', 0 ≤ h c ∧ h c ≤ 1 := by
  obtain ⟨w, hw, e, h1⟩ := exists_first_hit hc (zero_le_one.trans hu) hv
  have hsub : uIcc w u ⊆ uIcc u v := uIcc_subset_uIcc hw left_mem_uIcc
  obtain ⟨w', hw', e', h2⟩ := exists_first_hit (h := fun c => -h c) (u := w) (v := u) (a := -1) (hc.mono hsub).neg (by rw [e]; norm_num) (by linarith)
  have hsub' : uIcc w w' ⊆ uIcc w u := uIcc_subset_uIcc left_mem_uIcc hw'
  exact ⟨w, w', hsub'.trans hsub, e, by linarith, fun c hc => ⟨h1 c (by rw [uIcc_comm]; exact hsub' hc), by linarith [h2 c hc]⟩⟩

/-! ## The critical orbit as a function of the parameter -/

lemma continuous_rorb (n : ℕ) : Continuous fun x : ℝ => rorb x n := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact (ih.pow 2).add continuous_id

/-- The interval of the parameters. -/
abbrev Jx : Set ℝ := Icc (-2) (-(48 / 25))

lemma Jx_sub {x : ℝ} (hx : x ∈ Jx) : x ∈ Ico (-2 : ℝ) (-3 / 4) := ⟨hx.1, by linarith [hx.2]⟩

lemma bR_pos' {x : ℝ} (hx : x ∈ Jx) : 0 < bR x := by linarith [bR_gt_half (Jx_sub hx).2]

lemma bR_eq {x : ℝ} (hx : x ∈ Jx) : bR x ^ 2 + x = -bR x := bR_sq (by linarith [hx.2])

lemma z_two {x : ℝ} (hx : x ∈ Jx) : bR x < x ^ 2 + x := by nlinarith [bR_le_one hx.1, hx.1, hx.2]

lemma z_three {x : ℝ} (hx : x ∈ Jx) : bR x < (x ^ 2 + x) ^ 2 + x := by
  have h1 : 1.76 ≤ x ^ 2 + x := by nlinarith [hx.1, hx.2]
  nlinarith [bR_le_one hx.1, hx.1]

/-- On the interval between `u` and `v` the point `z_k` goes from `0` to `-α` and stays in `[0, -α]`. -/
def Stage (k : ℕ) (q : ℝ × ℝ) : Prop :=
  uIcc q.1 q.2 ⊆ Jx ∧ rorb q.1 k = 0 ∧ rorb q.2 k = bR q.2 ∧ ∀ c ∈ uIcc q.1 q.2, 0 ≤ rorb c k ∧ rorb c k ≤ bR c

/-- The crossing lemma for `z_k`. -/
lemma exists_stage {k : ℕ} {u v : ℝ} (hJ : uIcc u v ⊆ Jx) (hu : bR u ≤ rorb u k) (hv : rorb v k ≤ 0) :
    ∃ q, Stage k q ∧ uIcc q.1 q.2 ⊆ uIcc u v := by
  have hc : ContinuousOn (fun c => rorb c k / bR c) (uIcc u v) :=
    (continuous_rorb k).continuousOn.div continuous_bR.continuousOn fun c hc => (bR_pos' (hJ hc)).ne'
  obtain ⟨u', v', hsub, e1, e2, h⟩ := exists_crossing hc ((one_le_div (bR_pos' (hJ left_mem_uIcc))).2 hu)
    (div_nonpos_of_nonpos_of_nonneg hv (bR_pos' (hJ right_mem_uIcc)).le)
  have hp : ∀ c ∈ uIcc u' v', 0 < bR c := fun c hc => bR_pos' (hJ (hsub hc))
  refine ⟨(u', v'), ⟨hsub.trans hJ, ?_, ?_, fun c hc => ?_⟩, hsub⟩
  · exact (div_eq_zero_iff.1 e1).resolve_right (hp _ left_mem_uIcc).ne'
  · exact (div_eq_one_iff_eq (hp _ right_mem_uIcc).ne').1 e2
  · obtain ⟨h1, h2⟩ := h c hc
    exact ⟨by have := mul_nonneg h1 (hp c hc).le; rwa [div_mul_cancel₀ _ (hp c hc).ne'] at this, (div_le_one (hp c hc)).1 h2⟩

/-- The start: the letters `A B B`, then `C`. -/
lemma exists_stage_start : ∃ q, Stage 4 q := by
  have hJ : uIcc (-2 : ℝ) (-(48 / 25)) ⊆ Jx := by rw [uIcc_of_le (by norm_num)]
  obtain ⟨q, hq, -⟩ := exists_stage (k := 4) hJ (by have := bR_le_one (x := -2) le_rfl; norm_num [rorb]; linarith) (by norm_num [rorb])
  exact ⟨q, hq⟩

/-- **One block**, `C A` or `C A B`. -/
lemma exists_stage_step {k : ℕ} {q : ℝ × ℝ} (h : Stage k q) (b : Bool) :
    ∃ q', Stage (k + 2 + b.toNat) q' ∧ uIcc q'.1 q'.2 ⊆ uIcc q.1 q.2 ∧ (b = true → ∀ c ∈ uIcc q'.1 q'.2, bR c ≤ rorb c (k + 2)) := by
  obtain ⟨hJ, h0, h1, -⟩ := h
  have hu := hJ left_mem_uIcc
  have hv := hJ right_mem_uIcc
  have e1 : rorb q.1 (k + 2) = q.1 ^ 2 + q.1 := by show (rorb q.1 k ^ 2 + q.1) ^ 2 + q.1 = _; rw [h0]; ring
  have e2 : rorb q.2 (k + 2) = -bR q.2 := by
    show (rorb q.2 k ^ 2 + q.2) ^ 2 + q.2 = _
    rw [h1, bR_eq hv, neg_sq, bR_eq hv]
  cases b with
  | false =>
    obtain ⟨q', h2, h3⟩ := exists_stage (k := k + 2) hJ (by rw [e1]; exact (z_two hu).le) (by rw [e2]; linarith [bR_pos' hv])
    exact ⟨q', h2, h3, fun h => by simp at h⟩
  | true =>
    have hc : ContinuousOn (fun c => rorb c (k + 2) - bR c) (uIcc q.1 q.2) := ((continuous_rorb _).sub continuous_bR).continuousOn
    obtain ⟨w, hw, e3, h3⟩ := exists_first_hit (a := 0) hc (by rw [e1]; linarith [z_two hu]) (by rw [e2]; linarith [bR_pos' hv])
    have hsub : uIcc q.1 w ⊆ uIcc q.1 q.2 := uIcc_subset_uIcc left_mem_uIcc hw
    obtain ⟨q', h4, h5⟩ := exists_stage (k := k + 3) (hsub.trans hJ) (by
        show _ ≤ rorb q.1 (k + 2) ^ 2 + q.1
        rw [e1]; exact (z_three hu).le) (by
        show rorb w (k + 2) ^ 2 + w ≤ 0
        rw [sub_eq_zero.1 e3, bR_eq (hJ hw)]; linarith [bR_pos' (hJ hw)])
    exact ⟨q', h4, h5.trans hsub, fun _ c hc => by linarith [h3 c (h5 hc)]⟩

/-! ## The itinerary -/

/-- The time of the start of the block `n`. -/
def blockTime (s : ℕ → Bool) : ℕ → ℕ
  | 0 => 4
  | n + 1 => blockTime s n + 2 + (s n).toNat

/-- **The itinerary** `A B B`, then the blocks `C A` and `C A B`, in the closed parts. -/
structure Itin (s : ℕ → Bool) (x : ℝ) : Prop where
  mem : x ∈ Jx
  C : ∀ n, 0 ≤ rorb x (blockTime s n) ∧ rorb x (blockTime s n) ≤ bR x
  B : ∀ n, s n = true → bR x ≤ rorb x (blockTime s n + 2)

/-- **Every sequence of blocks occurs.** -/
theorem exists_itin (s : ℕ → Bool) : ∃ x, Itin s x := by
  obtain ⟨q₀, hq₀⟩ := exists_stage_start
  choose next h1 h2 h3 using fun (n : ℕ) (q : {q : ℝ × ℝ // Stage (blockTime s n) q}) => exists_stage_step q.2 (s n)
  let g : ∀ n, {q : ℝ × ℝ // Stage (blockTime s n) q} := fun n => Nat.rec ⟨q₀, hq₀⟩ (fun n q => ⟨next n q, h1 n q⟩) n
  obtain ⟨x, hx⟩ : (⋂ n, uIcc (g n).1.1 (g n).1.2).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ (fun n => h2 n (g n)) (fun n => nonempty_uIcc) isCompact_uIcc
      fun n => isCompact_uIcc.isClosed
  rw [mem_iInter] at hx
  exact ⟨x, (g 0).2.1 (hx 0), fun n => (g n).2.2.2.2 x (hx n), fun n hn => h3 n (g n) hn x (hx (n + 1))⟩

lemma add_two_le_blockTime (s : ℕ → Bool) (n : ℕ) : blockTime s n + 2 ≤ blockTime s (n + 1) := Nat.le_add_right _ _

lemma le_blockTime (s : ℕ → Bool) (n : ℕ) : n + 4 ≤ blockTime s n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => have := add_two_le_blockTime s n; omega

/-- Every time from `4` on is in a block. -/
lemma exists_block (s : ℕ → Bool) (i : ℕ) :
    ∃ n, 4 + i = blockTime s n ∨ 4 + i = blockTime s n + 1 ∨ (s n = true ∧ 4 + i = blockTime s n + 2) := by
  induction i with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ i ih =>
    obtain ⟨n, h | h | ⟨hs, h⟩⟩ := ih
    · exact ⟨n, Or.inr (Or.inl (by omega))⟩
    · cases hs : s n with
      | false => exact ⟨n + 1, Or.inl (by simp only [blockTime, hs, Bool.toNat_false]; omega)⟩
      | true => exact ⟨n, Or.inr (Or.inr ⟨hs, by omega⟩)⟩
    · exact ⟨n + 1, Or.inl (by simp only [blockTime, hs, Bool.toNat_true]; omega)⟩

namespace Itin

variable {s s' : ℕ → Bool} {x : ℝ}

/-- The critical orbit misses `α`. -/
lemma ne_alpha (h : Itin s x) (n : ℕ) : rorb x n ≠ -bR x := fun e => by
  have key : ∀ i, rorb x (n + i) = -bR x := fun i => by
    induction i with
    | zero => exact e
    | succ i ih => show rorb x (n + i) ^ 2 + x = _; rw [ih, neg_sq, bR_eq h.mem]
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (show n ≤ blockTime s n by have := le_blockTime s n; omega)
  have h1 := (h.C n).1
  rw [hi, key] at h1
  linarith [bR_pos' h.mem]

lemma ne_neg_alpha (h : Itin s x) (n : ℕ) : rorb x n ≠ bR x := fun e =>
  h.ne_alpha (n + 1) (by show rorb x n ^ 2 + x = _; rw [e, bR_eq h.mem])

lemma lt_C (h : Itin s x) (n : ℕ) : rorb x (blockTime s n) < bR x := lt_of_le_of_ne (h.C n).2 (h.ne_neg_alpha _)

lemma lt_A (h : Itin s x) (n : ℕ) : rorb x (blockTime s n + 1) < -bR x := by
  show rorb x (blockTime s n) ^ 2 + x < _
  have := bR_eq h.mem
  nlinarith [h.lt_C n, (h.C n).1]

lemma lt_B (h : Itin s x) {n : ℕ} (hn : s n = true) : bR x < rorb x (blockTime s n + 2) := lt_of_le_of_ne (h.B n hn) (h.ne_neg_alpha _).symm

/-- **The hypotheses of the theorem of Yoccoz hold**, if the block `C A B` occurs infinitely often. -/
theorem yoccozParam (h : Itin s x) (hs : ∀ X, ∃ n, X ≤ n ∧ s n = true) : YoccozParam (x : ℂ) := by
  have hb := bR_pos' h.mem
  refine yoccozParam_of_letters (Jx_sub h.mem) h.ne_alpha (fun X => ?_) fun j hj => ?_
  · obtain ⟨n, hn, hn'⟩ := hs X
    exact ⟨blockTime s n + 2, by have := le_blockTime s n; omega, h.lt_B hn'⟩
  by_contra hcon
  push Not at hcon
  -- `z_j` has the letter `C`, `z_{j+2}` and `z_{j+3}` have the letter `B`
  have h0 : ¬ rorb x j < -bR x ∧ ¬ bR x < rorb x j := by
    have := hcon 0
    rw [zero_add] at this
    exact ⟨fun h' => by have : (0 : ℝ) < -bR x := this.1.2 h'; linarith, fun h' => by have : bR x < 0 := this.2.2 h'; linarith⟩
  have e2 : rorb x 2 = x ^ 2 + x := by simp [rorb]
  have e3 : rorb x 3 = (x ^ 2 + x) ^ 2 + x := by simp [rorb]
  have b2 : bR x < rorb x 2 := by rw [e2]; exact z_two h.mem
  have b3 : bR x < rorb x 3 := by rw [e3]; exact z_three h.mem
  have h2 := (hcon 2).2.1 b2
  have h3 := (hcon 3).2.1 b3
  rcases Nat.lt_or_ge j 4 with hj4 | hj4
  · interval_cases j
    · refine h0.1 ?_
      have : rorb x 1 = x := by simp [rorb]
      rw [this]; linarith [h.mem.2, bR_le_one h.mem.1]
    · exact h0.2 b2
    · exact h0.2 b3
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj4
    obtain ⟨n, e | e | ⟨hn, e⟩⟩ := exists_block s i
    · rw [e] at h2 h3
      have h4 := h.lt_C (n + 1)
      cases hn : s n with
      | false =>
        rw [show blockTime s (n + 1) = 2 + blockTime s n by simp only [blockTime, hn, Bool.toNat_false]; omega] at h4
        linarith
      | true =>
        rw [show blockTime s (n + 1) = 3 + blockTime s n by simp only [blockTime, hn, Bool.toNat_true]; omega] at h4
        linarith
    · exact h0.1 (by rw [e]; exact h.lt_A n)
    · exact h0.2 (by rw [e]; exact h.lt_B hn)

/-- **The critical orbit is infinite**, if `C A B` occurs infinitely often and there are arbitrarily long runs of `C A`. -/
theorem infinite_orbit (h : Itin s x) (hs : ∀ X, ∃ n, X ≤ n ∧ s n = true) (hrun : ∀ L X, ∃ n, X ≤ n ∧ ∀ i < L, s (n + i) = false) :
    (range fun n => (fc (x : ℂ))^[n] 0).Infinite := by
  have hinj : Function.Injective fun n => (fc (x : ℂ))^[n] 0 := by
    intro a b hab
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this hab.symm (Ne.symm hne) (by omega)
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_lt hlt
    have e : rorb x (a + (p + 1)) = rorb x a := by
      have h1 : (fc (x : ℂ))^[a] 0 = (fc (x : ℂ))^[b] 0 := hab
      rw [iterate_eq_rorb, iterate_eq_rorb, hp] at h1
      exact_mod_cast h1.symm
    have hper : ∀ i, rorb x (a + i + (p + 1)) = rorb x (a + i) := fun i => by
      induction i with
      | zero => exact e
      | succ i ih =>
        rw [show a + (i + 1) + (p + 1) = (a + i + (p + 1)) + 1 by omega]
        show rorb x (a + i + (p + 1)) ^ 2 + x = rorb x (a + i) ^ 2 + x
        rw [ih]
    -- the letter `B` at a time `j ≥ a`, and at all `j + k (p + 1)`
    obtain ⟨n₀, hn₀, hB⟩ := hs a
    obtain ⟨i₀, hi₀⟩ := Nat.exists_eq_add_of_le (show a ≤ blockTime s n₀ + 2 by have := le_blockTime s n₀; omega)
    have hBk : ∀ k, bR x < rorb x (a + i₀ + k * (p + 1)) := fun k => by
      induction k with
      | zero => rw [zero_mul, add_zero, ← hi₀]; exact h.lt_B hB
      | succ k ih => rw [show a + i₀ + (k + 1) * (p + 1) = a + (i₀ + k * (p + 1)) + (p + 1) by ring, hper, ← add_assoc]; exact ih
    -- a long run of `C A`
    obtain ⟨n, hn, hr⟩ := hrun (p + 1) (a + i₀)
    have ht : ∀ i ≤ p + 1, blockTime s (n + i) = blockTime s n + 2 * i := fun i => by
      induction i with
      | zero => exact fun _ => rfl
      | succ i ih =>
        intro hi
        show blockTime s (n + i) + 2 + (s (n + i)).toNat = _
        rw [ih (by omega), hr i (by omega), Bool.toNat_false]; ring
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show a + i₀ ≤ blockTime s n by have := le_blockTime s n; omega)
    -- the time `a + i₀ + (j / (p + 1) + 1) (p + 1)` is in the run
    have h1 := Nat.div_add_mod j (p + 1)
    have h2 := Nat.mod_lt j (show 0 < p + 1 by omega)
    set k := j / (p + 1)
    obtain ⟨t, ht1, ht2⟩ : ∃ t, t ≤ p + 1 ∧ a + i₀ + (k + 1) * (p + 1) = blockTime s n + t :=
      ⟨p + 1 - j % (p + 1), Nat.sub_le _ _, by rw [hj, add_mul, one_mul, mul_comm k]; omega⟩
    have h3 := hBk (k + 1)
    rw [ht2] at h3
    rcases Nat.even_or_odd' t with ⟨i, hi | hi⟩
    · have h4 := h.lt_C (n + i)
      rw [ht i (by omega), ← hi] at h4
      linarith
    · have h4 := h.lt_A (n + i)
      rw [ht i (by omega), add_assoc, ← hi] at h4
      linarith [bR_pos' h.mem]
  exact infinite_range_of_injective hinj

/-- The parameter determines the sequence of the blocks. -/
theorem unique (h : Itin s x) (h' : Itin s' x) : s = s' := by
  have key : ∀ {s s' : ℕ → Bool}, Itin s x → Itin s' x → ∀ n, blockTime s n = blockTime s' n → s n = true → s' n = true := by
    intro s s' h h' n e hn
    by_contra hn'
    have h1 := h.lt_B hn
    have h2 := h'.lt_C (n + 1)
    rw [show blockTime s' (n + 1) = blockTime s n + 2 by simp only [blockTime, Bool.eq_false_of_not_eq_true hn', Bool.toNat_false, e]] at h2
    linarith
  have hb : ∀ n, blockTime s n = blockTime s' n → s n = s' n := fun n e =>
    Bool.eq_iff_iff.2 ⟨key h h' n e, key h' h n e.symm⟩
  have ht : ∀ n, blockTime s n = blockTime s' n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => simp only [blockTime, ih, hb n ih]
  exact funext fun n => hb n (ht n)

end Itin

/-! ## Uncountably many parameters -/

/-- The sequence with `1` at the places `2^(2k + t_k)`. -/
def sparse (t : ℕ → Bool) (n : ℕ) : Bool := by
  classical exact decide (∃ k, n = 2 ^ (2 * k + (t k).toNat))

lemma sparse_iff (t : ℕ → Bool) (n : ℕ) : sparse t n = true ↔ ∃ k, n = 2 ^ (2 * k + (t k).toNat) := by simp [sparse]

lemma sparse_often (t : ℕ → Bool) (X : ℕ) : ∃ n, X ≤ n ∧ sparse t n = true :=
  ⟨2 ^ (2 * X + (t X).toNat), by have := Nat.lt_two_pow_self (n := 2 * X + (t X).toNat); omega, (sparse_iff _ _).2 ⟨X, rfl⟩⟩

lemma sparse_run (t : ℕ → Bool) (L X : ℕ) : ∃ n, X ≤ n ∧ ∀ i < L, sparse t (n + i) = false := by
  have h1 := Nat.lt_two_pow_self (n := L + X)
  refine ⟨2 ^ (L + X) + 1, by omega, fun i hi => ?_⟩
  rw [← Bool.not_eq_true, sparse_iff]
  rintro ⟨k, hk⟩
  have h2 : L + X < 2 * k + (t k).toNat := (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).1 (by omega)
  have h3 : 2 * k + (t k).toNat < L + X + 1 := (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).1 (by rw [pow_succ]; omega)
  omega

lemma sparse_injective : Function.Injective sparse := by
  intro t t' e
  funext k
  have h1 : sparse t' (2 ^ (2 * k + (t k).toNat)) = true := by rw [← e]; exact (sparse_iff _ _).2 ⟨k, rfl⟩
  obtain ⟨k', hk'⟩ := (sparse_iff _ _).1 h1
  have h2 := Nat.pow_right_injective le_rfl hk'
  have b1 := Bool.toNat_lt (t k)
  have b2 := Bool.toNat_lt (t' k')
  obtain rfl : k = k' := by omega
  have h3 : (t k).toNat = (t' k).toNat := by omega
  revert h3
  cases t k <;> cases t' k <;> simp

/-- **Uncountably many real parameters with an infinite critical orbit satisfy the hypotheses of the theorem of Yoccoz.** -/
theorem not_countable_yoccozParam :
    ¬ {x : ℝ | YoccozParam (x : ℂ) ∧ (range fun n => (fc (x : ℂ))^[n] 0).Infinite}.Countable := by
  intro hc
  choose x hx using exists_itin
  have hinj : Function.Injective fun t => x (sparse t) := fun t t' e => by
    have e' : x (sparse t) = x (sparse t') := e
    exact sparse_injective ((hx (sparse t)).unique (e' ▸ hx (sparse t')))
  have h1 : (range fun t => x (sparse t)).Countable := hc.mono (by
    rintro _ ⟨t, rfl⟩
    exact ⟨(hx _).yoccozParam (sparse_often t), (hx _).infinite_orbit (sparse_often t) (sparse_run t)⟩)
  have : Countable (ℕ → Bool) := by
    have := h1.to_subtype
    exact (rangeFactorization_injective.2 hinj).countable
  -- the diagonal argument
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hg fun n => !(g n n)
  have := congrFun hn n
  simp at this

/-- **Lemma T holds at uncountably many real parameters with an infinite critical orbit.** -/
theorem not_countable_real_parameterRealization :
    ¬ {x : ℝ | (x : ℂ) ∈ MandelbrotSet ∧ (range fun n => (fc (x : ℂ))^[n] 0).Infinite ∧
      ∀ bud : MLC.Research.ReturnBudget, Nonempty (MLC.Research.ParameterRealization MandelbrotSet (x : ℂ) bud)}.Countable := by
  intro hc
  refine not_countable_yoccozParam (hc.mono ?_)
  rintro x ⟨h1, h2⟩
  exact ⟨h1.choose, h2, h1.nonempty_parameterRealization⟩

end

end MLC.Quadratic
