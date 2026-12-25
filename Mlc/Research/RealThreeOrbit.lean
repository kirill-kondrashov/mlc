import Mlc.Research.BlockItinerary
import Mlc.Research.RealThreeCycle

/-!
# Renormalizable parameters with an infinite critical orbit

For the real parameters `x ∈ [-1.7899, -1.7880]`, near the tip of the copy of `M` of period `3`, the map `f³` has a repelling fixed point `tripFix x ≈ 0.1` near `0`,
and `f³` near `0` looks like a quadratic map near the parameter `-2`, turned over. So the points `-f^{3n}(0)` have the letters `A`, `C`, `B` with
respect to `±tripFix x`, and `BlockItinerary.lean` gives a parameter for every sequence of the blocks `C A` and `C A B`.

* `trip_anti`, `tripFix`, `continuousOn_tripFix`: the fixed point of `f³`, and its continuity in `x`.
* `threeIntervals_of_mem`: these parameters are renormalizable with the period `3`.
* `threeFamily`, `exists_threeStage`: the hypotheses of `BlockItinerary.lean`.
* `parameterRealization_of_threeItin`: Lemma T, and every cycle is repelling, by the puzzle of the rays `k/9` at the cycle of `tripFix x`.
* **`not_countable_renormalizable_parameterRealization`**: there are uncountably many renormalizable real parameters with an infinite critical orbit
  that satisfy the hypotheses of the theorem for the rays at repelling cycles; they do not satisfy those of the theorem of Yoccoz for the rays at a fixed point.

Step R8 of `docs/plans/finitely_renormalizable.md`.
-/

open Complex Filter Topology Set

namespace MLC.Quadratic

noncomputable section

variable {x : ℝ}

/-- The interval of the parameters. -/
abbrev Wx : Set ℝ := Icc (-1.7899) (-1.7880)

/-! ## The map `f³` near `0` -/

/-- The map `f³` on the real line. -/
def trip (x t : ℝ) : ℝ := ((t ^ 2 + x) ^ 2 + x) ^ 2 + x

lemma trip_neg (x t : ℝ) : trip x (-t) = trip x t := by simp only [trip, neg_sq]

lemma rorb_trip (x : ℝ) (n : ℕ) : rorb x (3 * (n + 1)) = trip x (rorb x (3 * n)) := rfl

/-- The first two images of a point near `0`. -/
lemma trip_steps (hx : x ∈ Wx) {t : ℝ} (h0 : -0.3 ≤ t) (h1 : t ≤ 0.3) :
    (-1.79 ≤ t ^ 2 + x ∧ t ^ 2 + x ≤ -1.698) ∧ 1.09 ≤ (t ^ 2 + x) ^ 2 + x ∧ (t ^ 2 + x) ^ 2 + x ≤ 1.42 := by
  obtain ⟨x1, x2⟩ := hx
  have a1 : t ^ 2 ≤ 0.09 := by nlinarith
  have a2 : -1.79 ≤ t ^ 2 + x ∧ t ^ 2 + x ≤ -1.698 := ⟨by linarith [sq_nonneg t], by linarith⟩
  have := sq_bounds_neg (a := 1.698) (b := 1.79) (by norm_num) a2.1 a2.2
  norm_num at this
  exact ⟨a2, by linarith [this.1], by linarith [this.2]⟩

/-- **`f³` decreases on `[0, 0.3]`.** -/
lemma trip_anti (hx : x ∈ Wx) {t u : ℝ} (h0 : 0 ≤ t) (htu : t < u) (h1 : u ≤ 0.3) : trip x u < trip x t := by
  obtain ⟨-, b1, -⟩ := trip_steps hx (by linarith) (htu.le.trans h1)
  obtain ⟨⟨-, c2⟩, c1, -⟩ := trip_steps hx (by linarith) h1
  have e1 : t ^ 2 + x < u ^ 2 + x := by nlinarith
  have e2 : (u ^ 2 + x) ^ 2 + x < (t ^ 2 + x) ^ 2 + x := by nlinarith
  show ((u ^ 2 + x) ^ 2 + x) ^ 2 + x < ((t ^ 2 + x) ^ 2 + x) ^ 2 + x
  nlinarith

lemma trip_bound (hx : x ∈ Wx) {t : ℝ} (h0 : -0.21 ≤ t) (h1 : t ≤ 0.21) : -0.3 ≤ trip x t ∧ trip x t ≤ 0.3 := by
  obtain ⟨x1, x2⟩ := hx
  have a1 : t ^ 2 ≤ 0.0441 := by nlinarith
  have a2 := sq_bounds_neg (a := 1.7439) (b := 1.7899) (t := t ^ 2 + x) (by norm_num) (by linarith [sq_nonneg t]) (by linarith)
  norm_num at a2
  have a3 := sq_bounds (a := 1.2512) (b := 1.416) (t := (t ^ 2 + x) ^ 2 + x) (by norm_num) (by linarith [a2.1]) (by linarith [a2.2])
  norm_num at a3
  exact ⟨by unfold trip; linarith [a3.1], by unfold trip; linarith [a3.2]⟩

/-! ## The fixed point -/

lemma continuous_trip (t : ℝ) : Continuous fun x => trip x t := by unfold trip; fun_prop

lemma exists_tripFix (hx : x ∈ Wx) : ∃ t, 0.088 ≤ t ∧ t ≤ 0.115 ∧ trip x t = t := by
  obtain ⟨x1, x2⟩ := hx
  have hc : Continuous (fun t : ℝ => trip x t - t) := by unfold trip; fun_prop
  have hl : trip x 0.115 - 0.115 ≤ 0 := by
    have k1 := sq_bounds_neg (a := 1.774775) (b := 1.776675) (t := 0.115 ^ 2 + x) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
    have k2 := sq_bounds (a := 1.3599) (b := 1.3686) (t := (0.115 ^ 2 + x) ^ 2 + x) (by norm_num) (by norm_num at k1 ⊢; linarith [k1.1])
      (by norm_num at k1 ⊢; linarith [k1.2])
    unfold trip
    norm_num at k2 ⊢; linarith [k2.2]
  have hr : 0 ≤ trip x 0.088 - 0.088 := by
    have k1 := sq_bounds_neg (a := 1.780256) (b := 1.782156) (t := 0.088 ^ 2 + x) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
    have k2 := sq_bounds (a := 1.3794) (b := 1.3882) (t := (0.088 ^ 2 + x) ^ 2 + x) (by norm_num) (by norm_num at k1 ⊢; linarith [k1.1])
      (by norm_num at k1 ⊢; linarith [k1.2])
    unfold trip
    norm_num at k2 ⊢; linarith [k2.1]
  have hab : (0.088 : ℝ) ≤ 0.115 := by norm_num
  obtain ⟨t, h1, h2, e⟩ := exists_zero hab hc (Or.inr ⟨hl, hr⟩)
  exact ⟨t, h1, h2, sub_eq_zero.1 e⟩

open Classical in
/-- The fixed point of `f³` near `0.1`. -/
def tripFix (x : ℝ) : ℝ := if hx : x ∈ Wx then (exists_tripFix hx).choose else 0

lemma tripFix_spec (hx : x ∈ Wx) : 0.088 ≤ tripFix x ∧ tripFix x ≤ 0.115 ∧ trip x (tripFix x) = tripFix x := by
  rw [tripFix, dite_eq_left hx]; exact (exists_tripFix hx).choose_spec

lemma lt_tripFix_iff (hx : x ∈ Wx) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 0.3) : t < tripFix x ↔ t < trip x t := by
  obtain ⟨c1, c2, e⟩ := tripFix_spec hx
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := trip_anti hx h0 h (by linarith)
    linarith
  · by_contra hcon
    rcases (not_lt.1 hcon).eq_or_lt with h2 | h2
    · rw [← h2, e] at h; exact h.false
    · have := trip_anti hx (by linarith) h2 h1
      linarith

lemma tripFix_lt_iff (hx : x ∈ Wx) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 0.3) : tripFix x < t ↔ trip x t < t := by
  obtain ⟨c1, c2, e⟩ := tripFix_spec hx
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := trip_anti hx (by linarith) h h1
    linarith
  · by_contra hcon
    rcases (not_lt.1 hcon).eq_or_lt with h2 | h2
    · rw [h2, e] at h; exact h.false
    · have := trip_anti hx h0 h2 (by linarith)
      linarith

/-- **The fixed point is continuous in the parameter.** -/
theorem continuousOn_tripFix : ContinuousOn tripFix Wx := by
  intro x₀ hx₀
  obtain ⟨c1, c2, -⟩ := tripFix_spec hx₀
  refine tendsto_order.2 ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rcases lt_or_ge t 0.088 with h | h
    · filter_upwards [self_mem_nhdsWithin] with x hx using h.trans_le (tripFix_spec hx).1
    have h0 : 0 ≤ t := by linarith
    have h1 : t ≤ 0.3 := by linarith
    filter_upwards [self_mem_nhdsWithin, (continuous_trip t).continuousWithinAt.eventually (lt_mem_nhds ((lt_tripFix_iff hx₀ h0 h1).1 ht))] with x hx h2
    exact (lt_tripFix_iff hx h0 h1).2 h2
  · rcases lt_or_ge 0.115 t with h | h
    · filter_upwards [self_mem_nhdsWithin] with x hx using (tripFix_spec hx).2.1.trans_lt h
    have h0 : 0 ≤ t := by linarith
    have h1 : t ≤ 0.3 := by linarith
    filter_upwards [self_mem_nhdsWithin, (continuous_trip t).continuousWithinAt.eventually (gt_mem_nhds ((tripFix_lt_iff hx₀ h0 h1).1 ht))] with x hx h2
    exact (tripFix_lt_iff hx h0 h1).2 h2

/-! ## The first points of the critical orbit -/

/-- Bounds that are linear in the parameter. -/
lemma three_bounds (hx : x ∈ Wx) : (0.19 < rorb x 3 ∧ rorb x 3 < 0.21) ∧ rorb x 4 < -1.7 ∧ 1.2 < rorb x 5 ∧ (-0.21 < rorb x 6 ∧ rorb x 6 < -0.16) ∧
    -rorb x 3 ≤ rorb x 6 := by
  obtain ⟨s, hs⟩ : ∃ s, x = -1.7899 + s := ⟨x + 1.7899, by ring⟩
  have s0 : 0 ≤ s := by linarith [hx.1]
  have s1 : s ≤ 0.0019 := by linarith [hx.2]
  have ss : s ^ 2 ≤ 0.0019 * s := by nlinarith
  have ss0 := sq_nonneg s
  have sx : x ^ 2 = 1.7899 ^ 2 - 2 * 1.7899 * s + s ^ 2 := by rw [hs]; ring
  have e2 : rorb x 2 = x ^ 2 + x := by simp [rorb]
  have e3 : rorb x 3 = rorb x 2 ^ 2 + x := rfl
  have e4 : rorb x 4 = rorb x 3 ^ 2 + x := rfl
  have e5 : rorb x 5 = rorb x 4 ^ 2 + x := rfl
  have e6 : rorb x 6 = rorb x 5 ^ 2 + x := rfl
  have b2 : 1.41384 - 2.58 * s ≤ rorb x 2 ∧ rorb x 2 ≤ 1.41385 - 2.577 * s := by
    rw [e2, sx]; constructor <;> linarith
  have b3 : 0.20904 - 6.3 * s ≤ rorb x 3 ∧ rorb x 3 ≤ 0.20908 - 6.27 * s := by
    have := sq_bounds (by linarith) b2.1 b2.2
    rw [e3]; constructor <;> linarith [this.1, this.2]
  have b4 : -(1.74621 + 1.64 * s) ≤ rorb x 4 ∧ rorb x 4 ≤ -(1.74618 + 1.54 * s) := by
    have := sq_bounds (by linarith) b3.1 b3.2
    rw [e4]; constructor <;> linarith [this.1, this.2]
  have b5 : 1.25924 + 6.37 * s ≤ rorb x 5 ∧ rorb x 5 ≤ 1.25935 + 6.74 * s := by
    have := sq_bounds_neg (by linarith) b4.1 b4.2
    rw [e5]; constructor <;> linarith [this.1, this.2]
  have b6 : -0.20422 + 17 * s ≤ rorb x 6 ∧ rorb x 6 ≤ -0.20393 + 18.1 * s := by
    have := sq_bounds (by linarith) b5.1 b5.2
    rw [e6]; constructor <;> linarith [this.1, this.2]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ?_⟩ <;> linarith [b3.1, b3.2, b4.1, b4.2, b5.1, b6.1, b6.2]

/-- **These parameters are renormalizable with the period `3`.** -/
theorem threeIntervals_of_mem (hx : x ∈ Wx) : ThreeIntervals x := by
  obtain ⟨⟨h3, h3'⟩, h4, h5, -, h6⟩ := three_bounds hx
  exact .of_rorb (by linarith [hx.1]) (by linarith [hx.2]) h6 (by linarith) (by linarith) (by linarith)

/-! ## The itineraries -/

/-- The parameters at which `-f⁹(0)` has the letter `B`. -/
def Vx : Set ℝ := {x | x ∈ Wx ∧ tripFix x ≤ -rorb x 9}

/-- **The points `-f^{3n}(0)`.** -/
theorem threeFamily : BlockFamily Vx (fun x n => -rorb x (3 * n)) tripFix where
  cont n := (continuous_rorb _).neg
  contb := continuousOn_tripFix.mono fun _ h => h.1
  pos hx := by linarith [(tripFix_spec hx.1).1]
  zero _ := neg_zero
  next _ m n e := by simp only [rorb_trip, neg_injective e]
  fix {x} hx n e := by
    have h := (tripFix_spec hx.1).2.2
    have e' : trip x (rorb x (3 * n)) = tripFix x := by
      rcases e with e | e
      · rw [← trip_neg, e, h]
      · rw [neg_injective e, h]
    simp only [rorb_trip, e']
  left {x} hx n h0 h1 := by
    obtain ⟨c1, c2, h⟩ := tripFix_spec hx.1
    have := trip_anti hx.1 h0 h1 (by linarith)
    simp only [rorb_trip]
    rw [trip_neg] at this
    linarith
  two {x} hx := by
    have h1 := (three_bounds hx.1).2.2.2.1.2
    show tripFix x ≤ -rorb x 6
    linarith [(tripFix_spec hx.1).2.1]
  three hx := hx.2

/-- The start: the letters `A B B`, then `C`. -/
lemma exists_threeStage : ∃ q, BlockFamily.Stage Vx (fun x n => -rorb x (3 * n)) tripFix 4 q := by
  have hW : uIcc (-1.7899 : ℝ) (-1.7880) = Wx := uIcc_of_le (by norm_num)
  have hu : (-1.7899 : ℝ) ∈ Wx := ⟨le_rfl, by norm_num⟩
  have hv : (-1.7880 : ℝ) ∈ Wx := ⟨by norm_num, le_rfl⟩
  have hc : ContinuousOn (fun c => -rorb c 9 - tripFix c) (uIcc (-1.7899) (-1.7880)) := by
    rw [hW]; exact (continuous_rorb 9).neg.continuousOn.sub continuousOn_tripFix
  have n1 : 0.115 ≤ -rorb (-1.7899) 9 := by norm_num [rorb]
  have n2 : -rorb (-1.7880) 9 ≤ 0.088 := by norm_num [rorb]
  have n3 : 0.115 ≤ -rorb (-1.7899) 12 := by norm_num [rorb]
  obtain ⟨w, hw, e, h1⟩ := exists_first_hit (a := 0) hc (by linarith [(tripFix_spec hu).2.1]) (by linarith [(tripFix_spec hv).1])
  have hJ : uIcc (-1.7899) w ⊆ Vx := fun c hc => ⟨by rw [← hW]; exact uIcc_subset_uIcc left_mem_uIcc hw hc, by linarith [h1 c hc]⟩
  have hwV := hJ right_mem_uIcc
  obtain ⟨q, hq, -⟩ := threeFamily.exists_stage (k := 4) hJ ((tripFix_spec hu).2.1.trans n3) (by
    have : -rorb w (3 * 3) = tripFix w := sub_eq_zero.1 e
    rw [threeFamily.fix hwV (n := 3) (Or.inl this)]
    linarith [threeFamily.pos hwV])
  exact ⟨q, hq⟩

/-- The itinerary of the points `-f^{3n}(0)`. -/
abbrev ThreeItin (s : ℕ → Bool) (x : ℝ) : Prop := BlockFamily.Itin Vx (fun x n => -rorb x (3 * n)) tripFix s x

variable {s : ℕ → Bool}

/-- The points `f^{3n}(0)` stay near `0`. -/
lemma ThreeItin.small (h : ThreeItin s x) (k : ℕ) : -0.3 ≤ rorb x (3 * k) ∧ rorb x (3 * k) ≤ 0.3 := by
  have hx := h.mem.1
  obtain ⟨⟨h3, h3'⟩, -, -, ⟨h6, h6'⟩, -⟩ := three_bounds hx
  obtain ⟨c1, c2, -⟩ := tripFix_spec hx
  have hC : ∀ n, -0.115 ≤ rorb x (3 * blockTime s n) ∧ rorb x (3 * blockTime s n) ≤ 0 := fun n => by
    have : 0 ≤ -rorb x (3 * blockTime s n) ∧ -rorb x (3 * blockTime s n) ≤ tripFix x := h.C n
    constructor <;> linarith [this.1, this.2]
  rcases Nat.lt_or_ge k 4 with hk | hk
  · interval_cases k
    · show -0.3 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 0.3
      norm_num
    · exact ⟨show -0.3 ≤ rorb x 3 by linarith, show rorb x 3 ≤ 0.3 by linarith⟩
    · exact ⟨show -0.3 ≤ rorb x 6 by linarith, show rorb x 6 ≤ 0.3 by linarith⟩
    · exact trip_bound hx (t := rorb x 6) (by linarith) (by linarith)
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
    obtain ⟨n, e | e | ⟨-, e⟩⟩ := exists_block s i <;> rw [e]
    · constructor <;> linarith [(hC n).1, (hC n).2]
    · exact trip_bound hx (t := rorb x (3 * blockTime s n)) (by linarith [(hC n).1]) (by linarith [(hC n).2])
    · -- the point before is between `0` and `f³(0)`
      refine trip_bound hx (t := rorb x (3 * (blockTime s n + 1))) ?_ ?_
      · have : -rorb x (3 * (blockTime s n + 1)) < -tripFix x := h.lt_A threeFamily n
        linarith
      · rw [rorb_trip, ← trip_neg]
        have h0 : trip x 0 = rorb x 3 := rfl
        rcases (hC n).2.eq_or_lt with h1 | h1
        · rw [h1, neg_zero, h0]; exact h3'.le
        · have := trip_anti hx le_rfl (neg_pos.2 h1) (by linarith [(hC n).1])
          linarith

/-- **Lemma T**, and every cycle is repelling, if the block `C A B` occurs infinitely often. -/
theorem parameterRealization_of_threeItin (h : ThreeItin s x) (hs : ∀ X, ∃ n, X ≤ n ∧ s n = true) :
    (∀ bud : MLC.Research.ReturnBudget, Nonempty (MLC.Research.ParameterRealization MandelbrotSet (x : ℂ) bud)) ∧ AllCyclesRepelling (x : ℂ) := by
  have hx := h.mem.1
  obtain ⟨x1, x2⟩ := id hx
  obtain ⟨c1, c2, hfix⟩ := tripFix_spec hx
  have hne : ∀ k, rorb x (3 * k) ≠ tripFix x := fun k e => h.ne_neg threeFamily k (show -rorb x (3 * k) = _ by rw [e])
  have hne' : ∀ k, rorb x (3 * k) ≠ -tripFix x := fun k e => h.ne_pos threeFamily k (show -rorb x (3 * k) = _ by rw [e, neg_neg])
  have hstep := fun k => trip_steps hx (h.small k).1 (h.small k).2
  -- the cycle
  set q₃ := tripFix x
  obtain ⟨q₁, e3⟩ : ∃ q, q₃ ^ 2 + x = q := ⟨_, rfl⟩
  obtain ⟨q₂, e1⟩ : ∃ q, q₁ ^ 2 + x = q := ⟨_, rfl⟩
  have e2 : q₂ ^ 2 + x = q₃ := by rw [← e1, ← e3]; exact hfix
  have a1 : -1.783 < q₁ ∧ q₁ < -1.774 := by
    have := sq_bounds (by norm_num) c1 c2
    norm_num at this; constructor <;> linarith [this.1, this.2]
  have a2 : 1.357 < q₂ ∧ q₂ < 1.392 := by
    have := sq_bounds_neg (a := 1.774) (b := 1.783) (by norm_num) a1.1.le a1.2.le
    norm_num at this; constructor <;> linarith [this.1, this.2]
  have hrep : 1 < 8 * (-q₁ * q₂ * q₃) := by
    have d1 : 1.774 * 1.357 ≤ -q₁ * q₂ := mul_le_mul (by linarith) a2.1.le (by norm_num) (by linarith)
    have d2 : 1.774 * 1.357 * 0.088 ≤ -q₁ * q₂ * q₃ := mul_le_mul d1 c1 (by norm_num) (le_trans (by norm_num) d1)
    norm_num at d2 ⊢; linarith
  have hq : ThreeCycle x q₁ q₂ q₃ := ⟨real_mem_M ⟨by linarith, by linarith⟩, e1, e2, e3, by linarith, by linarith, by linarith, hrep⟩
  -- the times modulo `3`
  have hmod : ∀ n, ∃ k, n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2 := fun n => ⟨n / 3, by omega⟩
  have r1 : ∀ k, rorb x (3 * k + 1) ≤ -1.698 := fun k => (hstep k).1.2
  have r2 : ∀ k, 1.09 ≤ rorb x (3 * k + 2) := fun k => (hstep k).2.1
  refine hq.realSystem.parameterRealization_and_repelling (fun n i => ?_) (fun j hj => ?_) (fun X => ?_)
  · have key : ∀ a : ℝ, (a = q₁ ∨ a = q₂ ∨ a = q₃) → rorb x n ≠ a := by
      intro a ha e
      obtain ⟨k, rfl | rfl | rfl⟩ := hmod n
      · have := h.small k
        rcases ha with rfl | rfl | rfl
        · linarith
        · linarith
        · exact hne k e
      · have := r1 k
        rcases ha with rfl | rfl | rfl
        · refine hne (k + 1) ?_
          show (rorb x (3 * k + 1) ^ 2 + x) ^ 2 + x = _
          rw [e, e1, e2]
        · linarith
        · linarith
      · have := r2 k
        rcases ha with rfl | rfl | rfl
        · linarith
        · refine hne (k + 1) ?_
          show rorb x (3 * k + 2) ^ 2 + x = _
          rw [e, e2]
        · linarith
    fin_cases i
    · exact key _ (Or.inr (Or.inl rfl))
    · exact key _ (Or.inr (Or.inr rfl))
    · exact key _ (Or.inl rfl)
    · exact key _ (Or.inr (Or.inl rfl))
    · exact key _ (Or.inr (Or.inr rfl))
    · exact key _ (Or.inl rfl)
  · obtain ⟨k, rfl | rfl | rfl⟩ := hmod j
    · obtain ⟨i, hi⟩ := h.separated threeFamily (show 1 ≤ k by omega)
      refine ⟨3 * i, 1, ?_⟩
      rw [← mul_add]
      show Btw q₃ _ _ ∨ Btw (-q₃) _ _
      have hi' : ¬ ((-rorb x (3 * i) < -q₃ ↔ -rorb x (3 * (i + k)) < -q₃) ∧ (q₃ < -rorb x (3 * i) ↔ q₃ < -rorb x (3 * (i + k)))) := hi
      rcases lt_or_gt_of_ne (hne i) with g1 | g1 <;> rcases lt_or_gt_of_ne (hne (i + k)) with g2 | g2
      · rcases lt_or_gt_of_ne (hne' i) with g3 | g3 <;> rcases lt_or_gt_of_ne (hne' (i + k)) with g4 | g4
        · exact absurd ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, ⟨fun _ => by linarith, fun _ => by linarith⟩⟩ hi'
        · exact Or.inr (Or.inl ⟨g3, g4⟩)
        · exact Or.inr (Or.inr ⟨g4, g3⟩)
        · exact absurd ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, ⟨fun _ => by linarith, fun _ => by linarith⟩⟩ hi'
      · exact Or.inl (Or.inl ⟨g1, g2⟩)
      · exact Or.inl (Or.inr ⟨g2, g1⟩)
      · exact absurd ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, ⟨fun _ => by linarith, fun _ => by linarith⟩⟩ hi'
    · refine ⟨0, 1, ?_⟩
      rw [zero_add]
      show Btw q₃ 0 _ ∨ Btw (-q₃) 0 _
      exact Or.inr (Or.inr ⟨by linarith [r1 k], by linarith⟩)
    · refine ⟨0, 1, ?_⟩
      rw [zero_add]
      show Btw q₃ 0 _ ∨ Btw (-q₃) 0 _
      exact Or.inl (Or.inl ⟨by linarith, by linarith [r2 k]⟩)
  · obtain ⟨n, hn, hn'⟩ := hs X
    refine ⟨3 * (blockTime s n + 2), by have := le_blockTime s n; omega, fun i => ?_⟩
    have g1 : q₃ < -rorb x (3 * (blockTime s n + 2)) := h.lt_B threeFamily hn'
    have g2 := (h.small (blockTime s n + 2)).1
    have k1 : Btw q₂ (-rorb x (3 * (blockTime s n + 2))) (-q₁) := Or.inl ⟨by linarith, by linarith⟩
    have k2 : Btw q₃ (-rorb x (3 * (blockTime s n + 2))) (-q₂) := Or.inr ⟨by linarith, by linarith⟩
    have k3 : Btw q₃ (-rorb x (3 * (blockTime s n + 2))) (-q₃) := Or.inr ⟨by linarith, by linarith⟩
    fin_cases i
    · exact ⟨1, k2⟩
    · exact ⟨1, k3⟩
    · exact ⟨0, k1⟩
    · exact ⟨1, k2⟩
    · exact ⟨1, k3⟩
    · exact ⟨0, k1⟩

/-- **Uncountably many renormalizable real parameters with an infinite critical orbit satisfy the hypotheses of the theorem for the rays at repelling
cycles**, so Lemma T holds at them. All their cycles are repelling. They do not satisfy the hypotheses of the theorem of Yoccoz for the rays at a fixed point. -/
theorem not_countable_renormalizable_parameterRealization :
    ¬ {x : ℝ | ThreeIntervals x ∧ ¬ YoccozParam (x : ℂ) ∧ (range fun n => (fc (x : ℂ))^[n] 0).Infinite ∧ AllCyclesRepelling (x : ℂ) ∧
      ∀ bud : MLC.Research.ReturnBudget, Nonempty (MLC.Research.ParameterRealization MandelbrotSet (x : ℂ) bud)}.Countable := by
  refine threeFamily.not_countable exists_threeStage fun s x hs hrun h => ?_
  have h3 := threeIntervals_of_mem h.mem.1
  obtain ⟨h4, h5⟩ := parameterRealization_of_threeItin h hs
  refine ⟨h3, h3.not_yoccozParam, ?_, h5, h4⟩
  refine infinite_of_injective_forall_mem (f := fun n => (fc (x : ℂ))^[3 * n] 0) (fun m n e => ?_) fun n => ⟨3 * n, rfl⟩
  have e' : (fc (x : ℂ))^[3 * m] 0 = (fc (x : ℂ))^[3 * n] 0 := e
  rw [iterate_eq_rorb, iterate_eq_rorb] at e'
  exact h.injective threeFamily hs hrun (congrArg Neg.neg (Complex.ofReal_injective e'))

end

end MLC.Quadratic
