import Mlc.Research.StripBranch
import Mlc.Research.DyadicTips

/-!
# Pull-backs of a wake along a periodic pair of angles

Let `a_0 < b_0 < a_0 + 1` be a pair of preperiodic angles, and let `n` doublings map the pair `(a_{k+1}, b_{k+1})` to `(a_k + m, b_k + m + 1)`,
where `a_0 < a_1`, `b_1 < b_0`, the images of the pair `1` under `1, …, n - 1` doublings are outside `[a_0, b_0]`, and no image of `a_0`, `b_0`
is in the sector `(a_0, b_0)` (`PairPull`).

* `chain_of_wake_of_off`: in `chain_of_wake` no exceptional parameters are necessary, if no image of `u`, `u'` is in the sector
  `(u, u')` (`OffSector`). Otherwise `c` is the landing point of an image `φ` of these rays, so the parameter ray `φ` lands at `c`
  (`lands_of_dynRay`); but `φ` is not in the sector of the wake.
* **`PairPull.exists_wakeNest`**: if the parameter rays `a_0`, `b_0` land together and the pair `0` has its data over the whole wake, then
  **the parameter rays `a_k`, `b_k` land together at `x_k`, for all `k`**, the points `x_k` are different, the wakes decrease, and every
  `c ∈ M ∩ W_k` is inside the dynamical pair `k`, which lands together (`WakeNest`).
* **`WakeNest.pairNest`**, `WakeNest.periodic_land_together`: for `c ∈ M` in all the wakes, the periodic rays `θ = lim a_k`, `θ' = lim b_k` land
  together, if they land at repelling points.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ}

/-! ## The chain without exceptional parameters -/

/-- No image of `u` or `u'` under doubling is in the sector `(u, u')`. -/
def OffSector (u u' : ℝ) : Prop :=
  ∀ (j : ℕ) (l : ℤ), ¬ (u < 2 ^ j * u + l ∧ 2 ^ j * u + l < u') ∧ ¬ (u < 2 ^ j * u' + l ∧ 2 ^ j * u' + l < u')

lemma tendsto_paraRay_add_int {θ : ℝ} {x : ℂ} (l : ℤ) (h : Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 x)) :
    Tendsto (paraRay (θ + l)) (𝓝[>] 1) (𝓝 x) := by
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr using (paraRay_add_int θ l hr).symm

/-- If the ray `φ` of `f_c` lands at `c`, which falls on a repelling cycle, the parameter ray `φ` lands at `c`. -/
lemma lands_of_dynRay (hc : c ∈ MandelbrotSet) {φ : ℝ} {k q : ℕ} {m : ℤ} {α : ℂ} (hq : 1 ≤ q)
    (hm : (2 : ℝ) ^ q * (2 ^ k * φ) = 2 ^ k * φ + m) (hφ : Lands c φ c) (hα : Lands c (2 ^ k * φ) α)
    (hrep : 1 < ‖deriv ((fc c)^[q]) α‖) : Tendsto (paraRay φ) (𝓝[>] 1) (𝓝 c) := by
  have hk : (fc c)^[k] c = α := tendsto_nhds_unique (hφ.iterate hc k) hα
  refine paraRay_lands_of_dynRay_lands hc hq hm hφ (by rwa [hk]) fun h0 => ?_
  obtain ⟨j, -, h0⟩ := (MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c c _).1 h0
  exact iterate_ne_zero_of_repelling hq (iterate_fixed_of_landing hc hm hα) hk hrep j h0

/-- A parameter ray whose angle is not in the sector does not land in the wake. -/
lemma not_mem_wake_of_not_sector {u u' : ℝ} {y : ℂ} (h₁ : Tendsto (paraRay u) (𝓝[>] 1) (𝓝 y))
    (h₂ : Tendsto (paraRay u') (𝓝[>] 1) (𝓝 y)) (h12 : u < u') (h21 : u' < u + 1) {φ : ℝ}
    (hφ : ∀ l : ℤ, ¬ (u < φ + l ∧ φ + l < u')) {x : ℂ} (hx : Tendsto (paraRay φ) (𝓝[>] 1) (𝓝 x)) : x ∉ wake u u' y := by
  obtain ⟨l, hl1, hl2⟩ : ∃ l : ℤ, u < φ + l ∧ φ + l ≤ u + 1 := by
    refine ⟨⌊u - φ⌋ + 1, ?_, ?_⟩ <;> push_cast <;> linarith [Int.lt_floor_add_one (u - φ), Int.floor_le (u - φ)]
  have hx' := tendsto_paraRay_add_int l hx
  have hy : y ∉ wake u u' y := fun h => wake_subset_compl h (Or.inl rfl)
  have h3 : u' ≤ φ + l := not_lt.1 fun h => hφ l ⟨hl1, h⟩
  rcases h3.eq_or_lt with e | h3
  · rw [← e] at hx'
    rwa [tendsto_nhds_unique hx' h₂]
  rcases hl2.eq_or_lt with e | h4
  · rw [e] at hx'
    rwa [tendsto_nhds_unique hx' (tendsto_paraRay_add_one h₁)]
  · exact not_mem_wake_of_tendsto_opposite h₁ h₂ h12 h21 ⟨h3, h4⟩ hx'

variable {u u' : ℝ} {N r q : ℕ}

/-- The data of the pair `i` at every parameter of the wake. -/
theorem ChainAngles.sideData_of_off (A : ChainAngles u u' N r q) (O : OffSector u u') {y : ℂ}
    (h₁ : Tendsto (paraRay u) (𝓝[>] 1) (𝓝 y)) (h₂ : Tendsto (paraRay u') (𝓝[>] 1) (𝓝 y)) (hc : c ∈ MandelbrotSet)
    (hcW : c ∈ wake u u' y) (T : ChainTop c u u' N r q) {i : ℕ} (hi : i ≤ N) (hL : ChainLand c u u' i) :
    SideData (2 ^ i * u) (2 ^ i * u') c := by
  obtain ⟨v, α, -, -, hα₁, hα₂, hrep⟩ := T
  obtain ⟨w, hw₁, hw₂⟩ := hL
  have e : ∀ x : ℝ, 2 ^ (N + r - i) * (2 ^ i * x) = 2 ^ (N + r) * x := fun x => by
    rw [← mul_assoc, ← pow_add]; congr 2; omega
  obtain ⟨⟨m₁, p₁⟩, m₂, p₂⟩ := A.per_i hi
  -- the orbit of `w` does not contain `c`
  have key : ∀ j ≤ N + r - i, (fc c)^[j] w ≠ c := by
    intro j hj hjc
    have l : Lands c (2 ^ (i + j) * u) c := by
      have := hw₁.iterate hc j
      rw [hjc] at this
      rwa [pow_add, mul_comm ((2 : ℝ) ^ i), mul_assoc]
    have e' : (2 : ℝ) ^ (N + r - (i + j)) * (2 ^ (i + j) * u) = 2 ^ (N + r) * u := by
      rw [← mul_assoc, ← pow_add]; congr 2; omega
    obtain ⟨m, hm⟩ := A.per₁
    have hp := lands_of_dynRay hc A.hq (φ := 2 ^ (i + j) * u) (k := N + r - (i + j)) (by rw [e']; exact hm) l (by rw [e']; exact hα₁) hrep
    exact not_mem_wake_of_not_sector h₁ h₂ A.lt (by simpa using A.len_i (Nat.zero_le N)) (fun l => (O (i + j) l).1) hp hcW
  refine ⟨α, w, N + r - i, q, m₁, m₂, A.hq, p₁, p₂, by rw [e]; exact hα₁, by rw [e]; exact hα₂, hrep, hw₁, hw₂, fun hd => ?_,
    fun h => key 0 (Nat.zero_le _) h.symm⟩
  obtain ⟨j, hj, h0⟩ := (MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c w _).1 hd
  exact key (j + 1) hj (by rw [Function.iterate_succ_apply', h0, fc_zero_eq])

/-- **The chain over the wake of its first pair, without exceptional parameters.** -/
theorem chain_of_wake_of_off (A : ChainAngles u u' N r q) (O : OffSector u u') {y : ℂ} (h₁ : Tendsto (paraRay u) (𝓝[>] 1) (𝓝 y))
    (h₂ : Tendsto (paraRay u') (𝓝[>] 1) (𝓝 y)) (hT : ∀ c ∈ MandelbrotSet, c ∈ wake u u' y → ChainTop c u u' N r q)
    (hap : ∀ i, 1 ≤ i → i ≤ N → ∃ m : ℤ, 2 ^ i * u' ≤ u + m ∧ u' + m ≤ 2 ^ i * u + 1) (hc : c ∈ MandelbrotSet) (hcW : c ∈ wake u u' y) :
    (∀ i ≤ N, ChainLand c u u' i) ∧ (∀ i, 1 ≤ i → i ≤ N → ChainOpp c u u' i) ∧ SideIn u u' u u' c ∧ SideData u u' c :=
  chain_of_wake_of_sideData A h₁ h₂ hT hap finite_empty
    (fun c hc hcW _ _ hi hL => A.sideData_of_off O h₁ h₂ hc hcW (hT c hc hcW) hi hL) c hc hcW (notMem_empty c)

/-! ## The pull-backs of a pair of angles -/

/-- The pull-backs `(a_k, b_k)` of the pair `(a_0, b_0)` by `n` doublings. The tail of `a_0`, `b_0` is periodic of period `q` after `r` doublings. -/
structure PairPull (n r q : ℕ) (a b : ℕ → ℝ) (m : ℤ) : Prop where
  hn : 1 ≤ n
  hq : 1 ≤ q
  lt : a 0 < b 0
  len : b 0 < a 0 + 1
  left : a 0 < a 1
  right : b 1 < b 0
  rec_left : ∀ k, (2 : ℝ) ^ n * a (k + 1) = a k + m
  rec_right : ∀ k, (2 : ℝ) ^ n * b (k + 1) = b k + (m + 1 : ℤ)
  per₁ : ∃ l : ℤ, (2 : ℝ) ^ q * (2 ^ r * a 0) = 2 ^ r * a 0 + l
  per₂ : ∃ l : ℤ, (2 : ℝ) ^ q * (2 ^ r * b 0) = 2 ^ r * b 0 + l
  out : ∀ i, 1 ≤ i → i < n → ∃ l : ℤ, 2 ^ i * b 1 < a 0 + l ∧ b 0 + l < 2 ^ i * a 1 + 1
  off : OffSector (a 0) (b 0)

/-- The rays `2^r a_0`, `2^r b_0` land at one repelling point of period `q`. -/
def TailLands (c : ℂ) (a₀ b₀ : ℝ) (r q : ℕ) : Prop :=
  ∃ α : ℂ, Lands c (2 ^ r * a₀) α ∧ Lands c (2 ^ r * b₀) α ∧ 1 < ‖deriv ((fc c)^[q]) α‖

namespace PairPull

variable {n : ℕ} {a b : ℕ → ℝ} {m : ℤ}

lemma two_le (P : PairPull n r q a b m) : (2 : ℝ) ≤ 2 ^ n := by
  simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) P.hn

lemma pow_pred (P : PairPull n r q a b m) : (2 : ℝ) * 2 ^ (n - 1) = 2 ^ n := by
  rw [← pow_succ']; congr 1; have := P.hn; omega

lemma step_left (P : PairPull n r q a b m) (k : ℕ) : a k < a (k + 1) := by
  induction k with
  | zero => exact P.left
  | succ k ih => nlinarith [P.rec_left k, P.rec_left (k + 1), P.two_le]

lemma step_right (P : PairPull n r q a b m) (k : ℕ) : b (k + 1) < b k := by
  induction k with
  | zero => exact P.right
  | succ k ih => nlinarith [P.rec_right k, P.rec_right (k + 1), P.two_le]

lemma a_mono (P : PairPull n r q a b m) : StrictMono a := strictMono_nat_of_lt_succ P.step_left

lemma b_anti (P : PairPull n r q a b m) : StrictAnti b := strictAnti_nat_of_succ_lt P.step_right

lemma lt_k (P : PairPull n r q a b m) (k : ℕ) : a k < b k := by
  induction k with
  | zero => exact P.lt
  | succ k ih =>
    have h1 := P.rec_left k
    have h2 := P.rec_right k
    push_cast at h2
    nlinarith [P.two_le]

lemma len_k (P : PairPull n r q a b m) (k : ℕ) : b k < a k + 1 := by
  linarith [P.len, P.a_mono.monotone (Nat.zero_le k), P.b_anti.antitone (Nat.zero_le k)]

lemma pow_tail (P : PairPull n r q a b m) (k : ℕ) :
    (∃ L : ℤ, (2 : ℝ) ^ (n * k + r) * a k = 2 ^ r * a 0 + L) ∧ ∃ L : ℤ, (2 : ℝ) ^ (n * k + r) * b k = 2 ^ r * b 0 + L := by
  induction k with
  | zero => exact ⟨⟨0, by simp⟩, 0, by simp⟩
  | succ k ih =>
    obtain ⟨⟨L, h⟩, L', h'⟩ := ih
    refine ⟨⟨L + 2 ^ (n * k + r) * m, ?_⟩, L' + 2 ^ (n * k + r) * (m + 1), ?_⟩
    · rw [show n * (k + 1) + r = (n * k + r) + n by ring, pow_add, mul_assoc, P.rec_left k, mul_add, h]; push_cast; ring
    · rw [show n * (k + 1) + r = (n * k + r) + n by ring, pow_add, mul_assoc, P.rec_right k, mul_add, h']; push_cast; ring

lemma exp_eq (P : PairPull n r q a b m) (k : ℕ) : n - 1 + (n * k + r + 1) = n * (k + 1) + r := by
  have := P.hn; rw [mul_add, mul_one]; omega

/-- The images of a periodic tail. -/
lemma per_add {x y : ℝ} (h : ∃ l : ℤ, (2 : ℝ) ^ q * x = x + l) {L : ℤ} (e : y = x + L) : ∃ l : ℤ, (2 : ℝ) ^ q * y = y + l := by
  obtain ⟨l, hl⟩ := h
  exact ⟨l + 2 ^ q * L - L, by rw [e, mul_add, hl]; push_cast; ring⟩

/-- The chain from the pair `k + 1` to the pair `k`. -/
lemma chainAngles (P : PairPull n r q a b m) (k : ℕ) : ChainAngles (a (k + 1)) (b (k + 1)) (n - 1) (n * k + r + 1) q := by
  obtain ⟨⟨L, h⟩, L', h'⟩ := P.pow_tail (k + 1)
  refine ⟨P.hq, P.lt_k _, ?_, ?_, ?_⟩
  · have h1 := P.rec_left k
    have h2 := P.rec_right k
    push_cast at h2
    rw [← P.pow_pred] at h1 h2
    nlinarith [P.len_k k]
  · rw [P.exp_eq]; exact per_add P.per₁ h
  · rw [P.exp_eq]; exact per_add P.per₂ h'

lemma apart (P : PairPull n r q a b m) (k : ℕ) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ n - 1) :
    ∃ l : ℤ, 2 ^ i * b (k + 1) < a (k + 1) + l ∧ b (k + 1) + l < 2 ^ i * a (k + 1) + 1 := by
  obtain ⟨l, hl1, hl2⟩ := P.out i h1 (by have := P.hn; omega)
  have hp : (0 : ℝ) < 2 ^ i := by positivity
  have ha := P.a_mono.monotone (show 1 ≤ k + 1 by omega)
  have hb := P.b_anti.antitone (show 1 ≤ k + 1 by omega)
  exact ⟨l, by nlinarith [P.left], by nlinarith [P.right]⟩

/-- No image of `a_k`, `b_k` is in the sector `(a_k, b_k)`. -/
lemma off_k (P : PairPull n r q a b m) (k : ℕ) : OffSector (a k) (b k) := by
  induction k with
  | zero => exact P.off
  | succ k ih =>
    have hlt := P.lt_k (k + 1)
    have hlen := P.len_k (k + 1)
    intro j l
    rcases Nat.lt_or_ge j n with hj | hj
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · constructor
        · rintro ⟨h1, h2⟩
          have h3 : (0 : ℝ) < l := by linarith
          have h4 : (l : ℝ) < 1 := by linarith
          have h3 : 0 < l := by exact_mod_cast h3
          have h4 : l < 1 := by exact_mod_cast h4
          omega
        · rintro ⟨h1, h2⟩
          have h3 : (-1 : ℝ) < l := by linarith
          have h4 : (l : ℝ) < 0 := by linarith
          have h3 : -1 < l := by exact_mod_cast h3
          have h4 : l < 0 := by exact_mod_cast h4
          omega
      · obtain ⟨t, h1, h2⟩ := P.apart k (i := j) hj0 (by omega)
        have h3 : (2 : ℝ) ^ j * a (k + 1) < 2 ^ j * b (k + 1) := mul_lt_mul_of_pos_left hlt (by positivity)
        have key : ∀ φ : ℝ, φ < a (k + 1) + t → b (k + 1) + t < φ + 1 → ¬ (a (k + 1) < φ + l ∧ φ + l < b (k + 1)) := by
          rintro φ e1 e2 ⟨e3, e4⟩
          have h3 : (0 : ℝ) < ((l + t : ℤ) : ℝ) := by push_cast; linarith
          have h4 : ((l + t : ℤ) : ℝ) < 1 := by push_cast; linarith
          have h3 : 0 < l + t := by exact_mod_cast h3
          have h4 : l + t < 1 := by exact_mod_cast h4
          omega
        exact ⟨key _ (by linarith) h2, key _ h1 (by linarith)⟩
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
      have ha := P.step_left k
      have hb := P.step_right k
      have e1 : (2 : ℝ) ^ (n + i) * a (k + 1) + l = 2 ^ i * a k + ((2 ^ i * m + l : ℤ) : ℝ) := by
        rw [pow_add, mul_comm ((2 : ℝ) ^ n), mul_assoc, P.rec_left k]; push_cast; ring
      have e2 : (2 : ℝ) ^ (n + i) * b (k + 1) + l = 2 ^ i * b k + ((2 ^ i * (m + 1) + l : ℤ) : ℝ) := by
        rw [pow_add, mul_comm ((2 : ℝ) ^ n), mul_assoc, P.rec_right k]; push_cast; ring
      rw [e1, e2]
      exact ⟨fun h => (ih i (2 ^ i * m + l)).1 ⟨ha.trans h.1, h.2.trans hb⟩, fun h => (ih i (2 ^ i * (m + 1) + l)).2 ⟨ha.trans h.1, h.2.trans hb⟩⟩

/-- **The last pair of the chain lands together**, if `c` is inside the pair `k`. -/
theorem chainTop (P : PairPull n r q a b m) (hc : c ∈ MandelbrotSet) (T : TailLands c (a 0) (b 0) r q) {k : ℕ}
    (hS : SideIn (a k) (b k) (a k) (b k) c) : ChainTop c (a (k + 1)) (b (k + 1)) (n - 1) (n * k + r + 1) q := by
  obtain ⟨α, hα₁, hα₂, hrep⟩ := T
  obtain ⟨⟨L, h⟩, L', h'⟩ := P.pow_tail k
  obtain ⟨⟨M, g⟩, M', g'⟩ := P.pow_tail (k + 1)
  obtain ⟨l₁, p₁⟩ : ∃ l : ℤ, (2 : ℝ) ^ q * (2 ^ (n * k + r + 1) * (b k / 2)) = 2 ^ (n * k + r + 1) * (b k / 2) + l :=
    per_add P.per₂ (L := L') (by rw [← h', pow_succ]; ring)
  obtain ⟨l₂, p₂⟩ : ∃ l : ℤ, (2 : ℝ) ^ q * (2 ^ (n * k + r + 1) * ((a k + 1) / 2)) = 2 ^ (n * k + r + 1) * ((a k + 1) / 2) + l :=
    per_add P.per₁ (L := L + 2 ^ (n * k + r)) (by push_cast; rw [← add_assoc, ← h, pow_succ]; ring)
  -- the two rays of the opposite side have preimages that land together
  obtain ⟨v, hv₁, hv₂⟩ := exists_land_together_of_double hc (a := b k / 2) (b := (a k + 1) / 2) (by linarith [P.len_k k]) P.hq p₁ p₂ (by
    obtain ⟨w, w₁, w₂, hw⟩ := sideIn_iff_ptSide.1 hS
    rw [show 2 * ((a k + 1) / 2) = a k + ((1 : ℤ) : ℝ) by push_cast; ring, show 2 * (b k / 2) + 1 = b k + ((1 : ℤ) : ℝ) by push_cast; ring]
    exact sideIn_iff_ptSide.2 ⟨w, tendsto_extRay_add_int 1 w₁, tendsto_extRay_add_int 1 w₂, hw.add_int 1⟩)
  have ha : (2 : ℝ) ^ (n - 1) * a (k + 1) = (a k + m) / 2 := by
    have e : (2 : ℝ) * (2 ^ (n - 1) * a (k + 1)) = 2 ^ n * a (k + 1) := by rw [← P.pow_pred]; ring
    linarith [P.rec_left k]
  have hb : (2 : ℝ) ^ (n - 1) * b (k + 1) = (b k + (m + 1 : ℤ)) / 2 := by
    have e : (2 : ℝ) * (2 ^ (n - 1) * b (k + 1)) = 2 ^ n * b (k + 1) := by rw [← P.pow_pred]; ring
    linarith [P.rec_right k]
  have hα₁' : Lands c (2 ^ (n - 1 + (n * k + r + 1)) * a (k + 1)) α := by rw [P.exp_eq]; exact tendsto_dynRay_add_int M g hα₁
  have hα₂' : Lands c (2 ^ (n - 1 + (n * k + r + 1)) * b (k + 1)) α := by rw [P.exp_eq]; exact tendsto_dynRay_add_int M' g' hα₂
  rcases Int.even_or_odd' m with ⟨t, e | e⟩
  · refine ⟨-v, α, tendsto_dynRay_add_int (t - 1) ?_ (Lands.neg hc hv₂ 0), tendsto_dynRay_add_int t ?_ (Lands.neg hc hv₁ 0), hα₁', hα₂', hrep⟩
    · rw [ha, e]; push_cast; ring
    · rw [hb, e]; push_cast; ring
  · refine ⟨v, α, tendsto_dynRay_add_int t ?_ hv₂, tendsto_dynRay_add_int (t + 1) ?_ hv₁, hα₁', hα₂', hrep⟩
    · rw [ha, e]; push_cast; ring
    · rw [hb, e]; push_cast; ring

end PairPull

/-! ## The nest of wakes -/

/-- The parameter rays `a_k`, `b_k` land together at `x_k`; every `c ∈ M` in the wake `W_k` is inside the pair `k`, and the chain from the pair
`k + 1` to the pair `k` lands together over `W_{k+1}`. -/
structure WakeNest (n : ℕ) (a b : ℕ → ℝ) (x : ℕ → ℂ) : Prop where
  land_left : ∀ k, Tendsto (paraRay (a k)) (𝓝[>] 1) (𝓝 (x k))
  land_right : ∀ k, Tendsto (paraRay (b k)) (𝓝[>] 1) (𝓝 (x k))
  ne : ∀ k, x (k + 1) ≠ x k
  sub : ∀ k, wake (a (k + 1)) (b (k + 1)) (x (k + 1)) ⊆ wake (a k) (b k) (x k)
  side : ∀ k, ∀ c ∈ MandelbrotSet, c ∈ wake (a k) (b k) (x k) → SideIn (a k) (b k) (a k) (b k) c
  data : ∀ k, ∀ c ∈ MandelbrotSet, c ∈ wake (a k) (b k) (x k) → SideData (a k) (b k) c
  chain : ∀ k, ∀ c ∈ MandelbrotSet, c ∈ wake (a (k + 1)) (b (k + 1)) (x (k + 1)) → ∀ i ≤ n - 1, ChainLand c (a (k + 1)) (b (k + 1)) i

namespace PairPull

variable {n : ℕ} {a b : ℕ → ℝ} {m : ℤ}

/-- **One pull-back.** -/
theorem exists_succ (P : PairPull n r q a b m) {k : ℕ} {x : ℂ} (h₁ : Tendsto (paraRay (a k)) (𝓝[>] 1) (𝓝 x))
    (h₂ : Tendsto (paraRay (b k)) (𝓝[>] 1) (𝓝 x)) (hx : TailLands x (a 0) (b 0) r q)
    (hT : ∀ c ∈ MandelbrotSet, c ∈ wake (a k) (b k) x → TailLands c (a 0) (b 0) r q)
    (hS : ∀ c ∈ MandelbrotSet, c ∈ wake (a k) (b k) x → SideIn (a k) (b k) (a k) (b k) c) :
    ∃ y, Tendsto (paraRay (a (k + 1))) (𝓝[>] 1) (𝓝 y) ∧ Tendsto (paraRay (b (k + 1))) (𝓝[>] 1) (𝓝 y) ∧ y ≠ x ∧
      wake (a (k + 1)) (b (k + 1)) y ⊆ wake (a k) (b k) x := by
  have A := P.chainAngles k
  have hxM := mem_mandelbrot_of_tendsto h₁
  have hlt := P.lt_k (k + 1)
  have ha := P.step_left k
  have hb := P.step_right k
  obtain ⟨y, hy⟩ := exists_paraRay_landing_of_per A.hq A.per₁
  have hyx : y ≠ x := by
    rintro rfl
    obtain ⟨α, hα, -, hrep⟩ := hx
    obtain ⟨⟨L, h⟩, -⟩ := P.pow_tail k
    obtain ⟨⟨L', h'⟩, -⟩ := P.pow_tail (k + 1)
    obtain ⟨l, hl⟩ := per_add P.per₁ h
    obtain ⟨l', hl'⟩ := per_add P.per₁ h'
    have d1 : Lands y (a k) y := dynRay_lands_at_paraRay_landing P.hq (m := l) (by rw [pow_add, mul_right_comm, mul_comm, hl]) h₁
      (tendsto_dynRay_add_int L h hα) hrep
    have d2 : Lands y (a (k + 1)) y := dynRay_lands_at_paraRay_landing P.hq (m := l') (by rw [pow_add, mul_right_comm, mul_comm, hl']) hy
      (tendsto_dynRay_add_int L' h' hα) hrep
    have e1 : (fc y)^[n] y = y := tendsto_nhds_unique (d2.iterate hxM n) (tendsto_dynRay_add_int m (P.rec_left k) d1)
    obtain ⟨l₀, hl₀⟩ := P.per₁
    refine iterate_ne_self_of_repelling P.hq (iterate_fixed_of_landing hxM hl₀ hα)
      (tendsto_nhds_unique (d1.iterate hxM (n * k + r)) (tendsto_dynRay_add_int L h hα)) hrep (n - 1) ?_
    rwa [Nat.sub_add_cancel P.hn]
  have hyM := mem_mandelbrot_of_tendsto hy
  have hyW := mem_wake_of_tendsto h₁ h₂ (P.lt_k k) (P.len_k k) ⟨ha, by linarith⟩ hy hyx
  obtain ⟨g₁, g₂⟩ := paraRays_land_of_chain A (P.chainTop hyM (hT y hyM hyW) (hS y hyM hyW)) (Or.inl rfl) hy fun i h1 h2 => by
    obtain ⟨l, e1, e2⟩ := P.apart k h1 h2
    exact ⟨l, e1, by linarith⟩
  exact ⟨y, g₁, g₂, hyx, wake_subset_wake h₁ h₂ g₁ g₂ hlt ha hb (P.len_k k)⟩

/-- **The parameter rays `a_k`, `b_k` land together, for all `k`.** -/
theorem exists_wakeNest (P : PairPull n r q a b m) {x₀ : ℂ} (h₁ : Tendsto (paraRay (a 0)) (𝓝[>] 1) (𝓝 x₀))
    (h₂ : Tendsto (paraRay (b 0)) (𝓝[>] 1) (𝓝 x₀))
    (hT : ∀ c ∈ MandelbrotSet, c ∈ closure (wake (a 0) (b 0) x₀) → TailLands c (a 0) (b 0) r q)
    (hS : ∀ c ∈ MandelbrotSet, c ∈ wake (a 0) (b 0) x₀ → SideIn (a 0) (b 0) (a 0) (b 0) c ∧ SideData (a 0) (b 0) c) :
    ∃ x : ℕ → ℂ, x 0 = x₀ ∧ WakeNest n a b x := by
  -- the statement of level `k`
  set Q : ℕ → ℂ → Prop := fun k x => Tendsto (paraRay (a k)) (𝓝[>] 1) (𝓝 x) ∧ Tendsto (paraRay (b k)) (𝓝[>] 1) (𝓝 x) ∧
    wake (a k) (b k) x ⊆ wake (a 0) (b 0) x₀ ∧
    ∀ c ∈ MandelbrotSet, c ∈ wake (a k) (b k) x → SideIn (a k) (b k) (a k) (b k) c ∧ SideData (a k) (b k) c with hQ
  have hstep : ∀ k x, Q k x → ∃ y, Q (k + 1) y ∧ y ≠ x ∧ wake (a (k + 1)) (b (k + 1)) y ⊆ wake (a k) (b k) x ∧
      ∀ c ∈ MandelbrotSet, c ∈ wake (a (k + 1)) (b (k + 1)) y → ∀ i ≤ n - 1, ChainLand c (a (k + 1)) (b (k + 1)) i := by
    rintro k x ⟨l₁, l₂, hsub, H⟩
    have hT' : ∀ c ∈ MandelbrotSet, c ∈ wake (a k) (b k) x → TailLands c (a 0) (b 0) r q := fun c hc hcW =>
      hT c hc (subset_closure (hsub hcW))
    obtain ⟨y, g₁, g₂, hne, hs⟩ := P.exists_succ l₁ l₂
      (hT x (mem_mandelbrot_of_tendsto l₁) (closure_mono hsub (root_mem_closure_wake l₁ (P.lt_k k) (P.len_k k)))) hT' fun c hc hcW => (H c hc hcW).1
    have key := fun c (hc : c ∈ MandelbrotSet) (hcW : c ∈ wake (a (k + 1)) (b (k + 1)) y) =>
      chain_of_wake_of_off (P.chainAngles k) (P.off_k (k + 1)) g₁ g₂
        (fun c hc hcW => P.chainTop hc (hT' c hc (hs hcW)) (H c hc (hs hcW)).1)
        (fun i h1 h2 => by obtain ⟨l, e1, e2⟩ := P.apart k h1 h2; exact ⟨l, e1.le, e2.le⟩) hc hcW
    exact ⟨y, ⟨g₁, g₂, hs.trans hsub, fun c hc hcW => (key c hc hcW).2.2⟩, hne, hs, fun c hc hcW => (key c hc hcW).1⟩
  have hex : ∀ k, ∃ x, Q k x := fun k => by
    induction k with
    | zero => exact ⟨x₀, h₁, h₂, Subset.rfl, hS⟩
    | succ k ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨y, hy, -⟩ := hstep k x hx
      exact ⟨y, hy⟩
  choose x hx using hex
  have hstep' : ∀ k, x (k + 1) ≠ x k ∧ wake (a (k + 1)) (b (k + 1)) (x (k + 1)) ⊆ wake (a k) (b k) (x k) ∧
      ∀ c ∈ MandelbrotSet, c ∈ wake (a (k + 1)) (b (k + 1)) (x (k + 1)) → ∀ i ≤ n - 1, ChainLand c (a (k + 1)) (b (k + 1)) i := by
    intro k
    obtain ⟨y, hy, h⟩ := hstep k (x k) (hx k)
    rwa [tendsto_nhds_unique hy.1 (hx (k + 1)).1] at h
  exact ⟨x, tendsto_nhds_unique (hx 0).1 h₁, fun k => (hx k).1, fun k => (hx k).2.1, fun k => (hstep' k).1, fun k => (hstep' k).2.1,
    fun k c hc hcW => ((hx k).2.2.2 c hc hcW).1, fun k c hc hcW => ((hx k).2.2.2 c hc hcW).2, fun k => (hstep' k).2.2⟩

end PairPull

/-! ## The periodic rays in the intersection of the wakes -/

/-- Two pairs with disjoint sectors have disjoint sides. -/
lemma ptSide_disjoint (hc : c ∈ MandelbrotSet) {a b a' b' : ℝ} {w w' x : ℂ} (hab' : a' < b') (hba' : b' < a' + 1) {l : ℤ}
    (h1 : b' < a + l) (h2 : b + l < a' + 1) (ha : Lands c a w) (hb : Lands c b w) (ha' : Lands c a' w') (hb' : Lands c b' w')
    (hx : PtSide (psiU c) a b w x) (hx' : PtSide (psiU c) a' b' w' x) : False := by
  refine not_side_opposite hc hab' hba' ha' hb' hx' ?_
  exact PtSide.mono (isInvBottcher_psiU hc) hc h1 h2 (by linarith) (tendsto_extRay_add_int l (tendsto_extRay_of_dynRay ha))
    (tendsto_extRay_add_int l (tendsto_extRay_of_dynRay hb)) (tendsto_extRay_of_dynRay ha'.add_one) (hx.add_int l)

namespace WakeNest

variable {n : ℕ} {a b : ℕ → ℝ} {m : ℤ} {x : ℕ → ℂ}

/-- The root of a wake is not in the closure of the next one. -/
lemma root_not_mem_closure (W : WakeNest n a b x) (k : ℕ) : x k ∉ closure (wake (a (k + 1)) (b (k + 1)) (x (k + 1))) := by
  intro h
  have hM := mem_mandelbrot_of_tendsto (W.land_left k)
  by_cases h' : x k ∈ wake (a (k + 1)) (b (k + 1)) (x (k + 1))
  · exact wake_subset_compl (W.sub k h') (Or.inl rfl)
  · refine W.ne k (frontier_wake_inter_mandelbrot (W.land_left (k + 1)) (W.land_right (k + 1)) ⟨⟨h, ?_⟩, hM⟩).symm
    rwa [(isOpen_wake (W.land_left (k + 1)) (W.land_right (k + 1))).interior_eq]

/-- **The data of `PairNest`** for `c ∈ M` in all the wakes, and the critical values `c, …, f^{n-1}(c)` are not between the pairs. -/
theorem pairNest (W : WakeNest n a b x) (P : PairPull n r q a b m) {θ θ' : ℝ} (hθ : (2 : ℝ) ^ n * θ = θ + m)
    (hθ' : (2 : ℝ) ^ n * θ' = θ' + (m + 1 : ℤ)) (h1 : a 0 < θ) (h2 : θ ≤ θ') (h3 : θ' < b 0) (hc : c ∈ MandelbrotSet)
    (hcW : ∀ k, c ∈ wake (a k) (b k) (x k)) (hne : ∀ w, Lands c (a 0) w → ∀ p, 1 ≤ p → (fc c)^[p] w ≠ w) :
    ∃ z, PairNest c n a b z θ θ' m (m + 1) ∧ ∀ j < n, (fc c)^[j] c ∉ PairNest.region c a b z := by
  have hz := fun k => sideIn_iff_ptSide.1 (W.side k c hc (hcW k))
  choose z z₁ z₂ hz using hz
  have l₁ : ∀ k, Lands c (a k) (z k) := fun k => tendsto_dynRay_of_extRay (z₁ k)
  have l₂ : ∀ k, Lands c (b k) (z k) := fun k => tendsto_dynRay_of_extRay (z₂ k)
  have hit : ∀ k, (fc c)^[n * k] (z k) = z 0 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      have := tendsto_nhds_unique ((l₁ (k + 1)).iterate hc n) (tendsto_dynRay_add_int m (P.rec_left k) (l₁ k))
      rw [mul_add, mul_one, Function.iterate_add_apply, this, ih]
  refine ⟨z, ⟨hc, P.hn, h1, h2, h3, P.len, P.rec_left, P.rec_right, hθ, hθ', l₁, l₂, fun k e => ?_⟩, ?_⟩
  · refine hne _ (l₁ 0) (n * (k + 1)) (Nat.mul_pos P.hn k.succ_pos) ?_
    have := hit (k + 1)
    rwa [e] at this
  · rintro j hj ⟨hin, hout⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hout
      exact not_side_opposite hc (P.lt_k k) (P.len_k k) (l₁ k) (l₂ k) (hz k) hk
    · have A := P.chainAngles 0
      have hw : ∀ i, ∃ w, i ≤ n - 1 → Lands c (2 ^ i * a 1) w ∧ Lands c (2 ^ i * b 1) w := fun i => by
        by_cases hi : i ≤ n - 1
        · obtain ⟨w, hw⟩ := W.chain 0 c hc (hcW 1) i hi
          exact ⟨w, fun _ => hw⟩
        · exact ⟨0, fun h => (hi h).elim⟩
      choose w hw using hw
      have h0 := hw 0 (Nat.zero_le _)
      have e0 : w 0 = z 1 := tendsto_nhds_unique (by simpa using h0.1) (l₁ 1)
      have hc0 : c ∈ chainSide c (a 1) (b 1) 0 (w 0) := by
        show PtSide (psiU c) (2 ^ 0 * a 1) (2 ^ 0 * b 1) (w 0) c
        rw [pow_zero, one_mul, one_mul, e0]
        exact hz 1
      have hb := (A.bij hc (w := w) (fun i hi => hw i hi) (i := 0) j (by omega)).1
      have hcj : (fc c)^[j] c ∈ chainSide c (a 1) (b 1) (0 + j) (w (0 + j)) := hb ▸ mem_image_of_mem _ hc0
      rw [zero_add] at hcj
      obtain ⟨l, e1, e2⟩ := P.out j hj0 hj
      have hwj := hw j (by omega)
      exact ptSide_disjoint hc (A.lt_i j) (A.len_i (by omega)) e1 e2 (l₁ 0) (l₂ 0) hwj.1 hwj.2 hin hcj

/-- **In the intersection of the wakes the periodic rays `θ`, `θ'` land together**, if they land at repelling points. -/
theorem periodic_land_together (W : WakeNest n a b x) (P : PairPull n r q a b m) {θ θ' : ℝ} (hθ : (2 : ℝ) ^ n * θ = θ + m)
    (hθ' : (2 : ℝ) ^ n * θ' = θ' + (m + 1 : ℤ)) (h1 : a 0 < θ) (h2 : θ ≤ θ') (h3 : θ' < b 0) (hc : c ∈ MandelbrotSet)
    (hcW : ∀ k, c ∈ wake (a k) (b k) (x k)) (hne : ∀ w, Lands c (a 0) w → ∀ p, 1 ≤ p → (fc c)^[p] w ≠ w) {w w' : ℂ}
    (hw : Lands c θ w) (hw' : Lands c θ' w') (hrep : 1 < ‖deriv ((fc c)^[n]) w‖) (hrep' : 1 < ‖deriv ((fc c)^[n]) w'‖) : w = w' := by
  obtain ⟨z, D, hcrit⟩ := W.pairNest P hθ hθ' h1 h2 h3 hc hcW hne
  exact D.limits_land_together hcrit hw hw' hrep hrep'

end WakeNest

end

end MLC.Quadratic
