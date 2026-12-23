import Mlc.Research.SixthShrink
import Mlc.Research.TipApprox
import Mlc.Foundations.FDynStar

/-!
# Pairs of dynamical rays that approximate the pair `L_n`, `R_n` from inside

Put `L_{n,k} = L_n + e_k/4^n`, `R_{n,k} = R_n - e_k/4^n` with `e_k = 1/(56 · 8^k)` (`innerL`, `innerR`). Let `c ∈ M` be such that
the rays `1/7`, `2/7`, `4/7` land at a repelling fixed point `α`, and `c` is on the sides `(1/7, 2/7)` and `(L_1, R_1)`.

* `star_land`: the three families of pairs of `StarData` land together. The pair `A_{k+1}` is a pull-back of `C_k` through the
  critical value, so `c` must be inside `C_k ⊇ (9/56, 15/56) ⊇ (L_1, R_1)`; the first pair shares the ray `9/56 = L_1` with the last
  (`PtSide.mono_left`).
* `inner_pairs_land`: the rays `L_{n,k}`, `R_{n,k}` land together, for all `n`, `k`; `sideData_inner` is their `SideData`.
* **`false_of_not_inner`** (rigidity): if `c` is on the side `(L_n, R_n)`, it is on the side `(L_{n,k}, R_{n,k})` for some `k`.
  Otherwise `(-f²)^n(c)` is in the sector `(1/7, 2/7)` at `α` and not inside any pair `C_k`, hence it is `α`
  (`StarData.eq_of_star`), which is not on the side of a pair of rays that land at `α`.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c α : ℂ}

/-! ## The angles -/

/-- The angle `L_{n,k} = L_n + e_k/4^n`. -/
def innerL (n k : ℕ) : ℝ := sixthL n + starE k / 4 ^ n

/-- The angle `R_{n,k} = R_n - e_k/4^n`. -/
def innerR (n k : ℕ) : ℝ := sixthR n - starE k / 4 ^ n

lemma innerL_zero (k : ℕ) : innerL 0 k = 1 / 7 + starE k := by unfold innerL; rw [sixthL_zero]; norm_num

lemma innerR_zero (k : ℕ) : innerR 0 k = 2 / 7 - starE k := by unfold innerR; rw [sixthR_zero]; norm_num

lemma four_mul_inner_succ (n k : ℕ) :
    4 * innerL (n + 1) k = innerL n k + 1 / 2 ∧ 4 * innerR (n + 1) k = innerR n k + 1 / 2 := by
  obtain ⟨e1, e2⟩ := four_mul_sixth_succ n
  have e : 4 * (starE k / 4 ^ (n + 1)) = starE k / 4 ^ n := by rw [pow_succ]; field_simp
  unfold innerL innerR
  constructor <;> linarith

lemma inner_bounds (n k : ℕ) : sixthL n < innerL n k ∧ innerL n k < 1 / 6 ∧ 1 / 6 < innerR n k ∧ innerR n k < sixthR n := by
  have h : 0 < starE k / 4 ^ n := div_pos (starE_pos k) (by positivity)
  have key : innerL n k < 1 / 6 ∧ 1 / 6 < innerR n k := by
    induction n with
    | zero =>
      have := starE_le k
      rw [innerL_zero, innerR_zero]; constructor <;> linarith
    | succ n ih =>
      obtain ⟨e1, e2⟩ := four_mul_inner_succ n k
      have := ih (div_pos (starE_pos k) (by positivity))
      constructor <;> linarith [this.1, this.2]
  refine ⟨?_, key.1, key.2, ?_⟩
  · unfold innerL; linarith
  · unfold innerR; linarith

/-- After `N` doublings the angle `x` falls on `1/7 + h`, `2/7 + h` or `4/7 + h` modulo `1`. -/
def Falls (h : ℝ) (N : ℕ) (x : ℝ) : Prop :=
  ∃ i : ℤ, (2 : ℝ) ^ N * x = 1 / 7 + h + i ∨ (2 : ℝ) ^ N * x = 2 / 7 + h + i ∨ (2 : ℝ) ^ N * x = 4 / 7 + h + i

lemma Falls.half {h : ℝ} {N : ℕ} {x x' : ℝ} (hx : Falls h N x) (m : ℤ) (e : 2 * x' = x + m) : Falls h (N + 1) x' := by
  obtain ⟨i, hi⟩ := hx
  have e' : (2 : ℝ) ^ (N + 1) * x' = 2 ^ N * x + 2 ^ N * m := by rw [pow_succ, mul_assoc, e]; ring
  refine ⟨i + 2 ^ N * m, ?_⟩
  rw [e']; push_cast
  rcases hi with hi | hi | hi
  · exact Or.inl (by rw [hi]; ring)
  · exact Or.inr (Or.inl (by rw [hi]; ring))
  · exact Or.inr (Or.inr (by rw [hi]; ring))

lemma Falls.quarter {h : ℝ} {N : ℕ} {x x' : ℝ} (hx : Falls h (N + 1) x) (e : 4 * x' = x + 1 / 2) :
    Falls h (N + 1 + 2) x' := by
  obtain ⟨i, hi⟩ := hx
  have e' : (2 : ℝ) ^ (N + 1 + 2) * x' = 2 ^ (N + 1) * x + 2 ^ N := by
    rw [pow_add _ _ 2, show (2 : ℝ) ^ (N + 1) * 2 ^ 2 * x' = 2 ^ (N + 1) * (4 * x') by ring, e, pow_succ]; ring
  refine ⟨i + 2 ^ N, ?_⟩
  rw [e']; push_cast
  rcases hi with hi | hi | hi
  · exact Or.inl (by rw [hi]; ring)
  · exact Or.inr (Or.inl (by rw [hi]; ring))
  · exact Or.inr (Or.inr (by rw [hi]; ring))

lemma Falls.succ {N : ℕ} {x : ℝ} (hx : Falls 0 N x) : Falls 0 (N + 1) x := by
  obtain ⟨i, hi⟩ := hx
  have e' : (2 : ℝ) ^ (N + 1) * x = 2 * (2 ^ N * x) := by rw [pow_succ]; ring
  rcases hi with hi | hi | hi
  · exact ⟨2 * i, Or.inr (Or.inl (by rw [e', hi]; push_cast; ring))⟩
  · exact ⟨2 * i, Or.inr (Or.inr (by rw [e', hi]; push_cast; ring))⟩
  · exact ⟨2 * i + 1, Or.inl (by rw [e', hi]; push_cast; ring)⟩

lemma Falls.mono {N N' : ℕ} {x : ℝ} (hx : Falls 0 N x) (h : N ≤ N') : Falls 0 N' x := by
  induction N', h using Nat.le_induction with
  | base => exact hx
  | succ m _ ih => exact ih.succ

lemma Falls.of_half {N : ℕ} {x : ℝ} (hx : Falls (1 / 2) N x) : Falls 0 (N + 1) x := by
  obtain ⟨i, hi⟩ := hx
  have e' : (2 : ℝ) ^ (N + 1) * x = 2 * (2 ^ N * x) := by rw [pow_succ]; ring
  rcases hi with hi | hi | hi
  · exact ⟨2 * i + 1, Or.inr (Or.inl (by rw [e', hi]; push_cast; ring))⟩
  · exact ⟨2 * i + 1, Or.inr (Or.inr (by rw [e', hi]; push_cast; ring))⟩
  · exact ⟨2 * i + 2, Or.inl (by rw [e', hi]; push_cast; ring)⟩

lemma Falls.double {h : ℝ} {N : ℕ} {x : ℝ} (hx : Falls h (N + 1) x) : Falls h N (2 * x) := by
  obtain ⟨i, hi⟩ := hx
  have e' : (2 : ℝ) ^ N * (2 * x) = 2 ^ (N + 1) * x := by rw [pow_succ]; ring
  exact ⟨i, by rwa [e']⟩

lemma Falls.period {N : ℕ} {x : ℝ} (hx : Falls 0 N x) : ∃ m : ℤ, (2 : ℝ) ^ 3 * (2 ^ N * x) = 2 ^ N * x + m := by
  obtain ⟨i, hi | hi | hi⟩ := hx
  · exact ⟨1 + 7 * i, by rw [hi]; push_cast; ring⟩
  · exact ⟨2 + 7 * i, by rw [hi]; push_cast; ring⟩
  · exact ⟨4 + 7 * i, by rw [hi]; push_cast; ring⟩

/-- The ray `2^N x` lands at `α`. -/
lemma Falls.tendsto {N : ℕ} {x : ℝ} (hx : Falls 0 N x) (h : SeventhsAt c α) :
    Tendsto (fun s : ℝ => dynRay c (2 ^ N * x) s) (𝓝[>] 1) (𝓝 α) := by
  obtain ⟨i, hi | hi | hi⟩ := hx
  · exact tendsto_dynRay_add_int i (by rw [hi]; ring) h.land₁
  · exact tendsto_dynRay_add_int i (by rw [hi]; ring) h.land₂
  · exact tendsto_dynRay_add_int i (by rw [hi]; ring) h.land₄

/-- The ray `2^N x` lands at `-α`. -/
lemma Falls.tendsto_neg {N : ℕ} {x : ℝ} (hc : c ∈ MandelbrotSet) (hx : Falls (1 / 2) N x) (h : SeventhsAt c α) :
    Tendsto (fun s : ℝ => dynRay c (2 ^ N * x) s) (𝓝[>] 1) (𝓝 (-α)) := by
  have half : ∀ {φ : ℝ}, Tendsto (fun s : ℝ => dynRay c φ s) (𝓝[>] 1) (𝓝 α) →
      Tendsto (fun s : ℝ => dynRay c (φ + 1 / 2) s) (𝓝[>] 1) (𝓝 (-α)) := fun h =>
    tendsto_dynRay_of_extRay ((isInvBottcher_psiU hc).tendsto_extRay_add_half hc (tendsto_extRay_of_dynRay h))
  obtain ⟨i, hi | hi | hi⟩ := hx
  · exact tendsto_dynRay_add_int i hi (half h.land₁)
  · exact tendsto_dynRay_add_int i hi (half h.land₂)
  · exact tendsto_dynRay_add_int i hi (half h.land₄)

lemma falls_star (k : ℕ) : Falls (1 / 2) (3 * k) (4 / 7 + 4 * starE k) ∧ Falls (1 / 2) (3 * k) (8 / 7 - 4 * starE k) := by
  induction k with
  | zero =>
    rw [starE_zero]
    exact ⟨⟨0, Or.inl (by norm_num)⟩, ⟨0, Or.inr (Or.inr (by norm_num))⟩⟩
  | succ k ih =>
    have e := starE_succ k
    have hB1 : Falls (1 / 2) (3 * k + 1) (2 / 7 + 2 * starE k) := ih.1.half 0 (by push_cast; ring)
    have hB2 : Falls (1 / 2) (3 * k + 1) (4 / 7 - 2 * starE k) := ih.2.half 0 (by push_cast; ring)
    have hC1 : Falls (1 / 2) (3 * k + 2) (1 / 7 + starE k) := hB1.half 0 (by push_cast; ring)
    have hC2 : Falls (1 / 2) (3 * k + 2) (2 / 7 - starE k) := hB2.half 0 (by push_cast; ring)
    exact ⟨hC1.half 1 (by rw [e]; push_cast; ring), hC2.half 2 (by rw [e]; push_cast; ring)⟩

/-- The angles `L_{n,k}`, `R_{n,k}` fall on the angles of `-α` after `3k + 2n + 2` doublings. -/
lemma falls_inner (n k : ℕ) :
    Falls (1 / 2) (3 * k + 2 * n + 2) (innerL n k) ∧ Falls (1 / 2) (3 * k + 2 * n + 2) (innerR n k) := by
  induction n with
  | zero =>
    obtain ⟨h1, h2⟩ := falls_star k
    rw [innerL_zero, innerR_zero]
    have hB1 : Falls (1 / 2) (3 * k + 1) (2 / 7 + 2 * starE k) := h1.half 0 (by push_cast; ring)
    have hB2 : Falls (1 / 2) (3 * k + 1) (4 / 7 - 2 * starE k) := h2.half 0 (by push_cast; ring)
    exact ⟨hB1.half 0 (by push_cast; ring), hB2.half 0 (by push_cast; ring)⟩
  | succ n ih =>
    obtain ⟨e1, e2⟩ := four_mul_inner_succ n k
    exact ⟨ih.1.quarter e1, ih.2.quarter e2⟩

lemma falls_sixth (n : ℕ) : Falls 0 (2 * n + 1) (sixthL n) ∧ Falls 0 (2 * n + 1) (sixthR n) := by
  obtain ⟨N, h1, h2⟩ := pow_mul_sixth n
  exact ⟨⟨N, Or.inr (Or.inl (by rw [h1]; ring))⟩, ⟨N, Or.inr (Or.inr (by rw [h2]; ring))⟩⟩

/-! ## The pull-backs -/

/-- Transfer to a larger sector with the same first ray and the same landing point. -/
theorem PtSide.mono_left {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ) (hc : c ∈ MandelbrotSet) {a b b' : ℝ} {w p : ℂ}
    (hab : a < b) (hbb : b < b') (hba' : b' < a + 1) (ha : Tendsto (extRay ψ a) (𝓝[>] 0) (𝓝 w))
    (hb : Tendsto (extRay ψ b) (𝓝[>] 0) (𝓝 w)) (hb' : Tendsto (extRay ψ b') (𝓝[>] 0) (𝓝 w))
    (hp : PtSide ψ a b w p) : PtSide ψ a b' w p := by
  obtain ⟨φ, s, hs, h1, h2, q, hq0, hq1, hq⟩ := hp
  have hq' := h.path_not_mem_opposite hc hab (by linarith) ha hb (b₁ := b') (b₂ := b') rfl rfl ⟨hbb, hba'⟩ ⟨hbb, hba'⟩
    hb' hs ⟨h1, h2⟩ q hq1 hq
  refine ⟨φ, s, hs, h1, by linarith, q, hq0, hq1, fun t ht => ?_⟩
  rcases ht with e | ⟨r, hr, e | e⟩
  · exact hq t (Or.inl e)
  · exact hq t (Or.inr ⟨r, hr, Or.inl e⟩)
  · exact hq' t (Or.inr ⟨r, hr, Or.inl e⟩)

/-- The pull-back of a landing pair, for angles that fall on `1/7`, `2/7`, `4/7`. -/
lemma land_of_double (hc : c ∈ MandelbrotSet) {a b : ℝ} (hab : a < b) {N : ℕ} (ha : Falls 0 N a) (hb : Falls 0 N b)
    (hS : SideIn (2 * b) (2 * a + 1) (2 * b) (2 * a + 1) c) :
    ∃ w : ℂ, Tendsto (fun s : ℝ => dynRay c a s) (𝓝[>] 1) (𝓝 w) ∧ Tendsto (fun s : ℝ => dynRay c b s) (𝓝[>] 1) (𝓝 w) := by
  obtain ⟨m₁, hm₁⟩ := ha.period
  obtain ⟨m₂, hm₂⟩ := hb.period
  exact exists_land_together_of_double hc hab (by norm_num) hm₁ hm₂ hS

section Land

variable (hc : c ∈ MandelbrotSet) (hα : SeventhsAt c α) (hS : SideIn (1 / 7) (2 / 7) (1 / 7) (2 / 7) c)
include hc hS

/-- The two pull-backs from a pair inside `(1/7, 2/7)` to the next level. -/
lemma land_quarter {a b a' b' : ℝ} (h1 : 1 / 7 ≤ a) (hab : a < b) (h2 : b ≤ 2 / 7) (ea : 4 * a' = a + 1 / 2)
    (eb : 4 * b' = b + 1 / 2) {N : ℕ} (ha : Falls 0 (N + 1) a') (hb : Falls 0 (N + 1) b') {w : ℂ}
    (hw₁ : Tendsto (fun s : ℝ => dynRay c a s) (𝓝[>] 1) (𝓝 w)) (hw₂ : Tendsto (fun s : ℝ => dynRay c b s) (𝓝[>] 1) (𝓝 w)) :
    ∃ w' : ℂ, Tendsto (fun s : ℝ => dynRay c a' s) (𝓝[>] 1) (𝓝 w') ∧
      Tendsto (fun s : ℝ => dynRay c b' s) (𝓝[>] 1) (𝓝 w') := by
  have hS1 := hS.add_int 1
  have half : ∀ {φ : ℝ}, Tendsto (fun s : ℝ => dynRay c φ s) (𝓝[>] 1) (𝓝 w) →
      Tendsto (fun s : ℝ => dynRay c (φ + 1 / 2) s) (𝓝[>] 1) (𝓝 (-w)) := fun h =>
    tendsto_dynRay_of_extRay ((isInvBottcher_psiU hc).tendsto_extRay_add_half hc (tendsto_extRay_of_dynRay h))
  obtain ⟨u, hu₁, hu₂⟩ := land_of_double hc (a := 2 * a') (b := 2 * b') (by linarith) ha.double hb.double
    (hS1.mono hc (by push_cast; linarith) (by push_cast; linarith) (by linarith)
      (w' := -w) (tendsto_dynRay_add_int 0 (by push_cast; linarith) (half hw₂))
      (tendsto_dynRay_add_int 1 (by push_cast; linarith) (half hw₁)))
  exact land_of_double hc (by linarith) ha hb
    (hS1.mono hc (by push_cast; linarith) (by push_cast; linarith) (by linarith)
      (w' := u) hu₂ (tendsto_dynRay_add_int 1 (by push_cast; ring) hu₁))

/-- The pairs `B_k`, `C_k` from the pair `A_k`. -/
lemma star_land_BC {k : ℕ} {u : ℂ} (hu₁ : Tendsto (fun s : ℝ => dynRay c (4 / 7 + 4 * starE k) s) (𝓝[>] 1) (𝓝 u))
    (hu₂ : Tendsto (fun s : ℝ => dynRay c (8 / 7 - 4 * starE k) s) (𝓝[>] 1) (𝓝 u)) :
    (∃ v : ℂ, Tendsto (fun s : ℝ => dynRay c (2 / 7 + 2 * starE k) s) (𝓝[>] 1) (𝓝 v) ∧
      Tendsto (fun s : ℝ => dynRay c (4 / 7 - 2 * starE k) s) (𝓝[>] 1) (𝓝 v)) ∧
    ∃ w : ℂ, Tendsto (fun s : ℝ => dynRay c (1 / 7 + starE k) s) (𝓝[>] 1) (𝓝 w) ∧
      Tendsto (fun s : ℝ => dynRay c (2 / 7 - starE k) s) (𝓝[>] 1) (𝓝 w) := by
  have h0 := starE_pos k
  have h1 := starE_le k
  have hS1 := hS.add_int 1
  obtain ⟨f1, f2⟩ := falls_star k
  have hB1 : Falls (1 / 2) (3 * k + 1) (2 / 7 + 2 * starE k) := f1.half 0 (by push_cast; ring)
  have hB2 : Falls (1 / 2) (3 * k + 1) (4 / 7 - 2 * starE k) := f2.half 0 (by push_cast; ring)
  have hC1 : Falls (1 / 2) (3 * k + 2) (1 / 7 + starE k) := hB1.half 0 (by push_cast; ring)
  have hC2 : Falls (1 / 2) (3 * k + 2) (2 / 7 - starE k) := hB2.half 0 (by push_cast; ring)
  obtain ⟨v, hv₁, hv₂⟩ := land_of_double hc (by linarith) hB1.of_half hB2.of_half
    (hS1.mono hc (by push_cast; linarith) (by push_cast; linarith) (by linarith) (w' := u)
      (tendsto_dynRay_add_int 0 (by push_cast; ring) hu₂) (tendsto_dynRay_add_int 1 (by push_cast; ring) hu₁))
  exact ⟨⟨v, hv₁, hv₂⟩, land_of_double hc (by linarith) hC1.of_half hC2.of_half
    (hS1.mono hc (by push_cast; linarith) (by push_cast; linarith) (by linarith) (w' := v)
      (tendsto_dynRay_add_int 0 (by push_cast; ring) hv₂) (tendsto_dynRay_add_int 1 (by push_cast; ring) hv₁))⟩

include hα

/-- **The pairs of the star land together**, if `c` is on the side `C_0 = (9/56, 15/56)`. -/
theorem star_land_of_sideIn (hS1 : SideIn (9 / 56) (15 / 56) (9 / 56) (15 / 56) c) :
    ∃ u v w : ℕ → ℂ, StarData c (psiU c) u v w α := by
  have hψ := isInvBottcher_psiU hc
  have hA : ∀ k, ∃ u : ℂ, Tendsto (fun s : ℝ => dynRay c (4 / 7 + 4 * starE k) s) (𝓝[>] 1) (𝓝 u) ∧
      Tendsto (fun s : ℝ => dynRay c (8 / 7 - 4 * starE k) s) (𝓝[>] 1) (𝓝 u) := by
    intro k
    induction k with
    | zero =>
      have half : ∀ {φ : ℝ}, Tendsto (fun s : ℝ => dynRay c φ s) (𝓝[>] 1) (𝓝 α) →
          Tendsto (fun s : ℝ => dynRay c (φ + 1 / 2) s) (𝓝[>] 1) (𝓝 (-α)) := fun h =>
        tendsto_dynRay_of_extRay (hψ.tendsto_extRay_add_half hc (tendsto_extRay_of_dynRay h))
      rw [starE_zero]
      exact ⟨-α, tendsto_dynRay_add_int 0 (by norm_num) (half hα.land₁),
        tendsto_dynRay_add_int 0 (by norm_num) (half hα.land₄)⟩
    | succ k ih =>
      obtain ⟨u, hu₁, hu₂⟩ := ih
      obtain ⟨-, w, hw₁, hw₂⟩ := star_land_BC hc hS hu₁ hu₂
      have h0 := starE_pos k
      have h1 := starE_le k
      have e := starE_succ k
      -- `c` is inside `C_k`
      have hC : SideIn (1 / 7 + starE k) (2 / 7 - starE k) (1 / 7 + starE k) (2 / 7 - starE k) c := by
        rcases h1.eq_or_lt with e0 | h1
        · have e1 : 1 / 7 + starE k = 9 / 56 := by rw [e0]; norm_num
          have e2 : 2 / 7 - starE k = 15 / 56 := by rw [e0]; norm_num
          rw [e1, e2]
          exact hS1
        · exact hS1.mono hc (by linarith) (by linarith) (by linarith) hw₁ hw₂
      obtain ⟨f1, f2⟩ := falls_star (k + 1)
      have f2' : Falls 0 (3 * (k + 1) + 1) (8 / 7 - 4 * starE (k + 1) - 1) := by
        obtain ⟨i, hi⟩ := f2.of_half
        refine ⟨i - 2 ^ (3 * (k + 1) + 1), ?_⟩
        rw [mul_sub]; push_cast
        rcases hi with hi | hi | hi
        · exact Or.inl (by rw [hi]; ring)
        · exact Or.inr (Or.inl (by rw [hi]; ring))
        · exact Or.inr (Or.inr (by rw [hi]; ring))
      have hC1 := hC.add_int 1
      have g1 : 1 / 7 + starE k + ((1 : ℤ) : ℝ) = 2 * (4 / 7 + 4 * starE (k + 1)) := by rw [e]; push_cast; ring
      have g2 : 2 / 7 - starE k + ((1 : ℤ) : ℝ) = 2 * (8 / 7 - 4 * starE (k + 1) - 1) + 1 := by rw [e]; push_cast; ring
      rw [g1, g2] at hC1
      obtain ⟨u', hu₁', hu₂'⟩ := land_of_double hc (by linarith) f2' f1.of_half hC1
      exact ⟨u', hu₂', tendsto_dynRay_add_int 1 (by push_cast; ring) hu₁'⟩
  choose u hu₁ hu₂ using hA
  choose v hv₁ hv₂ using fun k => (star_land_BC hc hS (hu₁ k) (hu₂ k)).1
  choose w hw₁ hw₂ using fun k => (star_land_BC hc hS (hu₁ k) (hu₂ k)).2
  refine ⟨u, v, w, ⟨hψ, hc, fun k => tendsto_extRay_of_dynRay (hu₁ k), fun k => tendsto_extRay_of_dynRay (hu₂ k),
    fun k => tendsto_extRay_of_dynRay (hv₁ k), fun k => tendsto_extRay_of_dynRay (hv₂ k),
    fun k => tendsto_extRay_of_dynRay (hw₁ k), fun k => tendsto_extRay_of_dynRay (hw₂ k),
    tendsto_extRay_of_dynRay hα.land₁, tendsto_extRay_of_dynRay hα.land₂, tendsto_extRay_of_dynRay hα.land₄, hα.fixed, ?_⟩⟩
  intro e
  have := hα.repelling
  rw [e] at this
  norm_num at this

/-- **The pairs of the star land together**, if `c` is on the side `(L_1, R_1) = (9/56, 11/56)`. -/
theorem star_land (hS1 : SideIn (sixthL 1) (sixthR 1) (sixthL 1) (sixthR 1) c) :
    ∃ u v w : ℕ → ℂ, StarData c (psiU c) u v w α := by
  have hψ := isInvBottcher_psiU hc
  have eL : sixthL 1 = 9 / 56 := by unfold sixthL; norm_num
  have eR : sixthR 1 = 11 / 56 := by unfold sixthR; norm_num
  rw [eL, eR] at hS1
  have half : ∀ {φ : ℝ}, Tendsto (fun s : ℝ => dynRay c φ s) (𝓝[>] 1) (𝓝 α) →
      Tendsto (fun s : ℝ => dynRay c (φ + 1 / 2) s) (𝓝[>] 1) (𝓝 (-α)) := fun h =>
    tendsto_dynRay_of_extRay (hψ.tendsto_extRay_add_half hc (tendsto_extRay_of_dynRay h))
  -- the pair `C_0` shares the ray `9/56` with `(L_1, R_1)`
  obtain ⟨-, w, hw₁, hw₂⟩ := star_land_BC (k := 0) hc hS (u := -α)
    (by rw [starE_zero]; exact tendsto_dynRay_add_int 0 (by norm_num) (half hα.land₁))
    (by rw [starE_zero]; exact tendsto_dynRay_add_int 0 (by norm_num) (half hα.land₄))
  rw [starE_zero, show (1 / 7 + 1 / 56 : ℝ) = 9 / 56 by norm_num] at hw₁
  rw [starE_zero, show (2 / 7 - 1 / 56 : ℝ) = 15 / 56 by norm_num] at hw₂
  obtain ⟨w', hw₁', hw₂', hp⟩ := sideIn_iff_ptSide.1 hS1
  have hww := tendsto_nhds_unique (tendsto_extRay_of_dynRay hw₁) hw₁'
  subst hww
  exact star_land_of_sideIn hc hα hS (sideIn_iff_ptSide.2 ⟨w, hw₁', tendsto_extRay_of_dynRay hw₂,
    PtSide.mono_left hψ hc (by norm_num) (by norm_num) (by norm_num) hw₁' hw₂' (tendsto_extRay_of_dynRay hw₂) hp⟩)

/-- **The rays `L_{n,k}`, `R_{n,k}` land together**, for all `n`, `k`. -/
theorem inner_pairs_land (hS1 : SideIn (sixthL 1) (sixthR 1) (sixthL 1) (sixthR 1) c) (n k : ℕ) :
    ∃ w : ℂ, Tendsto (fun s : ℝ => dynRay c (innerL n k) s) (𝓝[>] 1) (𝓝 w) ∧
      Tendsto (fun s : ℝ => dynRay c (innerR n k) s) (𝓝[>] 1) (𝓝 w) := by
  induction n with
  | zero =>
    obtain ⟨u, v, w, D⟩ := star_land hc hα hS hS1
    rw [innerL_zero, innerR_zero]
    exact ⟨w k, tendsto_dynRay_of_extRay (D.c₁ k), tendsto_dynRay_of_extRay (D.c₂ k)⟩
  | succ n ih =>
    obtain ⟨w, hw₁, hw₂⟩ := ih
    obtain ⟨e1, e2⟩ := four_mul_inner_succ n k
    obtain ⟨b1, b2, b3, b4⟩ := inner_bounds n k
    obtain ⟨b5, -, -, b6⟩ := sixth_bounds n
    obtain ⟨f1, f2⟩ := falls_inner (n + 1) k
    exact land_quarter hc hS (by linarith) (by linarith) (by linarith) e1 e2 f1.of_half f2.of_half hw₁ hw₂

/-- `SideData` of the pair `L_{n,k}`, `R_{n,k}` off a finite set. -/
theorem sideData_inner (hS1 : SideIn (sixthL 1) (sixthR 1) (sixthL 1) (sixthR 1) c) {n k : ℕ}
    (hcZ : c ∉ misiurewiczTail (3 * k + 2 * n + 3)) : SideData (innerL n k) (innerR n k) c := by
  obtain ⟨w, hw₁, hw₂⟩ := inner_pairs_land hc hα hS hS1 n k
  obtain ⟨f1, f2⟩ := falls_inner n k
  obtain ⟨m₁, hm₁⟩ := f1.of_half.period
  obtain ⟨m₂, hm₂⟩ := f2.of_half.period
  have t1 := f1.of_half.tendsto hα
  obtain ⟨hne, hd⟩ := ne_and_deriv_ne_of_fixed_image hα.fixed (iterate_landing hc _ hw₁ t1) hcZ
  exact ⟨α, w, _, 3, m₁, m₂, by norm_num, hm₁, hm₂, t1, f2.of_half.tendsto hα, hα.repelling₃, hw₁, hw₂, hd, hne⟩

/-! ## Rigidity -/

/-- **Rigidity.** If `c` is on the side `(L_n, R_n)`, it is on the side `(L_{n,k}, R_{n,k})` for some `k`. -/
theorem false_of_not_inner (hS1 : SideIn (sixthL 1) (sixthR 1) (sixthL 1) (sixthR 1) c) {n : ℕ}
    (hSn : SideIn (sixthL n) (sixthR n) (sixthL n) (sixthR n) c)
    (hout : ∀ k, ¬ SideIn (innerL n k) (innerR n k) (innerL n k) (innerR n k) c) : False := by
  have hψ := isInvBottcher_psiU hc
  have hcK : c ∈ K c := by
    have := fc_mem_K_iff.2 (zero_mem_K hc)
    simpa [fc] using this
  choose w hw₁ hw₂ using fun n => sixth_pairs_land hc hS n
  choose q hq₁ hq₂ using fun n k => inner_pairs_land hc hα hS hS1 n k
  replace hw₁ := fun n => tendsto_extRay_of_dynRay (hw₁ n)
  replace hw₂ := fun n => tendsto_extRay_of_dynRay (hw₂ n)
  replace hq₁ := fun n k => tendsto_extRay_of_dynRay (hq₁ n k)
  replace hq₂ := fun n k => tendsto_extRay_of_dynRay (hq₂ n k)
  have hww : ∀ n, fc c (fc c (w (n + 1))) = -w n := fun n =>
    SixthLanding.fc_fc hc (fun n => ⟨hw₁ n, hw₂ n⟩) n
  have hqq : ∀ n k, fc c (fc c (q (n + 1) k)) = -q n k := fun n k => by
    have h1 := hψ.tendsto_extRay_double (hψ.tendsto_extRay_double (hq₁ (n + 1) k))
    rw [show 2 * (2 * innerL (n + 1) k) = innerL n k + 1 / 2 by linarith [(four_mul_inner_succ n k).1]] at h1
    exact tendsto_nhds_unique h1 (hψ.tendsto_extRay_add_half hc (hq₁ n k))
  -- the descent by `-f²`
  have hdesc : ∀ m, ∀ p ∈ K c, PtSide (psiU c) (sixthL m) (sixthR m) (w m) p →
      (∀ k, ¬ PtSide (psiU c) (innerL m k) (innerR m k) (q m k) p) →
      ∃ p ∈ K c, PtSide (psiU c) (sixthL 0) (sixthR 0) (w 0) p ∧
        ∀ k, ¬ PtSide (psiU c) (innerL 0 k) (innerR 0 k) (q 0 k) p := by
    intro m
    induction m with
    | zero => exact fun p hpK h1 h2 => ⟨p, hpK, h1, h2⟩
    | succ m ih =>
      intro p hpK h1 h2
      obtain ⟨b1, b2⟩ := sixth_succ_bounds m
      obtain ⟨-, b3, b4, -⟩ := sixth_bounds (m + 1)
      obtain ⟨e1, e2⟩ := four_mul_sixth_succ m
      have d₁ := hψ.tendsto_extRay_double (hw₁ (m + 1))
      have d₂ := hψ.tendsto_extRay_double (hw₂ (m + 1))
      have g1 := PtSide.map_fc hψ hc (by linarith) (hw₁ (m + 1)) (hw₂ (m + 1)) h1
      have g2 := PtSide.map_fc hψ hc (by linarith) d₁ d₂ g1
      refine ih (-fc c (fc c p)) ?_ ?_ fun k hi => ?_
      · rw [← fc_mem_K_iff, fc_neg]
        exact fc_mem_K_iff.2 (fc_mem_K_iff.2 (fc_mem_K_iff.2 hpK))
      · have := PtSide.add_int (PtSide.neg hψ hc g2) (-1)
        rwa [hww, neg_neg, show 2 * (2 * sixthL (m + 1)) + 1 / 2 + ((-1 : ℤ) : ℝ) = sixthL m by push_cast; linarith,
          show 2 * (2 * sixthR (m + 1)) + 1 / 2 + ((-1 : ℤ) : ℝ) = sixthR m by push_cast; linarith] at this
      · obtain ⟨c1, c2, c3, c4⟩ := inner_bounds (m + 1) k
        obtain ⟨e3, e4⟩ := four_mul_inner_succ m k
        have hi' := PtSide.neg hψ hc hi
        have r₁ := hψ.tendsto_extRay_double (hq₁ (m + 1) k)
        have r₂ := hψ.tendsto_extRay_double (hq₂ (m + 1) k)
        rw [neg_neg, ← hqq, show innerL m k + 1 / 2 = 2 * (2 * innerL (m + 1) k) by linarith,
          show innerR m k + 1 / 2 = 2 * (2 * innerR (m + 1) k) by linarith] at hi'
        obtain ⟨y, hy, hyp⟩ : fc c (fc c p) ∈ fc c ''
            {x | PtSide (psiU c) (2 * innerL (m + 1) k) (2 * innerR (m + 1) k) (fc c (q (m + 1) k)) x} := by
          rw [image_fc_ptSide hψ hc (by linarith) (by linarith) r₁ r₂]; exact hi'
        obtain ⟨x, hx, rfl⟩ : y ∈ fc c ''
            {x | PtSide (psiU c) (innerL (m + 1) k) (innerR (m + 1) k) (q (m + 1) k) x} := by
          rw [image_fc_ptSide hψ hc (by linarith) (by linarith) (hq₁ (m + 1) k) (hq₂ (m + 1) k)]; exact hy
        have hx' : PtSide (psiU c) (sixthL (m + 1)) (sixthR (m + 1)) (w (m + 1)) x :=
          PtSide.mono hψ hc c1 c4 (by linarith) (hq₁ (m + 1) k) (hq₂ (m + 1) k) (hw₂ (m + 1)) hx
        have g1' := PtSide.map_fc hψ hc (by linarith) (hw₁ (m + 1)) (hw₂ (m + 1)) hx'
        have e := injOn_fc_ptSide hψ hc (by linarith) (hw₁ (m + 1)) (hw₂ (m + 1)) hx' h1
          (injOn_fc_ptSide hψ hc (by linarith) d₁ d₂ g1' g1 hyp)
        exact h2 k (e ▸ hx)
  obtain ⟨p, hpK, hp, hpo⟩ := hdesc n c hcK
    (by
      obtain ⟨w', h₁, -, h⟩ := sideIn_iff_ptSide.1 hSn
      rwa [tendsto_nhds_unique h₁ (hw₁ n)] at h)
    fun k hi => hout k (sideIn_iff_ptSide.2 ⟨_, hq₁ n k, hq₂ n k, hi⟩)
  -- the star
  obtain ⟨u, v, w', D⟩ := star_land hc hα hS hS1
  have hw0 : w 0 = α := by
    have := hw₁ 0
    rw [sixthL_zero] at this
    exact tendsto_nhds_unique this D.l₁
  rw [hw0, sixthL_zero, sixthR_zero] at hp
  have hp1 := PtSide.add_int hp 1
  have l₁' := tendsto_extRay_add_int 1 D.l₁
  have l₂' := tendsto_extRay_add_int 1 D.l₂
  have e : p = α := D.eq_of_star hα.repelling ⟨hpK, fun k => ⟨fun hi => ?_, fun hi => ?_, fun hi => ?_⟩⟩
  · exact PtSide.not_mem hp (Or.inl e)
  · have h0 := starE_pos k
    have h1 := starE_le k
    exact D.not_bothA hi (PtSide.mono hψ hc (by push_cast; linarith) (by push_cast; linarith) (by linarith) l₁' l₂'
      (tendsto_extRay_add_one (D.a₁ k)) hp1)
  · have h0 := starE_pos k
    have h1 := starE_le k
    exact D.not_bothB hi (PtSide.mono hψ hc (by push_cast; linarith) (by push_cast; linarith) (by linarith) l₁' l₂'
      (tendsto_extRay_add_one (D.b₁ k)) hp1)
  · refine hpo k ?_
    have hqk : q 0 k = w' k := by
      have := hq₁ 0 k
      rw [innerL_zero] at this
      exact tendsto_nhds_unique this (D.c₁ k)
    rw [innerL_zero, innerR_zero, hqk]
    exact hi

end Land

end

end MLC.Quadratic
