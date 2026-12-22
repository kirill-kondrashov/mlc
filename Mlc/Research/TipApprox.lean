import Mlc.Research.TipWakes
import Mlc.Foundations.FDynStrip

/-!
# Rational pairs of rays that approximate the pair `θ_n`, `1 - θ_n` from inside

Put `t_j = 1/3 + (-1/2)^j / 12` (`innerAngle`: `t_0 = 5/12 = θ_2`, `t_{j+1} = (1 - t_j)/2`) and
`a_{n,k} = θ_n + 1/(6 · 2^n · 4^k)` (`tipAngle`: `a_{1,k} = t_{2k}`, `a_{n,0} = θ_{n+1}`, `2 a_{n+1,k} - 1/2 = a_{n,k}`,
`a_{n,k} ↓ θ_n`). Let `W_n` be the wakes of `exists_tipWakes`.

* In the dynamical plane of a parameter `c ∈ M ∩ W_n` off the finite set `Z_n`, `n ≥ 2`, the rays `t_j`, `1 - t_j` land
  together with `c` on their inner side (`inner_land_together`, by `rays_land_together_of_sector`), and for `k ≥ 1` the rays
  `a_{n,k}`, `1 - a_{n,k}` land together (`tipAngle_land_together`). The side of `c` in this last pair is not determined.
* In the parameter plane the rays `a_{n,k}`, `1 - a_{n,k}` land together at a real point of `W_n`
  (`exists_tipApprox`), so their wake lies in `W_n`. The landing point is not `x_n`: after `n + 2k` doublings the
  dynamical rays `θ_n` and `a_{n,k}` land at `z` and `-z`.
-/

open Complex Filter Topology Set Metric
open scoped Real ComplexConjugate

namespace MLC.Quadratic

noncomputable section

/-! ## The angles -/

/-- The angle `a_{n,k} = θ_n + 1/(6 · 2^n · 4^k)`. -/
def tipAngle (n k : ℕ) : ℝ := thetaN n + 1 / (6 * 2 ^ n * 4 ^ k)

lemma innerAngle_zero : innerAngle 0 = thetaN 2 := by unfold innerAngle thetaN; norm_num

lemma innerAngle_lt (j : ℕ) : innerAngle (j + 1) < thetaN 2 := by
  rw [thetaN_two, innerAngle_succ]; linarith [(innerAngle_bounds j).1]

lemma tipAngle_one (k : ℕ) : tipAngle 1 k = innerAngle (2 * k) := by
  unfold tipAngle innerAngle
  rw [thetaN_one, pow_mul, show ((-1 / 2 : ℝ)) ^ 2 = 1 / 4 by norm_num, one_div_pow]
  field_simp; ring

lemma two_mul_tipAngle_sub (n k : ℕ) : 2 * tipAngle (n + 1) k - 1 / 2 = tipAngle n k ∧
    3 / 2 - 2 * tipAngle (n + 1) k = 1 - tipAngle n k := by
  have h := (two_mul_thetaN_sub n).1
  have e : 2 * (1 / (6 * 2 ^ (n + 1) * 4 ^ k) : ℝ) = 1 / (6 * 2 ^ n * 4 ^ k) := by
    rw [pow_succ]; field_simp
  unfold tipAngle
  constructor <;> linarith

lemma thetaN_lt_tipAngle (n k : ℕ) : thetaN n < tipAngle n k := by
  have : (0 : ℝ) < 1 / (6 * 2 ^ n * 4 ^ k) := by positivity
  unfold tipAngle; linarith

lemma tipAngle_lt_succ (n : ℕ) {k : ℕ} (hk : 1 ≤ k) : tipAngle n k < thetaN (n + 1) := by
  have h4 : (1 : ℝ) < 4 ^ k := one_lt_pow₀ (by norm_num) (by omega)
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h : 1 / (6 * (2 : ℝ) ^ n * 4 ^ k) < 1 / (6 * 2 ^ n) :=
    one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  have e : thetaN (n + 1) = thetaN n + 1 / (6 * 2 ^ n) := by
    unfold thetaN; rw [pow_succ]; field_simp; ring
  rw [e]; unfold tipAngle; linarith

lemma tipAngle_lt_half (n : ℕ) {k : ℕ} (hk : 1 ≤ k) : tipAngle n k < 1 / 2 := by
  refine (tipAngle_lt_succ n hk).trans ?_
  have : (0 : ℝ) < 1 / (3 * 2 ^ (n + 1)) := by positivity
  unfold thetaN; linarith

/-- `4^k ≡ 1` modulo `3`. -/
lemma exists_four_pow (k : ℕ) : ∃ q : ℤ, (4 : ℝ) ^ k = 3 * q + 1 := by
  induction k with
  | zero => exact ⟨0, by norm_num⟩
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨4 * q + 1, by rw [pow_succ, hq]; push_cast; ring⟩

/-- The angle `a_{n+1,k}` falls on `5/6` after `n + 1 + 2k` doublings. -/
lemma exists_tipAngle_image (n k : ℕ) :
    ∃ i : ℤ, (2 : ℝ) ^ (n + 1 + 2 * k) * tipAngle (n + 1) k = 5 / 6 + i := by
  obtain ⟨q, hq⟩ := exists_four_pow k
  refine ⟨2 ^ n * 4 ^ k - q - 1, ?_⟩
  have e : (2 : ℝ) ^ (n + 1 + 2 * k) * tipAngle (n + 1) k = 2 ^ n * 4 ^ k - 4 ^ k / 3 + 1 / 6 := by
    unfold tipAngle thetaN
    rw [pow_add, pow_mul, pow_succ]; norm_num; field_simp
  rw [e]; push_cast; linarith

/-- The angle `a_{n+1,k}` falls on `2/3` after `n + 2 + 2k` doublings. -/
lemma exists_tipAngle_image' (n k : ℕ) :
    ∃ i : ℤ, (2 : ℝ) ^ (n + 1 + 2 * k + 1) * tipAngle (n + 1) k = 2 / 3 + i := by
  obtain ⟨i, hi⟩ := exists_tipAngle_image n k
  exact ⟨2 * i + 1, by rw [pow_succ, mul_right_comm, hi]; push_cast; ring⟩

/-- The angle `θ_{m+1}` falls on `2/3` after `m + 1 + 2k` doublings. -/
lemma exists_thetaN_image (m k : ℕ) :
    ∃ i : ℤ, (2 : ℝ) ^ (m + 1 + 2 * k) * thetaN (m + 1) = 2 / 3 + i := by
  obtain ⟨q, hq⟩ := exists_four_pow k
  refine ⟨2 ^ m * 4 ^ k - q - 1, ?_⟩
  have e : (2 : ℝ) ^ (m + 1 + 2 * k) * thetaN (m + 1) = 2 ^ m * 4 ^ k - 4 ^ k / 3 := by
    unfold thetaN
    rw [pow_add, pow_mul, pow_succ]; norm_num; field_simp
  rw [e]; push_cast; linarith

lemma innerAngle_odd_lt (i : ℕ) : innerAngle (2 * i + 1) < 1 / 3 := by
  have h := thetaN_lt_tipAngle 1 i
  rw [tipAngle_one, thetaN_one] at h
  rw [innerAngle_succ]; linarith

/-! ## The dynamical pairs -/

/-- The fixed point `z` is repelling for `f`. -/
lemma ThirdsAt.one_lt_norm {c z : ℂ} (h : ThirdsAt c z) : 1 < ‖2 * z‖ := by
  have hrep := h.2.2.2
  have hd : ∀ x, HasDerivAt (fc c) (2 * x) x := fun x => by
    have : HasDerivAt (fun x : ℂ => x ^ 2 + c) (2 * x) x := by simpa using (hasDerivAt_pow 2 x).add_const c
    exact this
  have hd2 : HasDerivAt (fc c)^[2] (2 * z * (2 * z)) z := by
    have h2 : HasDerivAt (fc c) (2 * z) (fc c z) := by rw [h.2.2.1]; exact hd z
    exact h2.comp z (hd z)
  rw [hd2.deriv, norm_mul] at hrep
  nlinarith [norm_nonneg (2 * z)]

lemma ThirdsAt.ne_zero {c z : ℂ} (h : ThirdsAt c z) : z ≠ 0 := by
  intro hz
  have hrep := h.2.2.2
  rw [(MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c z 2).2 ⟨0, by norm_num, by simpa using hz⟩] at hrep
  norm_num at hrep

/-- `SideIn` in terms of `PtSide`. -/
lemma sideIn_iff_ptSide {a b : ℝ} {c : ℂ} : SideIn a b a b c ↔
    ∃ w, Tendsto (extRay (psiU c) a) (𝓝[>] 0) (𝓝 w) ∧ Tendsto (extRay (psiU c) b) (𝓝[>] 0) (𝓝 w) ∧
      PtSide (psiU c) a b w c := by
  constructor
  · rintro ⟨w, φ, s, h₁, h₂, hs, h1, h2, hJ⟩
    exact ⟨w, tendsto_extRay_of_dynRay h₁, tendsto_extRay_of_dynRay h₂, φ, s, hs, h1, h2, hJ⟩
  · rintro ⟨w, h₁, h₂, φ, s, hs, h1, h2, hJ⟩
    exact ⟨w, φ, s, tendsto_dynRay_of_extRay h₁, tendsto_dynRay_of_extRay h₂, hs, h1, h2, hJ⟩

/-- **The inner pairs.** If `c ∈ M` is on the side `(θ_2, 1 - θ_2)`, then for every `j` the rays `t_j`, `1 - t_j` land
together and `c` is on their side `(t_j, 1 - t_j)`. -/
theorem inner_land_together {c : ℂ} (hc : c ∈ MandelbrotSet)
    (hS : SideIn (thetaN 2) (1 - thetaN 2) (thetaN 2) (1 - thetaN 2) c) (j : ℕ) :
    SideIn (innerAngle j) (1 - innerAngle j) (innerAngle j) (1 - innerAngle j) c := by
  have hψ := isInvBottcher_psiU hc
  obtain ⟨w, hw₁, hw₂, hw⟩ := sideIn_iff_ptSide.1 hS
  induction j with
  | zero => rwa [innerAngle_zero]
  | succ j ih =>
    obtain ⟨v, hv₁, hv₂, φ, s, hs, h1, h2, hJ⟩ := sideIn_iff_ptSide.1 ih
    obtain ⟨b1, b2⟩ := innerAngle_bounds j
    have e := innerAngle_succ j
    have hang : (2 : ℝ) ^ (j + 1 + 2 + 2) * innerAngle (j + 1) =
        2 ^ (j + 1 + 2) * innerAngle (j + 1) + ((2 ^ (j + 1 + 2) + (-1) ^ (j + 1) : ℤ) : ℝ) := by
      unfold innerAngle
      rw [neg_div, neg_pow, one_div_pow]; push_cast; field_simp; ring
    have hang' : (2 : ℝ) ^ (j + 1 + 2 + 2) * (1 - innerAngle (j + 1)) = 2 ^ (j + 1 + 2) * (1 - innerAngle (j + 1)) +
        ((3 * 2 ^ (j + 1 + 2) - (2 ^ (j + 1 + 2) + (-1) ^ (j + 1)) : ℤ) : ℝ) := by
      push_cast at hang ⊢
      have e4 : (2 : ℝ) ^ (j + 1 + 2 + 2) = 4 * 2 ^ (j + 1 + 2) := by rw [pow_add _ _ 2]; ring
      rw [e4] at hang ⊢
      linear_combination -hang
    obtain ⟨u₁, -, hu₁, -⟩ := hψ.extRay_lands_preperiodic _ (j + 1 + 2) (by norm_num : 1 ≤ 2) hang
    obtain ⟨u₂, -, hu₂, -⟩ := hψ.extRay_lands_preperiodic _ (j + 1 + 2) (by norm_num : 1 ≤ 2) hang'
    have e1 : 1 - 2 * innerAngle (j + 1) = innerAngle j := by rw [e]; ring
    have e2 : 2 * innerAngle (j + 1) = 1 - innerAngle j := by rw [e]; ring
    have hu : u₁ = u₂ := rays_land_together_of_sector hψ hc (θ := innerAngle (j + 1)) (v := v) (φ := φ) (s₀ := s)
      (by linarith) (by linarith) (by rw [e1]; exact hv₁) (by rw [e2]; exact hv₂) hs (by rw [e1, e2]; exact ⟨h1, h2⟩)
      (by rw [e1, e2]; exact hJ) hu₁ hu₂
    subst hu
    obtain ⟨t1, t2⟩ := thetaN_bounds (le_refl 2)
    exact sideIn_iff_ptSide.2 ⟨u₁, hu₁, hu₂, PtSide.mono_symm hψ hc (by linarith [(innerAngle_bounds (j + 1)).1])
      (innerAngle_lt j) t2 hw₁ hw₂ hu₂ hw⟩

/-- **The pairs `a_{n,k}` in the dynamical plane.** If `c ∈ M` is on the side `(θ_m, 1 - θ_m)` for `2 ≤ m ≤ n + 1`, the rays
`a_{n+1,k}`, `1 - a_{n+1,k}` land together, `k ≥ 1`. -/
theorem tipAngle_land_together {c : ℂ} (hc : c ∈ MandelbrotSet) {k : ℕ} (hk : 1 ≤ k) (n : ℕ)
    (h2 : SideIn (thetaN 2) (1 - thetaN 2) (thetaN 2) (1 - thetaN 2) c)
    (hS : ∀ m, 2 ≤ m → m ≤ n + 1 → SideIn (thetaN m) (1 - thetaN m) (thetaN m) (1 - thetaN m) c) :
    ∃ w : ℂ, Tendsto (fun s : ℝ => dynRay c (tipAngle (n + 1) k) s) (𝓝[>] 1) (𝓝 w) ∧
      Tendsto (fun s : ℝ => dynRay c (1 - tipAngle (n + 1) k) s) (𝓝[>] 1) (𝓝 w) := by
  have hψ := isInvBottcher_psiU hc
  induction n with
  | zero =>
    obtain ⟨w, φ, s, h₁, h₂', -⟩ := inner_land_together hc h2 (2 * k)
    rw [← tipAngle_one] at h₁ h₂'
    exact ⟨w, h₁, h₂'⟩
  | succ n ih =>
    obtain ⟨v, hv₁, hv₂⟩ := ih fun m hm hmn => hS m hm (by omega)
    have hb := thetaN_bounds (show 2 ≤ n + 1 + 1 by omega)
    obtain ⟨w, hw₁, hw₂, hw⟩ := sideIn_iff_ptSide.1 (hS (n + 1 + 1) (by omega) le_rfl)
    have hlt := tipAngle_lt_succ (n + 1) hk
    have hpos : 0 < tipAngle (n + 1) k := by
      have h1 := thetaN_lt_tipAngle (n + 1) k
      have h3 : 1 / (3 * (2 : ℝ) ^ (n + 1)) ≤ 1 / 3 := by
        apply one_div_le_one_div_of_le (by norm_num)
        linarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := n + 1)]
      unfold thetaN at h1; linarith
    have hside : SideIn (tipAngle (n + 1) k) (1 - tipAngle (n + 1) k) (tipAngle (n + 1) k)
        (1 - tipAngle (n + 1) k) c := sideIn_iff_ptSide.2 ⟨v, tendsto_extRay_of_dynRay hv₁,
      tendsto_extRay_of_dynRay hv₂, PtSide.mono_symm hψ hc hpos hlt hb.2 hw₁ hw₂ (tendsto_extRay_of_dynRay hv₂) hw⟩
    obtain ⟨i, hi⟩ := exists_tipAngle_image' (n + 1) k
    refine exists_land_together_of_sideIn hc (θ := tipAngle (n + 1 + 1) k)
      (by linarith [thetaN_lt_tipAngle (n + 1 + 1) k]) (tipAngle_lt_half _ hk) (k := n + 1 + 1 + 2 * k + 1) (p := 2)
      (m₁ := 2 + 3 * i) (m₂ := 3 * 2 ^ (n + 1 + 1 + 2 * k + 1) - 2 - 3 * i) (by norm_num) ?_ ?_ ?_
    · rw [hi]; push_cast; ring
    · rw [mul_sub, hi]; push_cast; ring
    · rw [(two_mul_tipAngle_sub (n + 1) k).1, (two_mul_tipAngle_sub (n + 1) k).2]; exact hside

/-- `SideData` of a landing pair `a`, `1 - a` with `2^N a ≡ 2/3` modulo `1`, off the finite tail `Z_N`. -/
theorem sideData_of_land_together {a : ℝ} {N : ℕ} {i : ℤ} (ha : (2 : ℝ) ^ N * a = 2 / 3 + i) {c z w : ℂ}
    (hc : c ∈ MandelbrotSet) (hcZ : c ∉ misiurewiczTail N) (h : ThirdsAt c z)
    (hw₁ : Tendsto (fun s : ℝ => dynRay c a s) (𝓝[>] 1) (𝓝 w))
    (hw₂ : Tendsto (fun s : ℝ => dynRay c (1 - a) s) (𝓝[>] 1) (𝓝 w)) : SideData a (1 - a) c := by
  have ha' : (2 : ℝ) ^ N * (1 - a) = 1 / 3 + ((2 ^ N - 1 - i : ℤ) : ℝ) := by
    rw [mul_sub, ha]; push_cast; ring
  have hz₁ : Tendsto (fun s : ℝ => dynRay c (2 ^ N * a) s) (𝓝[>] 1) (𝓝 z) := tendsto_dynRay_add_int i ha h.2.1
  have hz₂ : Tendsto (fun s : ℝ => dynRay c (2 ^ N * (1 - a)) s) (𝓝[>] 1) (𝓝 z) :=
    tendsto_dynRay_add_int _ ha' h.1
  obtain ⟨hne, hd⟩ := ne_and_deriv_ne_of_fixed_image h.2.2.1 (iterate_landing hc N hw₁ hz₁) hcZ
  refine ⟨z, w, N, 2, 2 + 3 * i, 1 + 3 * (2 ^ N - 1 - i), by norm_num, ?_, ?_, hz₁, hz₂, h.2.2.2, hw₁, hw₂, hd, hne⟩
  · rw [ha]; push_cast; ring
  · rw [ha']; push_cast; ring

/-! ## The parameter pairs -/

/-- The parameter rays `θ_n` and `a_{n,k}` do not land at the same parameter: after `n + 2k` doublings the dynamical rays
land at `z` and `-z`. -/
theorem tipAngle_landing_ne {x z : ℂ} (h : ThirdsAt x z) (m k : ℕ)
    (h₁ : Tendsto (paraRay (thetaN (m + 1))) (𝓝[>] 1) (𝓝 x))
    (h₂ : Tendsto (paraRay (tipAngle (m + 1) k)) (𝓝[>] 1) (𝓝 x)) : False := by
  have hx := mem_mandelbrot_of_tendsto h₁
  obtain ⟨i, hi⟩ := exists_tipAngle_image m k
  obtain ⟨i', hi'⟩ := exists_tipAngle_image' m k
  obtain ⟨j, hθ⟩ := exists_thetaN_image m k
  have e₁ := iterate_landing hx (m + 1 + 2 * k) (dynRay_thetaN_lands h m h₁) (tendsto_dynRay_add_int _ hθ h.2.1)
  have hl : Tendsto (fun s : ℝ => dynRay x (tipAngle (m + 1) k) s) (𝓝[>] 1) (𝓝 x) := by
    refine dynRay_lands_at_paraRay_landing (k := m + 1 + 2 * k + 1) (p := 2) (m := 2 + 3 * i') (by norm_num) ?_ h₂
      (tendsto_dynRay_add_int i' hi' h.2.1) h.2.2.2
    rw [pow_add _ _ 2, mul_right_comm, hi']; push_cast; ring
  have hneg : Tendsto (fun s : ℝ => dynRay x (1 / 3 + 1 / 2) s) (𝓝[>] 1) (𝓝 (-z)) :=
    tendsto_dynRay_of_extRay
      ((isInvBottcher_psiU hx).tendsto_extRay_add_half hx (tendsto_extRay_of_dynRay h.1))
  have e₂ := iterate_landing hx (m + 1 + 2 * k) hl
    (tendsto_dynRay_add_int i (by rw [hi]; norm_num) hneg)
  exact h.ne_zero (self_eq_neg.1 (e₁.symm.trans e₂))

section Wakes

variable {x : ℕ → ℂ} {W' : Set ℂ}

/-- The wakes `W_n` decrease. -/
lemma tipWakes_anti (hsub : ∀ n, 2 ≤ n → wake (thetaN (n + 1)) (1 - thetaN (n + 1)) (x (n + 1)) ⊆
      wake (thetaN n) (1 - thetaN n) (x n)) {i j : ℕ} (hi : 2 ≤ i) (hij : i ≤ j) :
    wake (thetaN j) (1 - thetaN j) (x j) ⊆ wake (thetaN i) (1 - thetaN i) (x i) := by
  induction j, hij using Nat.le_induction with
  | base => exact Subset.rfl
  | succ j hj ih => exact (hsub j (hi.trans hj)).trans ih

/-- A parameter of `M ∩ W_n` off `Z_n` is on the side `(θ_m, 1 - θ_m)` for all `2 ≤ m ≤ n`. -/
lemma sideIn_of_tipWakes (hx : ∀ n, 2 ≤ n → TipWake W' n (x n))
    (hsub : ∀ n, 2 ≤ n → wake (thetaN (n + 1)) (1 - thetaN (n + 1)) (x (n + 1)) ⊆
      wake (thetaN n) (1 - thetaN n) (x n)) {n : ℕ} {c : ℂ} (hcM : c ∈ MandelbrotSet)
    (hcW : c ∈ wake (thetaN n) (1 - thetaN n) (x n)) (hcZ : c ∉ misiurewiczTail n) (m : ℕ) (hm : 2 ≤ m)
    (hmn : m ≤ n) : SideIn (thetaN m) (1 - thetaN m) (thetaN m) (1 - thetaN m) c :=
  (hx m hm).side c hcM (tipWakes_anti hsub hm hmn hcW) fun hc => hcZ (misiurewiczTail_mono hmn hc)

/-- **The parameter pairs `a_{n,k}`.** Let `x_n` be the landing points of `exists_tipWakes`. For `n ≥ 2`, `k ≥ 1` the parameter
rays `a_{n,k}`, `1 - a_{n,k}` land together at a real point `y` of the wake `W_n`, and their wake lies in `W_n`. -/
theorem tipApprox_of_tipWakes (hx : ∀ n, 2 ≤ n → TipWake W' n (x n))
    (hsub : ∀ n, 2 ≤ n → wake (thetaN (n + 1)) (1 - thetaN (n + 1)) (x (n + 1)) ⊆
      wake (thetaN n) (1 - thetaN n) (x n))
    (hT : ∀ c ∈ MandelbrotSet, c ∈ closure W' → ∃ z, ThirdsAt c z) {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    ∃ y, Tendsto (paraRay (tipAngle n k)) (𝓝[>] 1) (𝓝 y) ∧ Tendsto (paraRay (1 - tipAngle n k)) (𝓝[>] 1) (𝓝 y) ∧
      conj y = y ∧ y ∈ wake (thetaN n) (1 - thetaN n) (x n) ∧
      wake (tipAngle n k) (1 - tipAngle n k) y ⊆ wake (thetaN n) (1 - thetaN n) (x n) ∧
      ∀ c ∈ MandelbrotSet, c ∈ wake (thetaN n) (1 - thetaN n) (x n) → c ∉ misiurewiczTail (n + 2 * k + 1) →
        SideData (tipAngle n k) (1 - tipAngle n k) c := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := hx _ hn
  obtain ⟨h1, h2⟩ := thetaN_bounds hn
  have hlt := thetaN_lt_tipAngle (m + 1) k
  have hhalf := tipAngle_lt_half (m + 1) hk
  set a := tipAngle (m + 1) k with ha
  have hxM := mem_mandelbrot_of_tendsto h.land₁
  have hWo := isOpen_wake h.land₁ h.land₂
  have hD : ∀ c ∈ MandelbrotSet, c ∈ wake (thetaN (m + 1)) (1 - thetaN (m + 1)) (x (m + 1)) →
      c ∉ misiurewiczTail (m + 1 + 2 * k + 1) → SideData a (1 - a) c := by
    intro c hcM hcW hcZ
    obtain ⟨z, hz⟩ := hT c hcM (subset_closure (h.sub hcW))
    have hS := sideIn_of_tipWakes hx hsub hcM hcW fun hc => hcZ (misiurewiczTail_mono (by omega) hc)
    obtain ⟨w, hw₁, hw₂⟩ := tipAngle_land_together hcM hk m (hS 2 le_rfl hn) hS
    obtain ⟨i, hi⟩ := exists_tipAngle_image' m k
    exact sideData_of_land_together hi hcM hcZ hz hw₁ hw₂
  have hsec : ∀ φ r : ℝ, thetaN (m + 1) < φ → φ < 1 - thetaN (m + 1) → 1 < r →
      paraRay φ r ∈ wake (thetaN (m + 1)) (1 - thetaN (m + 1)) (x (m + 1)) := fun φ r ha hb hr =>
    paraSector_subset_wake (by linarith) (by linarith) hxM ⟨(φ, r), ⟨⟨ha, hb⟩, hr⟩, rfl⟩
  -- the landing point and its mirror image
  obtain ⟨y, hy⟩ := exists_paraRay_landing (1 / 2 - 1 / (3 * 2 ^ (m + 1)) + 1 / (6 * 2 ^ (m + 1) * 4 ^ k))
  have hq : (((1 / 2 - 1 / (3 * 2 ^ (m + 1)) + 1 / (6 * 2 ^ (m + 1) * 4 ^ k) : ℚ)) : ℝ) = a := by
    rw [ha]; unfold tipAngle thetaN; push_cast; ring
  rw [hq] at hy
  have hy' := paraRay_one_sub_tendsto hy
  obtain ⟨z, hz⟩ := hT _ hxM (closure_mono h.sub (h.mem_closure hn))
  have hyx : y ≠ x (m + 1) := by
    intro e
    rw [e] at hy
    exact tipAngle_landing_ne hz m k h.land₁ hy
  have hyx' : conj y ≠ x (m + 1) := fun e => hyx (by
    have := congrArg conj e
    rwa [Complex.conj_conj, h.conj_eq] at this)
  have hyW := mem_wake_of_tendsto h.land₁ h.land₂ (by linarith) (by linarith) ⟨hlt, by linarith⟩ hy hyx
  have hyW' := mem_wake_of_tendsto h.land₁ h.land₂ (by linarith) (by linarith)
    ⟨by linarith, by linarith⟩ hy' hyx'
  have hfin := finite_misiurewiczTail (m + 1 + 2 * k + 1)
  obtain ⟨rA, hrA, hA⟩ := exists_paraRay_not_mem_finite (1 / 2) hfin
  obtain ⟨rB, hrB, hB⟩ := exists_paraRay_not_mem_finite (1 - (thetaN (m + 1) + a) / 2) hfin
  have hyy : y = conj y := paraRays_land_together hWo isPreconnected_wake (by linarith) (by linarith) hy hy'
    (fun r hr => hsec _ r hlt (by linarith) hr) (fun r hr => hsec _ r (by linarith) (by linarith) hr)
    hyW hyW' hfin
    ⟨1 / 2, rA, hrA, hhalf, by linarith, hsec _ _ h2 (by linarith) hrA, hA⟩
    ⟨_, rB, hrB, by linarith, by linarith, hsec _ _ (by linarith) (by linarith) hrB, hB⟩
    (fun c hc hcM => hD c hcM hc.1 fun hcZ => hc.2 (Or.inr hcZ))
  rw [← hyy] at hy'
  exact ⟨y, hy, hy', hyy.symm, hyW,
    wake_subset_wake h.land₁ h.land₂ hy hy' (by linarith) hlt (by linarith) (by linarith), hD⟩

end Wakes

/-- **The approximating pairs of parameter rays land together.** There are real `x_n`, `n ≥ 2`, the landing points of the
parameter rays `θ_n`, `1 - θ_n`, such that for every `k ≥ 1` the parameter rays `a_{n,k}`, `1 - a_{n,k}` land together at a
real point of the wake `W_n`. -/
theorem exists_tipApprox : ∃ x : ℕ → ℂ, ∀ n, 2 ≤ n →
    Tendsto (paraRay (thetaN n)) (𝓝[>] 1) (𝓝 (x n)) ∧ Tendsto (paraRay (1 - thetaN n)) (𝓝[>] 1) (𝓝 (x n)) ∧
    ∀ k, 1 ≤ k → ∃ y : ℂ, conj y = y ∧ Tendsto (paraRay (tipAngle n k)) (𝓝[>] 1) (𝓝 y) ∧
      Tendsto (paraRay (1 - tipAngle n k)) (𝓝[>] 1) (𝓝 y) ∧ y ∈ wake (thetaN n) (1 - thetaN n) (x n) := by
  obtain ⟨x, hx, hsub, hT⟩ := exists_tipWakes
  refine ⟨x, fun n hn => ⟨(hx n hn).land₁, (hx n hn).land₂, fun k hk => ?_⟩⟩
  obtain ⟨y, hy, hy', hr, hyW, -⟩ := tipApprox_of_tipWakes hx hsub hT hn hk
  exact ⟨y, hr, hy, hy', hyW⟩

end

end MLC.Quadratic
