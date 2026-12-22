import Mathlib
import Mlc.Foundations.FDynLocalInverse

/-!
# Continuing a periodic ray below the critical level

For `c ∉ M` the rays of `f_c` are only defined above the critical level `G_c = G_c(0)`. Near a repelling
`p`-periodic point `z₀` the ray of a periodic angle `ϑ` (`2^p ϑ ≡ ϑ`) can be continued by the contracting
inverse branch `g` of `f_c^p`: on the level band `s ∈ (s_*, s₁]`, `s_* = s₁^{2^{-(p+1)}}`, the ray is defined
and lies near `z₀`; the band `s^{2^{p j}} ∈ (s_*, s₁]` is carried down by `g^j`. This file works for a
single parameter `c` with the hypotheses bundled in `PerExt`:

* `extRayP`: the continued ray, `g^J (γ_c(ϑ, s^{2^{pJ}}))` with `J` the least index with
  `s^{2^{pJ}} > s_*` (so it is the ray itself for `s > s_*`);
* `PerExt.extRayP_window`: the same formula for every `j` with `s^{2^{pj}} ∈ (s_*, s₁]`;
* `PerExt.extRayP_eq_dynRay`: it is the ray of `f_c` wherever that is defined and `s ≤ s₁`;
* `PerExt.extRayP_fc`, `PerExt.green_extRayP`: `f_c^p (E(s)) = E(s^{2^p})` and `G_c(E(s)) = log s`;
* `PerExt.tendsto_extRayP`: `E(s) → z` as `s ↓ 1`, where `z` is the fixed point of `g` (the repelling
  periodic point of `f_c` near `z₀`);
* `PerExt.continuousOn_extRayP`: `E` is continuous on `(1, ∞)`.

By hand: the classical landing of periodic rays at repelling points, run below the critical level for
`c ∉ M` (as in Milnor, *Periodic orbits, external rays and the Mandelbrot set*, for the exterior
parameters). No improvement on the literature.
-/

open Complex Filter Topology Set Metric

namespace MLC.Quadratic

noncomputable section

/-- The lower end `s_* = s₁^{2^{-(p+1)}}` of the band of levels on which the continued ray is the ray. -/
def sStar (p : ℕ) (s1 : ℝ) : ℝ := s1 ^ ((1 / 2 : ℝ) ^ (p + 1))

lemma one_lt_sStar {p : ℕ} {s1 : ℝ} (hs1 : 1 < s1) : 1 < sStar p s1 :=
  Real.one_lt_rpow hs1 (by positivity)

lemma sStar_pow {p : ℕ} {s1 : ℝ} (hs1 : 1 < s1) : sStar p s1 ^ (2 ^ p) < s1 := by
  unfold sStar
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  have h : ((1 / 2 : ℝ) ^ (p + 1) * ((2 ^ p : ℕ) : ℝ)) = 1 / 2 := by
    push_cast
    rw [pow_succ, mul_comm ((1 / 2 : ℝ) ^ p) (1 / 2), mul_assoc, ← mul_pow]
    norm_num
  rw [h]
  have : s1 ^ (1 / 2 : ℝ) < s1 ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hs1 (by norm_num)
  simpa using this

lemma sStar_lt {p : ℕ} {s1 : ℝ} (hs1 : 1 < s1) : sStar p s1 < s1 := by
  have h1 := one_lt_sStar (p := p) hs1
  have h2 : sStar p s1 ≤ sStar p s1 ^ (2 ^ p) := by
    calc sStar p s1 = sStar p s1 ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ h1.le (Nat.one_le_two_pow)
  linarith [sStar_pow (p := p) hs1]

/-- The hypotheses for continuing the ray of the periodic angle `ϑ` of `f_c` near `z₀` by the inverse
branch `g` of `f_c^p`. -/
structure PerExt (c : ℂ) (p : ℕ) (z0 : ℂ) (μ r s1 : ℝ) (g : ℂ → ℂ) (ϑ : ℝ) : Prop where
  hp : 1 ≤ p
  hμ : 1 < μ
  hr : 0 < r
  hs1 : 1 < s1
  hcrit : Real.exp (green_function c 0) < sStar p s1
  per : ∃ m : ℤ, (2 : ℝ) ^ p * ϑ = ϑ + m
  exp : ∀ x y : ℂ, ‖x - z0‖ ≤ r → ‖y - z0‖ ≤ r → μ * ‖x - y‖ ≤ ‖(fc c)^[p] x - (fc c)^[p] y‖
  inv : ∀ y : ℂ, ‖y - z0‖ ≤ r → ‖g y - z0‖ ≤ r ∧ (fc c)^[p] (g y) = y
  cont : ContinuousOn g (closedBall z0 r)
  tail : ∀ s : ℝ, Real.exp (green_function c 0) < s → s ≤ s1 → ‖dynRay c ϑ s - z0‖ ≤ r

open scoped Classical in
/-- The continued ray: `g^J (γ_c(ϑ, s^{2^{pJ}}))`, `J` least with `s^{2^{pJ}} > s_*`. -/
def extRayP (c : ℂ) (p : ℕ) (s1 : ℝ) (g : ℂ → ℂ) (ϑ s : ℝ) : ℂ :=
  if h : ∃ j : ℕ, sStar p s1 < s ^ (2 ^ (p * j)) then
    g^[Nat.find h] (dynRay c ϑ (s ^ (2 ^ (p * Nat.find h))))
  else 0

namespace PerExt

variable {c z0 : ℂ} {p : ℕ} {μ r s1 : ℝ} {g : ℂ → ℂ} {ϑ : ℝ}

lemma pow_pow_succ (s : ℝ) (p j : ℕ) : s ^ (2 ^ (p * (j + 1))) = (s ^ (2 ^ (p * j))) ^ (2 ^ p) := by
  rw [← pow_mul, ← pow_add]; ring_nf

lemma pow_mono {s : ℝ} (hs : 1 < s) (p : ℕ) {i j : ℕ} (hij : i ≤ j) :
    s ^ (2 ^ (p * i)) ≤ s ^ (2 ^ (p * j)) :=
  pow_le_pow_right₀ hs.le (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left p hij))

lemma exists_window {s : ℝ} (hs : 1 < s) (p : ℕ) (hp : 1 ≤ p) (s1 : ℝ) :
    ∃ j : ℕ, sStar p s1 < s ^ (2 ^ (p * j)) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (sStar p s1) hs
  refine ⟨n, lt_of_lt_of_le hn (pow_le_pow_right₀ hs.le ?_)⟩
  calc n ≤ 2 ^ n := Nat.lt_two_pow_self.le
    _ ≤ 2 ^ (p * n) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-- The inverse branch undoes `f_c^p` on the ray near `z₀`. -/
lemma g_dynRay (D : PerExt c p z0 μ r s1 g ϑ) {t : ℝ} (ht : Real.exp (green_function c 0) < t)
    (ht1 : t ^ (2 ^ p) ≤ s1) : g (dynRay c ϑ (t ^ (2 ^ p))) = dynRay c ϑ t := by
  obtain ⟨m, hm⟩ := D.per
  have htt : t ≤ t ^ (2 ^ p) := by
    have h1 : 1 ≤ t := le_trans (by linarith [Real.one_le_exp (green_function_nonneg c 0)])
      ht.le
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ _ := pow_le_pow_right₀ h1 Nat.one_le_two_pow
  have hlt : Real.exp (green_function c 0) < t ^ (2 ^ p) := lt_of_lt_of_le ht htt
  have hy := D.tail _ hlt ht1
  obtain ⟨hgy, hfg⟩ := D.inv _ hy
  have hx := D.tail t ht (htt.trans ht1)
  have hf : (fc c)^[p] (dynRay c ϑ t) = dynRay c ϑ (t ^ (2 ^ p)) := iterate_dynRay_periodic c hm ht
  have := D.exp _ _ hgy hx
  rw [hfg, hf, sub_self, norm_zero] at this
  have h0 : ‖g (dynRay c ϑ (t ^ (2 ^ p))) - dynRay c ϑ t‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (g (dynRay c ϑ (t ^ (2 ^ p))) - dynRay c ϑ t), D.hμ])
      (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)

/-- The chain: `g^n` carries the ray at level `t_{a+n}` to the ray at level `t_a`. -/
lemma g_iterate_dynRay (D : PerExt c p z0 μ r s1 g ϑ) {s : ℝ} (hs : 1 < s) (a : ℕ) :
    ∀ n : ℕ, Real.exp (green_function c 0) < s ^ (2 ^ (p * a)) → s ^ (2 ^ (p * (a + n))) ≤ s1 →
      g^[n] (dynRay c ϑ (s ^ (2 ^ (p * (a + n))))) = dynRay c ϑ (s ^ (2 ^ (p * a))) := by
  intro n
  induction n with
  | zero => intro _ _; simp
  | succ n ih =>
    intro ha hb
    have hb' : s ^ (2 ^ (p * (a + n))) ≤ s1 :=
      (pow_mono hs p (by omega)).trans hb
    rw [Function.iterate_succ_apply]
    have e : s ^ (2 ^ (p * (a + (n + 1)))) = (s ^ (2 ^ (p * (a + n)))) ^ (2 ^ p) := by
      rw [show a + (n + 1) = (a + n) + 1 by ring, pow_pow_succ]
    rw [e, D.g_dynRay (lt_of_lt_of_le ha (pow_mono hs p (by omega))) (by rw [← e]; exact hb)]
    exact ih ha hb'

/-- The least window index `J` has `s^{2^{pJ}} ≤ s₁` unless `J = 0`. -/
lemma find_le (D : PerExt c p z0 μ r s1 g ϑ) {s : ℝ} (hs : 1 < s)
    (h : ∃ j : ℕ, sStar p s1 < s ^ (2 ^ (p * j))) (hJ : Nat.find h ≠ 0) :
    s ^ (2 ^ (p * Nat.find h)) < s1 := by
  obtain ⟨J', hJ'⟩ := Nat.exists_eq_succ_of_ne_zero hJ
  have hmin := Nat.find_min h (show J' < Nat.find h by omega)
  push Not at hmin
  rw [hJ', pow_pow_succ]
  have h1 : 1 ≤ s ^ (2 ^ (p * J')) := one_le_pow₀ hs.le
  calc (s ^ (2 ^ (p * J'))) ^ (2 ^ p) ≤ sStar p s1 ^ (2 ^ p) := pow_le_pow_left₀ (by linarith) hmin _
    _ < s1 := sStar_pow D.hs1

/-- **The window formula** holds for every `j` with `s^{2^{pj}} ∈ (s_*, s₁]`. -/
theorem extRayP_window (D : PerExt c p z0 μ r s1 g ϑ) {s : ℝ} (hs : 1 < s) {j : ℕ}
    (hj : sStar p s1 < s ^ (2 ^ (p * j))) (hj1 : s ^ (2 ^ (p * j)) ≤ s1) :
    extRayP c p s1 g ϑ s = g^[j] (dynRay c ϑ (s ^ (2 ^ (p * j)))) := by
  have h : ∃ j : ℕ, sStar p s1 < s ^ (2 ^ (p * j)) := ⟨j, hj⟩
  unfold extRayP
  simp only [h, ↓reduceDIte]
  set J := Nat.find h
  have hJj : J ≤ j := Nat.find_min' h hj
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hJj
  rw [Function.iterate_add_apply, D.g_iterate_dynRay hs J n
    (lt_trans D.hcrit (Nat.find_spec h)) hj1]

/-- The continued ray is the ray of `f_c` on `(e^{G_c(0)}, s₁]`. -/
theorem extRayP_eq_dynRay (D : PerExt c p z0 μ r s1 g ϑ) {s : ℝ}
    (hs : Real.exp (green_function c 0) < s) (hs1 : s ≤ s1) :
    extRayP c p s1 g ϑ s = dynRay c ϑ s := by
  have hs' : 1 < s := lt_of_le_of_lt (Real.one_le_exp (green_function_nonneg c 0)) hs
  have h := exists_window hs' p D.hp s1
  unfold extRayP
  simp only [h, ↓reduceDIte]
  set J := Nat.find h
  have hJ1 : s ^ (2 ^ (p * J)) ≤ s1 := by
    by_cases hJ : J = 0
    · rw [hJ]; simpa using hs1
    · exact (D.find_le hs' h hJ).le
  have := D.g_iterate_dynRay hs' 0 J (by simpa using hs) (by simpa using hJ1)
  simpa using this

/-- The continued ray lies in the disk on `(1, s₁]`. -/
theorem extRayP_mem (D : PerExt c p z0 μ r s1 g ϑ) {s : ℝ} (hs : 1 < s) (hs1 : s ≤ s1) :
    ‖extRayP c p s1 g ϑ s - z0‖ ≤ r := by
  have h := exists_window hs p D.hp s1
  set J := Nat.find h
  have hJ1 : s ^ (2 ^ (p * J)) ≤ s1 := by
    by_cases hJ : J = 0
    · rw [hJ]; simpa using hs1
    · exact (D.find_le hs h hJ).le
  rw [D.extRayP_window hs (Nat.find_spec h) hJ1]
  have hmem : ∀ n : ℕ, ∀ y : ℂ, ‖y - z0‖ ≤ r → ‖g^[n] y - z0‖ ≤ r := by
    intro n
    induction n with
    | zero => intro y hy; simpa using hy
    | succ n ih => intro y hy; rw [Function.iterate_succ_apply]; exact ih _ (D.inv y hy).1
  exact hmem J _ (D.tail _ (lt_trans D.hcrit (Nat.find_spec h)) hJ1)

/-- `g` maps the closed disk into itself. -/
lemma iterate_mem (D : PerExt c p z0 μ r s1 g ϑ) (n : ℕ) {y : ℂ} (hy : ‖y - z0‖ ≤ r) :
    ‖g^[n] y - z0‖ ≤ r := by
  induction n generalizing y with
  | zero => simpa using hy
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih (D.inv y hy).1

/-- `g` contracts by `1/μ`. -/
lemma contract (D : PerExt c p z0 μ r s1 g ϑ) {x y : ℂ} (hx : ‖x - z0‖ ≤ r) (hy : ‖y - z0‖ ≤ r) :
    μ * ‖g x - g y‖ ≤ ‖x - y‖ := by
  have := D.exp _ _ (D.inv x hx).1 (D.inv y hy).1
  rwa [(D.inv x hx).2, (D.inv y hy).2] at this

lemma iterate_contract (D : PerExt c p z0 μ r s1 g ϑ) (n : ℕ) {x y : ℂ} (hx : ‖x - z0‖ ≤ r)
    (hy : ‖y - z0‖ ≤ r) : μ ^ n * ‖g^[n] x - g^[n] y‖ ≤ ‖x - y‖ := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 := ih (D.inv x hx).1 (D.inv y hy).1
    have h2 := D.contract hx hy
    have hμ0 : 0 ≤ μ := by linarith [D.hμ]
    calc μ ^ (n + 1) * ‖g^[n] (g x) - g^[n] (g y)‖ = μ * (μ ^ n * ‖g^[n] (g x) - g^[n] (g y)‖) := by
          ring
      _ ≤ μ * ‖g x - g y‖ := mul_le_mul_of_nonneg_left h1 hμ0
      _ ≤ _ := h2

/-- **The fixed point of the inverse branch**: the repelling periodic point of `f_c` near `z₀`. -/
theorem exists_fixed (D : PerExt c p z0 μ r s1 g ϑ) :
    ∃ z : ℂ, ‖z - z0‖ ≤ r ∧ g z = z := by
  -- the orbit of `z₀` is Cauchy
  set x : ℕ → ℂ := fun n => g^[n] z0 with hx
  have hxmem : ∀ n, ‖x n - z0‖ ≤ r := fun n => D.iterate_mem n (by simp [D.hr.le])
  have hstep : ∀ n, ‖x (n + 1) - x n‖ ≤ 2 * r * (1 / μ) ^ n := by
    intro n
    have h := D.iterate_contract n (D.inv z0 (by simp [D.hr.le])).1 (y := z0) (by simp [D.hr.le])
    have hgz : ‖g z0 - z0‖ ≤ 2 * r := by
      have := (D.inv z0 (by simp [D.hr.le])).1
      linarith [D.hr]
    have hμn : 0 < μ ^ n := pow_pos (by linarith [D.hμ]) n
    have e : x (n + 1) = g^[n] (g z0) := by simp [hx, Function.iterate_succ_apply]
    rw [e]
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hμn]
    nlinarith
  have hC : CauchySeq x := by
    refine cauchySeq_of_le_geometric (1 / μ) (2 * r) ?_ (fun n => by
      rw [dist_eq_norm, norm_sub_rev]; exact hstep n)
    rw [div_lt_one (by linarith [D.hμ])]; exact D.hμ
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hC
  have hzmem : ‖z - z0‖ ≤ r := by
    have := (isClosed_closedBall (x := z0) (ε := r)).mem_of_tendsto hz
      (Eventually.of_forall fun n => mem_closedBall_iff_norm.2 (hxmem n))
    exact mem_closedBall_iff_norm.1 this
  refine ⟨z, hzmem, ?_⟩
  have h1 : Tendsto (fun n => g (x n)) atTop (𝓝 (g z)) :=
    ((D.cont z (mem_closedBall_iff_norm.2 hzmem)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hz, Eventually.of_forall fun n => mem_closedBall_iff_norm.2
        (hxmem n)⟩))
  have h2 : Tendsto (fun n => g (x n)) atTop (𝓝 z) := by
    have : (fun n => g (x n)) = fun n => x (n + 1) := by
      funext n; simp [hx, Function.iterate_succ_apply']
    rw [this]
    exact hz.comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique h1 h2

/-- `f_c^p` carries the continued ray to itself at the level `s^{2^p}`. -/
theorem extRayP_fc (D : PerExt c p z0 μ r s1 g ϑ) {s : ℝ} (hs : 1 < s) (hs1 : s ^ (2 ^ p) ≤ s1) :
    (fc c)^[p] (extRayP c p s1 g ϑ s) = extRayP c p s1 g ϑ (s ^ (2 ^ p)) := by
  have hsp : 1 < s ^ (2 ^ p) := one_lt_pow₀ hs (by positivity)
  have h := exists_window hsp p D.hp s1
  set J := Nat.find h
  have hJ1 : (s ^ (2 ^ p)) ^ (2 ^ (p * J)) ≤ s1 := by
    by_cases hJ : J = 0
    · rw [hJ]; simpa using hs1
    · exact (D.find_le hsp h hJ).le
  have e : (s ^ (2 ^ p)) ^ (2 ^ (p * J)) = s ^ (2 ^ (p * (J + 1))) := by
    rw [← pow_mul, ← pow_add]; ring_nf
  have hw1 := D.extRayP_window hsp (Nat.find_spec h) hJ1
  have hw2 := D.extRayP_window hs (j := J + 1) (by rw [← e]; exact Nat.find_spec h)
    (by rw [← e]; exact hJ1)
  rw [hw1, hw2, Function.iterate_succ_apply', ← e]
  exact (D.inv _ (D.iterate_mem J (D.tail _ (lt_trans D.hcrit (Nat.find_spec h)) hJ1))).2

/-- The Green function along the continued ray is `log s` on `(1, s₁]`. -/
theorem green_extRayP (D : PerExt c p z0 μ r s1 g ϑ) {s : ℝ} (hs : 1 < s) (hs1 : s ≤ s1) :
    green_function c (extRayP c p s1 g ϑ s) = Real.log s := by
  have h := exists_window hs p D.hp s1
  set J := Nat.find h
  have hJ1 : s ^ (2 ^ (p * J)) ≤ s1 := by
    by_cases hJ : J = 0
    · rw [hJ]; simpa using hs1
    · exact (D.find_le hs h hJ).le
  have hlev : Real.exp (green_function c 0) < s ^ (2 ^ (p * J)) := lt_trans D.hcrit (Nat.find_spec h)
  rw [D.extRayP_window hs (Nat.find_spec h) hJ1]
  set y := dynRay c ϑ (s ^ (2 ^ (p * J)))
  have hy : ‖y - z0‖ ≤ r := D.tail _ hlev hJ1
  have hGy : green_function c y = Real.log (s ^ (2 ^ (p * J))) := green_dynRay hlev
  have hiter : ∀ n : ℕ, ∀ x : ℂ, green_function c ((fc c)^[n] x) = 2 ^ n * green_function c x := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply', green_function_functional_eq, ih]; ring
  have hgiter : ∀ n : ℕ, ∀ x : ℂ, ‖x - z0‖ ≤ r → (fc c)^[p * n] (g^[n] x) = x := by
    intro n
    induction n with
    | zero => intro x _; simp
    | succ n ih =>
      intro x hx
      rw [show p * (n + 1) = p * n + p by ring, Function.iterate_add_apply,
        Function.iterate_succ_apply']
      have hm := D.iterate_mem n hx
      rw [(D.inv _ hm).2, ih x hx]
  have hG := hiter (p * J) (g^[J] y)
  rw [hgiter J y hy, hGy, Real.log_pow] at hG
  have h2 : (0 : ℝ) < 2 ^ (p * J) := by positivity
  push_cast at hG
  field_simp at hG
  linarith

/-- **The continued ray lands** at the fixed point of the inverse branch. -/
theorem tendsto_extRayP (D : PerExt c p z0 μ r s1 g ϑ) {z : ℂ} (hz : ‖z - z0‖ ≤ r) (hgz : g z = z) :
    Tendsto (extRayP c p s1 g ϑ) (𝓝[>] 1) (𝓝 z) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- choose `n` with `2 r / μ^n < ε`
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 2 * r / ε < μ ^ n := pow_unbounded_of_one_lt _ D.hμ
  have hstar : 1 < sStar p s1 := one_lt_sStar D.hs1
  -- for `s` close to `1`, `s^{2^{p n}} ≤ s_*`
  have hev : ∀ᶠ s in 𝓝[>] (1 : ℝ), s ^ (2 ^ (p * n)) < sStar p s1 ∧ s < s1 := by
    have hc : ContinuousAt (fun s : ℝ => s ^ (2 ^ (p * n))) 1 := (continuous_pow _).continuousAt
    have h1 : ∀ᶠ s in 𝓝 (1 : ℝ), s ^ (2 ^ (p * n)) < sStar p s1 :=
      hc.eventually (gt_mem_nhds (by simpa using hstar))
    have h2 : ∀ᶠ s in 𝓝 (1 : ℝ), s < s1 := gt_mem_nhds D.hs1
    exact nhdsWithin_le_nhds (h1.and h2)
  filter_upwards [hev, self_mem_nhdsWithin] with s ⟨hsn, hss⟩ hs1
  have hs : (1 : ℝ) < s := hs1
  have h := exists_window hs p D.hp s1
  set J := Nat.find h
  have hnJ : n < J := by
    by_contra hle
    push Not at hle
    have := pow_mono hs p hle
    linarith [Nat.find_spec h]
  have hJ1 : s ^ (2 ^ (p * J)) ≤ s1 := (D.find_le hs h (by omega)).le
  rw [D.extRayP_window hs (Nat.find_spec h) hJ1, dist_eq_norm]
  set y := dynRay c ϑ (s ^ (2 ^ (p * J)))
  have hy : ‖y - z0‖ ≤ r := D.tail _ (lt_trans D.hcrit (Nat.find_spec h)) hJ1
  have hgzJ : g^[J] z = z := Function.iterate_fixed hgz J
  have hc := D.iterate_contract J hy hz
  rw [hgzJ] at hc
  have hyz : ‖y - z‖ ≤ 2 * r := by
    calc ‖y - z‖ = ‖(y - z0) - (z - z0)‖ := by congr 1; ring
      _ ≤ ‖y - z0‖ + ‖z - z0‖ := norm_sub_le _ _
      _ ≤ 2 * r := by linarith
  have hμJ : μ ^ n ≤ μ ^ J := pow_le_pow_right₀ D.hμ.le hnJ.le
  have hμn : 0 < μ ^ n := pow_pos (by linarith [D.hμ]) n
  rw [div_lt_iff₀ hε] at hn
  nlinarith [norm_nonneg (g^[J] y - z)]

/-- **The continued ray is continuous** on `(1, ∞)`. -/
theorem continuousOn_extRayP (D : PerExt c p z0 μ r s1 g ϑ) :
    ContinuousOn (extRayP c p s1 g ϑ) (Ioi 1) := by
  intro s hs
  have hs : (1 : ℝ) < s := hs
  refine (ContinuousAt.continuousWithinAt ?_)
  have h := exists_window hs p D.hp s1
  set J := Nat.find h
  have hJs : sStar p s1 < s ^ (2 ^ (p * J)) := Nat.find_spec h
  have hcrit' : Real.exp (green_function c 0) < s ^ (2 ^ (p * J)) := lt_trans D.hcrit hJs
  have hcont_pow : Continuous (fun t : ℝ => t ^ (2 ^ (p * J))) := continuous_pow _
  -- the ray at the level `t^{2^{pJ}}` is continuous at `s`
  have hray : ContinuousAt (fun t : ℝ => dynRay c ϑ (t ^ (2 ^ (p * J)))) s := by
    have hc := continuousOn_dynRay.continuousAt (x := (c, ϑ, s ^ (2 ^ (p * J))))
      ((isOpen_lt (continuous_green_zero.comp continuous_fst).rexp
        (continuous_snd.comp continuous_snd)).mem_nhds (by exact hcrit'))
    exact hc.comp (f := fun t : ℝ => (c, ϑ, t ^ (2 ^ (p * J)))) (by fun_prop)
  by_cases hJ : J = 0
  · -- `s > s_*`: the continued ray is the ray near `s`
    have hJs' : sStar p s1 < s := by simpa [hJ] using hJs
    have heq : ∀ᶠ t in 𝓝 s, extRayP c p s1 g ϑ t = dynRay c ϑ t := by
      filter_upwards [lt_mem_nhds hJs'] with t ht
      have ht1 : 1 < t := lt_trans (one_lt_sStar D.hs1) ht
      have h' : ∃ j : ℕ, sStar p s1 < t ^ (2 ^ (p * j)) := ⟨0, by simpa using ht⟩
      have hf : Nat.find h' = 0 := (Nat.find_eq_zero h').2 (by simpa using ht)
      unfold extRayP
      simp only [h', ↓reduceDIte, hf]
      simp
    refine ContinuousAt.congr ?_ (EventuallyEq.symm heq)
    simpa [hJ] using hray
  · -- below: the window `J` is valid near `s`
    have hJ1 : s ^ (2 ^ (p * J)) < s1 := D.find_le hs h hJ
    have heq : ∀ᶠ t in 𝓝 s, extRayP c p s1 g ϑ t = g^[J] (dynRay c ϑ (t ^ (2 ^ (p * J)))) := by
      have h1 : ∀ᶠ t in 𝓝 s, sStar p s1 < t ^ (2 ^ (p * J)) :=
        hcont_pow.continuousAt.eventually (lt_mem_nhds hJs)
      have h2 : ∀ᶠ t in 𝓝 s, t ^ (2 ^ (p * J)) < s1 :=
        hcont_pow.continuousAt.eventually (gt_mem_nhds hJ1)
      have h3 : ∀ᶠ t in 𝓝 s, 1 < t := lt_mem_nhds hs
      filter_upwards [h1, h2, h3] with t ht1 ht2 ht3
      exact D.extRayP_window ht3 ht1 ht2.le
    refine ContinuousAt.congr ?_ (EventuallyEq.symm heq)
    -- `g^J` is continuous on the closed disk, which contains the ray near `s`
    have hgJ : ContinuousOn (g^[J]) (closedBall z0 r) := by
      have hmaps : MapsTo g (closedBall z0 r) (closedBall z0 r) := fun y hy =>
        mem_closedBall_iff_norm.2 (D.inv y (mem_closedBall_iff_norm.1 hy)).1
      clear heq
      induction J with
      | zero => exact continuousOn_id
      | succ n ih =>
        rw [Function.iterate_succ]
        exact ih.comp D.cont hmaps
    have hmem : ∀ᶠ t in 𝓝 s, dynRay c ϑ (t ^ (2 ^ (p * J))) ∈ closedBall z0 r := by
      have h1 : ∀ᶠ t in 𝓝 s, Real.exp (green_function c 0) < t ^ (2 ^ (p * J)) :=
        hcont_pow.continuousAt.eventually (lt_mem_nhds hcrit')
      have h2 : ∀ᶠ t in 𝓝 s, t ^ (2 ^ (p * J)) < s1 :=
        hcont_pow.continuousAt.eventually (gt_mem_nhds hJ1)
      filter_upwards [h1, h2] with t ht1 ht2
      exact mem_closedBall_iff_norm.2 (D.tail _ ht1 ht2.le)
    have hy0 : dynRay c ϑ (s ^ (2 ^ (p * J))) ∈ closedBall z0 r :=
      mem_closedBall_iff_norm.2 (D.tail _ hcrit' hJ1.le)
    have hf' : Tendsto (fun t : ℝ => dynRay c ϑ (t ^ (2 ^ (p * J)))) (𝓝 s)
        (𝓝[closedBall z0 r] (dynRay c ϑ (s ^ (2 ^ (p * J))))) :=
      tendsto_nhdsWithin_iff.2 ⟨hray, hmem⟩
    exact (ContinuousWithinAt.tendsto (hgJ _ hy0)).comp hf'

end PerExt


/-! ## The data, uniformly in the parameter -/

lemma iterate_fixed_of_landing {c0 z0 : ℂ} (hc0 : c0 ∈ MandelbrotSet) {ϑ : ℝ} {p : ℕ} {m : ℤ}
    (hm : (2 : ℝ) ^ p * ϑ = ϑ + m) (hz : Tendsto (fun s : ℝ => dynRay c0 ϑ s) (𝓝[>] 1) (𝓝 z0)) :
    (fc c0)^[p] z0 = z0 := by
  refine iterate_landing hc0 p hz (hz.congr' ?_)
  filter_upwards with s
  rw [hm, dynRay_angle]

/-- **The continuation data exist uniformly near `c₀`**, for two periodic angles landing at the same
repelling point `z₀`, with the same inverse branch, and with a disk radius `r ≤ ε`. -/
theorem perExt_uniform {c0 z0 : ℂ} (hc0 : c0 ∈ MandelbrotSet) {ϑ1 ϑ2 : ℝ} {p : ℕ} (hp : 1 ≤ p)
    {m1 m2 : ℤ} (hm1 : (2 : ℝ) ^ p * ϑ1 = ϑ1 + m1) (hm2 : (2 : ℝ) ^ p * ϑ2 = ϑ2 + m2)
    (hz1 : Tendsto (fun s : ℝ => dynRay c0 ϑ1 s) (𝓝[>] 1) (𝓝 z0))
    (hz2 : Tendsto (fun s : ℝ => dynRay c0 ϑ2 s) (𝓝[>] 1) (𝓝 z0))
    (hrep : 1 < ‖deriv ((fc c0)^[p]) z0‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ r s1 ρ δ : ℝ, 0 < δ ∧ r ≤ ε ∧ ∀ c : ℂ, ‖c - c0‖ < δ →
      PerExt c p z0 μ r s1 (localInv p z0 ρ c) ϑ1 ∧ PerExt c p z0 μ r s1 (localInv p z0 ρ c) ϑ2 := by
  have hfix := iterate_fixed_of_landing hc0 hm1 hz1
  have hd : deriv ((fc c0)^[p]) z0 ≠ 0 := fun h => by rw [h, norm_zero] at hrep; linarith
  obtain ⟨μ, hμ, ρe, hρe, δe, hδe, hexp⟩ := iterate_expansion hrep
  obtain ⟨μi, hμi, ρ, hρ, δi, hδi, ri, hri, hinj, hinv, hcont⟩ := iterate_local_inverse hd
  rw [hfix] at hinv hcont
  set g : ℂ → ℂ → ℂ := fun c y => localInv p z0 ρ c y with hgdef
  -- `g c₀ z₀ = z₀`
  have hg0 : g c0 z0 = z0 := by
    obtain ⟨hx, hfx⟩ := hinv c0 (by simp [hδi]) z0 (by simp [hri])
    exact iterate_local_inverse_unique hμi (hinj c0 (by simp [hδi])) hx.le (by simp [hρ.le])
      (by rw [hfx, hfix])
  have hgc : ContinuousAt (fun q : ℂ × ℂ => g q.1 q.2) (c0, z0) :=
    hcont.continuousAt (prod_mem_nhds (ball_mem_nhds _ hδi) (ball_mem_nhds _ hri))
  -- `g` stays in the expansion disk near `(c₀, z₀)`
  obtain ⟨η, hη, Hη⟩ := Metric.continuousAt_iff.1 hgc ρe hρe
  set r : ℝ := min (min ε ρe) (min (ri / 2) (η / 2)) with hrdef
  have hr : 0 < r := lt_min (lt_min hε hρe) (lt_min (by linarith) (by linarith))
  have hrε : r ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hrρe : r ≤ ρe := (min_le_left _ _).trans (min_le_right _ _)
  have hrri : r < ri := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hrη : r < η := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
  -- `g c z₀` close to `z₀`
  have hμ1 : 0 < r * (1 - 1 / μ) := mul_pos hr (by rw [sub_pos, div_lt_one (by linarith)]; exact hμ)
  have hgc0 : ContinuousAt (fun c : ℂ => g c z0) c0 :=
    hgc.comp (f := fun c : ℂ => (c, z0)) (by fun_prop)
  obtain ⟨δ2, hδ2, H2⟩ := Metric.continuousAt_iff.1 hgc0 _ hμ1
  -- the tails
  obtain ⟨δt1, hδt1, s1a, hs1a, T1⟩ := dynRay_tail_uniform hc0 hp hm1 hz1 hrep hr
  obtain ⟨δt2, hδt2, s1b, hs1b, T2⟩ := dynRay_tail_uniform hc0 hp hm2 hz2 hrep hr
  set s1 := min s1a s1b with hs1def
  have hs1 : 1 < s1 := lt_min hs1a hs1b
  -- the critical level
  have hG0 : Real.exp (green_function c0 0) < sStar p s1 := by
    rw [exp_green_zero_of_mem hc0]; exact one_lt_sStar hs1
  have hGc : ContinuousAt (fun c : ℂ => Real.exp (green_function c 0)) c0 :=
    continuous_green_zero.rexp.continuousAt
  obtain ⟨δ3, hδ3, H3⟩ := Metric.continuousAt_iff.1 hGc _ (sub_pos.2 hG0)
  set δ := min (min (min δe δi) (min η δ2)) (min (min δt1 δt2) δ3) with hδdef
  have hδ : 0 < δ := lt_min (lt_min (lt_min hδe hδi) (lt_min hη hδ2))
    (lt_min (lt_min hδt1 hδt2) hδ3)
  refine ⟨μ, r, s1, ρ, δ, hδ, hrε, fun c hc => ?_⟩
  have hce : ‖c - c0‖ < δe := lt_of_lt_of_le hc (by simp [hδdef])
  have hci : ‖c - c0‖ < δi := lt_of_lt_of_le hc (by simp [hδdef])
  have hcη : ‖c - c0‖ < η := lt_of_lt_of_le hc (by simp [hδdef])
  have hc2 : ‖c - c0‖ < δ2 := lt_of_lt_of_le hc (by simp [hδdef])
  have hct1 : ‖c - c0‖ < δt1 := lt_of_lt_of_le hc (by simp [hδdef])
  have hct2 : ‖c - c0‖ < δt2 := lt_of_lt_of_le hc (by simp [hδdef])
  have hc3 : ‖c - c0‖ < δ3 := lt_of_lt_of_le hc (by simp [hδdef])
  have hcrit : Real.exp (green_function c 0) < sStar p s1 := by
    have := H3 (by rw [dist_eq_norm]; exact hc3)
    rw [Real.dist_eq] at this
    linarith [le_abs_self (Real.exp (green_function c 0) - Real.exp (green_function c0 0))]
  -- `g c y` in the expansion disk
  have hgρe : ∀ y : ℂ, ‖y - z0‖ ≤ r → ‖g c y - z0‖ ≤ ρe := by
    intro y hy
    have := Hη (show dist (c, y) (c0, z0) < η by
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
      exact max_lt hcη (lt_of_le_of_lt hy hrη))
    rw [hg0, dist_eq_norm] at this
    exact this.le
  have hinvc : ∀ y : ℂ, ‖y - z0‖ ≤ r → ‖g c y - z0‖ ≤ r ∧ (fc c)^[p] (g c y) = y := by
    intro y hy
    have hF : (fc c)^[p] (g c y) = y := (hinv c hci y (lt_of_le_of_lt hy hrri)).2
    have hF0 : (fc c)^[p] (g c z0) = z0 := (hinv c hci z0 (by simp [hri])).2
    refine ⟨?_, hF⟩
    have h1 := hexp c hce _ _ (hgρe y hy) (hgρe z0 (by simp [hr.le]))
    rw [hF, hF0] at h1
    have h2 : ‖g c z0 - z0‖ < r * (1 - 1 / μ) := by
      have := H2 (by rw [dist_eq_norm]; exact hc2)
      rw [dist_eq_norm] at this
      simpa [hg0] using this
    have h3 : ‖g c y - g c z0‖ ≤ r / μ := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    calc ‖g c y - z0‖ = ‖(g c y - g c z0) + (g c z0 - z0)‖ := by congr 1; ring
      _ ≤ ‖g c y - g c z0‖ + ‖g c z0 - z0‖ := norm_add_le _ _
      _ ≤ r / μ + r * (1 - 1 / μ) := add_le_add h3 h2.le
      _ = r := by field_simp; ring
  have hcontc : ContinuousOn (g c) (closedBall z0 r) := by
    refine hcont.comp (f := fun y : ℂ => (c, y)) (continuous_const.prodMk continuous_id).continuousOn ?_
    intro y hy
    exact ⟨mem_ball_iff_norm.2 hci, mem_ball_iff_norm.2 (lt_of_le_of_lt
      (mem_closedBall_iff_norm.1 hy) hrri)⟩
  have hexpc : ∀ x y : ℂ, ‖x - z0‖ ≤ r → ‖y - z0‖ ≤ r →
      μ * ‖x - y‖ ≤ ‖(fc c)^[p] x - (fc c)^[p] y‖ :=
    fun x y hx hy => hexp c hce x y (hx.trans hrρe) (hy.trans hrρe)
  refine ⟨⟨hp, hμ, hr, hs1, hcrit, ⟨m1, hm1⟩, hexpc, hinvc, hcontc, fun s hs hs1' => ?_⟩,
    ⟨hp, hμ, hr, hs1, hcrit, ⟨m2, hm2⟩, hexpc, hinvc, hcontc, fun s hs hs1' => ?_⟩⟩
  · exact (T1 c hct1 s hs (hs1'.trans (min_le_left _ _))).le
  · exact (T2 c hct2 s hs (hs1'.trans (min_le_right _ _))).le


/-! ## Preperiodic rays -/

lemma green_iterate (c : ℂ) (n : ℕ) (x : ℂ) :
    green_function c ((fc c)^[n] x) = 2 ^ n * green_function c x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', green_function_functional_eq, ih]; ring

/-- The continued preperiodic ray: the ray above `s_θ`, the pull-back by the local inverse `h` of `f_c^k`
of the continued periodic ray below. -/
def extRayPre (c : ℂ) (k p : ℕ) (s1 sθ : ℝ) (g h : ℂ → ℂ) (θ s : ℝ) : ℂ :=
  if sθ < s then dynRay c θ s else h (extRayP c p s1 g (2 ^ k * θ) (s ^ (2 ^ k)))

/-- **Continued rays of a pair of preperiodic angles landing together.** Let `c₀ ∈ M`, let the rays
`θ₁, θ₂` of `f_{c₀}` land at `w₀`, with `(f_{c₀}^k)'(w₀) ≠ 0`, and let their images `2^k θᵢ` (of period `p`)
land at a repelling point `z₀`. For every `c` near `c₀`, inside `M` or not, there are continuous curves
`E₁, E₂ : (1, ∞) → ℂ` and a point `w` such that `Eᵢ` is the ray `θᵢ` of `f_c` wherever that is defined,
`G_c(Eᵢ(s)) = log s`, both land at `w`, and `Eᵢ((1, s₁])` and `w` lie within `ε` of `w₀`. -/
theorem exists_extended_pair {c0 z0 w0 : ℂ} (hc0 : c0 ∈ MandelbrotSet) {θ1 θ2 : ℝ} {k p : ℕ}
    (hp : 1 ≤ p) {m1 m2 : ℤ} (hm1 : (2 : ℝ) ^ p * (2 ^ k * θ1) = 2 ^ k * θ1 + m1)
    (hm2 : (2 : ℝ) ^ p * (2 ^ k * θ2) = 2 ^ k * θ2 + m2)
    (hz1 : Tendsto (fun s : ℝ => dynRay c0 (2 ^ k * θ1) s) (𝓝[>] 1) (𝓝 z0))
    (hz2 : Tendsto (fun s : ℝ => dynRay c0 (2 ^ k * θ2) s) (𝓝[>] 1) (𝓝 z0))
    (hrep : 1 < ‖deriv ((fc c0)^[p]) z0‖)
    (hw1 : Tendsto (fun s : ℝ => dynRay c0 θ1 s) (𝓝[>] 1) (𝓝 w0))
    (hw2 : Tendsto (fun s : ℝ => dynRay c0 θ2 s) (𝓝[>] 1) (𝓝 w0))
    (hd : deriv ((fc c0)^[k]) w0 ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ s1 > (1 : ℝ), ∀ c : ℂ, ‖c - c0‖ < δ → Real.exp (green_function c 0) < s1 ∧
      ∃ (E1 E2 : ℝ → ℂ) (w : ℂ),
        ContinuousOn E1 (Ioi 1) ∧ ContinuousOn E2 (Ioi 1) ∧
        Tendsto E1 (𝓝[>] 1) (𝓝 w) ∧ Tendsto E2 (𝓝[>] 1) (𝓝 w) ∧
        (∀ s : ℝ, Real.exp (green_function c 0) < s → E1 s = dynRay c θ1 s) ∧
        (∀ s : ℝ, Real.exp (green_function c 0) < s → E2 s = dynRay c θ2 s) ∧
        (∀ s : ℝ, 1 < s → green_function c (E1 s) = Real.log s) ∧
        (∀ s : ℝ, 1 < s → green_function c (E2 s) = Real.log s) ∧
        (∀ s ∈ Ioc 1 s1, ‖E1 s - w0‖ < ε) ∧ (∀ s ∈ Ioc 1 s1, ‖E2 s - w0‖ < ε) ∧ ‖w - w0‖ < ε ∧
        (fc c)^[p] ((fc c)^[k] w) = (fc c)^[k] w := by
  have hz0 : (fc c0)^[k] w0 = z0 := iterate_landing hc0 k hw1 hz1
  obtain ⟨μh, hμh, ρh, hρh, δh, hδh, rh, hrh, hinjh, hinvh, hconth⟩ := iterate_local_inverse hd
  rw [hz0] at hinvh hconth
  set h : ℂ → ℂ → ℂ := fun c y => localInv k w0 ρh c y with hhdef
  have hh0 : h c0 z0 = w0 := by
    obtain ⟨hx, hfx⟩ := hinvh c0 (by simp [hδh]) z0 (by simp [hrh])
    exact iterate_local_inverse_unique hμh (hinjh c0 (by simp [hδh])) hx.le (by simp [hρh.le])
      (by rw [hfx, hz0])
  have hhc : ContinuousAt (fun q : ℂ × ℂ => h q.1 q.2) (c0, z0) :=
    hconth.continuousAt (prod_mem_nhds (ball_mem_nhds _ hδh) (ball_mem_nhds _ hrh))
  obtain ⟨η, hη, Hη⟩ := Metric.continuousAt_iff.1 hhc ε hε
  obtain ⟨μ, r, s1, ρ, δp, hδp, hrε, HP⟩ := perExt_uniform hc0 hp hm1 hm2 hz1 hz2 hrep
    (ε := min (rh / 2) (η / 2)) (lt_min (by linarith) (by linarith))
  have hrrh : r < rh := lt_of_le_of_lt (hrε.trans (min_le_left _ _)) (by linarith)
  have hrη : r < η := lt_of_le_of_lt (hrε.trans (min_le_right _ _)) (by linarith)
  -- tails of the preperiodic rays inside the injectivity disk
  obtain ⟨δq1, hδq1, s1c, hs1c, Q1⟩ :=
    dynRay_tail_uniform_preperiodic hc0 hp hm1 hz1 hrep hw1 hρh
  obtain ⟨δq2, hδq2, s1d, hs1d, Q2⟩ :=
    dynRay_tail_uniform_preperiodic hc0 hp hm2 hz2 hrep hw2 hρh
  -- the levels
  have hD0 := (HP c0 (by simp [hδp])).1
  have hs1 : 1 < s1 := hD0.hs1
  set s1θ := min (min s1c s1d) (sStar k s1) with hs1θdef
  have hs1θ : 1 < s1θ := lt_min (lt_min hs1c hs1d) (one_lt_sStar hs1)
  have hs1θk : s1θ ^ (2 ^ k) < s1 :=
    lt_of_le_of_lt (pow_le_pow_left₀ (by linarith) (min_le_right _ _) _) (sStar_pow hs1)
  set sθ := sStar 0 s1θ with hsθdef
  have hsθ1 : 1 < sθ := one_lt_sStar hs1θ
  have hsθs : sθ < s1θ := sStar_lt hs1θ
  have hG0 : Real.exp (green_function c0 0) < sθ := by rw [exp_green_zero_of_mem hc0]; exact hsθ1
  obtain ⟨δ3, hδ3, H3⟩ := Metric.continuousAt_iff.1
    (continuous_green_zero.rexp.continuousAt (x := c0)) _ (sub_pos.2 hG0)
  set δ := min (min (min δh δp) (min δq1 δq2)) (min δ3 η) with hδdef
  have hδ : 0 < δ := lt_min (lt_min (lt_min hδh hδp) (lt_min hδq1 hδq2)) (lt_min hδ3 hη)
  refine ⟨δ, hδ, s1θ, hs1θ, fun c hc => ?_⟩
  have hch : ‖c - c0‖ < δh := lt_of_lt_of_le hc (by simp [hδdef])
  have hcp : ‖c - c0‖ < δp := lt_of_lt_of_le hc (by simp [hδdef])
  have hcq1 : ‖c - c0‖ < δq1 := lt_of_lt_of_le hc (by simp [hδdef])
  have hcq2 : ‖c - c0‖ < δq2 := lt_of_lt_of_le hc (by simp [hδdef])
  have hc3 : ‖c - c0‖ < δ3 := lt_of_lt_of_le hc (by simp [hδdef])
  have hcη : ‖c - c0‖ < η := lt_of_lt_of_le hc (by simp [hδdef])
  have hGc : Real.exp (green_function c 0) < sθ := by
    have := H3 (by rw [dist_eq_norm]; exact hc3)
    rw [Real.dist_eq] at this
    linarith [le_abs_self (Real.exp (green_function c 0) - Real.exp (green_function c0 0))]
  have hG1 : 1 ≤ Real.exp (green_function c 0) := Real.one_le_exp (green_function_nonneg c 0)
  obtain ⟨D1, D2⟩ := HP c hcp
  set g := localInv p z0 ρ c
  set hc' := h c
  -- `h` near `z₀`: a preimage close to `w₀`
  have hhmem : ∀ y : ℂ, ‖y - z0‖ ≤ r → ‖hc' y - w0‖ < ε ∧ ‖hc' y - w0‖ < ρh ∧
      (fc c)^[k] (hc' y) = y := by
    intro y hy
    have h1 := Hη (show dist (c, y) (c0, z0) < η by
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
      exact max_lt hcη (lt_of_le_of_lt hy hrη))
    rw [hh0, dist_eq_norm] at h1
    obtain ⟨h2, h3⟩ := hinvh c hch y (lt_of_le_of_lt hy hrrh)
    exact ⟨h1, h2, h3⟩
  have hhcont : ∀ y : ℂ, ‖y - z0‖ ≤ r → ContinuousAt hc' y := by
    intro y hy
    have := hconth.continuousAt (x := (c, y)) (prod_mem_nhds (isOpen_ball.mem_nhds
      (mem_ball_iff_norm.2 hch)) (isOpen_ball.mem_nhds (mem_ball_iff_norm.2 (lt_of_le_of_lt hy hrrh))))
    exact this.comp (f := fun y : ℂ => (c, y)) (continuous_const.prodMk continuous_id).continuousAt
  obtain ⟨z, hz, hgz⟩ := D1.exists_fixed
  -- everything for one angle
  have key : ∀ {θ : ℝ}, PerExt c p z0 μ r s1 g (2 ^ k * θ) →
      (∀ s : ℝ, Real.exp (green_function c 0) < s → s ≤ s1θ → ‖dynRay c θ s - w0‖ < ρh) →
      let E := extRayPre c k p s1 sθ g hc' θ
      ContinuousOn E (Ioi 1) ∧ Tendsto E (𝓝[>] 1) (𝓝 (hc' z)) ∧
        (∀ s : ℝ, Real.exp (green_function c 0) < s → E s = dynRay c θ s) ∧
        (∀ s : ℝ, 1 < s → green_function c (E s) = Real.log s) ∧
        (∀ s ∈ Ioc 1 s1θ, ‖E s - w0‖ < ε) := by
    intro θ D Q E
    have hpow : ∀ {s : ℝ}, 1 < s → s ≤ s1θ → 1 < s ^ (2 ^ k) ∧ s ^ (2 ^ k) ≤ s1 ∧ s ≤ s ^ (2 ^ k) :=
      fun {s} hs hs1 => ⟨one_lt_pow₀ hs (by positivity),
        (pow_le_pow_left₀ (by linarith) hs1 _).trans hs1θk.le,
        le_self_pow₀ hs.le (by positivity)⟩
    have hymem : ∀ {s : ℝ}, 1 < s → s ≤ s1θ → ‖extRayP c p s1 g (2 ^ k * θ) (s ^ (2 ^ k)) - z0‖ ≤ r :=
      fun {s} hs hs1 => D.extRayP_mem (hpow hs hs1).1 (hpow hs hs1).2.1
    have hagree : ∀ s : ℝ, Real.exp (green_function c 0) < s → s ≤ s1θ →
        hc' (extRayP c p s1 g (2 ^ k * θ) (s ^ (2 ^ k))) = dynRay c θ s := by
      intro s hs hs1
      have hs' : 1 < s := lt_of_le_of_lt hG1 hs
      obtain ⟨-, hsk1, hsk⟩ := hpow hs' hs1
      have he : extRayP c p s1 g (2 ^ k * θ) (s ^ (2 ^ k)) = dynRay c (2 ^ k * θ) (s ^ (2 ^ k)) :=
        D.extRayP_eq_dynRay (lt_of_lt_of_le hs hsk) hsk1
      obtain ⟨-, hρ', hF⟩ := hhmem _ (hymem hs' hs1)
      have hF' : (fc c)^[k] (dynRay c θ s) = extRayP c p s1 g (2 ^ k * θ) (s ^ (2 ^ k)) := by
        rw [he, iterate_dynRay c k θ s hs]
      exact iterate_local_inverse_unique hμh (hinjh c hch) hρ'.le (Q s hs hs1).le (by rw [hF, hF'])
    have hEbelow : ∀ s : ℝ, 1 < s → s < s1θ →
        E s = hc' (extRayP c p s1 g (2 ^ k * θ) (s ^ (2 ^ k))) := by
      intro s hs hs1
      show (if sθ < s then _ else _) = _
      split_ifs with hθs
      · exact (hagree s (lt_trans hGc hθs) hs1.le).symm
      · rfl
    have hEabove : ∀ s : ℝ, sθ < s → E s = dynRay c θ s := by
      intro s hs
      show (if sθ < s then _ else _) = _
      simp only [hs, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- continuity
      intro s hs
      have hs : (1 : ℝ) < s := hs
      refine ContinuousAt.continuousWithinAt ?_
      by_cases hθs : sθ < s
      · refine ContinuousAt.congr (f := fun t : ℝ => dynRay c θ t) ?_ (EventuallyEq.symm ?_)
        · have hc := continuousOn_dynRay.continuousAt (x := (c, θ, s))
            ((isOpen_lt (continuous_green_zero.comp continuous_fst).rexp
              (continuous_snd.comp continuous_snd)).mem_nhds (by exact lt_trans hGc hθs))
          exact hc.comp (f := fun t : ℝ => (c, θ, t)) (by fun_prop)
        · filter_upwards [lt_mem_nhds hθs] with t ht
          exact hEabove t ht
      · push Not at hθs
        have hs1 : s < s1θ := lt_of_le_of_lt hθs hsθs
        refine ContinuousAt.congr
          (f := fun t : ℝ => hc' (extRayP c p s1 g (2 ^ k * θ) (t ^ (2 ^ k)))) ?_ (EventuallyEq.symm ?_)
        · have hP : ContinuousAt (extRayP c p s1 g (2 ^ k * θ)) (s ^ (2 ^ k)) :=
            D.continuousOn_extRayP.continuousAt (Ioi_mem_nhds (hpow hs hs1.le).1)
          have hpw : ContinuousAt (fun t : ℝ => t ^ (2 ^ k)) s := (continuous_pow _).continuousAt
          exact ContinuousAt.comp (g := hc')
            (f := fun t : ℝ => extRayP c p s1 g (2 ^ k * θ) (t ^ (2 ^ k))) (hhcont _ (hymem hs hs1.le))
            (ContinuousAt.comp (f := fun t : ℝ => t ^ (2 ^ k)) hP hpw)
        · filter_upwards [lt_mem_nhds hs, gt_mem_nhds hs1] with t ht1 ht2
          exact hEbelow t ht1 ht2
    · -- landing
      have hP : Tendsto (fun s : ℝ => extRayP c p s1 g (2 ^ k * θ) (s ^ (2 ^ k))) (𝓝[>] 1) (𝓝 z) :=
        (D.tendsto_extRayP hz hgz).comp (tendsto_pow_nhdsGT_one k)
      have h1 := ((hhcont z hz).tendsto).comp hP
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hs1θ)] with s hs hs1
      exact (hEbelow s hs hs1).symm
    · -- the ray where it is defined
      intro s hs
      by_cases hθs : sθ < s
      · exact hEabove s hθs
      · push Not at hθs
        rw [hEbelow s (lt_of_le_of_lt hG1 hs) (lt_of_le_of_lt hθs hsθs)]
        exact hagree s hs (hθs.trans hsθs.le)
    · -- the Green function
      intro s hs
      by_cases hθs : sθ < s
      · rw [hEabove s hθs]; exact green_dynRay (lt_trans hGc hθs)
      · push Not at hθs
        have hs1 : s < s1θ := lt_of_le_of_lt hθs hsθs
        rw [hEbelow s hs hs1]
        obtain ⟨hpk, hpk1, -⟩ := hpow hs hs1.le
        set y := extRayP c p s1 g (2 ^ k * θ) (s ^ (2 ^ k))
        have hGy : green_function c y = Real.log (s ^ (2 ^ k)) := D.green_extRayP hpk hpk1
        have hit := green_iterate c k (hc' y)
        rw [(hhmem y (hymem hs hs1.le)).2.2, hGy, Real.log_pow] at hit
        have h2 : (0 : ℝ) < 2 ^ k := by positivity
        push_cast at hit
        field_simp at hit
        linarith
    · -- close to `w₀`
      rintro s ⟨hs, hs1⟩
      by_cases hθs : sθ < s
      · rw [hEabove s hθs, ← hagree s (lt_trans hGc hθs) hs1]
        exact (hhmem _ (hymem hs hs1)).1
      · push Not at hθs
        rw [hEbelow s hs (lt_of_le_of_lt hθs hsθs)]
        exact (hhmem _ (hymem hs hs1)).1
  obtain ⟨c1, l1, e1, g1, n1⟩ := key D1 (fun s hs hs1 => Q1 c hcq1 s hs
    (hs1.trans ((min_le_left _ _).trans (min_le_left _ _))))
  obtain ⟨c2, l2, e2, g2, n2⟩ := key D2 (fun s hs hs1 => Q2 c hcq2 s hs
    (hs1.trans ((min_le_left _ _).trans (min_le_right _ _))))
  exact ⟨lt_trans hGc hsθs, _, _, hc' z, c1, c2, l1, l2, e1, e2, g1, g2, n1, n2,
    (hhmem z hz).1, by
      have h1 := (D1.inv z hz).2
      rw [hgz] at h1
      rw [(hhmem z hz).2.2, h1]⟩
end

end MLC.Quadratic
